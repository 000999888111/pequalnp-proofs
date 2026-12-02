import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124883__k13_aux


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
def TARGET_FULL : ℕ := 9363627470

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
lemma hGOAL_eq : enc (allCells.map (fun p => (9363627470 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


def inpw_0 : List W := [⟨42,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨2688,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨172032,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨8322,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨33288,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩,⟨133152,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 174762 34954 139808 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_0 : checkNode 174762 34954 139808 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5) = true := by decide +kernel
lemma sub_0 : SubRefute 174762 5 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨44,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨2816,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨180224,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨16644,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨33288,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩,⟨133152,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 183084 35084 148000 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_1 : checkNode 183084 35084 148000 0xfffff 0 0 5 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 5) = true := by decide +kernel
lemma sub_1 : SubRefute 183084 5 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨56,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨3584,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨229376,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨33288,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨66576,0xf00f0,0x11111,0xe00e0,0xe11e1,0,0,0⟩,⟨133152,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 233016 101384 131632 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_2 : checkNode 233016 101384 131632 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5) = true := by decide +kernel
lemma sub_2 : SubRefute 233016 5 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨11,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨45056,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨2883584,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨266241,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,⟨532482,0x38007,0x12492,0x28005,0x2a495,0,0,0⟩,⟨2129928,0xe38,0x24924,0x618,0x2471c,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 2928651 823306 2105345 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_3 : checkNode 2928651 823306 2105345 0x3ffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 2928651 5 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨13,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨53248,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨3407872,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨266241,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,⟨1064964,0x38007,0x12492,0x28005,0x2a495,0,0,0⟩,⟨2129928,0xe38,0x24924,0x618,0x2471c,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 3461133 1347596 2113537 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_4 : checkNode 3461133 1347596 2113537 0x3ffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 3461133 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨1664,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨106496,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨6815744,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨532608,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨2130432,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨4260864,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 6923904 623744 6300160 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_5 : checkNode 6923904 623744 6300160 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5) = true := by decide +kernel
lemma sub_5 : SubRefute 6923904 5 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨1792,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨114688,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨7340032,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1065216,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨2130432,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨4260864,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 7456512 1148160 6308352 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_6 : checkNode 7456512 1148160 6308352 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 7456512 5 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨2688,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨172032,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨11010048,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨532608,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨2130432,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨8521728,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 11184768 559232 10625536 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_7 : checkNode 11184768 559232 10625536 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 11184768 5 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨2816,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨180224,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨11534336,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1065216,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨2130432,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨8521728,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 11717376 1083648 10633728 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_8 : checkNode 11717376 1083648 10633728 0xfffff 0 0 5 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 5) = true := by decide +kernel
lemma sub_8 : SubRefute 11717376 5 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := [⟨56,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨3584,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨939524096,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨134218248,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨268436496,0xf0,0x99999,0x60,0x99969,0,0,0⟩,⟨536872992,0xf0f00,0x22222,0xd0d00,0xd2d22,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 939527736 671091720 268436016 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_9 : checkNode 939527736 671091720 268436016 0xfffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 939527736 5 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨35,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨143360,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨587202560,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨16781313,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨33562626,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨537002016,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 587345955 570429442 16916513 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_10 : checkNode 587345955 570429442 16916513 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 587345955 5 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := [⟨37,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨151552,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨620756992,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨16781313,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨67125252,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨537002016,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 620908581 603983876 16924705 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_11 : checkNode 620908581 603983876 16924705 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5) = true := by decide +kernel
lemma sub_11 : SubRefute 620908581 5 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := [⟨50,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨204800,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨838860800,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨33562626,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨268501008,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨537002016,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 839065650 570490882 268574768 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_12 : checkNode 839065650 570490882 268574768 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 839065650 5 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨52,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨212992,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨872415232,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨67125252,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨268501008,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨537002016,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 872628276 604045316 268582960 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_13 : checkNode 872628276 604045316 268582960 0xfffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 872628276 5 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨3584,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨229376,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨939524096,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨134251008,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,⟨268502016,0xe07,0x24924,0x603,0x24723,0,0,0⟩,⟨537004032,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 939757056 671190016 268567040 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_14 : checkNode 939757056 671190016 268567040 0x3ffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 939757056 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨41,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨10747904,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨687865856,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨17039361,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨136314888,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨545259552,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 698613801 671350792 27263009 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_15 : checkNode 698613801 671350792 27263009 0xfffff 0 0 5 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 698613801 5 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨1600,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨6553600,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨419430400,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039424,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨136315392,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨272630784,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 425985600 134480960 291504640 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_16 : checkNode 425985600 134480960 291504640 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 425985600 5 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨77824,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨4980736,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨318767104,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨17043456,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨34086912,0xff000,0x11111,0xee000,0xee111,0,0,0⟩,⟨272695296,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 323825664 34410496 289415168 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_17 : checkNode 323825664 34410496 289415168 0xfffff 0 0 5 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5) = true := by decide +kernel
lemma sub_17 : SubRefute 323825664 5 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := [⟨86016,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨5505024,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨352321536,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨17043456,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨68173824,0xff000,0x11111,0xee000,0xee111,0,0,0⟩,⟨272695296,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 357912576 68489216 289423360 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_18 : checkNode 357912576 68489216 289423360 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5) = true := by decide +kernel
lemma sub_18 : SubRefute 357912576 5 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨106496,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨6815744,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨436207616,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨34086912,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨136347648,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨272695296,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 443129856 168394752 274735104 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_19 : checkNode 443129856 168394752 274735104 0xfffff 0 0 5 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5) = true := by decide +kernel
lemma sub_19 : SubRefute 443129856 5 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨114688,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨7340032,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨469762048,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨68173824,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨136347648,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨272695296,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 477216768 202473472 274743296 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_20 : checkNode 477216768 202473472 274743296 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 477216768 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨143360,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨9175040,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨587202560,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨17043456,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨34086912,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨545390592,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 596520960 571215872 25305088 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_21 : checkNode 596520960 571215872 25305088 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 596520960 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨151552,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨9699328,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨620756992,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨17043456,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨68173824,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨545390592,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 630607872 605294592 25313280 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_22 : checkNode 630607872 605294592 25313280 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5) = true := by decide +kernel
lemma sub_22 : SubRefute 630607872 5 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨167936,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨10747904,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨687865856,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨17043456,0xf0f,0x88888,0x707,0x88787,0,0,0⟩,⟨136347648,0xf0f0,0x22222,0xd0d0,0x2d2d2,0,0,0⟩,⟨545390592,0xf0000,0x55555,0xa0000,0xa5555,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 698781696 671387648 27394048 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_23 : checkNode 698781696 671387648 27394048 0xfffff 0 0 5 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 5) = true := by decide +kernel
lemma sub_23 : SubRefute 698781696 5 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := [⟨204800,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨13107200,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨838860800,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨34086912,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨272695296,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨545390592,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 852172800 571015168 281157632 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_24 : checkNode 852172800 571015168 281157632 0xfffff 0 0 5 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 5) = true := by decide +kernel
lemma sub_24 : SubRefute 852172800 5 :=
  prove_submat chk_24 (ball_nil) ok_24
def inpw_25 : List W := [⟨212992,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨13631488,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨872415232,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨68173824,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨272695296,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨545390592,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 886259712 605093888 281165824 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_25 : checkNode 886259712 605093888 281165824 0xfffff 0 0 5 [] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 5) = true := by decide +kernel
lemma sub_25 : SubRefute 886259712 5 :=
  prove_submat chk_25 (ball_nil) ok_25
def inpw_26 : List W := [⟨1664,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨106496,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨27917287424,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨2147491968,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨8589967872,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨17179935744,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 27917395584 8590034048 19327361536 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_26 : checkNode 27917395584 8590034048 19327361536 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 27917395584 5 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := [⟨1792,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨114688,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨30064771072,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨4294983936,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨8589967872,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨17179935744,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 30064887552 8590034176 21474853376 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_27 : checkNode 30064887552 8590034176 21474853376 0xfffff 0 0 5 [] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 5) = true := by decide +kernel
lemma sub_27 : SubRefute 30064887552 5 :=
  prove_submat chk_27 (ball_nil) ok_27
def inpw_28 : List W := [⟨3584,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨229376,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨60129542144,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨8589967872,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨17179935744,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨34359871488,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 60129775104 8590035968 51539739136 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_28 : checkNode 60129775104 8590035968 51539739136 0xfffff 0 0 5 [] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 5) = true := by decide +kernel
lemma sub_28 : SubRefute 60129775104 5 :=
  prove_submat chk_28 (ball_nil) ok_28
def inpw_29 : List W := [⟨45056,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨2883584,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨11811160064,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1074008064,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨2148016128,0xf000,0x99999,0x6000,0x96999,0,0,0⟩,⟨8592064512,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 11814088704 8590757888 3223330816 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_29 : checkNode 11814088704 8590757888 3223330816 0xfffff 0 0 5 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 5) = true := by decide +kernel
lemma sub_29 : SubRefute 11814088704 5 :=
  prove_submat chk_29 (ball_nil) ok_29
def inpw_30 : List W := [⟨53248,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨3407872,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨13958643712,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1074008064,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨4296032256,0xf000,0x99999,0x6000,0x96999,0,0,0⟩,⟨8592064512,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 13962104832 8591282176 5370822656 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_30 : checkNode 13962104832 8591282176 5370822656 0xfffff 0 0 5 [] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 5) = true := by decide +kernel
lemma sub_30 : SubRefute 13962104832 5 :=
  prove_submat chk_30 (ball_nil) ok_30
def inpw_31 : List W := [⟨106496,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨6815744,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2148016128,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨8592064512,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨17184129024,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 27924209664 8590557184 19333652480 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_31 : checkNode 27924209664 8590557184 19333652480 0xfffff 0 0 5 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 5) = true := by decide +kernel
lemma sub_31 : SubRefute 27924209664 5 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := [⟨2883584,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨184549376,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨11811160064,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1090781184,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨2181562368,0xff0,0x88888,0x770,0x88778,0,0,0⟩,⟨8726249472,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 11998593024 8758493184 3240099840 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_32 : checkNode 11998593024 8758493184 3240099840 0xfffff 0 0 5 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 5) = true := by decide +kernel
lemma sub_32 : SubRefute 11998593024 5 :=
  prove_submat chk_32 (ball_nil) ok_32
def inpw_33 : List W := [⟨3407872,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨218103808,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨13958643712,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1090781184,0xf,0x66666,0x9,0x66669,0,0,0⟩,⟨4363124736,0xff0,0x88888,0x770,0x88778,0,0,0⟩,⟨8726249472,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 14180155392 8792571904 5387583488 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_33 : checkNode 14180155392 8792571904 5387583488 0xfffff 0 0 5 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 5) = true := by decide +kernel
lemma sub_33 : SubRefute 14180155392 5 :=
  prove_submat chk_33 (ball_nil) ok_33
def inpw_34 : List W := [⟨58,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨3712,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨237568,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨8322,0x7c1f,0x210842108,0x5c17,0x210845d17,0,0,0⟩,⟨33288,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨66576,0x7c00f8000,0x42108421,0x7800f0000,0x7821f0421,1,0,1⟩,⟨133152,0x1f00000,0x4a5294a52,0xd00000,0x4a4d94a52,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 241338 101514 139824 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_34 : checkNode 241338 101514 139824 0x7ffffffff 32 32 6 [(174762,6)] inpw_34 = true := by decide +kernel
lemma ok_34 : (rs_34).all (fn_34 6) = true := by decide +kernel
lemma sub_34 : SubRefute 241338 6 :=
  prove_submat chk_34 (ball_cons sub_0 (ball_nil)) ok_34
def inpw_35 : List W := [⟨60,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨3840,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨245760,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨16644,0x7c1f,0x210842108,0x5c17,0x210845d17,0,0,0⟩,⟨33288,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨66576,0x7c00f8000,0x42108421,0x7800f0000,0x7821f0421,1,0,1⟩,⟨133152,0x1f00000,0x4a5294a52,0xd00000,0x4a4d94a52,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 249660 101644 148016 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_35 : checkNode 249660 101644 148016 0x7ffffffff 32 32 6 [(183084,6)] inpw_35 = true := by decide +kernel
lemma ok_35 : (rs_35).all (fn_35 6) = true := by decide +kernel
lemma sub_35 : SubRefute 249660 6 :=
  prove_submat chk_35 (ball_cons sub_1 (ball_nil)) ok_35
def inpw_36 : List W := [⟨15,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨61440,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨3932160,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨266241,0xf0f000,0x11111111,0xe0e000,0x11e1e111,0,0,0⟩,⟨532482,0xf00000f,0x22222222,0xd00000d,0x2d22222d,0,0,0⟩,⟨1064964,0xf00000f0,0x44444444,0xb00000b0,0xb44444b4,0,0,0⟩,⟨2129928,0xf0f00,0x88888888,0x70700,0x88878788,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 3993615 1871886 2121729 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_36 : checkNode 3993615 1871886 2121729 0xffffffff 0 0 5 [] inpw_36 = true := by decide +kernel
lemma ok_36 : (rs_36).all (fn_36 5) = true := by decide +kernel
lemma sub_36 : SubRefute 3993615 5 :=
  prove_submat chk_36 (ball_nil) ok_36
def inpw_37 : List W := [⟨39,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨159744,0x3f000,0x71c71c71c,0x23000,0x71c72371c,0,0,0⟩,⟨10223616,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨266241,0xfff000,0x41041041,0xfbe000,0x41fbe041,0,0,0⟩,⟨532482,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0,0,0⟩,⟨1064964,0xfc0000fc0,0x208208208,0xdc0000dc0,0xdc8208dc8,0,0,0⟩,⟨8519712,0x0,0xcb2cb2cb2,0x0,0xcb2cb2cb2,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 10383399 1839110 8544289 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_37 : checkNode 10383399 1839110 8544289 0xfffffffff 0 0 5 [] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 5) = true := by decide +kernel
lemma sub_37 : SubRefute 10383399 5 :=
  prove_submat chk_37 (ball_nil) ok_37
def inpw_38 : List W := [⟨43,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨176128,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨11272192,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨266241,0x3f03f000,0x41041041,0x3e03e000,0x7e07e041,0,0,0⟩,⟨532482,0xfc000003f,0x104104104,0xec000003b,0xec410413b,0,0,0⟩,⟨2129928,0xfc0fc0,0x410410410,0xbc0bc0,0x410bd0bd0,0,0,0⟩,⟨8519712,0x0,0xaaaaaaaaa,0x0,0xaaaaaaaaa,1,0,1⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 11448363 823306 10625057 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_38 : checkNode 11448363 823306 10625057 0xfffffffff 32 32 6 [(2928651,6)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 6) = true := by decide +kernel
lemma sub_38 : SubRefute 11448363 6 :=
  prove_submat chk_38 (ball_cons sub_3 (ball_nil)) ok_38
def inpw_39 : List W := [⟨45,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨184320,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨11796480,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨266241,0x3f03f000,0x41041041,0x3e03e000,0x7e07e041,0,0,0⟩,⟨1064964,0xfc000003f,0x104104104,0xec000003b,0xec410413b,0,0,0⟩,⟨2129928,0xfc0fc0,0x410410410,0xbc0bc0,0x410bd0bd0,0,0,0⟩,⟨8519712,0x0,0xaaaaaaaaa,0x0,0xaaaaaaaaa,1,0,1⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 11980845 1347596 10633249 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_39 : checkNode 11980845 1347596 10633249 0xfffffffff 32 32 6 [(3461133,6)] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 6) = true := by decide +kernel
lemma sub_39 : SubRefute 11980845 6 :=
  prove_submat chk_39 (ball_cons sub_4 (ball_nil)) ok_39
def inpw_40 : List W := [⟨46,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨188416,0xfc0000,0x38e38e38e,0xc40000,0x38ec4e38e,0,0,0⟩,⟨12058624,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨532482,0x3f00003f,0x82082082,0x3d00003d,0xbd0820bd,0,0,0⟩,⟨1064964,0xfc0000fc0,0x104104104,0xec0000ec0,0xec4104ec4,0,0,0⟩,⟨2129928,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨8519712,0x0,0xa69a69a69,0x0,0xa69a69a69,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 12247086 1605646 10641440 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_40 : checkNode 12247086 1605646 10641440 0xfffffffff 0 0 5 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 5) = true := by decide +kernel
lemma sub_40 : SubRefute 12247086 5 :=
  prove_submat chk_40 (ball_nil) ok_40
def inpw_41 : List W := [⟨1728,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨110592,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,⟨7077888,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨266304,0xf00f00f,0x0,0xf00f00f,0xf00f00f,1,0,1⟩,⟨532608,0xf00000f0,0x22222222,0xd00000d0,0xd22222d2,0,0,0⟩,⟨2130432,0xf0000,0x55555555,0xa0000,0x555a5555,0,0,0⟩,⟨4260864,0xf00f00,0x88888888,0x700700,0x88788788,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 7190208 890048 6300160 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_41 : checkNode 7190208 890048 6300160 0xffffffff 32 32 6 [(6923904,6)] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 6) = true := by decide +kernel
lemma sub_41 : SubRefute 7190208 6 :=
  prove_submat chk_41 (ball_cons sub_5 (ball_nil)) ok_41
def inpw_42 : List W := [⟨1920,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨122880,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨7864320,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨532608,0x3e00001f,0x84210842,0x3a00001d,0xba21085d,0,0,0⟩,⟨1065216,0x7c00003e0,0x108421084,0x6c0000360,0x6c8421364,1,0,1⟩,⟨2130432,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨4260864,0x1f07c00,0x421084210,0xf03c00,0x420f83e10,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 7989120 1672576 6316544 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_42 : checkNode 7989120 1672576 6316544 0x7ffffffff 32 32 6 [(6923904,6)] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 6) = true := by decide +kernel
lemma sub_42 : SubRefute 7989120 6 :=
  prove_submat chk_42 (ball_cons sub_5 (ball_nil)) ok_42
def inpw_43 : List W := [⟨2944,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨188416,0xfc0000,0x38e38e38e,0xc40000,0x38ec4e38e,0,0,0⟩,⟨12058624,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨532608,0x3f00003f,0x82082082,0x3d00003d,0xbd0820bd,0,0,0⟩,⟨1065216,0xfc0000fc0,0x104104104,0xec0000ec0,0xec4104ec4,0,0,0⟩,⟨2130432,0xfc0000,0x451451451,0xb80000,0x451b91451,0,0,0⟩,⟨8521728,0x3f000,0xa28a28a28,0x17000,0xa28a17a28,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 12249984 1608064 10641920 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_43 : checkNode 12249984 1608064 10641920 0xfffffffff 0 0 5 [] inpw_43 = true := by decide +kernel
lemma ok_43 : (rs_43).all (fn_43 5) = true := by decide +kernel
lemma sub_43 : SubRefute 12249984 5 :=
  prove_submat chk_43 (ball_nil) ok_43
def inpw_44 : List W := [⟨3712,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨237568,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨15204352,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨532608,0xfc000003f,0x82082082,0xf4000003d,0xf420820bd,0,0,0⟩,⟨2130432,0xfc0000,0x249249249,0xd80000,0x249d89249,0,0,0⟩,⟨4260864,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨8521728,0x3f000,0x924924924,0x1b000,0x92491b924,1,0,1⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 15445632 625792 14819840 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_44 : checkNode 15445632 625792 14819840 0xfffffffff 32 32 6 [(6923904,6)] inpw_44 = true := by decide +kernel
lemma ok_44 : (rs_44).all (fn_44 6) = true := by decide +kernel
lemma sub_44 : SubRefute 15445632 6 :=
  prove_submat chk_44 (ball_cons sub_5 (ball_nil)) ok_44
def inpw_45 : List W := [⟨3840,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨245760,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨15728640,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1065216,0xfc000003f,0x82082082,0xf4000003d,0xf420820bd,0,0,0⟩,⟨2130432,0xfc0000,0x249249249,0xd80000,0x249d89249,0,0,0⟩,⟨4260864,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨8521728,0x3f000,0x924924924,0x1b000,0x92491b924,1,0,1⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 15978240 1150208 14828032 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_45 : checkNode 15978240 1150208 14828032 0xfffffffff 32 32 6 [(7456512,6)] inpw_45 = true := by decide +kernel
lemma ok_45 : (rs_45).all (fn_45 6) = true := by decide +kernel
lemma sub_45 : SubRefute 15978240 6 :=
  prove_submat chk_45 (ball_cons sub_6 (ball_nil)) ok_45
def inpw_46 : List W := [⟨44,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨2816,0xfff000,0x82082082,0xf7d000,0x82f7d082,0,0,0⟩,⟨180224,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0,0,0⟩,⟨11534336,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨1065220,0xfc003f03f,0x104104104,0xec003b03b,0xec413b13b,0,0,0⟩,⟨2130440,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0,0,0⟩,⟨8521760,0xfc0000,0xa69a69a69,0x580000,0xa695a9a69,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 11717420 1083660 10633760 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_46 : checkNode 11717420 1083660 10633760 0xfffffffff 32 32 6 [(183084,6)] inpw_46 = true := by decide +kernel
lemma ok_46 : (rs_46).all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 11717420 6 :=
  prove_submat chk_46 (ball_cons sub_1 (ball_nil)) ok_46
def inpw_47 : List W := [⟨58,0xff,0x33333333,0xcc,0x333333cc,0,0,0⟩,⟨3712,0xfff00,0x44444444,0xbbb00,0x444bbb44,0,0,0⟩,⟨973078528,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨33554562,0xf00f0f,0x0,0xf00f0f,0xf00f0f,1,0,1⟩,⟨134218248,0xf0000f0,0x44444444,0xb0000b0,0x4b4444b4,0,0,0⟩,⟨268436496,0xf000,0x99999999,0x6000,0x99996999,0,0,0⟩,⟨536872992,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 973082298 704646282 268436016 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_47 : checkNode 973082298 704646282 268436016 0xffffffff 32 32 6 [(939527736,6)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 6) = true := by decide +kernel
lemma sub_47 : SubRefute 973082298 6 :=
  prove_submat chk_47 (ball_cons sub_9 (ball_nil)) ok_47
def inpw_48 : List W := [⟨60,0xff,0x33333333,0xcc,0x333333cc,0,0,0⟩,⟨3840,0xfff00,0x44444444,0xbbb00,0x444bbb44,0,0,0⟩,⟨1006632960,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨67109124,0xf00f0f,0x0,0xf00f0f,0xf00f0f,1,0,1⟩,⟨134218248,0xf0000f0,0x44444444,0xb0000b0,0x4b4444b4,0,0,0⟩,⟨268436496,0xf000,0x99999999,0x6000,0x99996999,0,0,0⟩,⟨536872992,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 1006636860 738200844 268436016 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_48 : checkNode 1006636860 738200844 268436016 0xffffffff 32 32 6 [(939527736,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 6) = true := by decide +kernel
lemma sub_48 : SubRefute 1006636860 6 :=
  prove_submat chk_48 (ball_cons sub_9 (ball_nil)) ok_48
def inpw_49 : List W := [⟨39,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨159744,0x3f000,0x71c71c71c,0x23000,0x71c72371c,0,0,0⟩,⟨654311424,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨16781313,0x3f000,0x861861861,0x1e000,0x86185e861,0,0,0⟩,⟨33562626,0xfc003f,0x104104104,0xec003b,0x104ec413b,0,0,0⟩,⟨67125252,0x3f000fc0,0x208208208,0x37000dc0,0x237208dc8,0,0,0⟩,⟨537002016,0xfc0000000,0x492492492,0xb40000000,0xb52492492,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 654471207 637538310 16932897 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_49 : checkNode 654471207 637538310 16932897 0xfffffffff 0 0 5 [] inpw_49 = true := by decide +kernel
lemma ok_49 : (rs_49).all (fn_49 5) = true := by decide +kernel
lemma sub_49 : SubRefute 654471207 5 :=
  prove_submat chk_49 (ball_nil) ok_49
def inpw_50 : List W := [⟨43,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨176128,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨721420288,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨16781313,0x7c00,0x46318c631,0x3800,0x46318ba31,0,0,0⟩,⟨33562626,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0,0,0⟩,⟨134250504,0x3e0f83e0,0x0,0x3e0f83e0,0x3e0f83e0,1,0,1⟩,⟨537002016,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 721596459 704679946 16916513 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_50 : checkNode 721596459 704679946 16916513 0x7ffffffff 32 32 6 [(587345955,6)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 6) = true := by decide +kernel
lemma sub_50 : SubRefute 721596459 6 :=
  prove_submat chk_50 (ball_cons sub_10 (ball_nil)) ok_50
def inpw_51 : List W := [⟨45,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨184320,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨754974720,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨16781313,0x7c00,0x46318c631,0x3800,0x46318ba31,0,0,0⟩,⟨67125252,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0,0,0⟩,⟨134250504,0x3e0f83e0,0x0,0x3e0f83e0,0x3e0f83e0,1,0,1⟩,⟨537002016,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 755159085 738234380 16924705 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_51 : checkNode 755159085 738234380 16924705 0x7ffffffff 32 32 6 [(620908581,6)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 6) = true := by decide +kernel
lemma sub_51 : SubRefute 755159085 6 :=
  prove_submat chk_51 (ball_cons sub_11 (ball_nil)) ok_51
def inpw_52 : List W := [⟨58,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨237568,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨973078528,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨33562626,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0,0,0⟩,⟨134250504,0x3e007fe0,0x0,0x3e007fe0,0x3e007fe0,1,0,1⟩,⟨268501008,0xf8000,0x46318c631,0x70000,0x463174631,0,0,0⟩,⟨537002016,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 973316154 704741386 268574768 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_52 : checkNode 973316154 704741386 268574768 0x7ffffffff 32 32 6 [(839065650,6)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 6) = true := by decide +kernel
lemma sub_52 : SubRefute 973316154 6 :=
  prove_submat chk_52 (ball_cons sub_12 (ball_nil)) ok_52
def inpw_53 : List W := [⟨60,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨245760,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨1006632960,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨67125252,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0,0,0⟩,⟨134250504,0x3e007fe0,0x0,0x3e007fe0,0x3e007fe0,1,0,1⟩,⟨268501008,0xf8000,0x46318c631,0x70000,0x463174631,0,0,0⟩,⟨537002016,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 1006878780 738295820 268582960 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_53 : checkNode 1006878780 738295820 268582960 0x7ffffffff 32 32 6 [(872628276,6)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 1006878780 6 :=
  prove_submat chk_53 (ball_cons sub_13 (ball_nil)) ok_53
def inpw_54 : List W := [⟨1920,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨122880,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨503316480,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨33562752,0xf0000f,0x22222222,0xd0000d,0x22d2222d,0,0,0⟩,⟨67125504,0xf0000f0,0x44444444,0xb0000b0,0x4b4444b4,0,0,0⟩,⟨134251008,0xf000f000,0x11111111,0xe000e000,0xe111e111,0,0,0⟩,⟨268502016,0xf0f00,0x88888888,0x70700,0x88878788,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 503441280 234980736 268460544 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_54 : checkNode 503441280 234980736 268460544 0xffffffff 0 0 5 [] inpw_54 = true := by decide +kernel
lemma ok_54 : (rs_54).all (fn_54 5) = true := by decide +kernel
lemma sub_54 : SubRefute 503441280 5 :=
  prove_submat chk_54 (ball_nil) ok_54
def inpw_55 : List W := [⟨3840,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨245760,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨1006632960,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨67125504,0xf0000f,0x22222222,0xd0000d,0x22d2222d,0,0,0⟩,⟨134251008,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0,0,0⟩,⟨268502016,0xf00f0,0x88888888,0x70070,0x88878878,0,0,0⟩,⟨537004032,0xf0000f00,0x44444444,0xb0000b00,0xb4444b44,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 1006882560 738299136 268583424 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_55 : checkNode 1006882560 738299136 268583424 0xffffffff 0 0 5 [] inpw_55 = true := by decide +kernel
lemma ok_55 : (rs_55).all (fn_55 5) = true := by decide +kernel
lemma sub_55 : SubRefute 1006882560 5 :=
  prove_submat chk_55 (ball_nil) ok_55
def inpw_56 : List W := [⟨50,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨3200,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨204800,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨838860800,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨33562754,0x3e0003ff,0x108421084,0x3600037b,0x13642137b,0,0,0⟩,⟨268502032,0x1f07c00,0x46318c631,0xe03800,0x462e8ba31,0,0,0⟩,⟨537004064,0x7c00f8000,0x294a5294a,0x5400a8000,0x554aaa94a,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 839068850 570494082 268574768 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_56 : checkNode 839068850 570494082 268574768 0x7ffffffff 32 32 6 [(839065650,6)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 839068850 6 :=
  prove_submat chk_56 (ball_cons sub_12 (ball_nil)) ok_56
def inpw_57 : List W := [⟨52,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨3328,0xfffe0,0x0,0xfffe0,0xfffe0,1,0,1⟩,⟨212992,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨872415232,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨67125508,0x3e0003ff,0x108421084,0x3600037b,0x13642137b,0,0,0⟩,⟨268502032,0x1f07c00,0x46318c631,0xe03800,0x462e8ba31,0,0,0⟩,⟨537004064,0x7c00f8000,0x294a5294a,0x5400a8000,0x554aaa94a,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 872631604 604048644 268582960 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_57 : checkNode 872631604 604048644 268582960 0x7ffffffff 32 32 6 [(872628276,6)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 6) = true := by decide +kernel
lemma sub_57 : SubRefute 872631604 6 :=
  prove_submat chk_57 (ball_cons sub_13 (ball_nil)) ok_57
def inpw_58 : List W := [⟨56,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨3584,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨229376,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0,0,0⟩,⟨939524096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨134251016,0x3e0f801f,0x108421084,0x360d801b,0x1364d909b,0,0,0⟩,⟨268502032,0x1f003e0,0x46318c631,0xe001c0,0x462e8c5d1,0,0,0⟩,⟨537004064,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0,0,0⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 939757112 671190024 268567088 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_58 : checkNode 939757112 671190024 268567088 0x7ffffffff 32 32 6 [(233016,6)] inpw_58 = true := by decide +kernel
lemma ok_58 : (rs_58).all (fn_58 6) = true := by decide +kernel
lemma sub_58 : SubRefute 939757112 6 :=
  prove_submat chk_58 (ball_cons sub_2 (ball_nil)) ok_58
def inpw_59 : List W := [⟨43,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨11272192,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨721420288,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17039361,0x7c00,0x46318c631,0x3800,0x46318ba31,0,0,0⟩,⟨34078722,0x1ff801f,0x0,0x1ff801f,0x1ff801f,1,0,1⟩,⟨136314888,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨545259552,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 732692523 705429514 27263009 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_59 : checkNode 732692523 705429514 27263009 0x7ffffffff 32 32 6 [(698613801,6)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 6) = true := by decide +kernel
lemma sub_59 : SubRefute 732692523 6 :=
  prove_submat chk_59 (ball_cons sub_15 (ball_nil)) ok_59
def inpw_60 : List W := [⟨45,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨11796480,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨754974720,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17039361,0x7c00,0x46318c631,0x3800,0x46318ba31,0,0,0⟩,⟨68157444,0x1ff801f,0x0,0x1ff801f,0x1ff801f,1,0,1⟩,⟨136314888,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨545259552,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 766771245 739508236 27263009 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_60 : checkNode 766771245 739508236 27263009 0x7ffffffff 32 32 6 [(698613801,6)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 6) = true := by decide +kernel
lemma sub_60 : SubRefute 766771245 6 :=
  prove_submat chk_60 (ball_cons sub_15 (ball_nil)) ok_60
def inpw_61 : List W := [⟨1728,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨7077888,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨452984832,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17039424,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨34078848,0x3ff003e0,0x0,0x3ff003e0,0x3ff003e0,1,0,1⟩,⟨136315392,0x7c0000000,0xc6318c63,0x700000000,0x706318c63,0,0,0⟩,⟨272630784,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 460064448 168559808 291504640 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_61 : checkNode 460064448 168559808 291504640 0x7ffffffff 32 32 6 [(425985600,6)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 6) = true := by decide +kernel
lemma sub_61 : SubRefute 460064448 6 :=
  prove_submat chk_61 (ball_cons sub_16 (ball_nil)) ok_61
def inpw_62 : List W := [⟨1856,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨7602176,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨486539264,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17039424,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨68157696,0x3ff003e0,0x0,0x3ff003e0,0x3ff003e0,1,0,1⟩,⟨136315392,0x7c0000000,0xc6318c63,0x700000000,0x706318c63,0,0,0⟩,⟨272630784,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 494143296 202638656 291504640 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_62 : checkNode 494143296 202638656 291504640 0x7ffffffff 32 32 6 [(425985600,6)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 6) = true := by decide +kernel
lemma sub_62 : SubRefute 494143296 6 :=
  prove_submat chk_62 (ball_cons sub_16 (ball_nil)) ok_62
def inpw_63 : List W := [⟨61440,0xff,0x33333333,0xcc,0x333333cc,0,0,0⟩,⟨3932160,0xfff00,0x44444444,0xbbb00,0x444bbb44,0,0,0⟩,⟨251658240,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,⟨17043456,0xf0f,0x88888888,0x707,0x88888787,0,0,0⟩,⟨34086912,0xf0f000,0x11111111,0xe0e000,0x11e1e111,0,0,0⟩,⟨68173824,0xf0f0000,0x22222222,0xd0d0000,0x2d2d2222,0,0,0⟩,⟨136347648,0xf00000f0,0x44444444,0xb00000b0,0xb44444b4,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 255651840 236752896 18898944 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_63 : checkNode 255651840 236752896 18898944 0xffffffff 0 0 5 [] inpw_63 = true := by decide +kernel
lemma ok_63 : (rs_63).all (fn_63 5) = true := by decide +kernel
lemma sub_63 : SubRefute 255651840 5 :=
  prove_submat chk_63 (ball_nil) ok_63
def inpw_64 : List W := [⟨110592,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨7077888,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨452984832,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17043456,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨34086912,0x3ff00000,0x42108421,0x3de00000,0x7de08421,0,0,0⟩,⟨136347648,0x7c00003e0,0x84210842,0x7400003a0,0x744210ba2,1,0,1⟩,⟨272695296,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 460173312 168660992 291512320 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_64 : checkNode 460173312 168660992 291512320 0x7ffffffff 32 32 6 [(323825664,6)] inpw_64 = true := by decide +kernel
lemma ok_64 : (rs_64).all (fn_64 6) = true := by decide +kernel
lemma sub_64 : SubRefute 460173312 6 :=
  prove_submat chk_64 (ball_cons sub_17 (ball_nil)) ok_64
def inpw_65 : List W := [⟨118784,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨7602176,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨486539264,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17043456,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨68173824,0x3ff00000,0x42108421,0x3de00000,0x7de08421,0,0,0⟩,⟨136347648,0x7c00003e0,0x84210842,0x7400003a0,0x744210ba2,1,0,1⟩,⟨272695296,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 494260224 202739712 291520512 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_65 : checkNode 494260224 202739712 291520512 0x7ffffffff 32 32 6 [(357912576,6)] inpw_65 = true := by decide +kernel
lemma ok_65 : (rs_65).all (fn_65 6) = true := by decide +kernel
lemma sub_65 : SubRefute 494260224 6 :=
  prove_submat chk_65 (ball_cons sub_18 (ball_nil)) ok_65
def inpw_66 : List W := [⟨122880,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨7864320,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨503316480,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨34086912,0x1f07c00,0x42108421,0x1e07800,0x43e0f821,0,0,0⟩,⟨68173824,0x3e0f8000,0x84210842,0x3a0e8000,0xba2e8842,1,0,1⟩,⟨136347648,0x7c000001f,0x108421084,0x6c000001b,0x6c842109b,0,0,0⟩,⟨272695296,0x3e0,0x6318c6318,0xe0,0x6318c60f8,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 511303680 236552192 274751488 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_66 : checkNode 511303680 236552192 274751488 0x7ffffffff 32 32 6 [(443129856,6)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 6) = true := by decide +kernel
lemma sub_66 : SubRefute 511303680 6 :=
  prove_submat chk_66 (ball_cons sub_19 (ball_nil)) ok_66
def inpw_67 : List W := [⟨159744,0x1f,0x1ce739ce7,0x18,0x1ce739cf8,0,0,0⟩,⟨10223616,0xfffe0,0x210842108,0xbdee0,0x2108bdee8,0,0,0⟩,⟨654311424,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17043456,0x3ff,0x421084210,0x1ef,0x4210841ef,0,0,0⟩,⟨34086912,0x1f07c00,0x42108421,0x1e07800,0x43e0f821,0,0,0⟩,⟨68173824,0x3e0f8000,0x84210842,0x3a0e8000,0xba2e8842,0,0,0⟩,⟨545390592,0x7c0000000,0x318c6318c,0x4c0000000,0x4d8c6318c,0,0,0⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 664694784 639373312 25321472 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_67 : checkNode 664694784 639373312 25321472 0x7ffffffff 0 0 5 [] inpw_67 = true := by decide +kernel
lemma ok_67 : (rs_67).all (fn_67 5) = true := by decide +kernel
lemma sub_67 : SubRefute 664694784 5 :=
  prove_submat chk_67 (ball_nil) ok_67
def inpw_68 : List W := [⟨176128,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨11272192,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨721420288,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17043456,0x7c1f,0x421084210,0x3c0f,0x421083e0f,0,0,0⟩,⟨34086912,0x1ff8000,0x42108421,0x1ef0000,0x43ef0421,0,0,0⟩,⟨136347648,0x3e0003e0,0x108421084,0x36000360,0x136421364,1,0,1⟩,⟨545390592,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 732868608 705466368 27402240 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_68 : checkNode 732868608 705466368 27402240 0x7ffffffff 32 32 6 [(596520960,6)] inpw_68 = true := by decide +kernel
lemma ok_68 : (rs_68).all (fn_68 6) = true := by decide +kernel
lemma sub_68 : SubRefute 732868608 6 :=
  prove_submat chk_68 (ball_cons sub_21 (ball_nil)) ok_68
def inpw_69 : List W := [⟨184320,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨11796480,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨754974720,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17043456,0x7c1f,0x421084210,0x3c0f,0x421083e0f,0,0,0⟩,⟨68173824,0x1ff8000,0x42108421,0x1ef0000,0x43ef0421,0,0,0⟩,⟨136347648,0x3e0003e0,0x108421084,0x36000360,0x136421364,1,0,1⟩,⟨545390592,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 766955520 739545088 27410432 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_69 : checkNode 766955520 739545088 27410432 0x7ffffffff 32 32 6 [(630607872,6)] inpw_69 = true := by decide +kernel
lemma ok_69 : (rs_69).all (fn_69 6) = true := by decide +kernel
lemma sub_69 : SubRefute 766955520 6 :=
  prove_submat chk_69 (ball_cons sub_22 (ball_nil)) ok_69
def inpw_70 : List W := [⟨208896,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨13369344,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨855638016,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨17043456,0x3f03f,0x410410410,0x2f02f,0x41042f42f,0,0,0⟩,⟨34086912,0x3ffc0000,0x41041041,0x3ef80000,0x7ef81041,0,0,0⟩,⟨272695296,0xfc0,0x924924924,0x6c0,0x9249246e4,0,0,0⟩,⟨545390592,0xfc0000000,0x28a28a28a,0xd40000000,0xd4a28a28a,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 869216256 571281408 297934848 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_70 : checkNode 869216256 571281408 297934848 0xfffffffff 0 0 7 [] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 7) = true := by decide +kernel
lemma sub_70 : SubRefute 869216256 7 :=
  prove_submat chk_70 (ball_nil) ok_70
def inpw_71 : List W := [⟨217088,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨13893632,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨889192448,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨17043456,0x3f03f,0x410410410,0x2f02f,0x41042f42f,0,0,0⟩,⟨68173824,0x3ffc0000,0x41041041,0x3ef80000,0x7ef81041,0,0,0⟩,⟨272695296,0xfc0,0x924924924,0x6c0,0x9249246e4,0,0,0⟩,⟨545390592,0xfc0000000,0x28a28a28a,0xd40000000,0xd4a28a28a,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 903303168 605360128 297943040 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_71 : checkNode 903303168 605360128 297943040 0xfffffffff 0 0 7 [] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 7) = true := by decide +kernel
lemma sub_71 : SubRefute 903303168 7 :=
  prove_submat chk_71 (ball_nil) ok_71
def inpw_72 : List W := [⟨237568,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨15204352,0x3f000,0x71c71c71c,0x23000,0x71c72371c,0,0,0⟩,⟨973078528,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨34086912,0xfff000,0x41041041,0xfbe000,0x41fbe041,0,0,0⟩,⟨136347648,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0,0,0⟩,⟨272695296,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩,⟨545390592,0xfc0000000,0x492492492,0xb40000000,0xb52492492,1,0,1⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 988520448 705265664 283254784 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_72 : checkNode 988520448 705265664 283254784 0xfffffffff 32 32 6 [(443129856,6)] inpw_72 = true := by decide +kernel
lemma ok_72 : (rs_72).all (fn_72 6) = true := by decide +kernel
lemma sub_72 : SubRefute 988520448 6 :=
  prove_submat chk_72 (ball_cons sub_19 (ball_nil)) ok_72
def inpw_73 : List W := [⟨245760,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨15728640,0x3f000,0x71c71c71c,0x23000,0x71c72371c,0,0,0⟩,⟨1006632960,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨68173824,0xfff000,0x41041041,0xfbe000,0x41fbe041,0,0,0⟩,⟨136347648,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0,0,0⟩,⟨272695296,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩,⟨545390592,0xfc0000000,0x492492492,0xb40000000,0xb52492492,1,0,1⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 1022607360 739344384 283262976 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_73 : checkNode 1022607360 739344384 283262976 0xfffffffff 32 32 6 [(477216768,6)] inpw_73 = true := by decide +kernel
lemma ok_73 : (rs_73).all (fn_73 6) = true := by decide +kernel
lemma sub_73 : SubRefute 1022607360 6 :=
  prove_submat chk_73 (ball_cons sub_20 (ball_nil)) ok_73
def inpw_74 : List W := [⟨11,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨45056,0xff00,0x22222222,0xdd00,0x2222dd22,0,0,0⟩,⟨2883584,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,⟨184549376,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨17043457,0xf0f00,0x99999999,0x60600,0x99969699,0,0,0⟩,⟨34086914,0xff0000f,0x22222222,0xdd0000d,0x2dd2222d,0,0,0⟩,⟨136347656,0xf000f0f0,0x44444444,0xb000b0b0,0xb444b4b4,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 187478027 168595466 18882561 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_74 : checkNode 187478027 168595466 18882561 0xffffffff 0 0 5 [] inpw_74 = true := by decide +kernel
lemma ok_74 : (rs_74).all (fn_74 5) = true := by decide +kernel
lemma sub_74 : SubRefute 187478027 5 :=
  prove_submat chk_74 (ball_nil) ok_74
def inpw_75 : List W := [⟨13,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨53248,0xff00,0x22222222,0xdd00,0x2222dd22,0,0,0⟩,⟨3407872,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,⟨218103808,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨17043457,0xf0f00,0x99999999,0x60600,0x99969699,0,0,0⟩,⟨68173828,0xff0000f,0x22222222,0xdd0000d,0x2dd2222d,0,0,0⟩,⟨136347656,0xf000f0f0,0x44444444,0xb000b0b0,0xb444b4b4,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 221564941 202674188 18890753 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_75 : checkNode 221564941 202674188 18890753 0xffffffff 0 0 5 [] inpw_75 = true := by decide +kernel
lemma ok_75 : (rs_75).all (fn_75 5) = true := by decide +kernel
lemma sub_75 : SubRefute 221564941 5 :=
  prove_submat chk_75 (ball_nil) ok_75
def inpw_76 : List W := [⟨35,0x3f,0xc30c30c3,0x3c,0xc30c30fc,1,0,1⟩,⟨143360,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0,0,0⟩,⟨9175040,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨587202560,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨17043457,0x3ffc0,0x861861861,0x1e780,0x86185e7a1,0,0,0⟩,⟨34086914,0x3ffc003f,0x104104104,0x3bec003b,0x13bec413b,0,0,0⟩,⟨545390624,0xfc0000000,0x69a69a69a,0x940000000,0x95a69a69a,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 596520995 571215874 25305121 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_76 : checkNode 596520995 571215874 25305121 0xfffffffff 32 32 6 [(596520960,6)] inpw_76 = true := by decide +kernel
lemma ok_76 : (rs_76).all (fn_76 6) = true := by decide +kernel
lemma sub_76 : SubRefute 596520995 6 :=
  prove_submat chk_76 (ball_cons sub_21 (ball_nil)) ok_76
def inpw_77 : List W := [⟨37,0x3f,0xc30c30c3,0x3c,0xc30c30fc,1,0,1⟩,⟨151552,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0,0,0⟩,⟨9699328,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨620756992,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨17043457,0x3ffc0,0x861861861,0x1e780,0x86185e7a1,0,0,0⟩,⟨68173828,0x3ffc003f,0x104104104,0x3bec003b,0x13bec413b,0,0,0⟩,⟨545390624,0xfc0000000,0x69a69a69a,0x940000000,0x95a69a69a,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 630607909 605294596 25313313 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_77 : checkNode 630607909 605294596 25313313 0xfffffffff 32 32 6 [(630607872,6)] inpw_77 = true := by decide +kernel
lemma ok_77 : (rs_77).all (fn_77 6) = true := by decide +kernel
lemma sub_77 : SubRefute 630607909 6 :=
  prove_submat chk_77 (ball_cons sub_22 (ball_nil)) ok_77
def inpw_78 : List W := [⟨41,0x3f,0xc30c30c3,0x3c,0xc30c30fc,1,0,1⟩,⟨167936,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨10747904,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨687865856,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨17043457,0xfc0fc0,0x861861861,0x780780,0x8617a17a1,0,0,0⟩,⟨136347656,0x3f03f03f,0x208208208,0x37037037,0x237237237,0,0,0⟩,⟨545390624,0xfc0000000,0x596596596,0xa40000000,0xa56596596,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 698781737 671387656 27394081 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_78 : checkNode 698781737 671387656 27394081 0xfffffffff 32 32 6 [(698781696,6)] inpw_78 = true := by decide +kernel
lemma ok_78 : (rs_78).all (fn_78 6) = true := by decide +kernel
lemma sub_78 : SubRefute 698781737 6 :=
  prove_submat chk_78 (ball_cons sub_23 (ball_nil)) ok_78
def inpw_79 : List W := [⟨42,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨172032,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0,0,0⟩,⟨11010048,0xf8000,0x6318c6318,0x38000,0x63183e318,0,0,0⟩,⟨704643072,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0,0,0⟩,⟨34086914,0x1ff801f,0x84210842,0x1de801d,0x85de885d,0,0,0⟩,⟨136347656,0x3e007fe0,0x210842108,0x2e005ee0,0x22e845ee8,0,0,0⟩,⟨545390624,0x7c0000000,0x56b5ad6b5,0x280000000,0x2ab5ad6b5,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 715825194 705200138 10625056 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_79 : checkNode 715825194 705200138 10625056 0x7ffffffff 0 0 5 [] inpw_79 = true := by decide +kernel
lemma ok_79 : (rs_79).all (fn_79 5) = true := by decide +kernel
lemma sub_79 : SubRefute 715825194 5 :=
  prove_submat chk_79 (ball_nil) ok_79
def inpw_80 : List W := [⟨44,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨180224,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0,0,0⟩,⟨11534336,0xf8000,0x6318c6318,0x38000,0x63183e318,0,0,0⟩,⟨738197504,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0,0,0⟩,⟨68173828,0x1ff801f,0x84210842,0x1de801d,0x85de885d,0,0,0⟩,⟨136347656,0x3e007fe0,0x210842108,0x2e005ee0,0x22e845ee8,0,0,0⟩,⟨545390624,0x7c0000000,0x56b5ad6b5,0x280000000,0x2ab5ad6b5,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 749912108 739278860 10633248 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_80 : checkNode 749912108 739278860 10633248 0x7ffffffff 0 0 5 [] inpw_80 = true := by decide +kernel
lemma ok_80 : (rs_80).all (fn_80 5) = true := by decide +kernel
lemma sub_80 : SubRefute 749912108 5 :=
  prove_submat chk_80 (ball_nil) ok_80
def inpw_81 : List W := [⟨1344,0xfff,0x0,0xfff,0xfff,1,0,1⟩,⟨86016,0xff000,0x11111111,0xee000,0x111ee111,0,0,0⟩,⟨5505024,0xff00000,0x22222222,0xdd00000,0x2dd22222,0,0,0⟩,⟨352321536,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0,0,0⟩,⟨17043520,0xf0f00f,0x44444444,0xb0b00b,0x44b4b44b,0,0,0⟩,⟨68174080,0xff0000f0,0x11111111,0xee0000e0,0xee1111e1,0,0,0⟩,⟨272696320,0xf0f00,0xaaaaaaaa,0x50500,0xaaa5a5aa,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 357913920 68490560 289423360 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_81 : checkNode 357913920 68490560 289423360 0xffffffff 32 32 6 [(357912576,6)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 6) = true := by decide +kernel
lemma sub_81 : SubRefute 357913920 6 :=
  prove_submat chk_81 (ball_cons sub_18 (ball_nil)) ok_81
def inpw_82 : List W := [⟨1600,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨102400,0x1fffc00,0x0,0x1fffc00,0x1fffc00,1,0,1⟩,⟨6553600,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0,0,0⟩,⟨419430400,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨17043520,0x3e007c1f,0x210842108,0x2e005c17,0x22e845d17,0,0,0⟩,⟨136348160,0x7c00f8000,0xc6318c63,0x7000e0000,0x7063e0c63,0,0,0⟩,⟨272696320,0x1f003e0,0x5294a5294,0xb00160,0x528ba5174,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 426088000 134583360 291504640 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_82 : checkNode 426088000 134583360 291504640 0x7ffffffff 32 32 6 [(425985600,6)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 6) = true := by decide +kernel
lemma sub_82 : SubRefute 426088000 6 :=
  prove_submat chk_82 (ball_cons sub_16 (ball_nil)) ok_82
def inpw_83 : List W := [⟨1664,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨106496,0xffc00,0x84210842,0xef400,0x842ef442,0,0,0⟩,⟨6815744,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨436207616,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨34087040,0x3ff0001f,0x84210842,0x3bd0001d,0xbbd1085d,0,0,0⟩,⟨136348160,0x7c0007c00,0x14a5294a5,0x680006800,0x68a52e8a5,0,0,0⟩,⟨272696320,0xf83e0,0x6318c6318,0x380e0,0x63183e0f8,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 443131520 168395904 274735616 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_83 : checkNode 443131520 168395904 274735616 0x7ffffffff 32 32 6 [(6923904,6)] inpw_83 = true := by decide +kernel
lemma ok_83 : (rs_83).all (fn_83 6) = true := by decide +kernel
lemma sub_83 : SubRefute 443131520 6 :=
  prove_submat chk_83 (ball_cons sub_5 (ball_nil)) ok_83
def inpw_84 : List W := [⟨1792,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨114688,0xffc00,0x84210842,0xef400,0x842ef442,0,0,0⟩,⟨7340032,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨469762048,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨68174080,0x3ff0001f,0x84210842,0x3bd0001d,0xbbd1085d,0,0,0⟩,⟨136348160,0x7c0007c00,0x14a5294a5,0x680006800,0x68a52e8a5,0,0,0⟩,⟨272696320,0xf83e0,0x6318c6318,0x380e0,0x63183e0f8,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 477218560 202474752 274743808 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_84 : checkNode 477218560 202474752 274743808 0x7ffffffff 32 32 6 [(7456512,6)] inpw_84 = true := by decide +kernel
lemma ok_84 : (rs_84).all (fn_84 6) = true := by decide +kernel
lemma sub_84 : SubRefute 477218560 6 :=
  prove_submat chk_84 (ball_cons sub_6 (ball_nil)) ok_84
def inpw_85 : List W := [⟨2688,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨172032,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0,0,0⟩,⟨11010048,0xf8000,0x6318c6318,0x38000,0x63183e318,0,0,0⟩,⟨704643072,0x7fff00000,0x0,0x7fff00000,0x7fff00000,1,0,1⟩,⟨34087040,0x1ff801f,0x84210842,0x1de801d,0x85de885d,0,0,0⟩,⟨136348160,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0,0,0⟩,⟨545392640,0x7c00003e0,0x5294a5294,0x2c0000160,0x2e94a5174,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 715827840 705202304 10625536 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_85 : checkNode 715827840 705202304 10625536 0x7ffffffff 32 32 6 [(11184768,6)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 6) = true := by decide +kernel
lemma sub_85 : SubRefute 715827840 6 :=
  prove_submat chk_85 (ball_cons sub_7 (ball_nil)) ok_85
def inpw_86 : List W := [⟨2816,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨180224,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0,0,0⟩,⟨11534336,0xf8000,0x6318c6318,0x38000,0x63183e318,0,0,0⟩,⟨738197504,0x7fff00000,0x0,0x7fff00000,0x7fff00000,1,0,1⟩,⟨68174080,0x1ff801f,0x84210842,0x1de801d,0x85de885d,0,0,0⟩,⟨136348160,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0,0,0⟩,⟨545392640,0x7c00003e0,0x5294a5294,0x2c0000160,0x2e94a5174,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 749914880 739281152 10633728 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_86 : checkNode 749914880 739281152 10633728 0x7ffffffff 32 32 6 [(11717376,6)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 6) = true := by decide +kernel
lemma sub_86 : SubRefute 749914880 6 :=
  prove_submat chk_86 (ball_cons sub_8 (ball_nil)) ok_86
def inpw_87 : List W := [⟨3200,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨204800,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨13107200,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨838860800,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨34087040,0x3ff0001f,0x42108421,0x3de0001e,0x7de0843e,0,0,0⟩,⟨272696320,0xf83e0,0x5294a5294,0x58160,0x52945d174,0,0,0⟩,⟨545392640,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 852176000 571018368 281157632 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_87 : checkNode 852176000 571018368 281157632 0x7ffffffff 32 32 6 [(852172800,6)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 6) = true := by decide +kernel
lemma sub_87 : SubRefute 852176000 6 :=
  prove_submat chk_87 (ball_cons sub_24 (ball_nil)) ok_87
def inpw_88 : List W := [⟨3328,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨212992,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨13631488,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨872415232,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨68174080,0x3ff0001f,0x42108421,0x3de0001e,0x7de0843e,0,0,0⟩,⟨272696320,0xf83e0,0x5294a5294,0x58160,0x52945d174,0,0,0⟩,⟨545392640,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 886263040 605097216 281165824 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_88 : checkNode 886263040 605097216 281165824 0x7ffffffff 32 32 6 [(886259712,6)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 6) = true := by decide +kernel
lemma sub_88 : SubRefute 886263040 6 :=
  prove_submat chk_88 (ball_cons sub_25 (ball_nil)) ok_88
def inpw_89 : List W := [⟨3584,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨229376,0xfff000,0x82082082,0xf7d000,0x82f7d082,0,0,0⟩,⟨14680064,0x0,0x71c71c71c,0x0,0x71c71c71c,1,0,1⟩,⟨939524096,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨136348160,0x3f03f000,0x145145145,0x3a03a000,0x17a17a145,0,0,0⟩,⟨272696320,0xfc003f,0xa28a28a28,0x5c0017,0xa285e8a17,0,0,0⟩,⟨545392640,0xfc0000fc0,0x492492492,0xb40000b40,0xb52492b52,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 954437120 671190016 283247104 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_89 : checkNode 954437120 671190016 283247104 0xfffffffff 32 32 6 [(939757056,6)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 6) = true := by decide +kernel
lemma sub_89 : SubRefute 954437120 6 :=
  prove_submat chk_89 (ball_cons sub_14 (ball_nil)) ok_89
def inpw_90 : List W := [⟨1920,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨122880,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨32212254720,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2147491968,0x3f,0x28a28a28a,0x35,0x28a28a2b5,0,0,0⟩,⟨4294983936,0xfc0,0x514514514,0xac0,0x514514ad4,0,0,0⟩,⟨8589967872,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,0,0,0⟩,⟨17179935744,0x3f03f000,0x820820820,0x1f01f000,0x81f81f820,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 32212379520 8590034304 23622345216 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_90 : checkNode 32212379520 8590034304 23622345216 0xfffffffff 0 0 5 [] inpw_90 = true := by decide +kernel
lemma ok_90 : (rs_90).all (fn_90 5) = true := by decide +kernel
lemma sub_90 : SubRefute 32212379520 5 :=
  prove_submat chk_90 (ball_nil) ok_90
def inpw_91 : List W := [⟨3712,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨237568,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨62277025792,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2147491968,0x3f,0x28a28a28a,0x35,0x28a28a2b5,0,0,0⟩,⟨8589967872,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,0,0,0⟩,⟨17179935744,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨34359871488,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 62277267072 8590036096 53687230976 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_91 : checkNode 62277267072 8590036096 53687230976 0xfffffffff 0 0 5 [] inpw_91 = true := by decide +kernel
lemma ok_91 : (rs_91).all (fn_91 5) = true := by decide +kernel
lemma sub_91 : SubRefute 62277267072 5 :=
  prove_submat chk_91 (ball_nil) ok_91
def inpw_92 : List W := [⟨3840,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨245760,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨64424509440,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨4294983936,0x3f,0x28a28a28a,0x35,0x28a28a2b5,0,0,0⟩,⟨8589967872,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,0,0,0⟩,⟨17179935744,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨34359871488,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 64424759040 8590036224 55834722816 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_92 : checkNode 64424759040 8590036224 55834722816 0xfffffffff 0 0 5 [] inpw_92 = true := by decide +kernel
lemma ok_92 : (rs_92).all (fn_92 5) = true := by decide +kernel
lemma sub_92 : SubRefute 64424759040 5 :=
  prove_submat chk_92 (ball_nil) ok_92
def inpw_93 : List W := [⟨1920,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨7864320,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨32212254720,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2148008064,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0,0,0⟩,⟨4296016128,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨8592032256,0xfc0000000,0xc30c30c3,0xf00000000,0xf030c30c3,0,0,0⟩,⟨17184064512,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 32220120960 8591508864 23628612096 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_93 : checkNode 32220120960 8591508864 23628612096 0xfffffffff 0 0 5 [] inpw_93 = true := by decide +kernel
lemma ok_93 : (rs_93).all (fn_93 5) = true := by decide +kernel
lemma sub_93 : SubRefute 32220120960 5 :=
  prove_submat chk_93 (ball_nil) ok_93
def inpw_94 : List W := [⟨2944,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨12058624,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨49392123904,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨2148008064,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0,0,0⟩,⟨4296016128,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨8592032256,0xfc0000000,0xc30c30c3,0xf00000000,0xf030c30c3,0,0,0⟩,⟨34368129024,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 49404185472 8591509888 40812675584 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_94 : checkNode 49404185472 8591509888 40812675584 0xfffffffff 0 0 5 [] inpw_94 = true := by decide +kernel
lemma ok_94 : (rs_94).all (fn_94 5) = true := by decide +kernel
lemma sub_94 : SubRefute 49404185472 5 :=
  prove_submat chk_94 (ball_nil) ok_94
def inpw_95 : List W := [⟨3712,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨15204352,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨62277025792,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2148008064,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨8592032256,0x7f0000000,0x3060c183,0x7c0000000,0x7c060c183,0,0,0⟩,⟨17184064512,0x3f80,0x244891224,0x2d80,0x244892da4,0,0,0⟩,⟨34368129024,0x1fc000,0x489122448,0xdc000,0x4890de448,0,0,0⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 62292233856 8590462080 53701771776 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_95 : checkNode 62292233856 8590462080 53701771776 0x7ffffffff 0 0 5 [] inpw_95 = true := by decide +kernel
lemma ok_95 : (rs_95).all (fn_95 5) = true := by decide +kernel
lemma sub_95 : SubRefute 62292233856 5 :=
  prove_submat chk_95 (ball_nil) ok_95
def inpw_96 : List W := [⟨3840,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨15728640,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨64424509440,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨4296016128,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨8592032256,0x7f0000000,0x3060c183,0x7c0000000,0x7c060c183,0,0,0⟩,⟨17184064512,0x3f80,0x244891224,0x2d80,0x244892da4,0,0,0⟩,⟨34368129024,0x1fc000,0x489122448,0xdc000,0x4890de448,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 64440241920 8590986496 55849255424 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_96 : checkNode 64440241920 8590986496 55849255424 0x7ffffffff 0 0 5 [] inpw_96 = true := by decide +kernel
lemma ok_96 : (rs_96).all (fn_96 5) = true := by decide +kernel
lemma sub_96 : SubRefute 64440241920 5 :=
  prove_submat chk_96 (ball_nil) ok_96
def inpw_97 : List W := [⟨110592,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨7077888,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨28991029248,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1074008064,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0,0,0⟩,⟨2148016128,0x3f000000,0x451451451,0x2e000000,0x46e451451,0,0,0⟩,⟨8592064512,0xfc0000fc0,0x82082082,0xf40000f40,0xf42082f42,0,0,0⟩,⟨17184129024,0x3f000,0x924924924,0x1b000,0x92491b924,1,0,1⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 28998217728 8590823424 20407394304 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_97 : checkNode 28998217728 8590823424 20407394304 0xfffffffff 32 32 6 [(11814088704,6)] inpw_97 = true := by decide +kernel
lemma ok_97 : (rs_97).all (fn_97 6) = true := by decide +kernel
lemma sub_97 : SubRefute 28998217728 6 :=
  prove_submat chk_97 (ball_cons sub_29 (ball_nil)) ok_97
def inpw_98 : List W := [⟨118784,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨7602176,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨31138512896,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1074008064,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0,0,0⟩,⟨4296032256,0x3f000000,0x451451451,0x2e000000,0x46e451451,0,0,0⟩,⟨8592064512,0xfc0000fc0,0x82082082,0xf40000f40,0xf42082f42,0,0,0⟩,⟨17184129024,0x3f000,0x924924924,0x1b000,0x92491b924,1,0,1⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 31146233856 8591347712 22554886144 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_98 : checkNode 31146233856 8591347712 22554886144 0xfffffffff 32 32 6 [(13962104832,6)] inpw_98 = true := by decide +kernel
lemma ok_98 : (rs_98).all (fn_98 6) = true := by decide +kernel
lemma sub_98 : SubRefute 31146233856 6 :=
  prove_submat chk_98 (ball_cons sub_30 (ball_nil)) ok_98
def inpw_99 : List W := [⟨122880,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨7864320,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨32212254720,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2148016128,0x1fc000,0x112244891,0x1b8000,0x1123b8891,0,0,0⟩,⟨4296032256,0xfe00000,0x224489122,0xba00000,0x22ba89122,1,0,1⟩,⟨8592064512,0x7f000007f,0x40810204,0x7b000007b,0x7b081027b,0,0,0⟩,⟨17184129024,0x3f80,0x489122448,0x1b80,0x489121bc8,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 32220241920 8591605760 23628636160 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_99 : checkNode 32220241920 8591605760 23628636160 0x7ffffffff 32 32 6 [(27924209664,6)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 6) = true := by decide +kernel
lemma sub_99 : SubRefute 32220241920 6 :=
  prove_submat chk_99 (ball_cons sub_31 (ball_nil)) ok_99
def inpw_100 : List W := [⟨237568,0xffff,0x3030303,0xfcfc,0x303fcfc,0,0,0⟩,⟨15204352,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0,0,0⟩,⟨62277025792,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨2148016128,0xff0000,0x21212121,0xde0000,0x21de2121,0,0,0⟩,⟨8592064512,0xff0000ff,0x4040404,0xfb0000fb,0xfb0404fb,0,0,0⟩,⟨17184129024,0xff00,0x48484848,0xb700,0x4848b748,0,0,0⟩,⟨34368258048,0x0,0x92929292,0x0,0x92929292,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 62292467712 8590557184 53701910528 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_100 : checkNode 62292467712 8590557184 53701910528 0xffffffff 0 0 5 [] inpw_100 = true := by decide +kernel
lemma ok_100 : (rs_100).all (fn_100 5) = true := by decide +kernel
lemma sub_100 : SubRefute 62292467712 5 :=
  prove_submat chk_100 (ball_nil) ok_100
def inpw_101 : List W := [⟨245760,0xffff,0x3030303,0xfcfc,0x303fcfc,0,0,0⟩,⟨15728640,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0,0,0⟩,⟨64424509440,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨4296032256,0xff0000,0x21212121,0xde0000,0x21de2121,0,0,0⟩,⟨8592064512,0xff0000ff,0x4040404,0xfb0000fb,0xfb0404fb,0,0,0⟩,⟨17184129024,0xff00,0x48484848,0xb700,0x4848b748,0,0,0⟩,⟨34368258048,0x0,0x92929292,0x0,0x92929292,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 64440483840 8591081472 55849402368 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_101 : checkNode 64440483840 8591081472 55849402368 0xffffffff 0 0 5 [] inpw_101 = true := by decide +kernel
lemma ok_101 : (rs_101).all (fn_101 5) = true := by decide +kernel
lemma sub_101 : SubRefute 64440483840 5 :=
  prove_submat chk_101 (ball_nil) ok_101
def inpw_102 : List W := [⟨1664,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨106496,0xfff000,0x82082082,0xf7d000,0x82f7d082,0,0,0⟩,⟨6815744,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0,0,0⟩,⟨27917287424,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨2148016256,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0,0,0⟩,⟨8592065024,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0,0,0⟩,⟨17184130048,0xfc0fc0,0xa28a28a28,0x5c05c0,0xa285e85e8,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 27924211328 8590558336 19333652992 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_102 : checkNode 27924211328 8590558336 19333652992 0xfffffffff 0 0 7 [] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 7) = true := by decide +kernel
lemma sub_102 : SubRefute 27924211328 7 :=
  prove_submat chk_102 (ball_nil) ok_102
def inpw_103 : List W := [⟨1792,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨114688,0xfff000,0x82082082,0xf7d000,0x82f7d082,0,0,0⟩,⟨7340032,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0,0,0⟩,⟨30064771072,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨4296032512,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0,0,0⟩,⟨8592065024,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0,0,0⟩,⟨17184130048,0xfc0fc0,0xa28a28a28,0x5c05c0,0xa285e85e8,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 30072227584 8591082752 21481144832 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0xfffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_103 : checkNode 30072227584 8591082752 21481144832 0xfffffffff 0 0 7 [] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 7) = true := by decide +kernel
lemma sub_103 : SubRefute 30072227584 7 :=
  prove_submat chk_103 (ball_nil) ok_103
def inpw_104 : List W := [⟨2688,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨172032,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨11010048,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨45097156608,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨2148016256,0xfe0007f,0x224489122,0xba0005d,0x22ba8915d,0,0,0⟩,⟨8592065024,0x7f01fc000,0x91224489,0x7601d8000,0x7613d8489,0,0,0⟩,⟨34368260096,0x3f80,0x54a952a54,0x1580,0x54a9515d4,0,0,0⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 45108341376 8590493824 36517847552 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_104 : checkNode 45108341376 8590493824 36517847552 0x7ffffffff 32 32 6 [(11184768,6)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 6) = true := by decide +kernel
lemma sub_104 : SubRefute 45108341376 6 :=
  prove_submat chk_104 (ball_cons sub_7 (ball_nil)) ok_104
def inpw_105 : List W := [⟨2816,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨180224,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨11534336,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨47244640256,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨4296032512,0xfe0007f,0x224489122,0xba0005d,0x22ba8915d,0,0,0⟩,⟨8592065024,0x7f01fc000,0x91224489,0x7601d8000,0x7613d8489,0,0,0⟩,⟨34368260096,0x3f80,0x54a952a54,0x1580,0x54a9515d4,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 47256357632 8591018240 38665339392 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_105 : checkNode 47256357632 8591018240 38665339392 0x7ffffffff 32 32 6 [(11717376,6)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 6) = true := by decide +kernel
lemma sub_105 : SubRefute 47256357632 6 :=
  prove_submat chk_105 (ball_cons sub_8 (ball_nil)) ok_105
def inpw_106 : List W := [⟨3584,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨229376,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨14680064,0x0,0x1c3870e1c,0x0,0x1c3870e1c,1,0,1⟩,⟨60129542144,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨8592065024,0x7f01fc000,0x50a14285,0x7a01e8000,0x7a0be8285,0,0,0⟩,⟨17184130048,0xfe0007f,0x2850a1428,0xae00057,0x28aea1457,0,0,0⟩,⟨34368260096,0x3f80,0x52a54a952,0x1680,0x52a5496d2,0,0,0⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 60144455168 8590035968 51554419200 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_106 : checkNode 60144455168 8590035968 51554419200 0x7ffffffff 32 32 6 [(60129775104,6)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 6) = true := by decide +kernel
lemma sub_106 : SubRefute 60144455168 6 :=
  prove_submat chk_106 (ball_cons sub_28 (ball_nil)) ok_106
def inpw_107 : List W := [⟨11272192,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨721420288,0x3ffff000,0x104104104,0x3befb000,0x13befb104,0,0,0⟩,⟨46170898432,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1090781184,0x3f,0x30c30c30c,0x33,0x30c30c333,0,0,0⟩,⟨2181562368,0x3ffc0,0x410410410,0x2fbc0,0x41042fbd0,0,0,0⟩,⟨8726249472,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,0,0,0⟩,⟨34904997888,0x3f000000,0x8a28a28a2,0x1d000000,0x89d8a28a2,1,0,1⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 46903590912 9295364096 37608226816 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_107 : checkNode 46903590912 9295364096 37608226816 0xfffffffff 32 32 6 [(11998593024,6)] inpw_107 = true := by decide +kernel
lemma ok_107 : (rs_107).all (fn_107 6) = true := by decide +kernel
lemma sub_107 : SubRefute 46903590912 6 :=
  prove_submat chk_107 (ball_cons sub_32 (ball_nil)) ok_107
def inpw_108 : List W := [⟨11796480,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨754974720,0x3ffff000,0x104104104,0x3befb000,0x13befb104,0,0,0⟩,⟨48318382080,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1090781184,0x3f,0x30c30c30c,0x33,0x30c30c333,0,0,0⟩,⟨4363124736,0x3ffc0,0x410410410,0x2fbc0,0x41042fbd0,0,0,0⟩,⟨8726249472,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,0,0,0⟩,⟨34904997888,0x3f000000,0x8a28a28a2,0x1d000000,0x89d8a28a2,1,0,1⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 49085153280 9329442816 39755710464 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_108 : checkNode 49085153280 9329442816 39755710464 0xfffffffff 32 32 6 [(14180155392,6)] inpw_108 = true := by decide +kernel
lemma ok_108 : (rs_108).all (fn_108 6) = true := by decide +kernel
lemma sub_108 : SubRefute 49085153280 6 :=
  prove_submat chk_108 (ball_cons sub_33 (ball_nil)) ok_108
def inpw_109 : List W := [⟨106496,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨6815744,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨436207616,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨27917287424,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨2181570560,0xfff000,0x451451451,0xbae000,0x451bae451,0,0,0⟩,⟨8726282240,0xfff00003f,0x82082082,0xf7d00003d,0xf7d0820bd,0,0,0⟩,⟨17452564480,0xfc0,0xb2cb2cb2c,0x4c0,0xb2cb2c4ec,0,0,0⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 28360417280 8758329344 19602087936 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_109 : checkNode 28360417280 8758329344 19602087936 0xfffffffff 32 32 6 [(443129856,6)] inpw_109 = true := by decide +kernel
lemma ok_109 : (rs_109).all (fn_109 6) = true := by decide +kernel
lemma sub_109 : SubRefute 28360417280 6 :=
  prove_submat chk_109 (ball_cons sub_19 (ball_nil)) ok_109
def inpw_110 : List W := [⟨114688,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨7340032,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨469762048,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨30064771072,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨4363141120,0xfff000,0x451451451,0xbae000,0x451bae451,0,0,0⟩,⟨8726282240,0xfff00003f,0x82082082,0xf7d00003d,0xf7d0820bd,0,0,0⟩,⟨17452564480,0xfc0,0xb2cb2cb2c,0x4c0,0xb2cb2c4ec,0,0,0⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 30541987840 8792408064 21749579776 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_110 : checkNode 30541987840 8792408064 21749579776 0xfffffffff 32 32 6 [(477216768,6)] inpw_110 = true := by decide +kernel
lemma ok_110 : (rs_110).all (fn_110 6) = true := by decide +kernel
lemma sub_110 : SubRefute 30541987840 6 :=
  prove_submat chk_110 (ball_cons sub_20 (ball_nil)) ok_110
def inpw_111 : List W := [⟨167936,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨10747904,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨687865856,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨44023414784,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨1090785280,0x3f03f,0x618618618,0x27027,0x618627627,0,0,0⟩,⟨8726282240,0xfc0fc0fc0,0x82082082,0xf40f40f40,0xf42f42f42,0,0,0⟩,⟨34905128960,0x3f000000,0x965965965,0x1a000000,0x95a965965,0,0,0⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 44722196480 9261322240 35460874240 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_111 : checkNode 44722196480 9261322240 35460874240 0xfffffffff 32 32 6 [(698781696,6)] inpw_111 = true := by decide +kernel
lemma ok_111 : (rs_111).all (fn_111 6) = true := by decide +kernel
lemma sub_111 : SubRefute 44722196480 6 :=
  prove_submat chk_111 (ball_cons sub_23 (ball_nil)) ok_111
def inpw_112 : List W := [⟨47,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨192512,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨12320768,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨266241,0x3f80fe00000,0x2040810204081,0x3f00fc00000,0x207f01fc04081,0,0,0⟩,⟨532482,0x1fc000000007f,0x8102040810204,0x1ec000000007b,0x9ec204081027b,0,0,0⟩,⟨1064964,0xfe000000003f80,0x10204081020408,0xee000000003b80,0xee204081023b88,0,0,0⟩,⟨2129928,0x7f01fc000,0x40810204081020,0x5f017c000,0x408105f417d020,0,0,0⟩,⟨8519712,0x0,0xa54a952a54a952,0x0,0xa54a952a54a952,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 12513327 1871886 10641441 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_112 : checkNode 12513327 1871886 10641441 0xffffffffffffff 0 0 6 [] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 6) = true := by decide +kernel
lemma sub_112 : SubRefute 12513327 6 :=
  prove_submat chk_112 (ball_nil) ok_112
def inpw_113 : List W := [⟨1984,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,0,0,0⟩,⟨126976,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,0,0,0⟩,⟨8126464,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,0,0,0⟩,⟨266304,0xf801f0001f,0x0,0xf801f0001f,0xf801f0001f,0,0,0⟩,⟨532608,0x1f00000003e0,0x421084210842,0x1d00000003a0,0x5d1084210ba2,0,0,0⟩,⟨1065216,0x3e00000007c00,0x842108421084,0x3600000006c00,0x3642108426c84,1,0,1⟩,⟨2130432,0x3e000000,0x1294a5294a529,0x2c000000,0x1294a6c94a529,0,0,0⟩,⟨4260864,0x7c00f8000,0x2108421084210,0x3c0078000,0x21083e107c210,0,0,0⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 8255424 1938880 6316544 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x3ffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_113 : checkNode 8255424 1938880 6316544 0x3ffffffffffff 32 32 7 [(7190208,7)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 7) = true := by decide +kernel
lemma sub_113 : SubRefute 8255424 7 :=
  prove_submat chk_113 (ball_cons sub_41 (ball_nil)) ok_113
def inpw_114 : List W := [⟨3968,0xfffffff,0x2040810204081,0xfdfbf7e,0x204081fdfbf7e,0,0,0⟩,⟨253952,0x3fff0000000,0x1c3870e1c3870e,0x38f10000000,0x1c3b8f11c3870e,0,0,0⟩,⟨16252928,0xfffc0000000000,0xe1c3870e1c3870,0x1e3c0000000000,0x1e3f870e1c3870,0,0,0⟩,⟨532608,0x1fc000000007f,0x4081020408102,0x1f4000000007d,0x5f4102040817d,0,0,0⟩,⟨1065216,0xfe000000003f80,0x8102040810204,0xf6000000003d80,0xf6102040813d84,1,0,1⟩,⟨2130432,0x7f0000000,0x22448912244891,0x6e0000000,0x22448ee2244891,0,0,0⟩,⟨4260864,0x3f8001fc000,0x40810204081020,0x2f80017c000,0x4082fa0417d020,0,0,0⟩,⟨8521728,0xfe00000,0x91224489122448,0x6e00000,0x91224486f22448,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 16510848 1674624 14836224 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_114 : checkNode 16510848 1674624 14836224 0xffffffffffffff 32 32 7 [(15445632,7)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 7) = true := by decide +kernel
lemma sub_114 : SubRefute 16510848 7 :=
  prove_submat chk_114 (ball_cons sub_44 (ball_nil)) ok_114
def inpw_115 : List W := [⟨60,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨3840,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,0,0,0⟩,⟨245760,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨15728640,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1065220,0xff00000000ff00ff,0x808080808080808,0xf700000000f700f7,0xf708080808f708f7,0,0,0⟩,⟨2130440,0xff000000ff00,0x2424242424242424,0xdb000000db00,0x2424db242424db24,0,0,0⟩,⟨4260880,0xff0000ff000000,0x4141414141414141,0xbe0000be000000,0x41be4141be414141,1,0,1⟩,⟨8521760,0xff00000000,0x9292929292929292,0x6d00000000,0x9292926d92929292,0,0,0⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 15978300 1150220 14828080 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_115 : checkNode 15978300 1150220 14828080 0xffffffffffffffff 32 32 7 [(11717420,7)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 7) = true := by decide +kernel
lemma sub_115 : SubRefute 15978300 7 :=
  prove_submat chk_115 (ball_cons sub_46 (ball_nil)) ok_115
def inpw_116 : List W := [⟨62,0xfff,0x33333333333,0xccc,0x33333333ccc,0,0,0⟩,⟨3968,0xffff000,0x44444444444,0xbbbb000,0x4444bbbb444,0,0,0⟩,⟨1040187392,0xffff0000000,0x88888888888,0x77770000000,0x77778888888,0,0,0⟩,⟨33554562,0xf000f00f,0x0,0xf000f00f,0xf000f00f,0,0,0⟩,⟨67109124,0xf000f00f0,0x0,0xf000f00f0,0xf000f00f0,0,0,0⟩,⟨134218248,0xf000000f00,0x44444444444,0xb000000b00,0x4b444444b44,0,0,0⟩,⟨268436496,0xf00000,0x99999999999,0x600000,0x99999699999,0,0,0⟩,⟨536872992,0xf000f000000,0x22222222222,0xd000d000000,0xd222d222222,0,0,0⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 1040191422 771755406 268436016 0xfffffffffff 0 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0xfffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_116 : checkNode 1040191422 771755406 268436016 0xfffffffffff 0 0 6 [] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 6) = true := by decide +kernel
lemma sub_116 : SubRefute 1040191422 6 :=
  prove_submat chk_116 (ball_nil) ok_116
def inpw_117 : List W := [⟨47,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨192512,0x3ffc0000,0x1c71c71c71c71c,0x238c0000,0x1c71c7238dc71c,0,0,0⟩,⟨788529152,0x3fffffc0000000,0x20820820820820,0x1f7df7c0000000,0x1f7df7e0820820,0,0,0⟩,⟨16781313,0xfc0000,0x21861861861861,0x780000,0x218618617a1861,0,0,0⟩,⟨33562626,0xfc000003f,0x4104104104104,0xec000003b,0x4104ec410413b,0,0,0⟩,⟨67125252,0x3f000000fc0,0x8208208208208,0x37000000dc0,0x8237208208dc8,0,0,0⟩,⟨134250504,0xfc003f03f000,0x0,0xfc003f03f000,0xfc003f03f000,0,0,0⟩,⟨537002016,0x3f000000000000,0x12492492492492,0x2d000000000000,0x2d492492492492,0,0,0⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 788721711 771788814 16932897 0x3fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x3fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_117 : checkNode 788721711 771788814 16932897 0x3fffffffffffff 0 0 6 [] inpw_117 = true := by decide +kernel
lemma ok_117 : (rs_117).all (fn_117 6) = true := by decide +kernel
lemma sub_117 : SubRefute 788721711 6 :=
  prove_submat chk_117 (ball_nil) ok_117
def inpw_118 : List W := [⟨1984,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,0,0,0⟩,⟨126976,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,0,0,0⟩,⟨520093696,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,0,0,0⟩,⟨16781376,0x1f0001f,0x1084210842108,0x1700017,0x1084211742117,0,0,0⟩,⟨33562752,0xf8000003e0,0x421084210842,0xe8000003a0,0x42e884210ba2,0,0,0⟩,⟨67125504,0x1f0000007c00,0x842108421084,0x1b0000006c00,0x9b2108426c84,0,0,0⟩,⟨134251008,0x3e0003e000000,0x210842108421,0x3c0003c000000,0x3c1087c108421,0,0,0⟩,⟨268502016,0x7c00f8000,0x2108421084210,0x3c0078000,0x21083e107c210,0,0,0⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 520222656 234984896 285237760 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_118 : checkNode 520222656 234984896 285237760 0x3ffffffffffff 0 0 6 [] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 6) = true := by decide +kernel
lemma sub_118 : SubRefute 520222656 6 :=
  prove_submat chk_118 (ball_nil) ok_118
def inpw_119 : List W := [⟨3968,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,0,0,0⟩,⟨253952,0x3ff00000,0x1ce739ce739ce,0x23100000,0x1ce73a31739ce,0,0,0⟩,⟨1040187392,0x3ffffc0000000,0x2108421084210,0x1ef7bc0000000,0x1ef7be1084210,0,0,0⟩,⟨33562752,0x7c000001f,0x421084210842,0x74000001d,0x42174421085d,0,0,0⟩,⟨67125504,0xf8000003e0,0x842108421084,0xd800000360,0x84d908421364,0,0,0⟩,⟨134251008,0x1f0001f00000,0x210842108421,0x1e0001e00000,0x3e0843e08421,0,0,0⟩,⟨268502016,0x3e007c00,0x2108421084210,0x1e003c00,0x210841f083e10,0,0,0⟩,⟨537004032,0x3e000000f8000,0x1084210842108,0x2e000000b8000,0x2e842108ba108,0,0,0⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 1040445312 771853696 268591616 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0x3ffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_119 : checkNode 1040445312 771853696 268591616 0x3ffffffffffff 0 0 5 [] inpw_119 = true := by decide +kernel
lemma ok_119 : (rs_119).all (fn_119 5) = true := by decide +kernel
lemma sub_119 : SubRefute 1040445312 5 :=
  prove_submat chk_119 (ball_nil) ok_119
def inpw_120 : List W := [⟨58,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0,0,0⟩,⟨3712,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x40000,0,0x40000⟩,⟨237568,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0,0,0⟩,⟨973078528,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,64,0,64⟩,⟨33562754,0xfc000003f03f,0x208208208208208,0xdc0000037037,0x208dc8208237237,1,0,1⟩,⟨134251016,0x3f000fc0000fc0,0x104104104104104,0x3b000ec0000ec0,0x13b104ec4104ec4,4096,0,4096⟩,⟨268502032,0x3f000fc0000,0x861861861861861,0x1e000780000,0x86185e8617a1861,0,0,0⟩,⟨537004064,0xfc000003f000000,0x492492492492492,0xb4000002d000000,0xb524924ad492492,0,0,0⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 973319866 704744586 268575280 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_120 : checkNode 973319866 704744586 268575280 0xfffffffffffffff 0x820820 0x861861 8 [(939757112,7),(241338,7),(839068850,7),(973316154,7)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 8) = true := by decide +kernel
lemma sub_120 : SubRefute 973319866 8 :=
  prove_submat chk_120 (ball_cons sub_58 (ball_cons sub_34 (ball_cons sub_56 (ball_cons sub_52 (ball_nil))))) ok_120
def inpw_121 : List W := [⟨60,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0,0,0⟩,⟨3840,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x40000,0,0x40000⟩,⟨245760,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0,0,0⟩,⟨1006632960,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,64,0,64⟩,⟨67125508,0xfc000003f03f,0x208208208208208,0xdc0000037037,0x208dc8208237237,1,0,1⟩,⟨134251016,0x3f000fc0000fc0,0x104104104104104,0x3b000ec0000ec0,0x13b104ec4104ec4,4096,0,4096⟩,⟨268502032,0x3f000fc0000,0x861861861861861,0x1e000780000,0x86185e8617a1861,0,0,0⟩,⟨537004064,0xfc000003f000000,0x492492492492492,0xb4000002d000000,0xb524924ad492492,0,0,0⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 1006882620 738299148 268583472 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_121 : checkNode 1006882620 738299148 268583472 0xfffffffffffffff 0x820820 0x861861 8 [(939757112,7),(249660,7),(872631604,7),(1006878780,7)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 8) = true := by decide +kernel
lemma sub_121 : SubRefute 1006882620 8 :=
  prove_submat chk_121 (ball_cons sub_58 (ball_cons sub_35 (ball_cons sub_57 (ball_cons sub_53 (ball_nil))))) ok_121
def inpw_122 : List W := [⟨47,0x7fff,0x6318c6318c63,0x739c,0x6318c631f39c,0,0,0⟩,⟨12320768,0x3fff8000,0x18c6318c6318c,0x27398000,0x18c632739b18c,0,0,0⟩,⟨788529152,0x3ffffc0000000,0x2108421084210,0x1ef7bc0000000,0x1ef7be1084210,0,0,0⟩,⟨17039361,0xf8000,0x2318c6318c631,0x70000,0x2318c63174631,0,0,0⟩,⟨34078722,0x7c1f0001f,0x0,0x7c1f0001f,0x7c1f0001f,0,0,0⟩,⟨68157444,0xf83e0003e0,0x0,0xf83e0003e0,0xf83e0003e0,0,0,0⟩,⟨136314888,0x1f0000007c00,0x842108421084,0x1b0000006c00,0x9b2108426c84,0,0,0⟩,⟨545259552,0x3e00000000000,0x14a5294a5294a,0x2a00000000000,0x2aa5294a5294a,0,0,0⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 800849967 773586958 27263009 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_122 : checkNode 800849967 773586958 27263009 0x3ffffffffffff 0 0 6 [] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 6) = true := by decide +kernel
lemma sub_122 : SubRefute 800849967 6 :=
  prove_submat chk_122 (ball_nil) ok_122
def inpw_123 : List W := [⟨1984,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,0,0,0⟩,⟨8126464,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,0,0,0⟩,⟨520093696,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,0,0,0⟩,⟨17039424,0x1f0001f,0x1084210842108,0x1700017,0x1084211742117,0,0,0⟩,⟨34078848,0xf83e0003e0,0x0,0xf83e0003e0,0xf83e0003e0,0,0,0⟩,⟨68157696,0x1f07c0007c00,0x0,0x1f07c0007c00,0x1f07c0007c00,0,0,0⟩,⟨136315392,0x3e00000000000,0x6318c6318c63,0x3800000000000,0x38318c6318c63,0,0,0⟩,⟨272630784,0xf8000,0x294a5294a5294,0x58000,0x294a52945d294,0,0,0⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 528222144 236717504 291504640 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_123 : checkNode 528222144 236717504 291504640 0x3ffffffffffff 0 0 6 [] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 6) = true := by decide +kernel
lemma sub_123 : SubRefute 528222144 6 :=
  prove_submat chk_123 (ball_nil) ok_123
def inpw_124 : List W := [⟨3968,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,0,0,0⟩,⟨16252928,0x3ff00000,0x1ce739ce739ce,0x23100000,0x1ce73a31739ce,0,0,0⟩,⟨1040187392,0x3ffffc0000000,0x2108421084210,0x1ef7bc0000000,0x1ef7be1084210,0,0,0⟩,⟨34078848,0x7c1f0001f,0x0,0x7c1f0001f,0x7c1f0001f,0,0,0⟩,⟨68157696,0xf83e0003e0,0x0,0xf83e0003e0,0xf83e0003e0,0,0,0⟩,⟨136315392,0x1f0000000000,0x6318c6318c63,0x1c0000000000,0x7c18c6318c63,0,0,0⟩,⟨272630784,0x7c00,0x294a5294a5294,0x2c00,0x294a5294a2e94,0,0,0⟩,⟨545261568,0x3e000000f8000,0x1084210842108,0x2e000000b8000,0x2e842108ba108,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 1056444288 773328256 283116032 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_124 : checkNode 1056444288 773328256 283116032 0x3ffffffffffff 0 0 6 [] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 6) = true := by decide +kernel
lemma sub_124 : SubRefute 1056444288 6 :=
  prove_submat chk_124 (ball_nil) ok_124
def inpw_125 : List W := [⟨58,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨3712,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0,0,0⟩,⟨15204352,0x3f800000000,0x3870e1c3870e1c38,0x23800000000,0x3870e23b870e1c38,1,0,1⟩,⟨973078528,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0,0,0⟩,⟨34078850,0x1fff8001fc07f,0x0,0x1fff8001fc07f,0x1fff8001fc07f,0,0,0⟩,⟨136315400,0xfe000000003f80,0xc183060c183060c,0xe6000000003980,0xce63060c183398c,0,0,0⟩,⟨272630800,0xfe00000,0x51a3468d1a3468d1,0x5c00000,0x51a3468d15d468d1,0,0,0⟩,⟨545261600,0x7f000007f0000000,0x2244891224489122,0x5d000005d0000000,0x5d448915d4489122,0,0,0⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 988286650 705170570 283116080 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_125 : checkNode 988286650 705170570 283116080 0x7fffffffffffffff 32 32 7 [(973082298,7)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 7) = true := by decide +kernel
lemma sub_125 : SubRefute 988286650 7 :=
  prove_submat chk_125 (ball_cons sub_47 (ball_nil)) ok_125
def inpw_126 : List W := [⟨60,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨3840,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0,0,0⟩,⟨15728640,0x3f800000000,0x3870e1c3870e1c38,0x23800000000,0x3870e23b870e1c38,1,0,1⟩,⟨1006632960,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0,0,0⟩,⟨68157700,0x1fff8001fc07f,0x0,0x1fff8001fc07f,0x1fff8001fc07f,0,0,0⟩,⟨136315400,0xfe000000003f80,0xc183060c183060c,0xe6000000003980,0xce63060c183398c,0,0,0⟩,⟨272630800,0xfe00000,0x51a3468d1a3468d1,0x5c00000,0x51a3468d15d468d1,0,0,0⟩,⟨545261600,0x7f000007f0000000,0x2244891224489122,0x5d000005d0000000,0x5d448915d4489122,0,0,0⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 1022365500 739249420 283116080 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_126 : checkNode 1022365500 739249420 283116080 0x7fffffffffffffff 32 32 7 [(1006636860,7)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 7) = true := by decide +kernel
lemma sub_126 : SubRefute 1022365500 7 :=
  prove_submat chk_126 (ball_cons sub_48 (ball_nil)) ok_126
def inpw_127 : List W := [⟨126976,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨8126464,0xffffc0000,0xc30c30c30c30c,0xcf3cc0000,0xc30ccf3ccc30c,0,0,0⟩,⟨520093696,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0,0,0⟩,⟨17043456,0xfc003f,0x10410410410410,0xbc002f,0x10410410bd042f,0,0,0⟩,⟨34086912,0x3f03f000000,0x1041041041041,0x3e03e000000,0x107e07e041041,0,0,0⟩,⟨68173824,0xfc0fc0000000,0x2082082082082,0xf40f40000000,0x2f42f42082082,1,0,1⟩,⟨136347648,0x3f000000000fc0,0x4104104104104,0x3b000000000ec0,0x3b104104104ec4,0,0,0⟩,⟨272695296,0x3f000,0x28a28a28a28a28,0x17000,0x28a28a28a17a28,0,0,0⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 528347136 236818432 291528704 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_127 : checkNode 528347136 236818432 291528704 0x3fffffffffffff 32 32 7 [(460173312,7)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 7) = true := by decide +kernel
lemma sub_127 : SubRefute 528347136 7 :=
  prove_submat chk_127 (ball_cons sub_64 (ball_nil)) ok_127
def inpw_128 : List W := [⟨192512,0xfff,0x71c71c71c71c7,0xe38,0x71c71c71c7e38,0,0,0⟩,⟨12320768,0x3ffff000,0x18618618618618,0x279e7000,0x186186279e7618,0,0,0⟩,⟨788529152,0x3fffffc0000000,0x20820820820820,0x1f7df7c0000000,0x1f7df7e0820820,0,0,0⟩,⟨17043456,0x3f03f,0x20820820820820,0x1f01f,0x2082082081f81f,0,0,0⟩,⟨34086912,0xfc0fc0000,0x1041041041041,0xf80f80000,0x1041f81f81041,0,0,0⟩,⟨68173824,0x3f03f000000,0x2082082082082,0x3d03d000000,0x20bd0bd082082,0,0,0⟩,⟨136347648,0xfc0000000fc0,0x8208208208208,0xdc0000000dc0,0x8dc8208208dc8,0,0,0⟩,⟨545390592,0x3f000000000000,0x14514514514514,0x2b000000000000,0x2b514514514514,0,0,0⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 801042432 773623808 27418624 0x3fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0x3fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_128 : checkNode 801042432 773623808 27418624 0x3fffffffffffff 0 0 6 [] inpw_128 = true := by decide +kernel
lemma ok_128 : (rs_128).all (fn_128 6) = true := by decide +kernel
lemma sub_128 : SubRefute 801042432 6 :=
  prove_submat chk_128 (ball_nil) ok_128
def inpw_129 : List W := [⟨225280,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨14417920,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,0,0,0⟩,⟨922746880,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨17043456,0x1fc07f,0x40810204081020,0x17c05f,0x4081020417d05f,0,0,0⟩,⟨34086912,0x3f80fe00000,0x2040810204081,0x3f00fc00000,0x207f01fc04081,0,0,0⟩,⟨68173824,0x1fc07f0000000,0x4081020408102,0x1f407d0000000,0x5f417d0408102,1,0,1⟩,⟨272695296,0x3f80,0x91224489122448,0x1b80,0x91224489121bc8,0,0,0⟩,⟨545390592,0xfe000000000000,0x2850a142850a14,0xd6000000000000,0xd650a142850a14,0,0,0⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 937390080 639438848 297951232 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0xffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_129 : checkNode 937390080 639438848 297951232 0xffffffffffffff 32 31 7 [(869216256,8)] inpw_129 = true := by decide +kernel
lemma ok_129 : (rs_129).all (fn_129 7) = true := by decide +kernel
lemma sub_129 : SubRefute 937390080 7 :=
  prove_submat chk_129 (ball_cons sub_70 (ball_nil)) ok_129
def inpw_130 : List W := [⟨241664,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨15466496,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨989855744,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨17043456,0xfe0007f,0x40810204081020,0xbe0005f,0x4081020be8105f,0,0,0⟩,⟨34086912,0x3fff0000000,0x2040810204081,0x3f7e0000000,0x207f7e0204081,0,0,0⟩,⟨136347648,0x1fc0000003f80,0x8102040810204,0x1ec0000003d80,0x9ec2040813d84,1,0,1⟩,⟨272695296,0x1fc000,0x91224489122448,0xdc000,0x912244890de448,0,0,0⟩,⟨545390592,0xfe000000000000,0x24489122448912,0xda000000000000,0xda489122448912,0,0,0⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 1005563904 705531904 300032000 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0xffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_130 : checkNode 1005563904 705531904 300032000 0xffffffffffffff 32 31 7 [(869216256,8)] inpw_130 = true := by decide +kernel
lemma ok_130 : (rs_130).all (fn_130 7) = true := by decide +kernel
lemma sub_130 : SubRefute 1005563904 7 :=
  prove_submat chk_130 (ball_cons sub_70 (ball_nil)) ok_130
def inpw_131 : List W := [⟨249856,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨15990784,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨1023410176,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨17043456,0xfe0007f,0x40810204081020,0xbe0005f,0x4081020be8105f,0,0,0⟩,⟨68173824,0x3fff0000000,0x2040810204081,0x3f7e0000000,0x207f7e0204081,0,0,0⟩,⟨136347648,0x1fc0000003f80,0x8102040810204,0x1ec0000003d80,0x9ec2040813d84,1,0,1⟩,⟨272695296,0x1fc000,0x91224489122448,0xdc000,0x912244890de448,0,0,0⟩,⟨545390592,0xfe000000000000,0x24489122448912,0xda000000000000,0xda489122448912,0,0,0⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 1039650816 739610624 300040192 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_131 : checkNode 1039650816 739610624 300040192 0xffffffffffffff 32 31 7 [(903303168,8)] inpw_131 = true := by decide +kernel
lemma ok_131 : (rs_131).all (fn_131 7) = true := by decide +kernel
lemma sub_131 : SubRefute 1039650816 7 :=
  prove_submat chk_131 (ball_cons sub_71 (ball_nil)) ok_131
def inpw_132 : List W := [⟨253952,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0,0,0⟩,⟨16252928,0xfffc000,0x70e1c3870e1c38,0x8f1c000,0x70e1c388f1dc38,0,0,0⟩,⟨1040187392,0xfffffff0000000,0x81020408102040,0x7efdfbf0000000,0x7efdfbf8102040,0,0,0⟩,⟨34086912,0x7f01fc000,0x2040810204081,0x7e01f8000,0x2040fe03f8081,0,0,0⟩,⟨68173824,0x3f80fe00000,0x4081020408102,0x3e80fa00000,0x40be82fa08102,1,0,1⟩,⟨136347648,0x1fc000000007f,0x10204081020408,0x1dc0000000077,0x11dc4081020477,0,0,0⟩,⟨272695296,0x3f80,0xa142850a142850,0x1780,0xa142850a1417d0,0,0,0⟩,⟨545390592,0xfe000000000000,0x48912244891224,0xb6000000000000,0xb6912244891224,0,0,0⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 1056694272 773423104 283271168 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_132 : checkNode 1056694272 773423104 283271168 0xffffffffffffff 32 32 7 [(988520448,7)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 7) = true := by decide +kernel
lemma sub_132 : SubRefute 1056694272 7 :=
  prove_submat chk_132 (ball_cons sub_72 (ball_nil)) ok_132
def inpw_133 : List W := [⟨15,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0,0,0⟩,⟨61440,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0,0,0⟩,⟨3932160,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0,0,0⟩,⟨251658240,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0,0,0⟩,⟨17043457,0x3e0f8000,0x46318c6318c631,0x1c070000,0x46318c5d174631,0,0,0⟩,⟨34086914,0x1f07c000001f,0x8421084210842,0x1d074000001d,0x85d174421085d,0,0,0⟩,⟨68173828,0x3e0f8000003e0,0x10842108421084,0x360d800000360,0x1364d908421364,0,0,0⟩,⟨136347656,0x7c000001f07c00,0x21084210842108,0x5c000001705c00,0x5d084211745d08,0,0,0⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 255651855 236752910 18898945 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0x7fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_133 : checkNode 255651855 236752910 18898945 0x7fffffffffffff 0 0 6 [] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 6) = true := by decide +kernel
lemma sub_133 : SubRefute 255651855 6 :=
  prove_submat chk_133 (ball_nil) ok_133
def inpw_134 : List W := [⟨39,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨159744,0x1fc000,0x1c3870e1c3870e1c,0x18c000,0x1c3870e1c398ce1c,0,0,0⟩,⟨10223616,0x3ffffe00000,0x2040810204081020,0x2fdfbe00000,0x204082fdfbe81020,0,0,0⟩,⟨654311424,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0,0,0⟩,⟨17043457,0xfffc000,0x4183060c183060c1,0x7cf8000,0x4183060c17cfa0c1,0,0,0⟩,⟨34086914,0x1fc07f000007f,0x408102040810204,0x1ec07b000007b,0x409ec27b081027b,0,0,0⟩,⟨68173828,0xfe03f800003f80,0x810204081020408,0xee03b800003b80,0x8ee23b881023b88,0,0,0⟩,⟨545390624,0x7f00000000000000,0x3264c993264c9932,0x4d00000000000000,0x4d64c993264c9932,0,0,0⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 664694823 639373318 25321505 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0x7fffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_134 : checkNode 664694823 639373318 25321505 0x7fffffffffffffff 0 0 6 [] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 6) = true := by decide +kernel
lemma sub_134 : SubRefute 664694823 6 :=
  prove_submat chk_134 (ball_nil) ok_134
def inpw_135 : List W := [⟨43,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,4096,0,4096⟩,⟨176128,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0,0,0⟩,⟨11272192,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,0x40000,0,0x40000⟩,⟨721420288,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0,0,0⟩,⟨17043457,0x7f01fc000,0x4183060c183060c1,0x3e00f8000,0x4183060be82fa0c1,0,0,0⟩,⟨34086914,0x1fff80000007f,0x408102040810204,0x1efd80000007b,0x409efd84081027b,1,0,1⟩,⟨136347656,0xfe00000fe03f80,0x1020408102040810,0xde00000de03780,0x10de40810de43790,64,0,64⟩,⟨545390624,0x7f00000000000000,0x2a54a952a54a952a,0x5500000000000000,0x5554a952a54a952a,0,0,0⟩]
abbrev fn_135 (k : ℕ) (s : St) : Bool := !noptF 732868651 705466378 27402273 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_135 : checkNode 732868651 705466378 27402273 0x7fffffffffffffff 0x820820 0x861861 8 [(698781737,7),(596520995,7),(732868608,7),(721596459,7)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 8) = true := by decide +kernel
lemma sub_135 : SubRefute 732868651 8 :=
  prove_submat chk_135 (ball_cons sub_78 (ball_cons sub_76 (ball_cons sub_68 (ball_cons sub_50 (ball_nil))))) ok_135
def inpw_136 : List W := [⟨45,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,4096,0,4096⟩,⟨184320,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0,0,0⟩,⟨11796480,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,0x40000,0,0x40000⟩,⟨754974720,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0,0,0⟩,⟨17043457,0x7f01fc000,0x4183060c183060c1,0x3e00f8000,0x4183060be82fa0c1,0,0,0⟩,⟨68173828,0x1fff80000007f,0x408102040810204,0x1efd80000007b,0x409efd84081027b,1,0,1⟩,⟨136347656,0xfe00000fe03f80,0x1020408102040810,0xde00000de03780,0x10de40810de43790,64,0,64⟩,⟨545390624,0x7f00000000000000,0x2a54a952a54a952a,0x5500000000000000,0x5554a952a54a952a,0,0,0⟩]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 766955565 739545100 27410465 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_136 : checkNode 766955565 739545100 27410465 0x7fffffffffffffff 0x820820 0x861861 8 [(698781737,7),(630607909,7),(766955520,7),(755159085,7)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 8) = true := by decide +kernel
lemma sub_136 : SubRefute 766955565 8 :=
  prove_submat chk_136 (ball_cons sub_78 (ball_cons sub_77 (ball_cons sub_69 (ball_cons sub_51 (ball_nil))))) ok_136
def inpw_137 : List W := [⟨46,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0,0,0⟩,⟨188416,0xfc0000,0x38e38e38e38e38e,0xc40000,0x38e38e38ec4e38e,0,0,0⟩,⟨12058624,0xfff000000,0xc30c30c30c30c30,0x3cf000000,0xc30c303cfc30c30,0,0,0⟩,⟨771751936,0xffffff000000000,0x0,0xffffff000000000,0xffffff000000000,0,0,0⟩,⟨34086914,0x3f03f00003f,0x82082082082082,0x3d03d00003d,0x820bd0bd0820bd,0,0,0⟩,⟨68173828,0xfc0fc0000fc0,0x104104104104104,0xec0ec0000ec0,0x104ec4ec4104ec4,0,0,0⟩,⟨136347656,0x3f000000fff000,0x410410410410410,0x2f000000bef000,0x42f410410bef410,0,0,0⟩,⟨545390624,0xfc0000000000000,0xa69a69a69a69a69,0x580000000000000,0x5a9a69a69a69a69,0,0,0⟩]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 783999022 773357582 10641440 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0xfffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_137 : checkNode 783999022 773357582 10641440 0xfffffffffffffff 0 0 6 [] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 6) = true := by decide +kernel
lemma sub_137 : SubRefute 783999022 6 :=
  prove_submat chk_137 (ball_nil) ok_137
def inpw_138 : List W := [⟨51,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,1,0,1⟩,⟨208896,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨13369344,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨855638016,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17043457,0xff803fe00,0x205028140a050281,0xbf002fc00,0x2050281bf206fc81,0,0,0⟩,⟨34086914,0x3ffff0000001ff,0x201008040201008,0x3eff70000001f7,0x23eff70402011f7,0,0,0⟩,⟨272695312,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,0,0,0⟩,⟨545390624,0x7fc0000000000000,0x150a8542a150a854,0x6ac0000000000000,0x6aca8542a150a854,0,0,0⟩]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 869216307 571281410 297934897 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_138 : checkNode 869216307 571281410 297934897 0x7fffffffffffffff 32 32 8 [(869216256,8)] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 8) = true := by decide +kernel
lemma sub_138 : SubRefute 869216307 8 :=
  prove_submat chk_138 (ball_cons sub_70 (ball_nil)) ok_138
def inpw_139 : List W := [⟨53,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,1,0,1⟩,⟨217088,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨13893632,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨889192448,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17043457,0xff803fe00,0x205028140a050281,0xbf002fc00,0x2050281bf206fc81,0,0,0⟩,⟨68173828,0x3ffff0000001ff,0x201008040201008,0x3eff70000001f7,0x23eff70402011f7,0,0,0⟩,⟨272695312,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,0,0,0⟩,⟨545390624,0x7fc0000000000000,0x150a8542a150a854,0x6ac0000000000000,0x6aca8542a150a854,0,0,0⟩]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 903303221 605360132 297943089 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_139 : checkNode 903303221 605360132 297943089 0x7fffffffffffffff 32 32 8 [(903303168,8)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 8) = true := by decide +kernel
lemma sub_139 : SubRefute 903303221 8 :=
  prove_submat chk_139 (ball_cons sub_71 (ball_nil)) ok_139
def inpw_140 : List W := [⟨60,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,1,0,1⟩,⟨245760,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0,0,0⟩,⟨15728640,0xff00000000,0x7070707070707070,0x8f00000000,0x7070708f70707070,0,0,0⟩,⟨1006632960,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨68173828,0xffff000000ff,0x404040404040404,0xfbfb000000fb,0x404fbfb040404fb,0,0,0⟩,⟨136347656,0xff000000ffff00,0x1010101010101010,0xef000000efef00,0x10ef101010efef10,0,0,0⟩,⟨272695312,0xff000000,0xa1a1a1a1a1a1a1a1,0x5e000000,0xa1a1a1a15ea1a1a1,0,0,0⟩,⟨545390624,0xff00000000000000,0x4a4a4a4a4a4a4a4a,0xb500000000000000,0xb54a4a4a4a4a4a4a,0,0,0⟩]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 1022607420 739344396 283263024 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_140 : checkNode 1022607420 739344396 283263024 0xffffffffffffffff 32 32 7 [(1022607360,7)] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : (rs_140).all (fn_140 7) = true := by decide +kernel
lemma sub_140 : SubRefute 1022607420 7 :=
  prove_submat chk_140 (ball_cons sub_73 (ball_nil)) ok_140
def inpw_141 : List W := [⟨960,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0,0,0⟩,⟨61440,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0,0,0⟩,⟨3932160,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0,0,0⟩,⟨251658240,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0,0,0⟩,⟨17043520,0x3e0f801f,0x42108421084210,0x1e07800f,0x4210841f07c20f,0,0,0⟩,⟨34087040,0x1f07c00003e0,0x8421084210842,0x1d07400003a0,0x85d1744210ba2,0,0,0⟩,⟨68174080,0x3e0f800007c00,0x10842108421084,0x360d800006c00,0x1364d908426c84,0,0,0⟩,⟨136348160,0x7c000001f00000,0x25294a5294a529,0x58000001600000,0x59294a5364a529,0,0,0⟩]
abbrev fn_141 (k : ℕ) (s : St) : Bool := !noptF 255652800 236753344 18899456 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_141 : List St := (inpw_141.sublists.filter (okRoot 0x7fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_141 : checkNode 255652800 236753344 18899456 0x7fffffffffffff 0 0 6 [] inpw_141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_141 : (rs_141).all (fn_141 6) = true := by decide +kernel
lemma sub_141 : SubRefute 255652800 6 :=
  prove_submat chk_141 (ball_nil) ok_141
def inpw_142 : List W := [⟨1472,0xfffff,0x0,0xfffff,0xfffff,0,0,0⟩,⟨94208,0x3ff00000,0xc6318c6318c63,0x39c00000,0xc6318f9c18c63,0,0,0⟩,⟨6029312,0x1fffc0000000,0x10842108421084,0x1bdec0000000,0x109bdec8421084,0,0,0⟩,⟨385875968,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0,0,0⟩,⟨17043520,0x7c1f0001f,0x21084210842108,0x5c1700017,0x210845d1742117,0,0,0⟩,⟨34087040,0x3e0f8000003e0,0x4210842108421,0x3c0f0000003c0,0x7c1f0421087c1,1,0,1⟩,⟨68174080,0x7c1f0000007c00,0x8421084210842,0x741d0000007400,0x745d1084217442,0,0,0⟩,⟨272696320,0x3e0f8000,0x5294a5294a5294,0x16058000,0x5294a51745d294,0,0,0⟩]
abbrev fn_142 (k : ℕ) (s : St) : Bool := !noptF 392000960 102569408 289431552 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_142 : List St := (inpw_142.sublists.filter (okRoot 0x7fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_142 : checkNode 392000960 102569408 289431552 0x7fffffffffffff 32 32 7 [(357913920,7)] inpw_142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_142 : (rs_142).all (fn_142 7) = true := by decide +kernel
lemma sub_142 : SubRefute 392000960 7 :=
  prove_submat chk_142 (ball_cons sub_81 (ball_nil)) ok_142
def inpw_143 : List W := [⟨1728,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,64,0,64⟩,⟨110592,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,0x40000,0,0x40000⟩,⟨7077888,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨452984832,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0,0,0⟩,⟨17043520,0x3f000fc003f,0x410410410410410,0x2f000bc002f,0x41042f410bd042f,1,0,1⟩,⟨34087040,0x3ffc0000000fc0,0x82082082082082,0x3df40000000f40,0xbdf42082082f42,4096,0,4096⟩,⟨136348160,0xfc000003f000000,0x145145145145145,0xe8000003a000000,0xe8514517a145145,0,0,0⟩,⟨272696320,0xfc003f000,0xa28a28a28a28a28,0x5c0017000,0xa28a285e8a17a28,0,0,0⟩]
abbrev fn_143 (k : ℕ) (s : St) : Bool := !noptF 460175040 168662208 291512832 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_143 : List St := (inpw_143.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_143 : checkNode 460175040 168662208 291512832 0xfffffffffffffff 0x820820 0x861861 8 [(443131520,7),(460173312,7),(426088000,7),(460064448,7)] inpw_143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_143 : (rs_143).all (fn_143 8) = true := by decide +kernel
lemma sub_143 : SubRefute 460175040 8 :=
  prove_submat chk_143 (ball_cons sub_83 (ball_cons sub_64 (ball_cons sub_82 (ball_cons sub_61 (ball_nil))))) ok_143
def inpw_144 : List W := [⟨1856,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,64,0,64⟩,⟨118784,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,0x40000,0,0x40000⟩,⟨7602176,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨486539264,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0,0,0⟩,⟨17043520,0x3f000fc003f,0x410410410410410,0x2f000bc002f,0x41042f410bd042f,1,0,1⟩,⟨68174080,0x3ffc0000000fc0,0x82082082082082,0x3df40000000f40,0xbdf42082082f42,4096,0,4096⟩,⟨136348160,0xfc000003f000000,0x145145145145145,0xe8000003a000000,0xe8514517a145145,0,0,0⟩,⟨272696320,0xfc003f000,0xa28a28a28a28a28,0x5c0017000,0xa28a285e8a17a28,0,0,0⟩]
abbrev fn_144 (k : ℕ) (s : St) : Bool := !noptF 494262080 202741056 291521024 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_144 : List St := (inpw_144.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_144 : checkNode 494262080 202741056 291521024 0xfffffffffffffff 0x820820 0x861861 8 [(477218560,7),(494260224,7),(426088000,7),(494143296,7)] inpw_144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_144 : (rs_144).all (fn_144 8) = true := by decide +kernel
lemma sub_144 : SubRefute 494262080 8 :=
  prove_submat chk_144 (ball_cons sub_84 (ball_cons sub_65 (ball_cons sub_82 (ball_cons sub_62 (ball_nil))))) ok_144
def inpw_145 : List W := [⟨1920,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0,0,0⟩,⟨122880,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0,0,0⟩,⟨7864320,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0,0,0⟩,⟨503316480,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0,0,0⟩,⟨34087040,0xfc0fc000003f,0x82082082082082,0xf40f4000003d,0x82f42f420820bd,1,0,1⟩,⟨68174080,0x3f03f000000fc0,0x104104104104104,0x3b03b000000ec0,0x13b13b104104ec4,0,0,0⟩,⟨136348160,0xfc0000000fc0000,0x249249249249249,0xd80000000d80000,0xd89249249d89249,0,0,0⟩,⟨272696320,0x3f03f000,0xc30c30c30c30c30,0xf00f000,0xc30c30c0fc0fc30,0,0,0⟩]
abbrev fn_145 (k : ℕ) (s : St) : Bool := !noptF 511305600 236553600 274752000 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_145 : checkNode 511305600 236553600 274752000 0xfffffffffffffff 32 32 7 [(477218560,7)] inpw_145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : (rs_145).all (fn_145 7) = true := by decide +kernel
lemma sub_145 : SubRefute 511305600 7 :=
  prove_submat chk_145 (ball_cons sub_84 (ball_nil)) ok_145
def inpw_146 : List W := [⟨2944,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0,0,0⟩,⟨188416,0xfc0000,0x38e38e38e38e38e,0xc40000,0x38e38e38ec4e38e,0,0,0⟩,⟨12058624,0xfff000000,0xc30c30c30c30c30,0x3cf000000,0xc30c303cfc30c30,0,0,0⟩,⟨771751936,0xffffff000000000,0x0,0xffffff000000000,0xffffff000000000,0,0,0⟩,⟨34087040,0x3f03f00003f,0x82082082082082,0x3d03d00003d,0x820bd0bd0820bd,0,0,0⟩,⟨68174080,0xfc0fc0000fc0,0x104104104104104,0xec0ec0000ec0,0x104ec4ec4104ec4,0,0,0⟩,⟨136348160,0x3f000000fc0000,0x451451451451451,0x2e000000b80000,0x46e451451b91451,0,0,0⟩,⟨545392640,0xfc000000003f000,0xa28a28a28a28a28,0x5c0000000017000,0x5e8a28a28a17a28,0,0,0⟩]
abbrev fn_146 (k : ℕ) (s : St) : Bool := !noptF 784001920 773360000 10641920 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot 0xfffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_146 : checkNode 784001920 773360000 10641920 0xfffffffffffffff 0 0 6 [] inpw_146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : (rs_146).all (fn_146 6) = true := by decide +kernel
lemma sub_146 : SubRefute 784001920 6 :=
  prove_submat chk_146 (ball_nil) ok_146
def inpw_147 : List W := [⟨3264,0xffffff,0x0,0xffffff,0xffffff,1,0,1⟩,⟨208896,0xfff000000,0xc30c30c30c30c3,0xf3c000000,0xc30c3f3c0c30c3,0,0,0⟩,⟨13369344,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨855638016,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0,0,0⟩,⟨17043520,0x3f03f00003f,0x410410410410410,0x2f02f00002f,0x41042f42f41042f,0,0,0⟩,⟨34087040,0x3ffc0000000fc0,0x41041041041041,0x3ef80000000f80,0x7ef81041041f81,0,0,0⟩,⟨272696320,0xfc003f000,0x924924924924924,0x6c001b000,0x9249246e491b924,0,0,0⟩,⟨545392640,0xfc0000000fc0000,0x28a28a28a28a28a,0xd40000000d40000,0xd4a28a28ad4a28a,0,0,0⟩]
abbrev fn_147 (k : ℕ) (s : St) : Bool := !noptF 869219520 571284672 297934848 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_147 : List St := (inpw_147.sublists.filter (okRoot 0xfffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_147 : checkNode 869219520 571284672 297934848 0xfffffffffffffff 32 32 8 [(869216256,8)] inpw_147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_147 : (rs_147).all (fn_147 8) = true := by decide +kernel
lemma sub_147 : SubRefute 869219520 8 :=
  prove_submat chk_147 (ball_cons sub_70 (ball_nil)) ok_147
def inpw_148 : List W := [⟨3392,0xffffff,0x0,0xffffff,0xffffff,1,0,1⟩,⟨217088,0xfff000000,0xc30c30c30c30c3,0xf3c000000,0xc30c3f3c0c30c3,0,0,0⟩,⟨13893632,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨889192448,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0,0,0⟩,⟨17043520,0x3f03f00003f,0x410410410410410,0x2f02f00002f,0x41042f42f41042f,0,0,0⟩,⟨68174080,0x3ffc0000000fc0,0x41041041041041,0x3ef80000000f80,0x7ef81041041f81,0,0,0⟩,⟨272696320,0xfc003f000,0x924924924924924,0x6c001b000,0x9249246e491b924,0,0,0⟩,⟨545392640,0xfc0000000fc0000,0x28a28a28a28a28a,0xd40000000d40000,0xd4a28a28ad4a28a,0,0,0⟩]
abbrev fn_148 (k : ℕ) (s : St) : Bool := !noptF 903306560 605363520 297943040 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_148 : List St := (inpw_148.sublists.filter (okRoot 0xfffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_148 : checkNode 903306560 605363520 297943040 0xfffffffffffffff 32 32 8 [(903303168,8)] inpw_148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_148 : (rs_148).all (fn_148 8) = true := by decide +kernel
lemma sub_148 : SubRefute 903306560 8 :=
  prove_submat chk_148 (ball_cons sub_71 (ball_nil)) ok_148
def inpw_149 : List W := [⟨3456,0xffffff,0x0,0xffffff,0xffffff,0,0,0⟩,⟨221184,0x3f000000,0x1c71c71c71c71c7,0x38000000,0x1c71c71f81c71c7,0,0,0⟩,⟨14155776,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0,0,0⟩,⟨905969664,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0,0,0⟩,⟨34087040,0xfc0fc000003f,0x41041041041041,0xf80f8000003e,0x41f81f8104107e,0,0,0⟩,⟨68174080,0x3f03f000000fc0,0x82082082082082,0x3d03d000000f40,0xbd0bd082082f42,0,0,0⟩,⟨272696320,0x3f03f000,0xa28a28a28a28a28,0x17017000,0xa28a28a17a17a28,0,0,0⟩,⟨545392640,0xfc0000000fc0000,0x514514514514514,0xac0000000ac0000,0xad4514514ad4514,0,0,0⟩]
abbrev fn_149 (k : ℕ) (s : St) : Bool := !noptF 920350080 639176064 281174016 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot 0xfffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_149 : checkNode 920350080 639176064 281174016 0xfffffffffffffff 0 0 6 [] inpw_149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : (rs_149).all (fn_149 6) = true := by decide +kernel
lemma sub_149 : SubRefute 920350080 6 :=
  prove_submat chk_149 (ball_nil) ok_149
def inpw_150 : List W := [⟨3712,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,64,0,64⟩,⟨237568,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0,0,0⟩,⟨15204352,0x3f800000000,0x3870e1c3870e1c38,0x23800000000,0x3870e23b870e1c38,0,0,0⟩,⟨973078528,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,1,0,1⟩,⟨34087040,0x1fff80000007f,0x204081020408102,0x1f7e80000007d,0x205f7e82040817d,0,0,0⟩,⟨136348160,0xfe00000fe00000,0x912244891224489,0xec00000ec00000,0x9ec24489ec24489,0x40000,0,0x40000⟩,⟨272696320,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0,0,0⟩,⟨545392640,0x7f000000001fc000,0x2448912244891224,0x5b0000000016c000,0x5b4891224496d224,4096,0,4096⟩]
abbrev fn_150 (k : ℕ) (s : St) : Bool := !noptF 988524160 705268864 283255296 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_150 : List St := (inpw_150.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_150 : checkNode 988524160 705268864 283255296 0x7fffffffffffffff 0x820820 0x861861 8 [(15445632,7),(988520448,7),(443131520,7),(852176000,7)] inpw_150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_150 : (rs_150).all (fn_150 8) = true := by decide +kernel
lemma sub_150 : SubRefute 988524160 8 :=
  prove_submat chk_150 (ball_cons sub_44 (ball_cons sub_72 (ball_cons sub_83 (ball_cons sub_87 (ball_nil))))) ok_150
def inpw_151 : List W := [⟨3840,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,64,0,64⟩,⟨245760,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0,0,0⟩,⟨15728640,0x3f800000000,0x3870e1c3870e1c38,0x23800000000,0x3870e23b870e1c38,0,0,0⟩,⟨1006632960,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,1,0,1⟩,⟨68174080,0x1fff80000007f,0x204081020408102,0x1f7e80000007d,0x205f7e82040817d,0,0,0⟩,⟨136348160,0xfe00000fe00000,0x912244891224489,0xec00000ec00000,0x9ec24489ec24489,0x40000,0,0x40000⟩,⟨272696320,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0,0,0⟩,⟨545392640,0x7f000000001fc000,0x2448912244891224,0x5b0000000016c000,0x5b4891224496d224,4096,0,4096⟩]
abbrev fn_151 (k : ℕ) (s : St) : Bool := !noptF 1022611200 739347712 283263488 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_151 : List St := (inpw_151.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x861861 8)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
lemma chk_151 : checkNode 1022611200 739347712 283263488 0x7fffffffffffffff 0x820820 0x861861 8 [(15978240,7),(1022607360,7),(477218560,7),(886263040,7)] inpw_151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_151 : (rs_151).all (fn_151 8) = true := by decide +kernel
lemma sub_151 : SubRefute 1022611200 8 :=
  prove_submat chk_151 (ball_cons sub_45 (ball_cons sub_73 (ball_cons sub_84 (ball_cons sub_88 (ball_nil))))) ok_151
def inpw_152 : List W := [⟨3968,0xffffffff,0x1010101010101,0xfefefefe,0x10101fefefefe,0,0,0⟩,⟨253952,0xffff00000000,0xe0e0e0e0e0e0e,0xf1f100000000,0xef1f10e0e0e0e,0,0,0⟩,⟨66571993088,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨2147491968,0xff,0x12121212121212,0xed,0x121212121212ed,0,0,0⟩,⟨4294983936,0xff00,0x24242424242424,0xdb00,0x2424242424db24,0,0,0⟩,⟨8589967872,0xff00ff00000000,0x1010101010101,0xfe00fe00000000,0xfe01fe01010101,0,0,0⟩,⟨17179935744,0xff0000ff0000,0x40404040404040,0xbf0000bf0000,0x40bf4040bf4040,0,0,0⟩,⟨34359871488,0xff000000,0x88888888888888,0x77000000,0x88888877888888,0,0,0⟩]
abbrev fn_152 (k : ℕ) (s : St) : Bool := !noptF 66572251008 8590036352 57982214656 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_152 : List St := (inpw_152.sublists.filter (okRoot 0xffffffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_152 : checkNode 66572251008 8590036352 57982214656 0xffffffffffffff 0 0 5 [] inpw_152 = true := by decide +kernel
lemma ok_152 : (rs_152).all (fn_152 5) = true := by decide +kernel
lemma sub_152 : SubRefute 66572251008 5 :=
  prove_submat chk_152 (ball_nil) ok_152
def inpw_153 : List W := [⟨3968,0xffffffff,0x1010101010101,0xfefefefe,0x10101fefefefe,0,0,0⟩,⟨16252928,0xffff00000000,0xe0e0e0e0e0e0e,0xf1f100000000,0xef1f10e0e0e0e,0,0,0⟩,⟨66571993088,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨2148008064,0xff000000ff,0x10101010101010,0xef000000ef,0x1010ef101010ef,0,0,0⟩,⟨4296016128,0xff000000ff00,0x20202020202020,0xdf000000df00,0x20df202020df20,0,0,0⟩,⟨8592032256,0xff000000000000,0x3030303030303,0xfc000000000000,0xfc030303030303,0,0,0⟩,⟨17184064512,0xff0000,0x44444444444444,0xbb0000,0x44444444bb4444,0,0,0⟩,⟨34368129024,0xff000000,0x88888888888888,0x77000000,0x88888877888888,0,0,0⟩]
abbrev fn_153 (k : ℕ) (s : St) : Bool := !noptF 66588249984 8591510912 57996739072 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_153 : List St := (inpw_153.sublists.filter (okRoot 0xffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_153 : checkNode 66588249984 8591510912 57996739072 0xffffffffffffff 0 0 6 [] inpw_153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_153 : (rs_153).all (fn_153 6) = true := by decide +kernel
lemma sub_153 : SubRefute 66588249984 6 :=
  prove_submat chk_153 (ball_nil) ok_153
def inpw_154 : List W := [⟨126976,0xffffff,0x3030303030303,0xfcfcfc,0x3030303fcfcfc,0,0,0⟩,⟨8126464,0xffffff000000,0xc0c0c0c0c0c0c,0xf3f3f3000000,0xcf3f3f30c0c0c,0,0,0⟩,⟨33285996544,0xff000000000000,0xf0f0f0f0f0f0f0,0xf000000000000,0xff0f0f0f0f0f0,0,0,0⟩,⟨1074008064,0xff0000ff,0x10101010101010,0xef0000ef,0x101010ef1010ef,0,0,0⟩,⟨2148016128,0xff00000000,0x21212121212121,0xde00000000,0x2121de21212121,0,0,0⟩,⟨4296032256,0xff0000000000,0x42424242424242,0xbd0000000000,0x42bd4242424242,1,0,1⟩,⟨8592064512,0xff00000000ff00,0x4040404040404,0xfb00000000fb00,0xfb04040404fb04,0,0,0⟩,⟨17184129024,0xff0000,0x88888888888888,0x770000,0x88888888778888,0,0,0⟩]
abbrev fn_154 (k : ℕ) (s : St) : Bool := !noptF 33294249984 8591872000 24702377984 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_154 : List St := (inpw_154.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_154 : checkNode 33294249984 8591872000 24702377984 0xffffffffffffff 32 32 7 [(28998217728,7)] inpw_154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_154 : (rs_154).all (fn_154 7) = true := by decide +kernel
lemma sub_154 : SubRefute 33294249984 7 :=
  prove_submat chk_154 (ball_cons sub_97 (ball_nil)) ok_154
def inpw_155 : List W := [⟨241664,0x7ffffff,0x6030180c0603,0x7f3f9fc,0x60301ff3f9fc,0,0,0⟩,⟨15466496,0x1ffff8000000,0x381c0e070381c,0x1e3f18000000,0x39e3f1870381c,0,0,0⟩,⟨63350767616,0x3fe00000000000,0x3c1e0f0783c1e0,0x3e00000000000,0x3fe0f0783c1e0,0,0,0⟩,⟨1074008064,0xff80001ff,0x4020100804020,0xef80001df,0x4020ef88041df,0,0,0⟩,⟨2148016128,0x1ff000000000,0x8241209048241,0x1be000000000,0x83be209048241,0,0,0⟩,⟨8592064512,0x3fe0000003fe00,0x804020100804,0x3f60000003f600,0x3f60402013f604,0,0,0⟩,⟨17184129024,0x7fc0000,0x11088442211088,0x5dc0000,0x11088445dd1088,0,0,0⟩,⟨34368258048,0x0,0x225128944a2512,0x0,0x225128944a2512,1,0,1⟩]
abbrev fn_155 (k : ℕ) (s : St) : Bool := !noptF 63366475776 8590823424 54775652352 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_155 : List St := (inpw_155.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_155 : checkNode 63366475776 8590823424 54775652352 0x3fffffffffffff 32 32 7 [(28998217728,7)] inpw_155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_155 : (rs_155).all (fn_155 7) = true := by decide +kernel
lemma sub_155 : SubRefute 63366475776 7 :=
  prove_submat chk_155 (ball_cons sub_97 (ball_nil)) ok_155
def inpw_156 : List W := [⟨249856,0x7ffffff,0x6030180c0603,0x7f3f9fc,0x60301ff3f9fc,0,0,0⟩,⟨15990784,0x1ffff8000000,0x381c0e070381c,0x1e3f18000000,0x39e3f1870381c,0,0,0⟩,⟨65498251264,0x3fe00000000000,0x3c1e0f0783c1e0,0x3e00000000000,0x3fe0f0783c1e0,0,0,0⟩,⟨1074008064,0xff80001ff,0x4020100804020,0xef80001df,0x4020ef88041df,0,0,0⟩,⟨4296032256,0x1ff000000000,0x8241209048241,0x1be000000000,0x83be209048241,0,0,0⟩,⟨8592064512,0x3fe0000003fe00,0x804020100804,0x3f60000003f600,0x3f60402013f604,0,0,0⟩,⟨17184129024,0x7fc0000,0x11088442211088,0x5dc0000,0x11088445dd1088,0,0,0⟩,⟨34368258048,0x0,0x225128944a2512,0x0,0x225128944a2512,1,0,1⟩]
abbrev fn_156 (k : ℕ) (s : St) : Bool := !noptF 65514491904 8591347712 56923144192 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_156 : List St := (inpw_156.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_156 : checkNode 65514491904 8591347712 56923144192 0x3fffffffffffff 32 32 7 [(31146233856,7)] inpw_156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_156 : (rs_156).all (fn_156 7) = true := by decide +kernel
lemma sub_156 : SubRefute 65514491904 7 :=
  prove_submat chk_156 (ball_cons sub_98 (ball_nil)) ok_156
def inpw_157 : List W := [⟨253952,0xfffff,0x701c0701c07,0xfe3f8,0x701c07fe3f8,0,0,0⟩,⟨16252928,0xfffff00000,0x380e0380e038,0xf1fc700000,0x38f1fc70e038,0,0,0⟩,⟨66571993088,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨2148016128,0x3ff00000,0x411044110441,0x3be00000,0x41107be10441,0,0,0⟩,⟨4296032256,0xffc0000000,0x822088220882,0xdf40000000,0x82df48220882,0,0,0⟩,⟨8592064512,0x3ff00000003ff,0x80200802008,0x3f700000003f7,0x3f702008023f7,0,0,0⟩,⟨17184129024,0xffc00,0x1104411044110,0xbbc00,0x11044110bbd10,0,0,0⟩,⟨34368258048,0x0,0x2248922489224,0x0,0x2248922489224,0,0,0⟩]
abbrev fn_157 (k : ℕ) (s : St) : Bool := !noptF 66588499968 8591605760 57996894208 0x3ffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_157 : List St := (inpw_157.sublists.filter (okRoot 0x3ffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_157 : checkNode 66588499968 8591605760 57996894208 0x3ffffffffffff 0 0 6 [] inpw_157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_157 : (rs_157).all (fn_157 6) = true := by decide +kernel
lemma sub_157 : SubRefute 66588499968 6 :=
  prove_submat chk_157 (ball_nil) ok_157
def inpw_158 : List W := [⟨1920,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨122880,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨7864320,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨32212254720,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨2148016256,0xff00000000ff,0x2222222222222222,0xdd00000000dd,0x2222dd22222222dd,1,0,1⟩,⟨4296032512,0xff00000000ff00,0x4444444444444444,0xbb00000000bb00,0x44bb44444444bb44,0,0,0⟩,⟨8592065024,0xff000000ff000000,0x909090909090909,0xf6000000f6000000,0xf6090909f6090909,0,0,0⟩,⟨17184130048,0xff00ff0000,0x9090909090909090,0x6f006f0000,0x9090906f906f9090,0,0,0⟩]
abbrev fn_158 (k : ℕ) (s : St) : Bool := !noptF 32220243840 8591607168 23628636672 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_158 : List St := (inpw_158.sublists.filter (okRoot 0xffffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_158 : checkNode 32220243840 8591607168 23628636672 0xffffffffffffffff 32 31 7 [(30072227584,8)] inpw_158 = true := by decide +kernel
lemma ok_158 : (rs_158).all (fn_158 7) = true := by decide +kernel
lemma sub_158 : SubRefute 32220243840 7 :=
  prove_submat chk_158 (ball_cons sub_103 (ball_nil)) ok_158
def inpw_159 : List W := [⟨2944,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨188416,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0,0,0⟩,⟨12058624,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨49392123904,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2148016256,0x1ff0000001ff,0x1088442211088442,0x1bd0000001bd,0x10885bd2110885bd,0,0,0⟩,⟨4296032512,0x3fe0000003fe00,0x2110884422110884,0x2f60000002f600,0x212f68442212f684,0,0,0⟩,⟨8592065024,0x7fc0000ff8000000,0x442211088442211,0x7b80000f70000000,0x7b82211f70442211,0,0,0⟩,⟨34368260096,0x7fc0000,0x4a25128944a25128,0x35c0000,0x4a251289435e5128,0,0,0⟩]
abbrev fn_159 (k : ℕ) (s : St) : Bool := !noptF 49404373888 8591542656 40812831232 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_159 : List St := (inpw_159.sublists.filter (okRoot 0x7fffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_159 : checkNode 49404373888 8591542656 40812831232 0x7fffffffffffffff 0 0 6 [] inpw_159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_159 : (rs_159).all (fn_159 6) = true := by decide +kernel
lemma sub_159 : SubRefute 49404373888 6 :=
  prove_submat chk_159 (ball_nil) ok_159
def inpw_160 : List W := [⟨3712,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨237568,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨15204352,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,0,0,0⟩,⟨62277025792,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2148016256,0x3fe000000001ff,0x1088442211088442,0x37a000000001bd,0x10b7a422110885bd,0,0,0⟩,⟨8592065024,0x7fc0000ff8000000,0x241209048241209,0x7d80000fb0000000,0x7d81209fb0241209,0,0,0⟩,⟨17184130048,0x1ff00003fe00,0x2412090482412090,0x16f00002de00,0x241216f48242de90,0,0,0⟩,⟨34368260096,0x7fc0000,0x4924924924924924,0x36c0000,0x49249249236e4924,1,0,1⟩]
abbrev fn_160 (k : ℕ) (s : St) : Bool := !noptF 62292471424 8590560384 53701911040 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_160 : List St := (inpw_160.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_160 : checkNode 62292471424 8590560384 53701911040 0x7fffffffffffffff 32 32 8 [(27924211328,8)] inpw_160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_160 : (rs_160).all (fn_160 8) = true := by decide +kernel
lemma sub_160 : SubRefute 62292471424 8 :=
  prove_submat chk_160 (ball_cons sub_102 (ball_nil)) ok_160
def inpw_161 : List W := [⟨3840,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨245760,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0,0,0⟩,⟨15728640,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,0,0,0⟩,⟨64424509440,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨4296032512,0x3fe000000001ff,0x1088442211088442,0x37a000000001bd,0x10b7a422110885bd,0,0,0⟩,⟨8592065024,0x7fc0000ff8000000,0x241209048241209,0x7d80000fb0000000,0x7d81209fb0241209,0,0,0⟩,⟨17184130048,0x1ff00003fe00,0x2412090482412090,0x16f00002de00,0x241216f48242de90,0,0,0⟩,⟨34368260096,0x7fc0000,0x4924924924924924,0x36c0000,0x49249249236e4924,1,0,1⟩]
abbrev fn_161 (k : ℕ) (s : St) : Bool := !noptF 64440487680 8591084800 55849402880 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_161 : List St := (inpw_161.sublists.filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_161 : checkNode 64440487680 8591084800 55849402880 0x7fffffffffffffff 32 32 8 [(30072227584,8)] inpw_161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_161 : (rs_161).all (fn_161 8) = true := by decide +kernel
lemma sub_161 : SubRefute 64440487680 8 :=
  prove_submat chk_161 (ball_cons sub_103 (ball_nil)) ok_161
def inpw_162 : List W := [⟨15466496,0x3ffff,0xe070381c0e07,0x3f1f8,0xe070381ff1f8,0,0,0⟩,⟨989855744,0x1ffffffc0000,0x30180c0603018,0x1e7f3f9c0000,0x31e7f3f9c3018,0,0,0⟩,⟨63350767616,0x3fe00000000000,0x3c1e0f0783c1e0,0x3e00000000000,0x3fe0f0783c1e0,0,0,0⟩,⟨1090781184,0x1ff,0x5028140a05028,0x1d7,0x5028140a051d7,0,0,0⟩,⟨2181562368,0x7fffe00,0x8040201008040,0x6ff7e00,0x8040206ff7e40,0,0,0⟩,⟨8726249472,0x3fe00ff8000000,0x201008040201,0x3fc00ff0000000,0x3fc01ff0040201,0,0,0⟩,⟨17452498944,0x0,0x12492492492492,0x0,0x12492492492492,1,0,1⟩,⟨34904997888,0x1ff000000000,0x20904824120904,0xfb000000000,0x208fb824120904,0,0,0⟩]
abbrev fn_162 (k : ℕ) (s : St) : Bool := !noptF 64356089856 9295364096 55060725760 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_162 : List St := (inpw_162.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_162 : checkNode 64356089856 9295364096 55060725760 0x3fffffffffffff 32 32 7 [(46903590912,7)] inpw_162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_162 : (rs_162).all (fn_162 7) = true := by decide +kernel
lemma sub_162 : SubRefute 64356089856 7 :=
  prove_submat chk_162 (ball_cons sub_107 (ball_nil)) ok_162
def inpw_163 : List W := [⟨15990784,0x3ffff,0xe070381c0e07,0x3f1f8,0xe070381ff1f8,0,0,0⟩,⟨1023410176,0x1ffffffc0000,0x30180c0603018,0x1e7f3f9c0000,0x31e7f3f9c3018,0,0,0⟩,⟨65498251264,0x3fe00000000000,0x3c1e0f0783c1e0,0x3e00000000000,0x3fe0f0783c1e0,0,0,0⟩,⟨1090781184,0x1ff,0x5028140a05028,0x1d7,0x5028140a051d7,0,0,0⟩,⟨4363124736,0x7fffe00,0x8040201008040,0x6ff7e00,0x8040206ff7e40,0,0,0⟩,⟨8726249472,0x3fe00ff8000000,0x201008040201,0x3fc00ff0000000,0x3fc01ff0040201,0,0,0⟩,⟨17452498944,0x0,0x12492492492492,0x0,0x12492492492492,1,0,1⟩,⟨34904997888,0x1ff000000000,0x20904824120904,0xfb000000000,0x208fb824120904,0,0,0⟩]
abbrev fn_163 (k : ℕ) (s : St) : Bool := !noptF 66537652224 9329442816 57208209408 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_163 : List St := (inpw_163.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_163 : checkNode 66537652224 9329442816 57208209408 0x3fffffffffffff 32 32 7 [(49085153280,7)] inpw_163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_163 : (rs_163).all (fn_163 7) = true := by decide +kernel
lemma sub_163 : SubRefute 66537652224 7 :=
  prove_submat chk_163 (ball_cons sub_108 (ball_nil)) ok_163
def inpw_164 : List W := [⟨110592,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨7077888,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨452984832,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨28991029248,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1090785280,0xff0000ff,0x2828282828282828,0xd70000d7,0x28282828d72828d7,1,0,1⟩,⟨2181570560,0xffff00000000,0x4141414141414141,0xbebe00000000,0x4141bebe41414141,0,0,0⟩,⟨8726282240,0xffff00000000ff00,0x202020202020202,0xfdfd00000000fd00,0xfdfd02020202fd02,0,0,0⟩,⟨17452564480,0xff0000,0x9494949494949494,0x6b0000,0x94949494946b9494,0,0,0⟩]
abbrev fn_164 (k : ℕ) (s : St) : Bool := !noptF 29451202560 8758595584 20692606976 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_164 : List St := (inpw_164.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_164 : checkNode 29451202560 8758595584 20692606976 0xffffffffffffffff 32 32 7 [(28360417280,7)] inpw_164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_164 : (rs_164).all (fn_164 7) = true := by decide +kernel
lemma sub_164 : SubRefute 29451202560 7 :=
  prove_submat chk_164 (ball_cons sub_109 (ball_nil)) ok_164
def inpw_165 : List W := [⟨118784,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨7602176,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0,0,0⟩,⟨486539264,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0,0,0⟩,⟨31138512896,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1090785280,0xff0000ff,0x2828282828282828,0xd70000d7,0x28282828d72828d7,1,0,1⟩,⟨4363141120,0xffff00000000,0x4141414141414141,0xbebe00000000,0x4141bebe41414141,0,0,0⟩,⟨8726282240,0xffff00000000ff00,0x202020202020202,0xfdfd00000000fd00,0xfdfd02020202fd02,0,0,0⟩,⟨17452564480,0xff0000,0x9494949494949494,0x6b0000,0x94949494946b9494,0,0,0⟩]
abbrev fn_165 (k : ℕ) (s : St) : Bool := !noptF 31632773120 8792674304 22840098816 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_165 : List St := (inpw_165.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_165 : checkNode 31632773120 8792674304 22840098816 0xffffffffffffffff 32 32 7 [(30541987840,7)] inpw_165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_165 : (rs_165).all (fn_165 7) = true := by decide +kernel
lemma sub_165 : SubRefute 31632773120 7 :=
  prove_submat chk_165 (ball_cons sub_110 (ball_nil)) ok_165
def inpw_166 : List W := [⟨122880,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨7864320,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0,0,0⟩,⟨503316480,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0,0,0⟩,⟨32212254720,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨2181570560,0xff00ff0000,0x2121212121212121,0xde00de0000,0x212121de21de2121,1,0,1⟩,⟨4363141120,0xff00ff000000,0x4242424242424242,0xbd00bd000000,0x4242bd42bd424242,0,0,0⟩,⟨8726282240,0xffff0000000000ff,0x404040404040404,0xfbfb0000000000fb,0xfbfb0404040404fb,0,0,0⟩,⟨17452564480,0xff00,0x9898989898989898,0x6700,0x9898989898986798,0,0,0⟩]
abbrev fn_166 (k : ℕ) (s : St) : Bool := !noptF 32723558400 8826486784 23897071616 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_166 : List St := (inpw_166.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_166 : checkNode 32723558400 8826486784 23897071616 0xffffffffffffffff 32 32 7 [(30541987840,7)] inpw_166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_166 : (rs_166).all (fn_166 7) = true := by decide +kernel
lemma sub_166 : SubRefute 32723558400 7 :=
  prove_submat chk_166 (ball_cons sub_110 (ball_nil)) ok_166
def inpw_167 : List W := [⟨176128,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨11272192,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0,0,0⟩,⟨721420288,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0,0,0⟩,⟨46170898432,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1090785280,0xff00ff,0x3030303030303030,0xcf00cf,0x3030303030cf30cf,0,0,0⟩,⟨2181570560,0xffff000000,0x4141414141414141,0xbebe000000,0x414141bebe414141,1,0,1⟩,⟨8726282240,0xff00ff000000ff00,0x404040404040404,0xfb00fb000000fb00,0xfb04fb040404fb04,0,0,0⟩,⟨34905128960,0xff000000000000,0x8a8a8a8a8a8a8a8a,0x75000000000000,0x8a758a8a8a8a8a8a,0,0,0⟩]
abbrev fn_167 (k : ℕ) (s : St) : Bool := !noptF 46903767040 9295400960 37608366080 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_167 : List St := (inpw_167.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_167 : checkNode 46903767040 9295400960 37608366080 0xffffffffffffffff 32 32 7 [(44722196480,7)] inpw_167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_167 : (rs_167).all (fn_167 7) = true := by decide +kernel
lemma sub_167 : SubRefute 46903767040 7 :=
  prove_submat chk_167 (ball_cons sub_111 (ball_nil)) ok_167
def inpw_168 : List W := [⟨184320,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨11796480,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0,0,0⟩,⟨754974720,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0,0,0⟩,⟨48318382080,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0,0,0⟩,⟨1090785280,0xff00ff,0x3030303030303030,0xcf00cf,0x3030303030cf30cf,0,0,0⟩,⟨4363141120,0xffff000000,0x4141414141414141,0xbebe000000,0x414141bebe414141,1,0,1⟩,⟨8726282240,0xff00ff000000ff00,0x404040404040404,0xfb00fb000000fb00,0xfb04fb040404fb04,0,0,0⟩,⟨34905128960,0xff000000000000,0x8a8a8a8a8a8a8a8a,0x75000000000000,0x8a758a8a8a8a8a8a,0,0,0⟩]
abbrev fn_168 (k : ℕ) (s : St) : Bool := !noptF 49085337600 9329479680 39755857920 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_168 : List St := (inpw_168.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_168 : checkNode 49085337600 9329479680 39755857920 0xffffffffffffffff 32 32 7 [(44722196480,7)] inpw_168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_168 : (rs_168).all (fn_168 7) = true := by decide +kernel
lemma sub_168 : SubRefute 49085337600 7 :=
  prove_submat chk_168 (ball_cons sub_111 (ball_nil)) ok_168
def inpw_169 : List W := [⟨208896,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨13369344,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨855638016,0xfffff0000000000,0xc0300c0300c030,0xf3fcf0000000000,0xf3fcf0c0300c030,0,0,0⟩,⟨54760833024,0x0,0xf03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0,1,0,1⟩,⟨1090785280,0x3ff003ff,0x140501405014050,0x3af003af,0x14050143af143af,0,0,0⟩,⟨2181570560,0x3ffffc0000000,0x204812048120481,0x37edf80000000,0x2077edf88120481,0,0,0⟩,⟨17452564480,0xffc00,0x491244912449124,0xb6c00,0x4912449124b6d24,0,0,0⟩,⟨34905128960,0xffc000000000000,0x82a0a82a0a82a0a,0x7d4000000000000,0x7d60a82a0a82a0a,0,0,0⟩]
abbrev fn_169 (k : ℕ) (s : St) : Bool := !noptF 55630049280 571281408 55058767872 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_169 : List St := (inpw_169.sublists.filter (okRoot 0xfffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_169 : checkNode 55630049280 571281408 55058767872 0xfffffffffffffff 32 31 7 [(869216256,8)] inpw_169 = true := by decide +kernel
lemma ok_169 : (rs_169).all (fn_169 7) = true := by decide +kernel
lemma sub_169 : SubRefute 55630049280 7 :=
  prove_submat chk_169 (ball_cons sub_70 (ball_nil)) ok_169
def inpw_170 : List W := [⟨217088,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨13893632,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨889192448,0xfffff0000000000,0xc0300c0300c030,0xf3fcf0000000000,0xf3fcf0c0300c030,0,0,0⟩,⟨56908316672,0x0,0xf03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0,1,0,1⟩,⟨1090785280,0x3ff003ff,0x140501405014050,0x3af003af,0x14050143af143af,0,0,0⟩,⟨4363141120,0x3ffffc0000000,0x204812048120481,0x37edf80000000,0x2077edf88120481,0,0,0⟩,⟨17452564480,0xffc00,0x491244912449124,0xb6c00,0x4912449124b6d24,0,0,0⟩,⟨34905128960,0xffc000000000000,0x82a0a82a0a82a0a,0x7d4000000000000,0x7d60a82a0a82a0a,0,0,0⟩]
abbrev fn_170 (k : ℕ) (s : St) : Bool := !noptF 57811619840 605360128 57206259712 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_170 : List St := (inpw_170.sublists.filter (okRoot 0xfffffffffffffff 32 31 7)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_170 : checkNode 57811619840 605360128 57206259712 0xfffffffffffffff 32 31 7 [(903303168,8)] inpw_170 = true := by decide +kernel
lemma ok_170 : (rs_170).all (fn_170 7) = true := by decide +kernel
lemma sub_170 : SubRefute 57811619840 7 :=
  prove_submat chk_170 (ball_cons sub_71 (ball_nil)) ok_170
def inpw_171 : List W := [⟨237568,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨15204352,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0,0,0⟩,⟨973078528,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨62277025792,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨2181570560,0xffffc0000,0x1048241209048241,0xdf6f80000,0x1048241df6f88241,0,0,0⟩,⟨8726282240,0x7fc01ff0000001ff,0x100804020100804,0x7ec01fb0000001fb,0x7ec09fb0201009fb,0,0,0⟩,⟨17452564480,0x3fe00,0x2a150a8542a150a8,0x2ae00,0x2a150a8542a2aea8,0,0,0⟩,⟨34905128960,0x3fe00000000000,0x44a25128944a2512,0x1da00000000000,0x449db128944a2512,0,0,0⟩]
abbrev fn_171 (k : ℕ) (s : St) : Bool := !noptF 63265546240 9295200256 53970345984 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_171 : List St := (inpw_171.sublists.filter (okRoot 0x7fffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_171 : checkNode 63265546240 9295200256 53970345984 0x7fffffffffffffff 0 0 6 [] inpw_171 = true := by decide +kernel
lemma ok_171 : (rs_171).all (fn_171 6) = true := by decide +kernel
lemma sub_171 : SubRefute 63265546240 6 :=
  prove_submat chk_171 (ball_nil) ok_171
def inpw_172 : List W := [⟨245760,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨15728640,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0,0,0⟩,⟨1006632960,0x3ffffff8000000,0x804020100804020,0x3bfdfef8000000,0x83bfdfef8804020,0,0,0⟩,⟨64424509440,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨4363141120,0xffffc0000,0x1048241209048241,0xdf6f80000,0x1048241df6f88241,0,0,0⟩,⟨8726282240,0x7fc01ff0000001ff,0x100804020100804,0x7ec01fb0000001fb,0x7ec09fb0201009fb,0,0,0⟩,⟨17452564480,0x3fe00,0x2a150a8542a150a8,0x2ae00,0x2a150a8542a2aea8,0,0,0⟩,⟨34905128960,0x3fe00000000000,0x44a25128944a2512,0x1da00000000000,0x449db128944a2512,0,0,0⟩]
abbrev fn_172 (k : ℕ) (s : St) : Bool := !noptF 65447116800 9329278976 56117837824 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_172 : List St := (inpw_172.sublists.filter (okRoot 0x7fffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_172 : checkNode 65447116800 9329278976 56117837824 0x7fffffffffffffff 0 0 6 [] inpw_172 = true := by decide +kernel
lemma ok_172 : (rs_172).all (fn_172 6) = true := by decide +kernel
lemma sub_172 : SubRefute 65447116800 6 :=
  prove_submat chk_172 (ball_nil) ok_172
def inpw_173 : List W := [⟨62,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0,0,0⟩,⟨3968,0x7ffffffff8000000,0x100804020100804020100804,0x7eff7fbfd8000000,0x100804027eff7fbfd8100804,0,0,0⟩,⟨253952,0x1ffff8000000000000000,0xe070381c0e070381c0e07038,0x1c7e38000000000000000,0xe071c7e38e070381c0e07038,0,0,0⟩,⟨16252928,0x7fffe00000000000000000000,0x70381c0e070381c0e070381c0,0xfc7e00000000000000000000,0xfc7fc0e070381c0e070381c0,0,0,0⟩,⟨532610,0x3fe00000000000ff80001ff,0x201008040201008040201008,0x3ee00000000000fb80001f7,0x23ee08040201008fb82011f7,1,0,1⟩,⟨1065220,0x7fc00000000001ff00003fe00,0x402010080402010080402010,0x7bc00000000001ef00003de00,0x7bc20100804021ef08043de10,0,0,0⟩,⟨2130440,0xff8000000007fc0000,0x1108844221108844221108844,0xdd8000000006ec0000,0x1108844dd9108844226ec8844,0,0,0⟩,⟨4260880,0x1ff00003fe00000000000,0x205028140a05028140a050281,0x17e00002fc00000000000,0x205037e40a06fc8140a050281,0,0,0⟩,⟨8521760,0x7fc0000000000000,0x48a45229148a45229148a4522,0x3740000000000000,0x48a45229137645229148a4522,0,0,0⟩]
abbrev fn_173 (k : ℕ) (s : St) : Bool := !noptF 16510910 1674638 14836272 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_173 : List St := (inpw_173.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_173 : checkNode 16510910 1674638 14836272 0x7ffffffffffffffffffffffff 32 32 8 [(15978300,8)] inpw_173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_173 : (rs_173).all (fn_173 8) = true := by decide +kernel
lemma sub_173 : SubRefute 16510910 8 :=
  prove_submat chk_173 (ball_cons sub_115 (ball_nil)) ok_173
def inpw_174 : List W := [⟨62,0x1fffff,0x3060c183060c183060c183,0x1f3e7c,0x3060c183060c18307f3e7c,0,0,0⟩,⟨3968,0x1ffffffe00000,0x4081020408102040810204,0x1efdfbf600000,0x4081020409efdfbf610204,0,0,0⟩,⟨253952,0x7ffe000000000000,0x3870e1c3870e1c3870e1c38,0x478e000000000000,0x3870e1c478ee1c3870e1c38,0,0,0⟩,⟨1040187392,0x7ffffff8000000000000000,0x40810204081020408102040,0x3f7efdf8000000000000000,0x3f7efdfc081020408102040,0,0,0⟩,⟨33562754,0x3f800000000fe0007f,0x8102040810204081020408,0x3b800000000ee00077,0x81023b881020408ee20477,1,0,1⟩,⟨67125508,0x1fc000000007f0003f80,0x10204081020408102040810,0x1bc000000006f0003780,0x1021bc810204086f2043790,0,0,0⟩,⟨134251016,0xfe00000fe0000001fc000,0x4081020408102040810204,0xf600000f60000001ec000,0x4f610204f61020409ec204,0,0,0⟩,⟨268502032,0x7f0003f800000000,0x4183060c183060c183060c1,0x3e0001f000000000,0x4183060be8305f4183060c1,0,0,0⟩,⟨537004064,0x7f000000001fc0000000000,0x22448912244891224489122,0x5d000000001740000000000,0x5d448912245751224489122,0,0,0⟩]
abbrev fn_174 (k : ℕ) (s : St) : Bool := !noptF 1040445374 771853710 268591664 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_174 : List St := (inpw_174.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 31 8)).map (fun l => ⟨0, Nat.sub 31 (sumC l), l⟩)
lemma chk_174 : checkNode 1040445374 771853710 268591664 0x7ffffffffffffffffffffff 32 31 8 [(1006882620,9)] inpw_174 = true := by decide +kernel
lemma ok_174 : (rs_174).all (fn_174 8) = true := by decide +kernel
lemma sub_174 : SubRefute 1040445374 8 :=
  prove_submat chk_174 (ball_cons sub_121 (ball_nil)) ok_174
def inpw_175 : List W := [⟨62,0x1fffff,0x3060c183060c183060c183,0x1f3e7c,0x3060c183060c18307f3e7c,0x40000,0,0x40000⟩,⟨3968,0x1ffffffe00000,0x4081020408102040810204,0x1efdfbf600000,0x4081020409efdfbf610204,0,0,0⟩,⟨16252928,0x7ffe000000000000,0x3870e1c3870e1c3870e1c38,0x478e000000000000,0x3870e1c478ee1c3870e1c38,4096,0,4096⟩,⟨1040187392,0x7ffffff8000000000000000,0x40810204081020408102040,0x3f7efdf8000000000000000,0x3f7efdfc081020408102040,0,0,0⟩,⟨34078850,0x3f80fe00000fe0007f,0x0,0x3f80fe00000fe0007f,0x3f80fe00000fe0007f,1,0,1⟩,⟨68157700,0x1fc07f000007f0003f80,0x0,0x1fc07f000007f0003f80,0x1fc07f000007f0003f80,64,0,64⟩,⟨136315400,0xfe00000000000001fc000,0xc183060c183060c183060c,0xe600000000000001cc000,0xce63060c183060c19cc60c,0,0,0⟩,⟨272630800,0x3f800000000,0x51a3468d1a3468d1a3468d1,0x17000000000,0x51a3468d1a345751a3468d1,0,0,0⟩,⟨545261600,0x7f000000001fc0000000000,0x22448912244891224489122,0x5d000000001740000000000,0x5d448912245751224489122,0,0,0⟩]
abbrev fn_175 (k : ℕ) (s : St) : Bool := !noptF 1056444350 773328270 283116080 0x7ffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_175 : List St := (inpw_175.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x820820 0x861820 8)).map (fun l => ⟨0, Nat.sub 0x861820 (sumC l), l⟩)
lemma chk_175 : checkNode 1056444350 773328270 283116080 0x7ffffffffffffffffffffff 0x820820 0x861820 8 [(1022365500,8),(988286650,8),(1040191422,7),(1056444288,7)] inpw_175 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_175 : (rs_175).all (fn_175 8) = true := by decide +kernel
lemma sub_175 : SubRefute 1056444350 8 :=
  prove_submat chk_175 (ball_cons sub_126 (ball_cons sub_125 (ball_cons sub_116 (ball_cons sub_124 (ball_nil))))) ok_175
def inpw_176 : List W := [⟨258048,0xffffff,0x7070707070707070707,0xf8f8f8,0x7070707070707f8f8f8,0,0,0⟩,⟨16515072,0xffffff000000,0x38383838383838383838,0xc7c7c7000000,0x38383838c7c7c7383838,0,0,0⟩,⟨1056964608,0xffffffff000000000000,0xc0c0c0c0c0c0c0c0c0c0,0x3f3f3f3f000000000000,0x3f3f3f3fc0c0c0c0c0c0,0,0,0⟩,⟨17043456,0xff0000ff,0x40404040404040404040,0xbf0000bf,0x404040404040bf4040bf,0,0,0⟩,⟨34086912,0xff00ff00000000,0x1010101010101010101,0xfe00fe00000000,0x10101fe01fe01010101,1,0,1⟩,⟨68173824,0xff00ff0000000000,0x2020202020202020202,0xfd00fd0000000000,0x202fd02fd0202020202,0,0,0⟩,⟨136347648,0xff000000000000ff00,0x8080808080808080808,0xf7000000000000f700,0x8f7080808080808f708,0,0,0⟩,⟨272695296,0xff0000,0x90909090909090909090,0x6f0000,0x909090909090906f9090,0,0,0⟩,⟨545390592,0xff000000000000000000,0x24242424242424242424,0xdb000000000000000000,0xdb242424242424242424,0,0,0⟩]
abbrev fn_176 (k : ℕ) (s : St) : Bool := !noptF 1073737728 773689344 300048384 0xffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_176 : List St := (inpw_176.sublists.filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_176 : checkNode 1073737728 773689344 300048384 0xffffffffffffffffffff 32 32 8 [(1039650816,8)] inpw_176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_176 : (rs_176).all (fn_176 8) = true := by decide +kernel
lemma sub_176 : SubRefute 1073737728 8 :=
  prove_submat chk_176 (ball_cons sub_131 (ball_nil)) ok_176
def inpw_177 : List W := [⟨47,0xffffff,0x30303030303030303030303,0xfcfcfc,0x30303030303030303fcfcfc,0x41000000000040001000000000041000000000000040000,0,0x41000000000040001000000000041000000000000040000⟩,⟨192512,0xffff000000,0x1c1c1c1c1c1c1c1c1c1c1c1c,0xe3e3000000,0x1c1c1c1c1c1c1ce3e31c1c1c,0x1001000000000000040000000,0,0x1001000000000000040000000⟩,⟨12320768,0xffffff0000000000,0x606060606060606060606060,0x9f9f9f0000000000,0x606060609f9f9f6060606060,0x40000000000040040000000000000001000000,0,0x40000000000040040000000000000001000000⟩,⟨788529152,0xffffffff0000000000000000,0x808080808080808080808080,0x7f7f7f7f0000000000000000,0x7f7f7f7f8080808080808080,0x41000000001000041000000000000000001000000000,0,0x41000000001000041000000000000000001000000000⟩,⟨17043457,0xff00ff000000,0x818181818181818181818181,0x7e007e000000,0x8181818181817e817e818181,0x40041000000000000000000000000001000000000000,0,0x40041000000000000000000000000001000000000000⟩,⟨34086914,0xff00ff0000000000ff,0x40404040404040404040404,0xfb00fb0000000000fb,0x40404fb04fb0404040404fb,0x41000040000000040001001040040001040000000000001,0,0x41000040000000040001001040040001040000000000001⟩,⟨68173828,0xff00ff0000000000ff00,0x80808080808080808080808,0xf700f70000000000f700,0x808f708f70808080808f708,0x1000001001000000040040001001040040000000000040,0,0x1000001001000000040040001001040040000000000040⟩,⟨136347656,0xff0000000000ff00ff0000,0x202020202020202020202020,0xdf0000000000df00df0000,0x20df2020202020df20df2020,0x40001000040000001000000000000041000000000001000,0,0x40001000040000001000000000000041000000000001000⟩,⟨545390624,0xff0000000000000000000000,0x525252525252525252525252,0xad0000000000000000000000,0xad5252525252525252525252,0x1041040000000000000000000040000000000,0,0x1041040000000000000000000040000000000⟩]
abbrev fn_177 (k : ℕ) (s : St) : Bool := !noptF 801042479 773623822 27418657 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rs_177 : List St := (inpw_177.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38e38a28a28a28a28a28a28a28a28a2820 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e38e38e38e38a28a28a28a28a28a28a28a28a2820 (sumC l), l⟩)
lemma chk_177 : checkNode 801042479 773623822 27418657 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38e38a28a28a28a28a28a28a28a28a2820 9 [(766955565,9),(732868651,9),(664694823,7),(801042432,7),(788721711,7),(800849967,7),(12513327,7),(255651855,7),(783999022,7),(698781737,7),(630607909,7),(596520995,7),(732868608,7),(766955520,7),(732692523,7),(755159085,7),(766771245,7),(721596459,7),(11980845,7),(11448363,7),(664694784,6),(221564941,6),(3993615,6),(255651840,6),(187478027,6),(654471207,6),(715825194,6),(749912108,6),(10383399,6),(12247086,6),(698781696,6),(630607872,6)] inpw_177 = true := by decide +kernel
abbrev ex_177_0 : List St := (rs_177).flatMap (kidsL 801042479 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 8)
abbrev ex_177_1 : List St := ex_177_0.drop 43
abbrev ex_177_2 : List St := ex_177_1.drop 39
abbrev ex_177_3 : List St := ex_177_2.drop 22
abbrev ex_177_4 : List St := ex_177_3.drop 29
abbrev ex_177_5 : List St := ex_177_4.drop 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c0 : (ex_177_0.take 43).all (fn_177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c1 : (ex_177_1.take 39).all (fn_177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c2 : (ex_177_2.take 22).all (fn_177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c3 : (ex_177_3.take 29).all (fn_177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c4 : (ex_177_4.take 45).all (fn_177 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177_c5 : (ex_177_5).all (fn_177 8) = true := by decide +kernel
lemma ok_177_t4 : (ex_177_4).all (fn_177 8) = true := by
  rw [← List.take_append_drop 45 ex_177_4, List.all_append, ok_177_c4, ok_177_c5]; rfl
lemma ok_177_t3 : (ex_177_3).all (fn_177 8) = true := by
  rw [← List.take_append_drop 29 ex_177_3, List.all_append, ok_177_c3, ok_177_t4]; rfl
lemma ok_177_t2 : (ex_177_2).all (fn_177 8) = true := by
  rw [← List.take_append_drop 22 ex_177_2, List.all_append, ok_177_c2, ok_177_t3]; rfl
lemma ok_177_t1 : (ex_177_1).all (fn_177 8) = true := by
  rw [← List.take_append_drop 39 ex_177_1, List.all_append, ok_177_c1, ok_177_t2]; rfl
lemma ok_177_t0 : (ex_177_0).all (fn_177 8) = true := by
  rw [← List.take_append_drop 43 ex_177_0, List.all_append, ok_177_c0, ok_177_t1]; rfl
lemma ok_177_h1 : (rs_177).all (fun s => !isGoalW 773623822 s.ws) = true := by decide +kernel
lemma ok_177 : (rs_177).all (fn_177 9) = true :=
  expand_refute 801042479 773623822 27418657 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 6 rs_177 ok_177_h1 ok_177_t0
lemma sub_177 : SubRefute 801042479 9 :=
  prove_submat chk_177 (ball_cons sub_136 (ball_cons sub_135 (ball_cons sub_134 (ball_cons sub_128 (ball_cons sub_117 (ball_cons sub_122 (ball_cons sub_112 (ball_cons sub_133 (ball_cons sub_137 (ball_cons sub_78 (ball_cons sub_77 (ball_cons sub_76 (ball_cons sub_68 (ball_cons sub_69 (ball_cons sub_59 (ball_cons sub_51 (ball_cons sub_60 (ball_cons sub_50 (ball_cons sub_39 (ball_cons sub_38 (ball_cons sub_67 (ball_cons sub_75 (ball_cons sub_36 (ball_cons sub_63 (ball_cons sub_74 (ball_cons sub_49 (ball_cons sub_79 (ball_cons sub_80 (ball_cons sub_37 (ball_cons sub_40 (ball_cons sub_23 (ball_cons sub_22 (ball_nil))))))))))))))))))))))))))))))))) ok_177
def inpw_178 : List W := [⟨59,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨241664,0x3fffffff00000,0x601806018060180601806018,0x3e7f9fe700000,0x601806018063e7f9fe706018,0,0,0⟩,⟨15466496,0x3ffffc000000000000,0x380e0380e0380e0380e0380e0,0x31fc7c000000000000,0x380e03831fc7ce0380e0380e0,0,0,0⟩,⟨989855744,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0,0,0⟩,⟨17043457,0xffc00003ff00000,0x4050140501405014050140501,0xbf800002fe00000,0x4050140501bf901406fe40501,0,0,0⟩,⟨34086914,0xfffff0000000000003ff,0x200802008020080200802008,0xfdff70000000000003f7,0x2008fdff70200802008023f7,0,0,0⟩,⟨136347656,0x3ff0000000000ffc00ffc00,0x802008020080200802008020,0x3df0000000000f7c00f7c00,0x83df0802008020f7c20f7c20,1,0,1⟩,⟨272695312,0x3ff0000000000,0x90a4290a4290a4290a4290a42,0x1bd0000000000,0x90a4290a42909bd90a4290a42,0,0,0⟩,⟨545390624,0xffc0000000000000000000000,0x2509425094250942509425094,0xdac0000000000000000000000,0xdac9425094250942509425094,0,0,0⟩]
abbrev fn_178 (k : ℕ) (s : St) : Bool := !noptF 1005563963 705531914 300032049 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_178 : List St := (inpw_178.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_178 : checkNode 1005563963 705531914 300032049 0xfffffffffffffffffffffffff 32 32 9 [(869216307,9)] inpw_178 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_178 : (rs_178).all (fn_178 9) = true := by decide +kernel
lemma sub_178 : SubRefute 1005563963 9 :=
  prove_submat chk_178 (ball_cons sub_138 (ball_nil)) ok_178
def inpw_179 : List W := [⟨61,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨249856,0x3fffffff00000,0x601806018060180601806018,0x3e7f9fe700000,0x601806018063e7f9fe706018,0,0,0⟩,⟨15990784,0x3ffffc000000000000,0x380e0380e0380e0380e0380e0,0x31fc7c000000000000,0x380e03831fc7ce0380e0380e0,0,0,0⟩,⟨1023410176,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0,0,0⟩,⟨17043457,0xffc00003ff00000,0x4050140501405014050140501,0xbf800002fe00000,0x4050140501bf901406fe40501,0,0,0⟩,⟨68173828,0xfffff0000000000003ff,0x200802008020080200802008,0xfdff70000000000003f7,0x2008fdff70200802008023f7,0,0,0⟩,⟨136347656,0x3ff0000000000ffc00ffc00,0x802008020080200802008020,0x3df0000000000f7c00f7c00,0x83df0802008020f7c20f7c20,1,0,1⟩,⟨272695312,0x3ff0000000000,0x90a4290a4290a4290a4290a42,0x1bd0000000000,0x90a4290a42909bd90a4290a42,0,0,0⟩,⟨545390624,0xffc0000000000000000000000,0x2509425094250942509425094,0xdac0000000000000000000000,0xdac9425094250942509425094,0,0,0⟩]
abbrev fn_179 (k : ℕ) (s : St) : Bool := !noptF 1039650877 739610636 300040241 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_179 : List St := (inpw_179.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_179 : checkNode 1039650877 739610636 300040241 0xfffffffffffffffffffffffff 32 32 9 [(903303221,9)] inpw_179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_179 : (rs_179).all (fn_179 9) = true := by decide +kernel
lemma sub_179 : SubRefute 1039650877 9 :=
  prove_submat chk_179 (ball_cons sub_139 (ball_nil)) ok_179
def inpw_180 : List W := [⟨62,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0,0,0⟩,⟨253952,0x1ffff8000000,0x70381c0e070381c0e070381c,0x1e3f18000000,0x70381c0e07039e3f1870381c,0,0,0⟩,⟨16252928,0x7fffe00000000000,0x381c0e070381c0e070381c0e0,0x47e3e00000000000,0x381c0e07047e3ee070381c0e0,0,0,0⟩,⟨1040187392,0x7ffffffff8000000000000000,0x4020100804020100804020100,0x3fdfeff7f8000000000000000,0x3fdfeff7fc020100804020100,0,0,0⟩,⟨34086914,0xff803fe000000001ff,0x100804020100804020100804,0xfd803f6000000001fb,0x100804fd813f6040201009fb,1,0,1⟩,⟨68173828,0x1ff007fc000000003fe00,0x201008040201008040201008,0x1f7007dc000000003ee00,0x2011f7047dc100804023ee08,0,0,0⟩,⟨136347656,0x3fe00000000000ffffc0000,0x804020100804020100804020,0x3be00000000000eff7c0000,0x83be20100804020eff7c4020,0,0,0⟩,⟨272695312,0x1ff000000000,0x5068341a0d068341a0d068341,0xbe000000000,0x5068341a0d0682bea0d068341,0,0,0⟩,⟨545390624,0x7fc0000000000000000000000,0x2492492492492492492492492,0x5b40000000000000000000000,0x5b52492492492492492492492,0,0,0⟩]
abbrev fn_180 (k : ℕ) (s : St) : Bool := !noptF 1056694334 773423118 283271216 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_180 : List St := (inpw_180.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_180 : checkNode 1056694334 773423118 283271216 0x7ffffffffffffffffffffffff 32 32 8 [(1022607420,8)] inpw_180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_180 : (rs_180).all (fn_180 8) = true := by decide +kernel
lemma sub_180 : SubRefute 1056694334 8 :=
  prove_submat chk_180 (ball_cons sub_140 (ball_nil)) ok_180
def inpw_181 : List W := [⟨1984,0xfffffff,0x1020408102040810204081,0xfdfbf7e,0x102040810204081fdfbf7e,0x40000000000001000,0,0x40000000000001000⟩,⟨126976,0x1fffff0000000,0x60c183060c183060c18306,0x1e7cf90000000,0x60c183060de7cf90c18306,0x1000000000,0,0x1000000000⟩,⟨8126464,0x3ffffe000000000000,0x183060c183060c183060c18,0x33e7ce000000000000,0x1830633e7ce60c183060c18,0x40000000000,0,0x40000000000⟩,⟨520093696,0x7ffffc00000000000000000,0x60c183060c183060c183060,0x1f3e7c00000000000000000,0x1f3e7f060c183060c183060,0x1000000,0,0x1000000⟩,⟨17043520,0xfe0007f000007f,0x20408102040810204081020,0xbe0005f000005f,0x204081020be8105f408105f,0x1040000000040000,0,0x1040000000040000⟩,⟨34087040,0x1fc07f00000000003f80,0x2040810204081020408102,0x1f407d00000000003e80,0x205f417d0408102040be82,0x40040000000000001,0,0x40040000000000001⟩,⟨68174080,0xfe03f80000000001fc000,0x4081020408102040810204,0xf603d80000000001ec000,0x4f613d84081020409ec204,0x1000000000000040,0,0x1000000000000040⟩,⟨136348160,0x7f00000000003f800000000,0x9122448912244891224489,0x7600000000003b000000000,0x7612244891227b091224489,0x40000000,0,0x40000000⟩,⟨272696320,0x1fc000fe00000,0x50a142850a142850a142850,0xbc0005e00000,0x50a142850a0be8505f42850,0x1000000000000,0,0x1000000000000⟩]
abbrev fn_181 (k : ℕ) (s : St) : Bool := !noptF 528349120 236819904 291529216 0x7ffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs_181 : List St := (inpw_181.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x820820820820820820 0x8a28a28a2861861820 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a2861861820 (sumC l), l⟩)
lemma chk_181 : checkNode 528349120 236819904 291529216 0x7ffffffffffffffffffffff 0x820820820820820820 0x8a28a28a2861861820 9 [(494262080,9),(460175040,9),(528347136,8),(511305600,8),(8255424,8),(392000960,8),(528222144,7),(520222656,7),(255652800,7),(477218560,7),(443131520,7),(494260224,7)] inpw_181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_181 : (rs_181).all (fn_181 9) = true := by decide +kernel
lemma sub_181 : SubRefute 528349120 9 :=
  prove_submat chk_181 (ball_cons sub_144 (ball_cons sub_143 (ball_cons sub_127 (ball_cons sub_145 (ball_cons sub_113 (ball_cons sub_142 (ball_cons sub_123 (ball_cons sub_118 (ball_cons sub_141 (ball_cons sub_84 (ball_cons sub_83 (ball_cons sub_65 (ball_nil))))))))))))) ok_181
def inpw_182 : List W := [⟨3776,0xffffffff,0x10101010101010101010101,0xfefefefe,0x101010101010101fefefefe,0,0,0⟩,⟨241664,0xffffff00000000,0x60606060606060606060606,0xf9f9f900000000,0x606060606f9f9f906060606,0,0,0⟩,⟨15466496,0xffff00000000000000,0x383838383838383838383838,0xc7c700000000000000,0x383838c7c738383838383838,0,0,0⟩,⟨989855744,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,0,0,0⟩,⟨17043520,0xff0000ff000000ff,0x404040404040404040404040,0xbf0000bf000000bf,0x40404040bf4040bf404040bf,0,0,0⟩,⟨34087040,0xffff000000000000ff00,0x20202020202020202020202,0xfdfd000000000000fd00,0x202fdfd020202020202fd02,0,0,0⟩,⟨136348160,0xff00000000ff0000000000,0x90909090909090909090909,0xf600000000f60000000000,0x9f609090909f60909090909,1,0,1⟩,⟨272696320,0xff000000ff0000,0x909090909090909090909090,0x6f0000006f0000,0x90909090906f9090906f9090,0,0,0⟩,⟨545392640,0xff00000000000000ff000000,0x242424242424242424242424,0xdb00000000000000db000000,0xdb24242424242424db242424,0,0,0⟩]
abbrev fn_182 (k : ℕ) (s : St) : Bool := !noptF 1005567680 705535168 300032512 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_182 : List St := (inpw_182.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_182 : checkNode 1005567680 705535168 300032512 0xffffffffffffffffffffffff 32 32 9 [(869219520,9)] inpw_182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_182 : (rs_182).all (fn_182 9) = true := by decide +kernel
lemma sub_182 : SubRefute 1005567680 9 :=
  prove_submat chk_182 (ball_cons sub_147 (ball_nil)) ok_182
def inpw_183 : List W := [⟨3904,0xffffffff,0x10101010101010101010101,0xfefefefe,0x101010101010101fefefefe,0,0,0⟩,⟨249856,0xffffff00000000,0x60606060606060606060606,0xf9f9f900000000,0x606060606f9f9f906060606,0,0,0⟩,⟨15990784,0xffff00000000000000,0x383838383838383838383838,0xc7c700000000000000,0x383838c7c738383838383838,0,0,0⟩,⟨1023410176,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,0,0,0⟩,⟨17043520,0xff0000ff000000ff,0x404040404040404040404040,0xbf0000bf000000bf,0x40404040bf4040bf404040bf,0,0,0⟩,⟨68174080,0xffff000000000000ff00,0x20202020202020202020202,0xfdfd000000000000fd00,0x202fdfd020202020202fd02,0,0,0⟩,⟨136348160,0xff00000000ff0000000000,0x90909090909090909090909,0xf600000000f60000000000,0x9f609090909f60909090909,1,0,1⟩,⟨272696320,0xff000000ff0000,0x909090909090909090909090,0x6f0000006f0000,0x90909090906f9090906f9090,0,0,0⟩,⟨545392640,0xff00000000000000ff000000,0x242424242424242424242424,0xdb00000000000000db000000,0xdb24242424242424db242424,0,0,0⟩]
abbrev fn_183 (k : ℕ) (s : St) : Bool := !noptF 1039654720 739614016 300040704 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_183 : List St := (inpw_183.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_183 : checkNode 1039654720 739614016 300040704 0xffffffffffffffffffffffff 32 32 9 [(903306560,9)] inpw_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_183 : (rs_183).all (fn_183 9) = true := by decide +kernel
lemma sub_183 : SubRefute 1039654720 9 :=
  prove_submat chk_183 (ball_cons sub_148 (ball_nil)) ok_183
def inpw_184 : List W := [⟨3968,0xffffffff,0x10101010101010101010101,0xfefefefe,0x101010101010101fefefefe,0x1000000000000000041000000001000,0,0x1000000000000000041000000001000⟩,⟨253952,0xffff00000000,0xe0e0e0e0e0e0e0e0e0e0e0e,0xf1f100000000,0xe0e0e0e0e0ef1f10e0e0e0e,0x40000000000,0,0x40000000000⟩,⟨16252928,0xffff000000000000,0x707070707070707070707070,0x8f8f000000000000,0x707070708f8f707070707070,0x41040000000000000000000000000000000,0,0x41040000000000000000000000000000000⟩,⟨1040187392,0xffffffff0000000000000000,0x808080808080808080808080,0x7f7f7f7f0000000000000000,0x7f7f7f7f8080808080808080,0x40000000000041000000000040000,0,0x40000000000041000000000040000⟩,⟨34087040,0xff00ff0000000000ff,0x20202020202020202020202,0xfd00fd0000000000fd,0x20202fd02fd0202020202fd,0x40000001001001001001040000000000001,0,0x40000001001001001001040000000000001⟩,⟨68174080,0xff00ff0000000000ff00,0x40404040404040404040404,0xfb00fb0000000000fb00,0x404fb04fb0404040404fb04,0x1040040040040001000000000040,0,0x1040040040040001000000000040⟩,⟨136348160,0xff0000000000ff00000000,0x111111111111111111111111,0xee0000000000ee00000000,0x11ee1111111111ee11111111,0x41000000000001000000000,0,0x41000000000001000000000⟩,⟨272696320,0xff0000ff0000,0xa0a0a0a0a0a0a0a0a0a0a0a0,0x5f00005f0000,0xa0a0a0a0a0a05fa0a05fa0a0,0x41000000000000000040000000,0,0x41000000000000000040000000⟩,⟨545392640,0xff00000000000000ff000000,0x484848484848484848484848,0xb700000000000000b7000000,0xb748484848484848b7484848,0x1001040000000041000000000001000000,0,0x1001040000000041000000000001000000⟩]
abbrev fn_184 (k : ℕ) (s : St) : Bool := !noptF 1056698240 773426560 283271680 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rs_184 : List St := (inpw_184.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8e38e28a28a28a28a28a28a28a28a1861820 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a28a28a28a28a28a28a1861820 (sumC l), l⟩)
lemma chk_184 : checkNode 1056698240 773426560 283271680 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8e38e28a28a28a28a28a28a28a28a1861820 9 [(1022611200,9),(988524160,9),(1056694272,8),(16510848,8),(511305600,8),(784001920,7),(920350080,7),(1056444288,7),(988520448,7),(1022607360,7),(15978240,7),(15445632,7),(477218560,7),(443131520,7),(886263040,7),(852176000,7),(749914880,7),(715827840,7),(954437120,7),(7989120,7),(511303680,7),(1040445312,6),(503441280,6),(1006882560,6)] inpw_184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_184 : (rs_184).all (fn_184 9) = true := by decide +kernel
lemma sub_184 : SubRefute 1056698240 9 :=
  prove_submat chk_184 (ball_cons sub_151 (ball_cons sub_150 (ball_cons sub_132 (ball_cons sub_114 (ball_cons sub_145 (ball_cons sub_146 (ball_cons sub_149 (ball_cons sub_124 (ball_cons sub_72 (ball_cons sub_73 (ball_cons sub_45 (ball_cons sub_44 (ball_cons sub_84 (ball_cons sub_83 (ball_cons sub_88 (ball_cons sub_87 (ball_cons sub_86 (ball_cons sub_85 (ball_cons sub_89 (ball_cons sub_42 (ball_cons sub_66 (ball_cons sub_119 (ball_cons sub_54 (ball_cons sub_55 (ball_nil))))))))))))))))))))))))) ok_184
def inpw_185 : List W := [⟨58,0x3ffff,0xc06030180c06030180c0603,0x3f9fc,0xc06030180c06030180ff9fc,0,0,0⟩,⟨3712,0x1ffffffc0000,0x100804020100804020100804,0x1fbfdfec0000,0x1008040201009fbfdfec0804,0,0,0⟩,⟨237568,0x7fffe00000000000,0x6030180c06030180c0603018,0x79fce00000000000,0x6030180c79fce180c0603018,0,0,0⟩,⟨15204352,0xff8000000000000000,0x381c0e070381c0e070381c0e0,0x8f8000000000000000,0x381c0e08fb81c0e070381c0e0,1,0,1⟩,⟨973078528,0x7ffffff000000000000000000,0x4020100804020100804020100,0x3fdfeff000000000000000000,0x3fdfeff804020100804020100,0,0,0⟩,⟨34087042,0x1ffff8000000007fc01ff,0x201008040201008040201008,0x1f7fb8000000007dc01f7,0x2011f7fb8201008047dc11f7,0,0,0⟩,⟨136348168,0x3fe0000003fe0000003fe00,0x904824120904824120904824,0x3b60000003b60000003b600,0x93b62412093b62412093b624,0,0,0⟩,⟨272696336,0x7fc0000ff8000000,0x5068341a0d068341a0d068341,0x2f800005f0000000,0x5068341a0afa83415f5068341,0,0,0⟩,⟨545392672,0x7fc00000000001ff000000000,0x2492492492492492492492492,0x5b4000000000016d000000000,0x5b5249249249256d492492492,0,0,0⟩]
abbrev fn_185 (k : ℕ) (s : St) : Bool := !noptF 988524218 705268874 283255344 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_185 : List St := (inpw_185.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_185 : checkNode 988524218 705268874 283255344 0x7ffffffffffffffffffffffff 32 32 9 [(973319866,9)] inpw_185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_185 : (rs_185).all (fn_185 9) = true := by decide +kernel
lemma sub_185 : SubRefute 988524218 9 :=
  prove_submat chk_185 (ball_cons sub_120 (ball_nil)) ok_185
def inpw_186 : List W := [⟨60,0x3ffff,0xc06030180c06030180c0603,0x3f9fc,0xc06030180c06030180ff9fc,0,0,0⟩,⟨3840,0x1ffffffc0000,0x100804020100804020100804,0x1fbfdfec0000,0x1008040201009fbfdfec0804,0,0,0⟩,⟨245760,0x7fffe00000000000,0x6030180c06030180c0603018,0x79fce00000000000,0x6030180c79fce180c0603018,0,0,0⟩,⟨15728640,0xff8000000000000000,0x381c0e070381c0e070381c0e0,0x8f8000000000000000,0x381c0e08fb81c0e070381c0e0,1,0,1⟩,⟨1006632960,0x7ffffff000000000000000000,0x4020100804020100804020100,0x3fdfeff000000000000000000,0x3fdfeff804020100804020100,0,0,0⟩,⟨68174084,0x1ffff8000000007fc01ff,0x201008040201008040201008,0x1f7fb8000000007dc01f7,0x2011f7fb8201008047dc11f7,0,0,0⟩,⟨136348168,0x3fe0000003fe0000003fe00,0x904824120904824120904824,0x3b60000003b60000003b600,0x93b62412093b62412093b624,0,0,0⟩,⟨272696336,0x7fc0000ff8000000,0x5068341a0d068341a0d068341,0x2f800005f0000000,0x5068341a0afa83415f5068341,0,0,0⟩,⟨545392672,0x7fc00000000001ff000000000,0x2492492492492492492492492,0x5b4000000000016d000000000,0x5b5249249249256d492492492,0,0,0⟩]
abbrev fn_186 (k : ℕ) (s : St) : Bool := !noptF 1022611260 739347724 283263536 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_186 : List St := (inpw_186.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_186 : checkNode 1022611260 739347724 283263536 0x7ffffffffffffffffffffffff 32 32 9 [(1006882620,9)] inpw_186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_186 : (rs_186).all (fn_186 9) = true := by decide +kernel
lemma sub_186 : SubRefute 1022611260 9 :=
  prove_submat chk_186 (ball_cons sub_121 (ball_nil)) ok_186
def inpw_187 : List W := [⟨258048,0x1ffffffff,0x1c0380700e01c03807,0x1fe3fc7f8,0x1c0380700ffe3fc7f8,0,0,0⟩,⟨16515072,0x3fffffffe00000000,0xe01c0380700e01c038,0x3e3fc7f8e00000000,0xe3e3fc7f8e0e01c038,0,0,0⟩,⟨67645734912,0x1ffc0000000000000000,0x1f03e07c0f81f03e07c0,0xfc0000000000000000,0xffe07c0f81f03e07c0,0,0,0⟩,⟨1074008064,0xffe000007ff,0x1002004008010020040,0xf7e000007bf,0x10020040f7e100207bf,0,0,0⟩,⟨2148016128,0x7ff00000000000,0x2044088110220440881,0x77e00000000000,0x20440f7e10220440881,64,0,64⟩,⟨4296032256,0x3ff80000000000000,0x4088110220440881102,0x37e80000000000000,0x40b7e90220440881102,0,0,0⟩,⟨8592064512,0x1ffc00000000003ff800,0x200400801002004008,0x1fdc00000000003fb800,0x1fdc04008010023fb808,0,0,0⟩,⟨17184129024,0x1ffc00000,0x8410821042084108210,0x17bc00000,0x841082104217bd08210,0,0,0⟩,⟨34368258048,0x0,0x10921242484909212424,0x0,0x10921242484909212424,1,0,1⟩]
abbrev fn_187 (k : ℕ) (s : St) : Bool := !noptF 67662508032 8591872000 59070636032 0x1fffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_187 : List St := (inpw_187.sublists.filter (okRoot 0x1fffffffffffffffffff 2080 2080 8)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_187 : checkNode 67662508032 8591872000 59070636032 0x1fffffffffffffffffff 2080 2080 8 [(33294249984,8),(65514491904,8)] inpw_187 = true := by decide +kernel
lemma ok_187 : (rs_187).all (fn_187 8) = true := by decide +kernel
lemma sub_187 : SubRefute 67662508032 8 :=
  prove_submat chk_187 (ball_cons sub_154 (ball_cons sub_156 (ball_nil))) ok_187
def inpw_188 : List W := [⟨3968,0xfffffffffff,0x10020040080100200400801,0xffdffbff7fe,0x100200400801ffdffbff7fe,0x1040000000000000001000000000040000000000,0,0x1040000000000000001000000000040000000000⟩,⟨253952,0x3fffff00000000000,0xe01c0380700e01c0380700e,0x3f8ff100000000000,0xe01c03bf8ff101c0380700e,0x1041040000000000000001000000000,0,0x1041040000000000000001000000000⟩,⟨16252928,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,0x41040001001040000001000000000000000000000000,0,0x41040001001040000001000000000000000000000000⟩,⟨66571993088,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x41000000000040000000000000040001040000000040000,0,0x41000000000040000000000000040001040000000040000⟩,⟨2148016256,0x1ffc00000000000007ff,0x821042084108210420841082,0x1df4000000000000077d,0x82105df4410821042084177d,0x1040040040000040000040040001001000000040000001,0,0x1040040040000040000040040001001000000040000001⟩,⟨4296032512,0xffe00000000000003ff800,0x1042084108210420841082104,0xdf6000000000000037d800,0x104df6410821042084137d904,0x40001041000001000001000040000040040000001000040,0,0x40001041000001000001000040000040040000001000040⟩,⟨8592065024,0x7ff000000007ff00000000000,0x110220440881102204408811,0x7ee000000007ee00000000000,0x7ee02204408fee02204408811,0,0,0⟩,⟨17184130048,0x3ff800001ffc00000,0x2204408811022044088110220,0x2ef80000177c00000,0x220440882efa2044177d10220,0x40000040000000001040001000000000000,0,0x40000040000000001040001000000000000⟩,⟨34368260096,0xffe00000000,0x4488911222444889112224448,0x76e00000000,0x4488911222444876f12224448,0x41041000001000001000000001040000000000041001000,0,0x41041000001000001000000001040000000000041001000⟩]
abbrev fn_188 (k : ℕ) (s : St) : Bool := !noptF 66588503936 8591609216 57996894720 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rs_188 : List St := (inpw_188.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38e38e38e38a28a28a28a28a2861861820 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e38e38e38e38e38e38a28a28a28a28a2861861820 (sumC l), l⟩)
lemma chk_188 : checkNode 66588503936 8591609216 57996894720 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38e38e38e38a28a28a28a28a2861861820 9 [(64440487680,9),(62292471424,9),(32220243840,8),(16510848,8),(27924211328,8),(30072227584,8),(66588249984,7),(66588499968,7),(49404373888,7),(15445632,7),(15978240,7),(45108341376,7),(47256357632,7),(7989120,7),(32220241920,7),(60144455168,7),(66572251008,6),(64440241920,6),(62292233856,6),(49404185472,6),(32220120960,6),(64424759040,6),(62277267072,6),(12249984,6),(32212379520,6),(64440483840,6),(62292467712,6),(60129775104,6),(27917395584,6),(30064887552,6),(7456512,6),(6923904,6)] inpw_188 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_188 : (rs_188).all (fn_188 9) = true := by decide +kernel
lemma sub_188 : SubRefute 66588503936 9 :=
  prove_submat chk_188 (ball_cons sub_161 (ball_cons sub_160 (ball_cons sub_158 (ball_cons sub_114 (ball_cons sub_102 (ball_cons sub_103 (ball_cons sub_153 (ball_cons sub_157 (ball_cons sub_159 (ball_cons sub_44 (ball_cons sub_45 (ball_cons sub_104 (ball_cons sub_105 (ball_cons sub_42 (ball_cons sub_99 (ball_cons sub_106 (ball_cons sub_152 (ball_cons sub_96 (ball_cons sub_95 (ball_cons sub_94 (ball_cons sub_93 (ball_cons sub_92 (ball_cons sub_91 (ball_cons sub_43 (ball_cons sub_90 (ball_cons sub_101 (ball_cons sub_100 (ball_cons sub_28 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_6 (ball_cons sub_5 (ball_nil))))))))))))))))))))))))))))))))) ok_188
def inpw_189 : List W := [⟨16515072,0x3fffffff,0x1c0701c0701c0701c07,0x3f8fe3f8,0x1c0701c0701ff8fe3f8,0,0,0⟩,⟨1056964608,0x3fffffffffc0000000,0x6018060180601806018,0x3e7f9fe7f9c0000000,0x63e7f9fe7f9c1806018,0,0,0⟩,⟨67645734912,0xffc00000000000000000,0xf83e0f83e0f83e0f83e0,0x7c00000000000000000,0x7fe0f83e0f83e0f83e0,0,0,0⟩,⟨1090781184,0x3ff,0xa0280a0280a0280a028,0x3d7,0xa0280a0280a0280a3d7,0,0,0⟩,⟨2181562368,0xffc00ffc00,0x10040100401004010040,0xefc00efc00,0x1004010040efc40efc40,0,0,0⟩,⟨4363124736,0x3ff003ff00000,0x20080200802008020080,0x37f0037f00000,0x200802037f2037f20080,0,0,0⟩,⟨8726249472,0xffc00ffc000000000000,0x401004010040100401,0xff800ff8000000000000,0xff801ff8010040100401,0,0,0⟩,⟨17452498944,0x0,0x44912449124491244912,0x0,0x44912449124491244912,0,0,0⟩,⟨34904997888,0x3ff000000000000000,0x81204812048120481204,0x1fb000000000000000,0x811fb812048120481204,0,0,0⟩]
abbrev fn_189 (k : ℕ) (s : St) : Bool := !noptF 68719214592 9363521536 59355693056 0xffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_189 : List St := (inpw_189.sublists.filter (okRoot 0xffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_189 : checkNode 68719214592 9363521536 59355693056 0xffffffffffffffffffff 0 0 7 [] inpw_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_189 : (rs_189).all (fn_189 7) = true := by decide +kernel
lemma sub_189 : SubRefute 68719214592 7 :=
  prove_submat chk_189 (ball_nil) ok_189
def inpw_190 : List W := [⟨126976,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,0,0,0⟩,⟨8126464,0xfffffffc0000000,0x300c0300c0300c0300c0300c,0xfcff3fcc0000000,0x300c0300cfcff3fcc0c0300c,0,0,0⟩,⟨520093696,0x3fffffff000000000000000,0xc0300c0300c0300c0300c030,0x3cff3fcf000000000000000,0xc3cff3fcf0c0300c0300c030,0,0,0⟩,⟨33285996544,0xffc0000000000000000000000,0xf03c0f03c0f03c0f03c0f03c0,0xfc0000000000000000000000,0xffc0f03c0f03c0f03c0f03c0,0,0,0⟩,⟨1090785280,0xffc00003ff,0x1405014050140501405014050,0xebc00003af,0x140501405014050ebc50143af,0,0,0⟩,⟨2181570560,0x3ff003ff0000000000,0x2048120481204812048120481,0x37e0037e0000000000,0x204812077e2077e2048120481,1,0,1⟩,⟨4363141120,0xffc00ffc000000000000,0x4090240902409024090240902,0xbf400bf4000000000000,0x40902bf502bf5024090240902,0,0,0⟩,⟨8726282240,0xfffff000000000000000ffc00,0x100401004010040100401004,0xfeffb000000000000000fec00,0xfeffb010040100401004fec04,0,0,0⟩,⟨17452564480,0x3ff00000,0x8a2288a2288a2288a2288a228,0x1d700000,0x8a2288a2288a2288a1d78a228,0,0,0⟩]
abbrev fn_190 (k : ℕ) (s : St) : Bool := !noptF 33814343680 8826753024 24987590656 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_190 : List St := (inpw_190.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_190 : checkNode 33814343680 8826753024 24987590656 0xfffffffffffffffffffffffff 32 32 8 [(31632773120,8)] inpw_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_190 : (rs_190).all (fn_190 8) = true := by decide +kernel
lemma sub_190 : SubRefute 33814343680 8 :=
  prove_submat chk_190 (ball_cons sub_165 (ball_nil)) ok_190
def inpw_191 : List W := [⟨192512,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,0,0,0⟩,⟨12320768,0x3fffffff00000,0x601806018060180601806018,0x3e7f9fe700000,0x601806018063e7f9fe706018,0,0,0⟩,⟨788529152,0x3fffffffffc000000000000,0x802008020080200802008020,0x3dff7fdff7c000000000000,0x83dff7fdff7c200802008020,0,0,0⟩,⟨50465865728,0xffc0000000000000000000000,0xf03c0f03c0f03c0f03c0f03c0,0xfc0000000000000000000000,0xffc0f03c0f03c0f03c0f03c0,0,0,0⟩,⟨1090785280,0x3ff003ff,0x1806018060180601806018060,0x39f0039f,0x1806018060180601839f1839f,0,0,0⟩,⟨2181570560,0xffc00ffc0000000,0x2048120481204812048120481,0xdf800df80000000,0x2048120481df881df88120481,0,0,0⟩,⟨4363141120,0x3ff003ff0000000000,0x4090240902409024090240902,0x2fd002fd0000000000,0x4090240afd40afd4090240902,0,0,0⟩,⟨8726282240,0xffc00ffc000000000000ffc00,0x200802008020080200802008,0xfdc00fdc000000000000fdc00,0xfdc08fdc080200802008fdc08,0,0,0⟩,⟨34905128960,0x3ff00000000000000000000,0x8521485214852148521485214,0x1eb00000000000000000000,0x851eb85214852148521485214,0,0,0⟩]
abbrev fn_191 (k : ℕ) (s : St) : Bool := !noptF 51266908160 9363558400 41903349760 0xfffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_191 : List St := (inpw_191.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_191 : checkNode 51266908160 9363558400 41903349760 0xfffffffffffffffffffffffff 0 0 7 [] inpw_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_191 : (rs_191).all (fn_191 7) = true := by decide +kernel
lemma sub_191 : SubRefute 51266908160 7 :=
  prove_submat chk_191 (ball_nil) ok_191
def inpw_192 : List W := [⟨225280,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0,0,0⟩,⟨14417920,0xfffffffff000000,0x18018018018018018018018,0xfe7fe7fe7000000,0x18018018fe7fe7fe7018018,0,0,0⟩,⟨922746880,0xfffffffff000000000000000,0x60060060060060060060060,0xf9ff9ff9f000000000000000,0xf9ff9ff9f060060060060060,0,0,0⟩,⟨59055800320,0x0,0xf80f80f80f80f80f80f80f80,0x0,0xf80f80f80f80f80f80f80f80,0,0,0⟩,⟨1090785280,0xfff000fff,0xa00a00a00a00a00a00a00a0,0xf5f000f5f,0xa00a00a00a00a0f5f0a0f5f,0,0,0⟩,⟨2181570560,0xfff000fff000000000,0x101101101101101101101101,0xefe000efe000000000,0x101101efe101efe101101101,1,0,1⟩,⟨4363141120,0xfff000fff000000000000,0x202202202202202202202202,0xdfd000dfd000000000000,0x202dfd202dfd202202202202,0,0,0⟩,⟨17452564480,0xfff000,0x448448448448448448448448,0xbb7000,0x448448448448448448bb7448,0,0,0⟩,⟨34905128960,0xfff000000000000000000000,0x814814814814814814814814,0x7eb000000000000000000000,0x7eb814814814814814814814,0,0,0⟩]
abbrev fn_192 (k : ℕ) (s : St) : Bool := !noptF 59993190400 639438848 59353751552 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_192 : List St := (inpw_192.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_192 : checkNode 59993190400 639438848 59353751552 0xffffffffffffffffffffffff 32 32 8 [(57811619840,8)] inpw_192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_192 : (rs_192).all (fn_192 8) = true := by decide +kernel
lemma sub_192 : SubRefute 59993190400 8 :=
  prove_submat chk_192 (ball_cons sub_170 (ball_nil)) ok_192
def inpw_193 : List W := [⟨241664,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x40000000,0,0x40000000⟩,⟨15466496,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0,0,0⟩,⟨989855744,0xffffffff80000000000000,0x600c0180300600c018030060,0xf3fe7fcf80000000000000,0x60f3fe7fcf8600c018030060,0x1000000,0,0x1000000⟩,⟨63350767616,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x1000000001,0,0x1000000001⟩,⟨1090785280,0xffe000007ff,0xa0140280500a0140280500a0,0xebe0000075f,0xa0140280500a0ebe2805075f,0x40000000000,0,0x40000000000⟩,⟨2181570560,0x3fffff00000000000,0x1012024048090120240480901,0x37f6fe00000000000,0x1012024077f6fe20240480901,0,0,0⟩,⟨8726282240,0x7ff001ffc00000000003ff800,0x40080100200400801002004,0x7fb001fec00000000003fd800,0x7fb009fec02004008013fd804,0x1000000040,0,0x1000000040⟩,⟨17452564480,0x1ffc00000,0x2484909212424849092124248,0x16dc00000,0x248490921242484916dd24248,0x40000,0,0x40000⟩,⟨34905128960,0xffe0000000000000000000,0x41282504a0941282504a09412,0x7da0000000000000000000,0x4127db04a0941282504a09412,4096,0,4096⟩]
abbrev fn_193 (k : ℕ) (s : St) : Bool := !noptF 64356331520 9295466496 55060865024 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_193 : List St := (inpw_193.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8a1861861861 9)).map (fun l => ⟨0, Nat.sub 0x8a1861861861 (sumC l), l⟩)
lemma chk_193 : checkNode 64356331520 9295466496 55060865024 0x7ffffffffffffffffffffffff 0x820820820820 0x8a1861861861 9 [(1005563904,8),(55630049280,8),(29451202560,8),(46903767040,8),(63366475776,8),(64356089856,8),(869216256,8),(63265546240,7)] inpw_193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_193 : (rs_193).all (fn_193 9) = true := by decide +kernel
lemma sub_193 : SubRefute 64356331520 9 :=
  prove_submat chk_193 (ball_cons sub_130 (ball_cons sub_169 (ball_cons sub_164 (ball_cons sub_167 (ball_cons sub_155 (ball_cons sub_162 (ball_cons sub_70 (ball_cons sub_171 (ball_nil))))))))) ok_193
def inpw_194 : List W := [⟨249856,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x40000000,0,0x40000000⟩,⟨15990784,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0,0,0⟩,⟨1023410176,0xffffffff80000000000000,0x600c0180300600c018030060,0xf3fe7fcf80000000000000,0x60f3fe7fcf8600c018030060,0x1000000,0,0x1000000⟩,⟨65498251264,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0x1000000001,0,0x1000000001⟩,⟨1090785280,0xffe000007ff,0xa0140280500a0140280500a0,0xebe0000075f,0xa0140280500a0ebe2805075f,0x40000000000,0,0x40000000000⟩,⟨4363141120,0x3fffff00000000000,0x1012024048090120240480901,0x37f6fe00000000000,0x1012024077f6fe20240480901,0,0,0⟩,⟨8726282240,0x7ff001ffc00000000003ff800,0x40080100200400801002004,0x7fb001fec00000000003fd800,0x7fb009fec02004008013fd804,0x1000000040,0,0x1000000040⟩,⟨17452564480,0x1ffc00000,0x2484909212424849092124248,0x16dc00000,0x248490921242484916dd24248,0x40000,0,0x40000⟩,⟨34905128960,0xffe0000000000000000000,0x41282504a0941282504a09412,0x7da0000000000000000000,0x4127db04a0941282504a09412,4096,0,4096⟩]
abbrev fn_194 (k : ℕ) (s : St) : Bool := !noptF 66537902080 9329545216 57208356864 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_194 : List St := (inpw_194.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8a1861861861 9)).map (fun l => ⟨0, Nat.sub 0x8a1861861861 (sumC l), l⟩)
lemma chk_194 : checkNode 66537902080 9329545216 57208356864 0x7ffffffffffffffffffffffff 0x820820820820 0x8a1861861861 9 [(1039650816,8),(57811619840,8),(31632773120,8),(49085337600,8),(65514491904,8),(66537652224,8),(903303168,8),(65447116800,7)] inpw_194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_194 : (rs_194).all (fn_194 9) = true := by decide +kernel
lemma sub_194 : SubRefute 66537902080 9 :=
  prove_submat chk_194 (ball_cons sub_131 (ball_cons sub_170 (ball_cons sub_165 (ball_cons sub_168 (ball_cons sub_156 (ball_cons sub_163 (ball_cons sub_71 (ball_cons sub_172 (ball_nil))))))))) ok_194
def inpw_195 : List W := [⟨253952,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,0,0,0⟩,⟨16252928,0xfffffc00000,0x380700e01c0380700e01c038,0xf8ff1c00000,0x380700e01c038f8ff1c1c038,0,0,0⟩,⟨1040187392,0xfffffffffff00000000000,0x400801002004008010020040,0xf7feffdffbf00000000000,0x40f7feffdffbf08010020040,0,0,0⟩,⟨66571993088,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,0,0,0⟩,⟨2181570560,0x7ff001ffc00000,0x811022044088110220440881,0x77e001df800000,0x8110220440f7e103df840881,0,0,0⟩,⟨4363141120,0x3ff800ffe00000000,0x1022044088110220440881102,0x37e800dfa00000000,0x10220440b7e902dfa40881102,0,0,0⟩,⟨8726282240,0x7ff001ffc00000000000007ff,0x80100200400801002004008,0x7f7001fdc00000000000007f7,0x7f7011fdc04008010020047f7,0,0,0⟩,⟨17452564480,0x3ff800,0x2504a0941282504a094128250,0x2d7800,0x2504a0941282504a0942d7a50,0,0,0⟩,⟨34905128960,0xffe0000000000000000000,0x4248490921242484909212424,0x7b60000000000000000000,0x4247b70921242484909212424,0,0,0⟩]
abbrev fn_195 (k : ℕ) (s : St) : Bool := !noptF 67628687360 9363357696 58265329664 0x7ffffffffffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_195 : List St := (inpw_195.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma chk_195 : checkNode 67628687360 9363357696 58265329664 0x7ffffffffffffffffffffffff 0 0 7 [] inpw_195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_195 : (rs_195).all (fn_195 7) = true := by decide +kernel
lemma sub_195 : SubRefute 67628687360 7 :=
  prove_submat chk_195 (ball_nil) ok_195
def inpw_196 : List W := [⟨3712,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,0,0,0⟩,⟨237568,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,0,0,0⟩,⟨15204352,0xffc000000000000,0xe0380e0380e0380e0380e038,0xf1c000000000000,0xe0380e038f1c380e0380e038,0,0,0⟩,⟨973078528,0x3fffffff000000000000000,0x1004010040100401004010040,0x3bfeffbf000000000000000,0x103bfeffbf100401004010040,1,0,1⟩,⟨62277025792,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0,0,0⟩,⟨2181570688,0x3ffffc0000000003ff,0x2088220882208822088220882,0x37ddf400000000037d,0x2088220b7ddf4822088220b7d,0,0,0⟩,⟨8726282752,0xffc00ffc0000000ffc0000000,0x240902409024090240902409,0xfd800fd80000000fd80000000,0xfd809fd80902409fd80902409,0,0,0⟩,⟨17452565504,0x3ff00000ffc00,0x5415054150541505415054150,0x2af00000abc00,0x5415054150542af54150abd50,0,0,0⟩,⟨34905131008,0x3ff0000000000003ff00000,0x8922489224892248922489224,0x1db0000000000001db00000,0x891db8922489224891db89224,0,0,0⟩]
abbrev fn_196 (k : ℕ) (s : St) : Bool := !noptF 63265549952 9295203456 53970346496 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_196 : List St := (inpw_196.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_196 : checkNode 63265549952 9295203456 53970346496 0xfffffffffffffffffffffffff 32 32 9 [(62292471424,9)] inpw_196 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_196 : (rs_196).all (fn_196 9) = true := by decide +kernel
lemma sub_196 : SubRefute 63265549952 9 :=
  prove_submat chk_196 (ball_cons sub_160 (ball_nil)) ok_196
def inpw_197 : List W := [⟨3840,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,0,0,0⟩,⟨245760,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,0,0,0⟩,⟨15728640,0xffc000000000000,0xe0380e0380e0380e0380e038,0xf1c000000000000,0xe0380e038f1c380e0380e038,0,0,0⟩,⟨1006632960,0x3fffffff000000000000000,0x1004010040100401004010040,0x3bfeffbf000000000000000,0x103bfeffbf100401004010040,1,0,1⟩,⟨64424509440,0xffc0000000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc0000000000000000000000,0x1ff80e0380e0380e0380e0380,0,0,0⟩,⟨4363141376,0x3ffffc0000000003ff,0x2088220882208822088220882,0x37ddf400000000037d,0x2088220b7ddf4822088220b7d,0,0,0⟩,⟨8726282752,0xffc00ffc0000000ffc0000000,0x240902409024090240902409,0xfd800fd80000000fd80000000,0xfd809fd80902409fd80902409,0,0,0⟩,⟨17452565504,0x3ff00000ffc00,0x5415054150541505415054150,0x2af00000abc00,0x5415054150542af54150abd50,0,0,0⟩,⟨34905131008,0x3ff0000000000003ff00000,0x8922489224892248922489224,0x1db0000000000001db00000,0x891db8922489224891db89224,0,0,0⟩]
abbrev fn_197 (k : ℕ) (s : St) : Bool := !noptF 65447120640 9329282304 56117838336 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_197 : List St := (inpw_197.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma chk_197 : checkNode 65447120640 9329282304 56117838336 0xfffffffffffffffffffffffff 32 32 9 [(64440487680,9)] inpw_197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_197 : (rs_197).all (fn_197 9) = true := by decide +kernel
lemma sub_197 : SubRefute 65447120640 9 :=
  prove_submat chk_197 (ball_cons sub_161 (ball_nil)) ok_197
def inpw_198 : List W := [⟨63,0x1ffffffff,0x700e01c0380700e01c0380700e01c03807,0x1fe3fc7f8,0x700e01c0380700e01c0380700ffe3fc7f8,0,0,0⟩,⟨258048,0x3fffffffe00000000,0x380700e01c0380700e01c0380700e01c038,0x3e3fc7f8e00000000,0x380700e01c0380700e3e3fc7f8e0e01c038,0,0,0⟩,⟨16515072,0x7fffffffc0000000000000000,0x1c0380700e01c0380700e01c0380700e01c0,0x63fc7f8fc0000000000000000,0x1c0380700e063fc7f8fce01c0380700e01c0,0,0,0⟩,⟨1056964608,0x7ffffffffff8000000000000000000000000,0x600c0180300600c0180300600c0180300600,0x1ff3fe7fcff8000000000000000000000000,0x1ff3fe7fcffe00c0180300600c0180300600,0,0,0⟩,⟨17043457,0x1ffc00000ffe00000000,0x20140280500a0140280500a0140280500a01,0x17f800000bfc00000000,0x20140280500a014037f900a01bfc80500a01,0,0,0⟩,⟨34086914,0x3ff800ffe00000000000000007ff,0x8010020040080100200400801002004008,0x3fb800fee00000000000000007f7,0x8010023fb808fee02004008010020047f7,1,0,1⟩,⟨68173828,0x1ffc007ff00000000000000003ff800,0x10020040080100200400801002004008010,0x1fbc007ef00000000000000003f7800,0x10021fbc087ef02004008010020043f7810,64,0,64⟩,⟨136347656,0xffe00000000000000007ff001ffc00000,0x40080100200400801002004008010020040,0xf7e00000000000000007bf001efc00000,0x40f7e10020040080100207bf081efc20040,0,0,0⟩,⟨272695312,0x3ff80000000000000,0x48290520a4148290520a4148290520a41482,0x1be80000000000000,0x48290520a41482905209bec8290520a41482,4096,0,4096⟩,⟨545390624,0x7ff000000000000000000000000000000000,0x124248490921242484909212424849092124,0x6db000000000000000000000000000000000,0x6db248490921242484909212424849092124,0,0,0⟩]
abbrev fn_198 (k : ℕ) (s : St) : Bool := !noptF 1073737791 773689358 300048433 0x7fffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_198 : List St := (inpw_198.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 0x20820 0x20820 10)).map (fun l => ⟨0, Nat.sub 0x20820 (sumC l), l⟩)
lemma chk_198 : checkNode 1073737791 773689358 300048433 0x7fffffffffffffffffffffffffffffffffff 0x20820 0x20820 10 [(1039650877,10),(1005563963,10),(801042479,10)] inpw_198 = true := by decide +kernel
lemma ok_198 : (rs_198).all (fn_198 10) = true := by decide +kernel
lemma sub_198 : SubRefute 1073737791 10 :=
  prove_submat chk_198 (ball_cons sub_179 (ball_cons sub_178 (ball_cons sub_177 (ball_nil)))) ok_198
def inpw_199 : List W := [⟨4032,0x1fffffffffff,0x40201008040201008040201008040201,0x1feff7fbfdfe,0x402010080402010080403feff7fbfdfe,0,0,0⟩,⟨258048,0xffffffe00000000000,0x381c0e070381c0e070381c0e070381c0e,0xf8fc7e200000000000,0x381c0e070381c0ef8fc7e20e070381c0e,0,0,0⟩,⟨16515072,0x7ffffff000000000000000000,0x1c0e070381c0e070381c0e070381c0e070,0x63f1f8f000000000000000000,0x1c0e0703863f1f8f381c0e070381c0e070,0,0,0⟩,⟨1056964608,0x7ffffffff8000000000000000000000000,0x6030180c06030180c06030180c06030180,0x1fcfe7f3f8000000000000000000000000,0x1fcfe7f3fe030180c06030180c06030180,0,0,0⟩,⟨17043520,0x1ff00003fe000000001ff,0x2010080402010080402010080402010080,0x17f00002fe0000000017f,0x201008040201017f40202fe8040201017f,0,0,0⟩,⟨34087040,0xff803fe0000000000000003fe00,0x80402010080402010080402010080402,0xfe803fa0000000000000003fa00,0x80402fe80bfa020100804020100bfa02,1,0,1⟩,⟨68174080,0x1ff007fc0000000000000007fc0000,0x100804020100804020100804020100804,0x1fb007ec0000000000000007ec0000,0x1009fb027ec0804020100804027ec0804,64,0,64⟩,⟨136348160,0x3fe00000000000007fc0000000000000,0x442211088442211088442211088442211,0x3dc00000000000007b80000000000000,0x47dc1108844221108fb82211088442211,0,0,0⟩,⟨272696320,0xff8000000ff8000000,0x4824120904824120904824120904824120,0x6f80000006f8000000,0x48241209048241206fc8241206fc824120,0,0,0⟩,⟨545392640,0x7fc00000000000000000001ff000000000,0x1209048241209048241209048241209048,0x6dc00000000000000000001b7000000000,0x6dc90482412090482412091b7241209048,4096,0,4096⟩]
abbrev fn_199 (k : ℕ) (s : St) : Bool := !noptF 1073741760 773692864 300048896 0x7fffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_199 : List St := (inpw_199.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 0x20820 0x20820 10)).map (fun l => ⟨0, Nat.sub 0x20820 (sumC l), l⟩)
lemma chk_199 : checkNode 1073741760 773692864 300048896 0x7fffffffffffffffffffffffffffffffff 0x20820 0x20820 10 [(1039654720,10),(1005567680,10),(528349120,10)] inpw_199 = true := by decide +kernel
lemma ok_199 : (rs_199).all (fn_199 10) = true := by decide +kernel
lemma sub_199 : SubRefute 1073741760 10 :=
  prove_submat chk_199 (ball_cons sub_183 (ball_cons sub_182 (ball_cons sub_181 (ball_nil)))) ok_199
def inpw_200 : List W := [⟨62,0x3fffffff,0x300c0300c0300c0300c0300c0300c0300c03,0x3fcff3fc,0x300c0300c0300c0300c0300c0300ffcff3fc,4096,0,4096⟩,⟨3968,0x3fffffffffc0000000,0x401004010040100401004010040100401004,0x3fbfeffbfec0000000,0x4010040100401004013fbfeffbfec0401004,0x40000000,0,0x40000000⟩,⟨253952,0x3ffffc00000000000000000,0x380e0380e0380e0380e0380e0380e0380e038,0x3c7f1c00000000000000000,0x380e0380e0380e3c7f1c380e0380e0380e038,0x1000000000,0,0x1000000000⟩,⟨16252928,0x3ffffc0000000000000000000000,0x1c0701c0701c0701c0701c0701c0701c0701c0,0x23f8fc0000000000000000000000,0x1c0701c07023f8fdc0701c0701c0701c0701c0,0x40000040000,0,0x40000040000⟩,⟨1040187392,0x3fffffffffc000000000000000000000000000,0x20080200802008020080200802008020080200,0x1ff7fdff7fc000000000000000000000000000,0x1ff7fdff7fe008020080200802008020080200,0x1000000,0,0x1000000⟩,⟨34087042,0xffc00ffc000000000000ffc00003ff,0x802008020080200802008020080200802008,0xfdc00fdc000000000000fdc00003f7,0x802008fdc08fdc080200802008fdc08023f7,0x40000000001,0,0x40000000001⟩,⟨68174084,0x3ff003ff0000000000003ff00000ffc00,0x1004010040100401004010040100401004010,0x3ef003ef0000000000003ef00000fbc00,0x10043ef043ef0401004010043ef04010fbc10,64,0,64⟩,⟨136348168,0xffc000000000000ffc0000000003ff00000,0x4411044110441104411044110441104411044,0xeec000000000000eec0000000003bb00000,0x44eec441104411044eec4411044113bb11044,0,0,0⟩,⟨272696336,0x3ff00000ffc000000000000,0x281a0681a0681a0681a0681a0681a0681a0681,0x17e000005f8000000000000,0x281a0681a0681a057ea06815fa81a0681a0681,0,0,0⟩,⟨545392672,0x3ff000000000000000003ff000000000000000,0x12248922489224892248922489224892248922,0x2dd000000000000000002dd000000000000000,0x2dd48922489224892248add489224892248922,0,0,0⟩]
abbrev fn_200 (k : ℕ) (s : St) : Bool := !noptF 1056698302 773426574 283271728 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_200 : List St := (inpw_200.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x861861860820 10)).map (fun l => ⟨0, Nat.sub 0x861861860820 (sumC l), l⟩)
lemma chk_200 : checkNode 1056698302 773426574 283271728 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x861861860820 10 [(1022611260,10),(988524218,10),(1056698240,10),(1040445374,9),(16510910,9),(1056694334,9),(1056444350,9),(1006882620,9)] inpw_200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_200 : (rs_200).all (fn_200 10) = true := by decide +kernel
lemma sub_200 : SubRefute 1056698302 10 :=
  prove_submat chk_200 (ball_cons sub_186 (ball_cons sub_185 (ball_cons sub_184 (ball_cons sub_174 (ball_cons sub_173 (ball_cons sub_180 (ball_cons sub_175 (ball_cons sub_121 (ball_nil))))))))) ok_200
def inpw_201 : List W := [⟨258048,0x7fffffffff,0x1c00e007003801c00e007003801c00e007,0x7fe3ff1ff8,0x1c00e007003801c00e007003ffe3ff1ff8,0x40000000000000000000001000000000000,0,0x40000000000000000000001000000000000⟩,⟨16515072,0x3fffffffff8000000000,0xe007003801c00e007003801c00e0070038,0x3f8ffc7fe38000000000,0xe007003801c00e3f8ffc7fe380e0070038,0,0,0⟩,⟨1056964608,0x3ffffffffffffc0000000000000000000,0x3001800c006003001800c006003001800c0,0x3e7ff3ff9ffcfc0000000000000000000,0x303e7ff3ff9ffcfc1800c006003001800c0,0x1000040000000000000000000000001000,0,0x1000040000000000000000000000001000⟩,⟨67645734912,0x7ffc00000000000000000000000000000000,0x7c03e01f00f807c03e01f00f807c03e01f00,0x3fc00000000000000000000000000000000,0x3ffe01f00f807c03e01f00f807c03e01f00,0x1001000000001001040000000040000,0,0x1001000000001001040000000040000⟩,⟨1090785280,0xfff8000001fff,0x5002801400a005002801400a00500280140,0xf5f8000001ebf,0x5002801400a00500280140f5f8500281ebf,0x41000000000000000000001000000000,0,0x41000000000000000000001000000000⟩,⟨2181570560,0x7ffc001fff0000000000000,0x80440220110088044022011008804402201,0x77f8001dfe0000000000000,0x804402201100f7f8403dfe1008804402201,0x1001040000040000000000001,0,0x1001040000040000000000001⟩,⟨4363141120,0xfff8003ffe0000000000000000,0x100880440220110088044022011008804402,0xdfe80037fa0000000000000000,0x1008804402dfe900b7fa4022011008804402,0x41000000040040000041000000000000040,0,0x41000000040040000041000000000000040⟩,⟨8726282240,0x7ffc001fff00000000000000000003ffe000,0x2001000800400200100080040020010008,0x7fdc001ff700000000000000000003fee000,0x7fdc011ff700400200100080040023fee008,0x41040000000040000000,0,0x41040000000040000000⟩,⟨17452564480,0x7ffc000000,0x224112089044822411208904482241120890,0x5dbc000000,0x224112089044822411208904485dbd120890,0x41000000000040000000000,0,0x41000000000040000000000⟩,⟨34905128960,0x3ffe00000000000000000000000000000,0x409204902481240920490248124092049024,0x1fb600000000000000000000000000000,0x4091fb702481240920490248124092049024,0x40041041000000000000000001000000,0,0x40041041000000000000000001000000⟩]
abbrev fn_201 (k : ℕ) (s : St) : Bool := !noptF 68719472640 9363623936 59355848704 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rs_201 : List St := (inpw_201.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8a28a28a28a28a28a28a28a28a2861861820 10)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a28a28a28a28a28a2861861820 (sumC l), l⟩)
lemma chk_201 : checkNode 68719472640 9363623936 59355848704 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8a28a28a28a28a28a28a28a28a2861861820 10 [(66537902080,10),(64356331520,10),(67662508032,9),(1073737728,9),(33814343680,9),(59993190400,9),(67628687360,8),(51266908160,8),(68719214592,8),(1039650816,8),(1005563904,8),(55630049280,8),(937390080,8),(57811619840,8),(49085337600,8),(46903767040,8),(31632773120,8),(29451202560,8),(528347136,8),(33294249984,8),(1056694272,8),(32723558400,8),(63366475776,8),(64356089856,8)] inpw_201 = true := by decide +kernel
abbrev ex_201_0 : List St := (rs_201).flatMap (kidsL 68719472640 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 9)
abbrev ex_201_1 : List St := ex_201_0.drop 12
abbrev ex_201_2 : List St := ex_201_1.drop 21
abbrev ex_201_3 : List St := ex_201_2.drop 23
abbrev ex_201_4 : List St := ex_201_3.drop 20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201_c0 : (ex_201_0.take 12).all (fn_201 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201_c1 : (ex_201_1.take 21).all (fn_201 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201_c2 : (ex_201_2.take 23).all (fn_201 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201_c3 : (ex_201_3.take 20).all (fn_201 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_201_c4 : (ex_201_4).all (fn_201 9) = true := by decide +kernel
lemma ok_201_t3 : (ex_201_3).all (fn_201 9) = true := by
  rw [← List.take_append_drop 20 ex_201_3, List.all_append, ok_201_c3, ok_201_c4]; rfl
lemma ok_201_t2 : (ex_201_2).all (fn_201 9) = true := by
  rw [← List.take_append_drop 23 ex_201_2, List.all_append, ok_201_c2, ok_201_t3]; rfl
lemma ok_201_t1 : (ex_201_1).all (fn_201 9) = true := by
  rw [← List.take_append_drop 21 ex_201_1, List.all_append, ok_201_c1, ok_201_t2]; rfl
lemma ok_201_t0 : (ex_201_0).all (fn_201 9) = true := by
  rw [← List.take_append_drop 12 ex_201_0, List.all_append, ok_201_c0, ok_201_t1]; rfl
lemma ok_201_h1 : (rs_201).all (fun s => !isGoalW 9363623936 s.ws) = true := by decide +kernel
lemma ok_201 : (rs_201).all (fn_201 10) = true :=
  expand_refute 68719472640 9363623936 59355848704 0x7fffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820 7 rs_201 ok_201_h1 ok_201_t0
lemma sub_201 : SubRefute 68719472640 10 :=
  prove_submat chk_201 (ball_cons sub_194 (ball_cons sub_193 (ball_cons sub_187 (ball_cons sub_176 (ball_cons sub_190 (ball_cons sub_192 (ball_cons sub_195 (ball_cons sub_191 (ball_cons sub_189 (ball_cons sub_131 (ball_cons sub_130 (ball_cons sub_169 (ball_cons sub_129 (ball_cons sub_170 (ball_cons sub_168 (ball_cons sub_167 (ball_cons sub_165 (ball_cons sub_164 (ball_cons sub_127 (ball_cons sub_154 (ball_cons sub_132 (ball_cons sub_166 (ball_cons sub_155 (ball_cons sub_162 (ball_nil))))))))))))))))))))))))) ok_201
def inpw_202 : List W := [⟨59,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,1,0,1⟩,⟨241664,0x3ffffffffff0000000,0x1800600180060018006001800600180060018,0x3fe7ff9ffe70000000,0x18006001800600180063fe7ff9ffe70060018,0,0,0⟩,⟨15466496,0x3ffffffc00000000000000000,0xe003800e003800e003800e003800e003800e0,0x3f1ffc7c00000000000000000,0xe003800e00383f1ffc7c0e003800e003800e0,0,0,0⟩,⟨989855744,0xffffffffffc000000000000000000000000,0x3000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0x300f3ffcfff3fc3000c003000c003000c00300,0,0,0⟩,⟨63350767616,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,64,0,64⟩,⟨1090785281,0xfffc0000003fff0000000,0x50114045011404501140450114045011404501,0xebf80000003afe0000000,0x50114045011404501ebf85011407afe1404501,0,0,0⟩,⟨2181570562,0xfffffff000000000000000003fff,0x80820208082020808202080820208082020808,0xdfdf7f70000000000000000037f7,0x8082020808dfdf7f72020808202080820237f7,0,0,0⟩,⟨8726282248,0x3fff0003fff00000000000000fffc000fffc000,0x2000800200080020008002000800200080020,0x3fdf0003fdf00000000000000ff7c000ff7c000,0x3fdf0083fdf00800200080020ff7c020ff7c020,0,0,0⟩,⟨17452564496,0x3fff00000000000000,0x124249092424909242490924249092424909242,0x2dbd00000000000000,0x124249092424909242490adbd49092424909242,0,0,0⟩,⟨34905128992,0xfffc0000000000000000000000000000000,0x209482520948252094825209482520948252094,0x7dac0000000000000000000000000000000,0x20947dae0948252094825209482520948252094,0,0,0⟩]
abbrev fn_202 (k : ℕ) (s : St) : Bool := !noptF 64356331579 9295466506 55060865073 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_202 : List St := (inpw_202.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_202 : checkNode 64356331579 9295466506 55060865073 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10 [(64356331520,10),(1005563963,10)] inpw_202 = true := by decide +kernel
lemma ok_202 : (rs_202).all (fn_202 10) = true := by decide +kernel
lemma sub_202 : SubRefute 64356331579 10 :=
  prove_submat chk_202 (ball_cons sub_193 (ball_cons sub_178 (ball_nil))) ok_202
def inpw_203 : List W := [⟨61,0xfffffff,0x7001c007001c007001c007001c007001c007,0xffe3ff8,0x7001c007001c007001c007001c007ffe3ff8,1,0,1⟩,⟨249856,0x3ffffffffff0000000,0x1800600180060018006001800600180060018,0x3fe7ff9ffe70000000,0x18006001800600180063fe7ff9ffe70060018,0,0,0⟩,⟨15990784,0x3ffffffc00000000000000000,0xe003800e003800e003800e003800e003800e0,0x3f1ffc7c00000000000000000,0xe003800e00383f1ffc7c0e003800e003800e0,0,0,0⟩,⟨1023410176,0xffffffffffc000000000000000000000000,0x3000c003000c003000c003000c003000c00300,0xf3ffcfff3fc000000000000000000000000,0x300f3ffcfff3fc3000c003000c003000c00300,0,0,0⟩,⟨65498251264,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,64,0,64⟩,⟨1090785281,0xfffc0000003fff0000000,0x50114045011404501140450114045011404501,0xebf80000003afe0000000,0x50114045011404501ebf85011407afe1404501,0,0,0⟩,⟨4363141124,0xfffffff000000000000000003fff,0x80820208082020808202080820208082020808,0xdfdf7f70000000000000000037f7,0x8082020808dfdf7f72020808202080820237f7,0,0,0⟩,⟨8726282248,0x3fff0003fff00000000000000fffc000fffc000,0x2000800200080020008002000800200080020,0x3fdf0003fdf00000000000000ff7c000ff7c000,0x3fdf0083fdf00800200080020ff7c020ff7c020,0,0,0⟩,⟨17452564496,0x3fff00000000000000,0x124249092424909242490924249092424909242,0x2dbd00000000000000,0x124249092424909242490adbd49092424909242,0,0,0⟩,⟨34905128992,0xfffc0000000000000000000000000000000,0x209482520948252094825209482520948252094,0x7dac0000000000000000000000000000000,0x20947dae0948252094825209482520948252094,0,0,0⟩]
abbrev fn_203 (k : ℕ) (s : St) : Bool := !noptF 66537902141 9329545228 57208356913 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_203 : List St := (inpw_203.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_203 : checkNode 66537902141 9329545228 57208356913 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10 [(66537902080,10),(1039650877,10)] inpw_203 = true := by decide +kernel
lemma ok_203 : (rs_203).all (fn_203 10) = true := by decide +kernel
lemma sub_203 : SubRefute 66537902141 10 :=
  prove_submat chk_203 (ball_cons sub_194 (ball_cons sub_179 (ball_nil))) ok_203
def inpw_204 : List W := [⟨3968,0xffffffffffff,0x1001001001001001001001001001001001001,0xffeffeffeffe,0x1001001001001001001001001ffeffeffeffe,0,0,0⟩,⟨253952,0xffffff000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00e,0xff1ff1000000000000,0xe00e00e00e00e00e00eff1ff100e00e00e00e,0,0,0⟩,⟨16252928,0xffffff000000000000000000,0x70070070070070070070070070070070070070,0xf8ff8f000000000000000000,0x70070070070070f8ff8f070070070070070070,0,0,0⟩,⟨1040187392,0xffffffffffff000000000000000000000000,0x80080080080080080080080080080080080080,0xf7ff7ff7ff7f000000000000000000000000,0x80f7ff7ff7ff7f080080080080080080080080,4096,0,4096⟩,⟨66571993088,0xfff000000000000000000000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f00,0xff000000000000000000000000000000000000,0xfff00f00f00f00f00f00f00f00f00f00f00f00,0x40000,0,0x40000⟩,⟨2181570688,0xfff000fff000000000000000fff,0x102102102102102102102102102102102102102,0xefd000efd000000000000000efd,0x102102102102efd102efd102102102102102efd,1,0,1⟩,⟨4363141376,0xfff000fff000000000000000fff000,0x204204204204204204204204204204204204204,0xdfb000dfb000000000000000dfb000,0x204204204dfb204dfb204204204204204dfb204,64,0,64⟩,⟨8726282752,0xfff000fff000000000000000fff000000000000,0x11011011011011011011011011011011011011,0xfee000fee000000000000000fee000000000000,0xfee011fee011011011011011fee011011011011,0,0,0⟩,⟨17452565504,0xfff000000fff000000,0x4a04a04a04a04a04a04a04a04a04a04a04a04a0,0xb5f000000b5f000000,0x4a04a04a04a04a04a04a0b5f4a04a0b5f4a04a0,0,0,0⟩,⟨34905131008,0xfff000000000000000000000fff000000000,0x848848848848848848848848848848848848848,0x7b70000000000000000000007b7000000000,0x8487b78488488488488488488487b7848848848,0,0,0⟩]
abbrev fn_204 (k : ℕ) (s : St) : Bool := !noptF 67628691328 9363361152 58265330176 0xfffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_204 : List St := (inpw_204.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 10)).map (fun l => ⟨0, Nat.sub 0x820820 (sumC l), l⟩)
lemma chk_204 : checkNode 67628691328 9363361152 58265330176 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 10 [(65447120640,10),(63265549952,10),(66588503936,10),(1056698240,10)] inpw_204 = true := by decide +kernel
lemma ok_204 : (rs_204).all (fn_204 10) = true := by decide +kernel
lemma sub_204 : SubRefute 67628691328 10 :=
  prove_submat chk_204 (ball_cons sub_197 (ball_cons sub_196 (ball_cons sub_188 (ball_cons sub_184 (ball_nil))))) ok_204
def inpw_205 : List W := [⟨58,0xffffff,0x3003003003003003003003003003003003,0xffcffc,0x3003003003003003003003003003ffcffc,1,0,1⟩,⟨3712,0xfffffffff000000,0x4004004004004004004004004004004004,0xffbffbffb000000,0x4004004004004004004ffbffbffb004004,0,0,0⟩,⟨237568,0xffffff000000000000000,0x18018018018018018018018018018018018,0xfe7fe7000000000000000,0x18018018018018fe7fe7018018018018018,0,0,0⟩,⟨15204352,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e0,0xf1f000000000000000000000,0xe00e00e00e0f1f0e00e00e00e00e00e00e0,0,0,0⟩,⟨973078528,0xfffffffff000000000000000000000000,0x100100100100100100100100100100100100,0xeffeffeff000000000000000000000000,0x100effeffeff100100100100100100100100,0,0,0⟩,⟨62277025792,0xfff000000000000000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00,0x1ff000000000000000000000000000000000,0x1ffe00e00e00e00e00e00e00e00e00e00e00,64,0,64⟩,⟨2181570690,0xffffff000000000000fff000fff,0x208208208208208208208208208208208208,0xdf7df7000000000000df7000df7,0x208208208df7df7208208208208df7208df7,0,0,0⟩,⟨8726282760,0xfff000fff000000000fff000000000fff000,0x24024024024024024024024024024024024,0xfdb000fdb000000000fdb000000000fdb000,0xfdb024fdb024024024fdb024024024fdb024,0,0,0⟩,⟨17452565520,0xfff000000fff000000000,0x541541541541541541541541541541541541,0xabe000000abe000000000,0x541541541541541abe541541abe541541541,0,0,0⟩,⟨34905131040,0xfff000000000000000fff000000000000,0x892892892892892892892892892892892892,0x76d00000000000000076d000000000000,0x89276d89289289289289276d892892892892,0,0,0⟩]
abbrev fn_205 (k : ℕ) (s : St) : Bool := !noptF 63265550010 9295203466 53970346544 0xffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_205 : List St := (inpw_205.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_205 : checkNode 63265550010 9295203466 53970346544 0xffffffffffffffffffffffffffffffffffff 2080 2080 10 [(63265549952,10),(988524218,10)] inpw_205 = true := by decide +kernel
lemma ok_205 : (rs_205).all (fn_205 10) = true := by decide +kernel
lemma sub_205 : SubRefute 63265550010 10 :=
  prove_submat chk_205 (ball_cons sub_196 (ball_cons sub_185 (ball_nil))) ok_205
def inpw_206 : List W := [⟨60,0xffffff,0x3003003003003003003003003003003003,0xffcffc,0x3003003003003003003003003003ffcffc,1,0,1⟩,⟨3840,0xfffffffff000000,0x4004004004004004004004004004004004,0xffbffbffb000000,0x4004004004004004004ffbffbffb004004,0,0,0⟩,⟨245760,0xffffff000000000000000,0x18018018018018018018018018018018018,0xfe7fe7000000000000000,0x18018018018018fe7fe7018018018018018,0,0,0⟩,⟨15728640,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e0,0xf1f000000000000000000000,0xe00e00e00e0f1f0e00e00e00e00e00e00e0,0,0,0⟩,⟨1006632960,0xfffffffff000000000000000000000000,0x100100100100100100100100100100100100,0xeffeffeff000000000000000000000000,0x100effeffeff100100100100100100100100,0,0,0⟩,⟨64424509440,0xfff000000000000000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00,0x1ff000000000000000000000000000000000,0x1ffe00e00e00e00e00e00e00e00e00e00e00,64,0,64⟩,⟨4363141380,0xffffff000000000000fff000fff,0x208208208208208208208208208208208208,0xdf7df7000000000000df7000df7,0x208208208df7df7208208208208df7208df7,0,0,0⟩,⟨8726282760,0xfff000fff000000000fff000000000fff000,0x24024024024024024024024024024024024,0xfdb000fdb000000000fdb000000000fdb000,0xfdb024fdb024024024fdb024024024fdb024,0,0,0⟩,⟨17452565520,0xfff000000fff000000000,0x541541541541541541541541541541541541,0xabe000000abe000000000,0x541541541541541abe541541abe541541541,0,0,0⟩,⟨34905131040,0xfff000000000000000fff000000000000,0x892892892892892892892892892892892892,0x76d00000000000000076d000000000000,0x89276d89289289289289276d892892892892,0,0,0⟩]
abbrev fn_206 (k : ℕ) (s : St) : Bool := !noptF 65447120700 9329282316 56117838384 0xffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_206 : List St := (inpw_206.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_206 : checkNode 65447120700 9329282316 56117838384 0xffffffffffffffffffffffffffffffffffff 2080 2080 10 [(65447120640,10),(1022611260,10)] inpw_206 = true := by decide +kernel
lemma ok_206 : (rs_206).all (fn_206 10) = true := by decide +kernel
lemma sub_206 : SubRefute 65447120700 10 :=
  prove_submat chk_206 (ball_cons sub_197 (ball_cons sub_186 (ball_nil))) ok_206
def inpw_207 : List W := [⟨63,0xfffffffff,0x7007007007007007007007007007007007007007007007007007,0xff8ff8ff8,0x7007007007007007007007007007007007007007007ff8ff8ff8,1,0,1⟩,⟨4032,0xfffffffffffffff000000000,0x8008008008008008008008008008008008008008008008008008,0xff7ff7ff7ff7ff7000000000,0x8008008008008008008008008008ff7ff7ff7ff7ff7008008008,64,0,64⟩,⟨258048,0xfffffffff000000000000000000000000,0x70070070070070070070070070070070070070070070070070070,0xf8ff8ff8f000000000000000000000000,0x70070070070070070070f8ff8ff8f070070070070070070070070,0,0,0⟩,⟨16515072,0xfffffffff000000000000000000000000000000000,0x380380380380380380380380380380380380380380380380380380,0xc7fc7fc7f000000000000000000000000000000000,0x380380380380c7fc7fc7f380380380380380380380380380380380,0,0,0⟩,⟨1056964608,0xffffffffffff000000000000000000000000000000000000000000,0xc00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00,0x3ff3ff3ff3ff000000000000000000000000000000000000000000,0x3ff3ff3ff3ffc00c00c00c00c00c00c00c00c00c00c00c00c00c00,0,0,0⟩,⟨17043521,0xfff000000fff000000000000fff000000000,0x401401401401401401401401401401401401401401401401401401,0xbfe000000bfe000000000000bfe000000000,0x401401401401401401bfe401401bfe401401401401bfe401401401,0,0,0⟩,⟨34087042,0xfff000fff000000000000000000000fff000000000fff,0x10010010010010010010010010010010010010010010010010010,0xfef000fef000000000000000000000fef000000000fef,0x10010010fef010fef010010010010010010010fef010010010fef,0,0,0⟩,⟨68174084,0xfff000fff000000000000000000000fff000000000fff000,0x20020020020020020020020020020020020020020020020020020,0xfdf000fdf000000000000000000000fdf000000000fdf000,0x20020fdf020fdf020020020020020020020fdf020020020fdf020,0,0,0⟩,⟨136348168,0xfff000000000000000000fff000000000000000000fff000000,0x88088088088088088088088088088088088088088088088088088,0xf77000000000000000000f77000000000000000000f77000000,0x88f77088088088088088088f77088088088088088088f77088088,0,0,0⟩,⟨272696336,0xfff000000000fff000000000000000000,0x902902902902902902902902902902902902902902902902902902,0x6fd0000000006fd000000000000000000,0x9029029029029029029026fd9029029026fd902902902902902902,0,0,0⟩,⟨545392672,0xfff000000000000000000000000000fff000000000000000000000,0x244244244244244244244244244244244244244244244244244244,0xdbb000000000000000000000000000dbb000000000000000000000,0xdbb244244244244244244244244244dbb244244244244244244244,0,0,0⟩]
abbrev fn_207 (k : ℕ) (s : St) : Bool := !noptF 1073741823 773692878 300048945 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_207 : List St := (inpw_207.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma chk_207 : checkNode 1073741823 773692878 300048945 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 2080 2080 11 [(1073741760,11),(1073737791,11)] inpw_207 = true := by decide +kernel
lemma ok_207 : (rs_207).all (fn_207 11) = true := by decide +kernel
lemma sub_207 : SubRefute 1073741823 11 :=
  prove_submat chk_207 (ball_cons sub_199 (ball_cons sub_198 (ball_nil))) ok_207
def inpw_208 : List W := [⟨63,0xffffffffffff,0x70007000700070007000700070007000700070007000700070007,0xfff8fff8fff8,0x70007000700070007000700070007000700070007fff8fff8fff8,0x40000,0,0x40000⟩,⟨258048,0xffffffffffff000000000000,0x380038003800380038003800380038003800380038003800380038,0xffc7ffc7ffc7000000000000,0x380038003800380038003800380038ffc7ffc7ffc7003800380038,0,0,0⟩,⟨16515072,0xffffffffffff000000000000000000000000,0x1c001c001c001c001c001c001c001c001c001c001c001c001c001c0,0xfe3ffe3ffe3f000000000000000000000000,0x1c001c001c001c001c0fe3ffe3ffe3f01c001c001c001c001c001c0,0,0,0⟩,⟨1056964608,0xffffffffffffffff000000000000000000000000000000000000,0x6000600060006000600060006000600060006000600060006000600,0xf9fff9fff9fff9ff000000000000000000000000000000000000,0x600f9fff9fff9fff9ff060006000600060006000600060006000600,0,0,0⟩,⟨67645734912,0xffff0000000000000000000000000000000000000000000000000000,0xf800f800f800f800f800f800f800f800f800f800f800f800f800f800,0x7ff0000000000000000000000000000000000000000000000000000,0x7fff800f800f800f800f800f800f800f800f800f800f800f800f800,4096,0,4096⟩,⟨1090785281,0xffff00000000ffff000000000000,0xa010a010a010a010a010a010a010a010a010a010a010a010a010a01,0xf5fe00000000f5fe000000000000,0xa010a010a010a010a010a010a01f5fe0a010a01f5fe0a010a010a01,0,0,0⟩,⟨2181570562,0xffff0000ffff000000000000000000000000ffff,0x10081008100810081008100810081008100810081008100810081008,0xeff70000eff7000000000000000000000000eff7,0x1008100810081008eff71008eff7100810081008100810081008eff7,1,0,1⟩,⟨4363141124,0xffff0000ffff000000000000000000000000ffff0000,0x20102010201020102010201020102010201020102010201020102010,0xdfef0000dfef000000000000000000000000dfef0000,0x201020102010dfef2010dfef201020102010201020102010dfef2010,64,0,64⟩,⟨8726282248,0xffff0000ffff000000000000000000000000ffff0000ffff00000000,0x400040004000400040004000400040004000400040004000400040,0xffbf0000ffbf000000000000000000000000ffbf0000ffbf00000000,0xffbf0040ffbf004000400040004000400040ffbf0040ffbf00400040,0,0,0⟩,⟨17452564496,0xffff00000000000000000000,0x44824482448244824482448244824482448244824482448244824482,0xbb7d00000000000000000000,0x44824482448244824482448244824482bb7d44824482448244824482,0,0,0⟩,⟨34905128992,0xffff000000000000000000000000000000000000000000000000,0x81248124812481248124812481248124812481248124812481248124,0x7edb000000000000000000000000000000000000000000000000,0x81247edb812481248124812481248124812481248124812481248124,0,0,0⟩]
abbrev fn_208 (k : ℕ) (s : St) : Bool := !noptF 68719472703 9363623950 59355848753 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_208 : List St := (inpw_208.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 11)).map (fun l => ⟨0, Nat.sub 0x820820 (sumC l), l⟩)
lemma chk_208 : checkNode 68719472703 9363623950 59355848753 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 11 [(66537902141,11),(64356331579,11),(1073737791,11),(68719472640,11)] inpw_208 = true := by decide +kernel
lemma ok_208 : (rs_208).all (fn_208 11) = true := by decide +kernel
lemma sub_208 : SubRefute 68719472703 11 :=
  prove_submat chk_208 (ball_cons sub_203 (ball_cons sub_202 (ball_cons sub_198 (ball_cons sub_201 (ball_nil))))) ok_208
def inpw_209 : List W := [⟨62,0x3ffffffffff,0xc003000c003000c003000c003000c003000c003000c003000c003,0x3ffcfff3ffc,0xc003000c003000c003000c003000c003000c003000fffcfff3ffc,64,0,64⟩,⟨3968,0x3fffffffffffffc0000000000,0x100040010004001000400100040010004001000400100040010004,0x3ffbffefffbffec0000000000,0x100040010004001000400100040013ffbffefffbffec0040010004,0,0,0⟩,⟨253952,0x3ffffffc000000000000000000000000,0xe003800e003800e003800e003800e003800e003800e003800e0038,0x3fc7ff1c000000000000000000000000,0xe003800e003800e003800e3fc7ff1c03800e003800e003800e0038,0,0,0⟩,⟨16252928,0x3ffffffc0000000000000000000000000000000,0x7001c007001c007001c007001c007001c007001c007001c007001c0,0x3e3ff8fc0000000000000000000000000000000,0x7001c007001c00703e3ff8fc1c007001c007001c007001c007001c0,0,0,0⟩,⟨1040187392,0x3fffffffffffffc00000000000000000000000000000000000000,0x8002000800200080020008002000800200080020008002000800200,0x3dfff7ffdfff7fc00000000000000000000000000000000000000,0x803dfff7ffdfff7fc20008002000800200080020008002000800200,0,0,0⟩,⟨66571993088,0xfffc0000000000000000000000000000000000000000000000000000,0xf003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00,0xffc0000000000000000000000000000000000000000000000000000,0xfffc00f003c00f003c00f003c00f003c00f003c00f003c00f003c00,0x40000,0,0x40000⟩,⟨2181570690,0xfffc000fffc00000000000000000fffc0000003fff,0x10204081020408102040810204081020408102040810204081020408,0xefdc000efdc00000000000000000efdc0000003bf7,0x10204081020408efdc408efdc40810204081020408efdc4081023bf7,1,0,1⟩,⟨4363141380,0x3fff0003fff000000000000000003fff0000000fffc000,0x20408102040810204081020408102040810204081020408102040810,0x37ef00037ef0000000000000000037ef0000000dfbc000,0x204081020437ef20437ef2040810204081020437ef2040810dfbc810,4096,0,4096⟩,⟨8726282760,0xfffc000fffc00000000000000000fffc00000000000003fff0000000,0x1100440110044011004401100440110044011004401100440110044,0xfeec000feec00000000000000000feec00000000000003fbb0000000,0xfeec044feec04401100440110044feec04401100440113fbb0110044,0,0,0⟩,⟨17452565520,0x3fff0000000fffc00000000000000000,0x4a052814a052814a052814a052814a052814a052814a052814a05281,0x2d7e0000000b5f800000000000000000,0x4a052814a052814a052814a06d7e4a05281b5f92814a052814a05281,0,0,0⟩,⟨34905131040,0x3fff0000000000000000000000003fff000000000000000000000,0x848a122848a122848a122848a122848a122848a122848a122848a122,0x1edd0000000000000000000000001edd000000000000000000000,0x8489edd848a122848a122848a1228489edd848a122848a122848a122,0,0,0⟩]
abbrev fn_209 (k : ℕ) (s : St) : Bool := !noptF 67628691390 9363361166 58265330224 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_209 : List St := (inpw_209.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 11)).map (fun l => ⟨0, Nat.sub 0x820820 (sumC l), l⟩)
lemma chk_209 : checkNode 67628691390 9363361166 58265330224 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x820820 11 [(65447120700,11),(67628691328,11),(63265550010,11),(1056698302,11)] inpw_209 = true := by decide +kernel
lemma ok_209 : (rs_209).all (fn_209 11) = true := by decide +kernel
lemma sub_209 : SubRefute 67628691390 11 :=
  prove_submat chk_209 (ball_cons sub_206 (ball_cons sub_204 (ball_cons sub_205 (ball_cons sub_200 (ball_nil))))) ok_209
def inpw_210 : List W := [⟨63,0x7ffffffffffff,0x1c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e0007,0x7ffe3fff1fff8,0x1c000e000700038001c000e000700038001c000e000700038001c000e00070003fffe3fff1fff8,0,0,0⟩,⟨4032,0xfffffffffffffffffffff8000000000000,0x200010000800040002000100008000400020001000080004000200010000800040002000100008,0xfffbfffdfffeffff7fffb8000000000000,0x20001000080004000200010000800040002000100008fffbfffdfffeffff7fffb8002000100008,4096,0,4096⟩,⟨258048,0x7ffffffffffff0000000000000000000000000000000000,0x1c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e00070,0x7fe3fff1fff8f0000000000000000000000000000000000,0x1c000e000700038001c000e0007000387fe3fff1fff8f0038001c000e000700038001c000e00070,0,0,0⟩,⟨16515072,0x3ffffffffffff80000000000000000000000000000000000000000000000,0xe000700038001c000e000700038001c000e000700038001c000e000700038001c000e0007000380,0x3f8fffc7ffe3f80000000000000000000000000000000000000000000000,0xe000700038001c000e03f8fffc7ffe3f80e000700038001c000e000700038001c000e0007000380,0,0,0⟩,⟨1056964608,0x3ffffffffffffffffc00000000000000000000000000000000000000000000000000000000000,0x300018000c0006000300018000c0006000300018000c0006000300018000c0006000300018000c00,0x3e7fff3fff9fffcffc00000000000000000000000000000000000000000000000000000000000,0x3003e7fff3fff9fffcffc18000c0006000300018000c0006000300018000c0006000300018000c00,0,0,0⟩,⟨67645734912,0x7fffc0000000000000000000000000000000000000000000000000000000000000000000000000000,0x7c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000,0x3ffc0000000000000000000000000000000000000000000000000000000000000000000000000000,0x3fffe001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000,64,0,64⟩,⟨1090785345,0xffff800000001ffff00000000000000000ffff8000000000000,0x5004280214010a0085004280214010a0085004280214010a0085004280214010a008500428021401,0xf5ff000000001ebfe00000000000000000f5ff0000000000000,0x5004280214010a008500428021401f5ff050042803ebfe0a008500428021401f5ff0500428021401,1,0,1⟩,⟨2181570690,0x7fffc0001ffff000000000000000000000000000001ffff0000000000001ffff,0x80404020201010080804040202010100808040402020101008080404020201010080804040202010,0x77fbc0001dfef000000000000000000000000000001dfef0000000000001dfef,0x804040202010100877fbc4021dfef100808040402020101008080404021dfef1008080404021dfef,0,0,0⟩,⟨4363141380,0xffff80003fffe000000000000000000000000000003fffe0000000000003fffe0000,0x100808040402020101008080404020201010080804040202010100808040402020101008080404020,0xdfef800037fbe0000000000000000000000000000037fbe00000000000037fbe0000,0x1008080404020dfef900837fbe4020201010080804040202010100837fbe40202010100837fbe4020,0,0,0⟩,⟨8726282760,0x7fffc0001ffff00000000000000000000000003fffe00000000000000000000000007fffc00000000,0x2200110008800440022001100088004400220011000880044002200110008800440022001100088,0x7fddc0001ff7700000000000000000000000003feee00000000000000000000000007fddc00000000,0x7fddc0111ff7700440022001100088004400223feee00880044002200110008800447fddc01100088,0,0,0⟩,⟨17452565520,0x7fffc0000000000007fffc0000000000000000000000000,0x224091204890244812240912048902448122409120489024481224091204890244812240912048902,0x5dbf40000000000005dbf40000000000000000000000000,0x22409120489024481224091204890244815dbf51204890244815dbf51204890244812240912048902,0,0,0⟩,⟨34905131040,0x3fffe00000000000000000000000000000000000000ffff800000000000000000000000000000,0x409120489024481224091204890244812240912048902448122409120489024481224091204890244,0x1fb76000000000000000000000000000000000000007edd800000000000000000000000000000,0x40911fb77024481224091204890244812240912048902447eddc09120489024481224091204890244,0,0,0⟩]
abbrev fn_210 (k : ℕ) (s : St) : Bool := !noptF 68719476735 9363627470 59355849265 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_210 : List St := (inpw_210.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 0x20820 12)).map (fun l => ⟨0, Nat.sub 0x20820 (sumC l), l⟩)
lemma chk_210 : checkNode 68719476735 9363627470 59355849265 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 0x20820 12 [(67628691390,12),(1073741823,12),(68719472703,12)] inpw_210 = true := by decide +kernel
lemma ok_210 : (rs_210).all (fn_210 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_210 (ball_cons sub_209 (ball_cons sub_207 (ball_cons sub_208 (ball_nil)))) ok_210

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9363627470 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124883__k13_aux

namespace PEqualNP.Outside.V_meta_124883__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 11]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.or, [12, 15]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.and, [16, 17]⟩,
      ⟨GateOp.or, [4, 6]⟩,
      ⟨GateOp.and, [16, 20]⟩,
      ⟨GateOp.not, [19]⟩,
      ⟨GateOp.or, [18, 21]⟩,
      ⟨GateOp.and, [22, 23]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124883__k13.Wit

open PEqualNP.Outside.V_meta_124883__k13.Wit in
theorem PEqualNP.Outside.V_meta_124883__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9363627470 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9363627470 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124883__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
