import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124680__k14_aux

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
def TARGET_FULL : ℕ := 1465080801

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
lemma hGOAL_eq : enc (allCells.map (fun p => (1465080801 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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


abbrev Ls0 : List (ℕ × ℕ) := []
abbrev Is0 : List W := mkInpwA 6555225 4194881 Ls0 (inpA 4087)
abbrev fs0 (k : ℕ) (s : St) : Bool := !noptF 6555225 4194881 2360344 0xfffff 0 k s.ls s.pz s.ws
abbrev rs0 : List St := (Is0.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs0 : checkNodeS 6555225 4194881 2360344 0xfffff 0 0 6 Ls0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os0 : rs0.all (fs0 6) = true := by decide +kernel
lemma s0 : SubRefuteFrom 6555225 (inpA 4087) 6 := prove_submatAS cs0 ball_nil os0
lemma s0_a1603 : SubRefuteFrom 6555225 (inpA 1603) 6 :=
  subRefuteFrom_mono (by decide +kernel) s0
lemma s1 : SubRefuteFrom 14683704 (inpA 4087) 6 :=
  transportA [(20,23),(19,23),(18,23),(8,11),(7,11),(6,11),(2,5),(1,5),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
lemma s2 : SubRefuteFrom 26850100800 (inpA 4087) 6 :=
  transportA [(33,34),(32,33),(31,34),(30,33),(29,30),(28,34),(27,33),(26,30),(25,34),(24,33),(23,30),(20,34),(19,33),(17,30),(16,34),(15,33),(14,30),(13,34),(12,33),(11,30),(8,34),(7,33),(5,30),(4,34),(3,33),(2,30),(1,30),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
lemma s3 : SubRefuteFrom 52626194481 (inpA 4087) 6 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,35),(29,30),(28,34),(27,35),(26,30),(25,34),(24,35),(23,30),(21,23),(20,34),(19,35),(17,30),(16,34),(15,35),(14,30),(13,34),(12,35),(11,30),(10,34),(9,35),(8,30),(7,30),(6,30),(5,35),(4,34),(3,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
lemma s4 : SubRefuteFrom 52626197568 (inpA 4087) 6 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,35),(29,30),(28,34),(27,35),(26,30),(25,34),(24,35),(23,30),(21,23),(20,34),(19,35),(17,30),(16,34),(15,35),(14,30),(13,34),(12,35),(11,30),(9,11),(8,34),(7,35),(5,30),(4,34),(3,35),(2,30),(1,30),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
abbrev Ls5 : List (ℕ × ℕ) := []
abbrev Is5 : List W := mkInpwA 12848241 4196449 Ls5 (inpA 4087)
abbrev fs5 (k : ℕ) (s : St) : Bool := !noptF 12848241 4196449 8651792 0xfffff 0 k s.ls s.pz s.ws
abbrev rs5 : List St := (Is5.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs5 : checkNodeS 12848241 4196449 8651792 0xfffff 0 0 4 Ls5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os5 : rs5.all (fs5 4) = true := by decide +kernel
lemma s5 : SubRefuteFrom 12848241 (inpA 4087) 4 := prove_submatAS cs5 ball_nil os5
abbrev Ls6 : List (ℕ × ℕ) := [(6555225,7),(14683704,7),(26850100800,7),(52626194481,7),(52626197568,7),(12848241,5)]
abbrev Is6 : List W := mkInpwA 61218229881 1077938785 Ls6 (inpA 4087)
abbrev fs6 (k : ℕ) (s : St) : Bool := !noptF 61218229881 1077938785 60140291096 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs6 : List St := (Is6.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x9228a28a2 9)).map (fun l => ⟨0, Nat.sub 0x9228a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs6 : checkNodeS 61218229881 1077938785 60140291096 0x7fffffffffffffff 0x820820820 0x9228a28a2 9 Ls6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os6 : rs6.all (fs6 9) = true := by decide +kernel
lemma s6 : SubRefuteFrom 61218229881 (inpA 4087) 9 := prove_submatAS cs6 (bc s0 (bc s1 (bc s2 (bc s3 (bc s4 (bc s5 ball_nil)))))) os6
lemma s7 : SubRefuteFrom 13110450 (inpA 4087) 6 :=
  transportA [(21,23),(19,23),(18,23),(9,11),(7,11),(6,11),(3,5),(1,5),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
abbrev Ls8 : List (ℕ × ℕ) := []
abbrev Is8 : List W := mkInpwA 13634868 5245216 Ls8 (inpA 4087)
abbrev fs8 (k : ℕ) (s : St) : Bool := !noptF 13634868 5245216 8389652 0xfffff 0 k s.ls s.pz s.ws
abbrev rs8 : List St := (Is8.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs8 : checkNodeS 13634868 5245216 8389652 0xfffff 0 0 6 Ls8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os8 : rs8.all (fs8 6) = true := by decide +kernel
lemma s8 : SubRefuteFrom 13634868 (inpA 4087) 6 := prove_submatAS cs8 ball_nil os8
abbrev Ls9 : List (ℕ × ℕ) := []
abbrev Is9 : List W := mkInpwA 374867328 374342016 Ls9 (inpA 4087)
abbrev fs9 (k : ℕ) (s : St) : Bool := !noptF 374867328 374342016 525312 0x3fff 0 k s.ls s.pz s.ws
abbrev rs9 : List St := (Is9.sublists.filter (okRoot 0x3fff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs9 : checkNodeS 374867328 374342016 525312 0x3fff 0 0 5 Ls9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os9 : rs9.all (fs9 5) = true := by decide +kernel
lemma s9 : SubRefuteFrom 374867328 (inpA 4087) 5 := prove_submatAS cs9 ball_nil os9
abbrev Ls10 : List (ℕ × ℕ) := []
abbrev Is10 : List W := mkInpwA 5768598 5243264 Ls10 (inpA 4087)
abbrev fs10 (k : ℕ) (s : St) : Bool := !noptF 5768598 5243264 525334 0xfffff 0 k s.ls s.pz s.ws
abbrev rs10 : List St := (Is10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs10 : checkNodeS 5768598 5243264 525334 0xfffff 0 0 5 Ls10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os10 : rs10.all (fs10 5) = true := by decide +kernel
lemma s10 : SubRefuteFrom 5768598 (inpA 4087) 5 := prove_submatAS cs10 ball_nil os10
abbrev Ls11 : List (ℕ × ℕ) := []
abbrev Is11 : List W := mkInpwA 851971200 306186368 Ls11 INP_ALL
abbrev fs11 (k : ℕ) (s : St) : Bool := !noptF 851971200 306186368 545784832 0xfffff 0 k s.ls s.pz s.ws
abbrev rs11 : List St := (Is11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs11 : checkNodeS 851971200 306186368 545784832 0xfffff 0 0 5 Ls11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os11 : rs11.all (fs11 5) = true := by decide +kernel
lemma s11 : SubRefuteFrom 851971200 INP_ALL 5 := prove_submatAS cs11 ball_nil os11
abbrev Ls12 : List (ℕ × ℕ) := []
abbrev Is12 : List W := mkInpwA 647495718 101711904 Ls12 INP_ALL
abbrev fs12 (k : ℕ) (s : St) : Bool := !noptF 647495718 101711904 545783814 0xfffff 0 k s.ls s.pz s.ws
abbrev rs12 : List St := (Is12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs12 : checkNodeS 647495718 101711904 545783814 0xfffff 0 0 5 Ls12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os12 : rs12.all (fs12 5) = true := by decide +kernel
lemma s12 : SubRefuteFrom 647495718 INP_ALL 5 := prove_submatAS cs12 ball_nil os12
lemma s12_a2457 : SubRefuteFrom 647495718 (inpA 2457) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
lemma s13 : SubRefuteFrom 851968050 INP_ALL 5 :=
  transportA [(27,28),(26,28),(21,22),(20,22),(3,4),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
abbrev Ls14 : List (ℕ × ℕ) := []
abbrev Is14 : List W := mkInpwA 886050048 340789504 Ls14 INP_ALL
abbrev fs14 (k : ℕ) (s : St) : Bool := !noptF 886050048 340789504 545260544 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs14 : List St := (Is14.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs14 : checkNodeS 886050048 340789504 545260544 0x3ffff 0 0 4 Ls14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os14 : rs14.all (fs14 4) = true := by decide +kernel
lemma s14 : SubRefuteFrom 886050048 INP_ALL 4 := prove_submatAS cs14 ball_nil os14
abbrev Ls15 : List (ℕ × ℕ) := []
abbrev Is15 : List W := mkInpwA 886046772 340787232 Ls15 INP_ALL
abbrev fs15 (k : ℕ) (s : St) : Bool := !noptF 886046772 340787232 545259540 0xfffff 0 k s.ls s.pz s.ws
abbrev rs15 : List St := (Is15.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs15 : checkNodeS 886046772 340787232 545259540 0xfffff 0 0 3 Ls15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os15 : rs15.all (fs15 3) = true := by decide +kernel
lemma s15 : SubRefuteFrom 886046772 INP_ALL 3 := prove_submatAS cs15 ball_nil os15
abbrev Ls16 : List (ℕ × ℕ) := [(13110450,7),(13634868,7),(374867328,6),(5768598,6),(851971200,6),(647495718,6),(851968050,6),(886050048,5),(886046772,4)]
abbrev Is16 : List W := mkInpwA 920128950 374344096 Ls16 (inpA 4087)
abbrev fs16 (k : ℕ) (s : St) : Bool := !noptF 920128950 374344096 545784854 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs16 : List St := (Is16.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820820 0x259238e38e38a2 9)).map (fun l => ⟨0, Nat.sub 0x259238e38e38a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs16 : checkNodeS 920128950 374344096 545784854 0x7fffffffffffffff 0x20820820820820 0x259238e38e38a2 9 Ls16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js16_0 : (rs16.take 2).all (fs16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js16_1 : (rs16.drop 2).all (fs16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os16 : rs16.all (fs16 9) = true :=
  all_first rs16 (fs16 9) 2 js16_0 js16_1
lemma s15_a4087 : SubRefuteFrom 886046772 (inpA 4087) 3 :=
  subRefuteFrom_mono (by decide +kernel) s15
lemma s14_a4087 : SubRefuteFrom 886050048 (inpA 4087) 4 :=
  subRefuteFrom_mono (by decide +kernel) s14
lemma s13_a4087 : SubRefuteFrom 851968050 (inpA 4087) 5 :=
  subRefuteFrom_mono (by decide +kernel) s13
lemma s12_a4087 : SubRefuteFrom 647495718 (inpA 4087) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
lemma s11_a4087 : SubRefuteFrom 851971200 (inpA 4087) 5 :=
  subRefuteFrom_mono (by decide +kernel) s11
lemma s16 : SubRefuteFrom 920128950 (inpA 4087) 9 := prove_submatAS cs16 (bc s7 (bc s8 (bc s9 (bc s10 (bc s11_a4087 (bc s12_a4087 (bc s13_a4087 (bc s14_a4087 (bc s15_a4087 ball_nil))))))))) os16
lemma s8_a3331 : SubRefuteFrom 13634868 (inpA 3331) 6 :=
  subRefuteFrom_mono (by decide +kernel) s8
lemma s17 : SubRefuteFrom 838864050 (inpA 2047) 6 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(24,25),(23,29),(22,28),(21,25),(20,25),(11,25),(7,8),(5,28),(2,10),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
lemma s18 : SubRefuteFrom 839065650 (inpA 2047) 6 :=
  transportA [(28,29),(27,28),(26,29),(24,28),(23,29),(22,25),(21,28),(20,28),(17,28),(16,28),(15,16),(14,28),(12,16),(11,28),(10,13),(9,16),(8,16),(5,25),(4,13),(2,13),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
abbrev Ls19 : List (ℕ × ℕ) := []
abbrev Is19 : List W := mkInpwA 839068800 302188672 Ls19 INP_ALL
abbrev fs19 (k : ℕ) (s : St) : Bool := !noptF 839068800 302188672 536880128 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs19 : List St := (Is19.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs19 : checkNodeS 839068800 302188672 536880128 0x3ffff 0 0 5 Ls19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os19 : rs19.all (fs19 5) = true := by decide +kernel
lemma s19 : SubRefuteFrom 839068800 INP_ALL 5 := prove_submatAS cs19 ball_nil os19
abbrev Ls20 : List (ℕ × ℕ) := [(838864050,7),(839065650,7),(839068800,6)]
abbrev Is20 : List W := mkInpwA 839068850 302188704 Ls20 (inpA 2047)
abbrev fs20 (k : ℕ) (s : St) : Bool := !noptF 839068850 302188704 536880146 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs20 : List St := (Is20.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs20 : checkNodeS 839068850 302188704 536880146 0x7ffffffff 0x20820 0x22861 8 Ls20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os20 : rs20.all (fs20 8) = true := by decide +kernel
lemma s19_a2047 : SubRefuteFrom 839068800 (inpA 2047) 5 :=
  subRefuteFrom_mono (by decide +kernel) s19
lemma s20 : SubRefuteFrom 839068850 (inpA 2047) 8 := prove_submatAS cs20 (bc s17 (bc s18 (bc s19_a2047 ball_nil))) os20
lemma s117 : SubRefuteFrom 637689894 (inpA 4079) 6 :=
  transportA [(28,29),(27,29),(26,29),(24,26),(23,29),(22,25),(21,26),(20,26),(16,17),(15,17),(14,17),(12,14),(11,17),(10,13),(9,14),(8,14),(3,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
abbrev Ls128 : List (ℕ × ℕ) := [(637689894,7)]
abbrev Is128 : List W := mkInpwA 771940398 100810784 Ls128 (inpA 4079)
abbrev fs128 (k : ℕ) (s : St) : Bool := !noptF 771940398 100810784 671129614 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs128 : List St := (Is128.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs128 : checkNodeS 771940398 100810784 671129614 0x7ffffffff 0x20 0x20 7 Ls128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os128 : rs128.all (fs128 7) = true := by decide +kernel
lemma s128 : SubRefuteFrom 771940398 (inpA 4079) 7 := prove_submatAS cs128 (bc s117 ball_nil) os128
lemma s128_a2949 : SubRefuteFrom 771940398 (inpA 2949) 7 :=
  subRefuteFrom_mono (by decide +kernel) s128
lemma s21 : SubRefuteFrom 54525955250 (inpA 2047) 7 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,31),(27,35),(26,34),(25,28),(24,31),(23,25),(22,31),(21,25),(20,31),(19,25),(18,31),(17,25),(16,31),(15,31),(14,34),(13,14),(12,14),(11,13),(10,12),(7,34),(6,34),(5,28),(4,10),(3,34),(2,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s128_a2949
lemma s22 : SubRefuteFrom 54526156850 (inpA 2047) 7 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,31),(28,34),(27,35),(26,28),(24,31),(23,34),(22,31),(21,34),(20,31),(19,34),(18,31),(17,28),(16,31),(15,34),(14,16),(12,31),(11,31),(10,31),(9,31),(8,31),(7,31),(6,31),(5,25),(4,13),(3,31),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s128_a2949
abbrev Ls23 : List (ℕ × ℕ) := []
abbrev Is23 : List W := mkInpwA 53687299200 198784 Ls23 INP_ALL
abbrev fs23 (k : ℕ) (s : St) : Bool := !noptF 53687299200 198784 53687100416 0xfffff 0 k s.ls s.pz s.ws
abbrev rs23 : List St := (Is23.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs23 : checkNodeS 53687299200 198784 53687100416 0xfffff 0 0 4 Ls23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os23 : rs23.all (fs23 4) = true := by decide +kernel
lemma s23 : SubRefuteFrom 53687299200 INP_ALL 4 := prove_submatAS cs23 ball_nil os23
lemma s23_a3238 : SubRefuteFrom 53687299200 (inpA 3238) 4 :=
  subRefuteFrom_mono (by decide +kernel) s23
lemma s24 : SubRefuteFrom 54525955200 INP_ALL 4 :=
  transportA [(31,35),(27,29),(26,28),(25,28),(24,29),(23,25),(22,28),(21,29),(20,25),(19,28),(18,29),(17,25),(16,28),(15,29),(14,29),(13,29),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s25 : SubRefuteFrom 54526156800 INP_ALL 4 :=
  transportA [(34,35),(31,35),(28,29),(27,28),(26,29),(25,29),(24,28),(23,25),(22,29),(21,28),(20,25),(19,29),(18,28),(17,28),(16,25),(15,16),(14,29),(13,29),(12,17),(11,16),(10,13),(9,17),(8,17),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls26 : List (ℕ × ℕ) := [(839068800,6),(53687299200,5),(54525955200,5),(54526156800,5)]
abbrev Is26 : List W := mkInpwA 54526160000 302188672 Ls26 INP_ALL
abbrev fs26 (k : ℕ) (s : St) : Bool := !noptF 54526160000 302188672 54223971328 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs26 : List St := (Is26.sublists.filter (okRoot 0xfffffffff 0x820820 0x861860 6)).map (fun l => ⟨0, Nat.sub 0x861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs26 : checkNodeS 54526160000 302188672 54223971328 0xfffffffff 0x820820 0x861860 6 Ls26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os26 : rs26.all (fs26 6) = true := by decide +kernel
lemma s26 : SubRefuteFrom 54526160000 INP_ALL 6 := prove_submatAS cs26 (bc s19 (bc s23 (bc s24 (bc s25 ball_nil)))) os26
abbrev Ls27 : List (ℕ × ℕ) := [(839068850,9),(54525955250,8),(54526156850,8),(54526160000,7),(53687299200,5)]
abbrev Is27 : List W := mkInpwA 54526160050 302188704 Ls27 (inpA 2047)
abbrev fs27 (k : ℕ) (s : St) : Bool := !noptF 54526160050 302188704 54223971346 0xffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs27 : List St := (Is27.sublists.filter (okRoot 0xffffffffffffff 0x20820820 0x248a1860 9)).map (fun l => ⟨0, Nat.sub 0x248a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs27 : checkNodeS 54526160050 302188704 54223971346 0xffffffffffffff 0x20820820 0x248a1860 9 Ls27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os27 : rs27.all (fs27 9) = true := by decide +kernel
lemma s23_a2047 : SubRefuteFrom 53687299200 (inpA 2047) 4 :=
  subRefuteFrom_mono (by decide +kernel) s23
lemma s26_a2047 : SubRefuteFrom 54526160000 (inpA 2047) 6 :=
  subRefuteFrom_mono (by decide +kernel) s26
lemma s27 : SubRefuteFrom 54526160050 (inpA 2047) 9 := prove_submatAS cs27 (bc s20 (bc s21 (bc s22 (bc s26_a2047 (bc s23_a2047 ball_nil))))) os27
abbrev Ls28 : List (ℕ × ℕ) := [(54526160050,10)]
abbrev Is28 : List W := mkInpwA 63250345658 302189216 Ls28 (inpA 2047)
abbrev fs28 (k : ℕ) (s : St) : Bool := !noptF 63250345658 302189216 62948156442 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs28 : List St := (Is28.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs28 : checkNodeS 63250345658 302189216 62948156442 0xffffffffffffffffffffffff 0x20 0x20 10 Ls28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os28 : rs28.all (fs28 10) = true := by decide +kernel
lemma s28 : SubRefuteFrom 63250345658 (inpA 2047) 10 := prove_submatAS cs28 (bc s27 ball_nil) os28
lemma s29 : SubRefuteFrom 5506389 (inpA 4031) 6 :=
  transportA [(21,23),(19,21),(18,19),(11,20),(9,11),(7,9),(6,7),(5,22),(3,5),(2,10),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
abbrev Ls30 : List (ℕ × ℕ) := []
abbrev Is30 : List W := mkInpwA 357826581 357564417 Ls30 (inpA 4031)
abbrev fs30 (k : ℕ) (s : St) : Bool := !noptF 357826581 357564417 262164 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs30 : List St := (Is30.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs30 : checkNodeS 357826581 357564417 262164 0x3ffff 0 0 5 Ls30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os30 : rs30.all (fs30 5) = true := by decide +kernel
lemma s30 : SubRefuteFrom 357826581 (inpA 4031) 5 := prove_submatAS cs30 ball_nil os30
lemma s9_a1426 : SubRefuteFrom 374867328 (inpA 1426) 5 :=
  subRefuteFrom_mono (by decide +kernel) s9
lemma s31 : SubRefuteFrom 357827904 (inpA 4031) 5 :=
  transportA [(24,25),(20,24),(18,19),(8,28),(7,22),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
abbrev Ls32 : List (ℕ × ℕ) := [(5506389,7),(357826581,6),(357827904,6)]
abbrev Is32 : List W := mkInpwA 357827925 357564737 Ls32 (inpA 4031)
abbrev fs32 (k : ℕ) (s : St) : Bool := !noptF 357827925 357564737 263188 0xffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs32 : List St := (Is32.sublists.filter (okRoot 0xffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs32 : checkNodeS 357827925 357564737 263188 0xffffffff 0x20820 0x21860 7 Ls32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os32 : rs32.all (fs32 7) = true := by decide +kernel
lemma s32 : SubRefuteFrom 357827925 (inpA 4031) 7 := prove_submatAS cs32 (bc s29 (bc s30 (bc s31 ball_nil))) os32
lemma s32_a1307 : SubRefuteFrom 357827925 (inpA 1307) 7 :=
  subRefuteFrom_mono (by decide +kernel) s32
lemma s120 : SubRefuteFrom 654471207 (inpA 4079) 7 :=
  transportA [(28,29),(26,29),(25,26),(23,26),(22,26),(19,20),(18,29),(17,19),(16,18),(15,16),(14,15),(13,14),(12,13),(11,14),(10,13),(9,14),(8,14),(6,26),(5,6),(3,4),(2,13),(1,3),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32_a1307
abbrev Ls33 : List (ℕ × ℕ) := []
abbrev Is33 : List W := mkInpwA 419432025 285213249 Ls33 (inpA 4031)
abbrev fs33 (k : ℕ) (s : St) : Bool := !noptF 419432025 285213249 134218776 0xfffff 0 k s.ls s.pz s.ws
abbrev rs33 : List St := (Is33.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs33 : checkNodeS 419432025 285213249 134218776 0xfffff 0 0 4 Ls33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os33 : rs33.all (fs33 4) = true := by decide +kernel
lemma s33 : SubRefuteFrom 419432025 (inpA 4031) 4 := prove_submatAS cs33 ball_nil os33
abbrev Ls34 : List (ℕ × ℕ) := [(419432025,5)]
abbrev Is34 : List W := mkInpwA 486541149 352322369 Ls34 (inpA 4031)
abbrev fs34 (k : ℕ) (s : St) : Bool := !noptF 486541149 352322369 134218780 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs34 : List St := (Is34.sublists.filter (okRoot 0x7ffffffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs34 : checkNodeS 486541149 352322369 134218780 0x7ffffffff 0x20 0x21 6 Ls34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os34 : rs34.all (fs34 6) = true := by decide +kernel
lemma s34 : SubRefuteFrom 486541149 (inpA 4031) 6 := prove_submatAS cs34 (bc s33 ball_nil) os34
lemma s34_a1811 : SubRefuteFrom 486541149 (inpA 1811) 6 :=
  subRefuteFrom_mono (by decide +kernel) s34
lemma s122 : SubRefuteFrom 119304199 (inpA 4079) 6 :=
  transportA [(27,28),(26,28),(25,28),(24,26),(23,27),(22,23),(21,22),(20,21),(19,24),(18,24),(17,18),(16,24),(15,18),(14,25),(13,19),(12,19),(11,24),(10,18),(9,25),(8,12),(7,19),(6,24),(5,19),(4,19),(2,13),(1,3),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s34_a1811
abbrev Ls35 : List (ℕ × ℕ) := []
abbrev Is35 : List W := mkInpwA 3408717 1049409 Ls35 (inpA 4031)
abbrev fs35 (k : ℕ) (s : St) : Bool := !noptF 3408717 1049409 2359308 0xfffff 0 k s.ls s.pz s.ws
abbrev rs35 : List St := (Is35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs35 : checkNodeS 3408717 1049409 2359308 0xfffff 0 0 5 Ls35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os35 : rs35.all (fs35 5) = true := by decide +kernel
lemma s35 : SubRefuteFrom 3408717 (inpA 4031) 5 := prove_submatAS cs35 ball_nil os35
lemma s35_a779 : SubRefuteFrom 3408717 (inpA 779) 5 :=
  subRefuteFrom_mono (by decide +kernel) s35
lemma s123 : SubRefuteFrom 647651328 (inpA 4079) 5 :=
  transportA [(28,29),(27,29),(24,29),(23,25),(22,26),(21,23),(20,26),(19,26),(18,29),(17,19),(16,25),(15,20),(13,19),(12,26),(11,13),(10,25),(9,20),(8,14),(7,19),(6,26),(5,13),(4,25),(3,19),(2,13),(1,25),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s30_a1305 : SubRefuteFrom 357826581 (inpA 1305) 5 :=
  subRefuteFrom_mono (by decide +kernel) s30
lemma s118 : SubRefuteFrom 587345955 (inpA 4079) 5 :=
  transportA [(28,29),(25,26),(22,29),(21,22),(20,29),(19,21),(18,29),(17,20),(16,19),(15,18),(14,16),(13,15),(12,14),(5,13),(4,13),(1,2),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s30_a1305
lemma s10_a1411 : SubRefuteFrom 5768598 (inpA 1411) 5 :=
  subRefuteFrom_mono (by decide +kernel) s10
lemma s124 : SubRefuteFrom 596377635 (inpA 4079) 5 :=
  transportA [(28,29),(27,29),(26,29),(25,29),(23,29),(22,25),(21,23),(20,24),(19,29),(18,19),(17,18),(16,23),(15,19),(14,18),(13,23),(12,19),(11,18),(10,23),(9,19),(8,18),(7,19),(5,19),(4,19),(2,18),(1,23),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a1411
lemma s125 : SubRefuteFrom 596520960 (inpA 4079) 5 :=
  transportA [(28,29),(27,29),(26,29),(25,29),(22,25),(21,29),(20,24),(19,29),(18,23),(17,18),(16,17),(15,19),(14,23),(13,17),(12,23),(11,18),(10,13),(9,19),(8,12),(7,17),(6,23),(5,18),(4,19),(3,23),(2,18),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a1411
lemma s11_a3226 : SubRefuteFrom 851971200 (inpA 3226) 5 :=
  subRefuteFrom_mono (by decide +kernel) s11
lemma s126 : SubRefuteFrom 630456357 INP_ALL 5 :=
  transportA [(27,28),(26,27),(24,25),(21,22),(20,21),(18,19),(10,11),(9,11),(8,10),(7,9),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
abbrev Ls127 : List (ℕ × ℕ) := [(654471207,8),(637689894,7),(119304199,7),(647651328,6),(587345955,6),(596377635,6),(596520960,6),(630456357,6),(647495718,6)]
abbrev Is127 : List W := mkInpwA 664694823 118640673 Ls127 (inpA 4079)
abbrev fs127 (k : ℕ) (s : St) : Bool := !noptF 664694823 118640673 546054150 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs127 : List St := (Is127.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820820 0x238e38e38e28a1 9)).map (fun l => ⟨0, Nat.sub 0x238e38e38e28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs127 : checkNodeS 664694823 118640673 546054150 0x7fffffffffffffff 0x20820820820820 0x238e38e38e28a1 9 Ls127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js127_0 : (rs127.take 3).all (fs127 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js127_1 : (rs127.drop 3).all (fs127 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os127 : rs127.all (fs127 9) = true :=
  all_first rs127 (fs127 9) 3 js127_0 js127_1
lemma s12_a4079 : SubRefuteFrom 647495718 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
lemma s126_a4079 : SubRefuteFrom 630456357 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s126
lemma s127 : SubRefuteFrom 664694823 (inpA 4079) 9 := prove_submatAS cs127 (bc s120 (bc s117 (bc s122 (bc s123 (bc s118 (bc s124 (bc s125 (bc s126_a4079 (bc s12_a4079 ball_nil))))))))) os127
lemma s127_a2509 : SubRefuteFrom 664694823 (inpA 2509) 9 :=
  subRefuteFrom_mono (by decide +kernel) s127
lemma s40 : SubRefuteFrom 494143325 (inpA 4031) 9 :=
  transportA [(28,29),(27,28),(25,28),(22,23),(21,22),(20,26),(19,22),(18,27),(17,20),(16,17),(15,16),(14,26),(13,14),(12,26),(11,15),(10,14),(9,13),(8,12),(7,11),(6,7),(5,22),(4,5),(3,4),(2,10),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127_a2509
lemma s52 : SubRefuteFrom 24702186944 (inpA 4031) 9 :=
  transportA [(33,34),(32,34),(31,34),(30,31),(29,32),(28,30),(27,34),(26,31),(25,30),(24,34),(23,31),(22,23),(19,31),(18,32),(17,20),(16,17),(14,34),(13,32),(12,14),(10,22),(9,22),(8,34),(7,16),(6,10),(5,22),(4,34),(3,16),(2,10),(1,34),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127_a2509
lemma s53 : SubRefuteFrom 834928689 (inpA 3071) 6 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(21,29),(20,28),(19,24),(18,24),(17,29),(16,18),(15,24),(14,29),(13,18),(12,24),(11,29),(10,18),(9,24),(8,24),(4,23),(2,29),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
lemma s54 : SubRefuteFrom 834931776 (inpA 3071) 6 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(21,29),(20,28),(19,24),(18,23),(17,29),(16,24),(15,23),(14,29),(13,24),(12,23),(11,29),(10,18),(9,11),(8,24),(7,23),(6,29),(5,11),(4,23),(3,29),(2,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a3331
lemma s5_a3139 : SubRefuteFrom 12848241 (inpA 3139) 4 :=
  subRefuteFrom_mono (by decide +kernel) s5
lemma s55 : SubRefuteFrom 12848241 (inpA 3071) 4 :=
  transportA [(10,23),(5,6),(4,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5_a3139
lemma s14_a3354 : SubRefuteFrom 886050048 (inpA 3354) 4 :=
  subRefuteFrom_mono (by decide +kernel) s14
lemma s56 : SubRefuteFrom 822086769 INP_ALL 4 :=
  transportA [(25,26),(24,25),(23,24),(21,23),(20,22),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,28),(10,29),(9,14),(8,24),(7,13),(6,12),(5,9),(4,8),(3,7),(2,3),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls57 : List (ℕ × ℕ) := [(834928689,7),(834931776,7),(12848241,5),(822086769,5)]
abbrev Is57 : List W := mkInpwA 834931825 289409121 Ls57 (inpA 3071)
abbrev fs57 (k : ℕ) (s : St) : Bool := !noptF 834931825 289409121 545522704 0x7ffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs57 : List St := (Is57.sublists.filter (okRoot 0x7ffffffff 0x820820 0x8a2820 7)).map (fun l => ⟨0, Nat.sub 0x8a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs57 : checkNodeS 834931825 289409121 545522704 0x7ffffffff 0x820820 0x8a2820 7 Ls57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os57 : rs57.all (fs57 7) = true := by decide +kernel
lemma s56_a3071 : SubRefuteFrom 822086769 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s56
lemma s57 : SubRefuteFrom 834931825 (inpA 3071) 7 := prove_submatAS cs57 (bc s53 (bc s54 (bc s55 (bc s56_a3071 ball_nil)))) os57
lemma s58 : SubRefuteFrom 13634868 INP_ALL 5 :=
  transportA [(27,29),(26,28),(25,27),(24,27),(23,25),(22,26),(21,26),(20,25),(19,24),(18,24),(17,21),(16,19),(15,18),(14,17),(13,16),(12,15),(11,22),(10,23),(9,14),(8,13),(7,20),(6,12),(5,9),(4,7),(3,6),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s59 : SubRefuteFrom 872418612 INP_ALL 5 :=
  transportA [(25,26),(23,26),(21,23),(20,22),(19,21),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,28),(10,29),(9,14),(8,13),(7,26),(6,12),(5,9),(4,7),(3,6),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
abbrev Ls60 : List (ℕ × ℕ) := [(13634868,6),(872418612,6),(886050048,5),(886046772,4)]
abbrev Is60 : List W := mkInpwA 886050100 340789536 Ls60 INP_ALL
abbrev fs60 (k : ℕ) (s : St) : Bool := !noptF 886050100 340789536 545260564 0x7ffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs60 : List St := (Is60.sublists.filter (okRoot 0x7ffffffff 0x820820 0x8a1820 6)).map (fun l => ⟨0, Nat.sub 0x8a1820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs60 : checkNodeS 886050100 340789536 545260564 0x7ffffffff 0x820820 0x8a1820 6 Ls60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os60 : rs60.all (fs60 6) = true := by decide +kernel
lemma s60 : SubRefuteFrom 886050100 INP_ALL 6 := prove_submatAS cs60 (bc s58 (bc s59 (bc s14 (bc s15 ball_nil)))) os60
lemma s61 : SubRefuteFrom 357827904 (inpA 3071) 5 :=
  transportA [(24,25),(20,28),(18,19),(10,18),(8,24),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s62 : SubRefuteFrom 5506389 INP_ALL 5 :=
  transportA [(27,29),(26,28),(25,26),(24,27),(22,25),(21,26),(20,25),(19,22),(18,24),(17,23),(16,21),(15,19),(14,17),(13,16),(12,15),(11,22),(10,18),(9,14),(8,13),(7,20),(6,12),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s63 : SubRefuteFrom 357826581 INP_ALL 4 :=
  transportA [(27,29),(26,28),(25,27),(24,25),(23,24),(22,26),(21,23),(20,26),(19,21),(18,19),(10,18),(9,11),(8,24),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls64 : List (ℕ × ℕ) := [(834931825,8),(834928689,7),(834931776,7),(886050100,7),(357827904,6),(5506389,6),(13634868,6),(872418612,6),(12848241,5),(357826581,5),(822086769,5),(886050048,5),(886046772,4)]
abbrev Is64 : List W := mkInpwA 903089525 357566817 Ls64 (inpA 3071)
abbrev fs64 (k : ℕ) (s : St) : Bool := !noptF 903089525 357566817 545522708 0xfffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs64 : List St := (Is64.sublists.filter (okRoot 0xfffffffffffffff 0x20820820820820820820 0x259249248e38e38a28a1 9)).map (fun l => ⟨0, Nat.sub 0x259249248e38e38a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs64 : checkNodeS 903089525 357566817 545522708 0xfffffffffffffff 0x20820820820820820820 0x259249248e38e38a28a1 9 Ls64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js64_0 : (rs64.take 4).all (fs64 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js64_1 : (rs64.drop 4).all (fs64 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os64 : rs64.all (fs64 9) = true :=
  all_first rs64 (fs64 9) 4 js64_0 js64_1
lemma s15_a3071 : SubRefuteFrom 886046772 (inpA 3071) 3 :=
  subRefuteFrom_mono (by decide +kernel) s15
lemma s14_a3071 : SubRefuteFrom 886050048 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s14
lemma s63_a3071 : SubRefuteFrom 357826581 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s63
lemma s59_a3071 : SubRefuteFrom 872418612 (inpA 3071) 5 :=
  subRefuteFrom_mono (by decide +kernel) s59
lemma s58_a3071 : SubRefuteFrom 13634868 (inpA 3071) 5 :=
  subRefuteFrom_mono (by decide +kernel) s58
lemma s62_a3071 : SubRefuteFrom 5506389 (inpA 3071) 5 :=
  subRefuteFrom_mono (by decide +kernel) s62
lemma s60_a3071 : SubRefuteFrom 886050100 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s60
lemma s64 : SubRefuteFrom 903089525 (inpA 3071) 9 := prove_submatAS cs64 (bc s57 (bc s53 (bc s54 (bc s60_a3071 (bc s61 (bc s62_a3071 (bc s58_a3071 (bc s59_a3071 (bc s55 (bc s63_a3071 (bc s56_a3071 (bc s14_a3071 (bc s15_a3071 ball_nil))))))))))))) os64
lemma s65 : SubRefuteFrom 52626194481 (inpA 3071) 6 :=
  transportA [(33,35),(32,34),(31,35),(29,34),(28,35),(27,30),(26,34),(25,35),(24,30),(23,35),(21,34),(20,23),(19,30),(18,23),(17,35),(16,18),(15,30),(14,35),(13,18),(12,30),(11,35),(10,18),(9,30),(8,35),(7,35),(6,35),(5,35),(4,23),(3,35),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
lemma s66 : SubRefuteFrom 52626197568 (inpA 3071) 6 :=
  transportA [(33,35),(32,34),(31,35),(30,35),(29,34),(28,30),(27,35),(26,34),(25,30),(24,35),(23,30),(21,34),(20,23),(19,35),(17,30),(16,23),(15,35),(14,30),(13,23),(12,35),(10,18),(9,30),(8,23),(7,35),(5,11),(4,23),(3,35),(2,11),(1,11),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
lemma s220 : SubRefuteFrom 14913024 INP_ALL 5 :=
  transportA [(27,29),(26,28),(24,27),(23,26),(21,26),(20,25),(19,23),(18,24),(17,20),(16,19),(15,18),(9,11),(8,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s221 : SubRefuteFrom 60129775104 INP_ALL 4 :=
  transportA [(32,33),(31,33),(14,15),(13,15),(8,9),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls68 : List (ℕ × ℕ) := []
abbrev Is68 : List W := mkInpwA 55834578228 2336 Ls68 INP_ALL
abbrev fs68 (k : ℕ) (s : St) : Bool := !noptF 55834578228 2336 55834575892 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs68 : List St := (Is68.sublists.filter (okRoot 0x3ffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs68 : checkNodeS 55834578228 2336 55834575892 0x3ffff 0 0 3 Ls68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os68 : rs68.all (fs68 3) = true := by decide +kernel
lemma s68 : SubRefuteFrom 55834578228 INP_ALL 3 := prove_submatAS cs68 ball_nil os68
lemma s68_a3363 : SubRefuteFrom 55834578228 (inpA 3363) 3 :=
  subRefuteFrom_mono (by decide +kernel) s68
lemma s222 : SubRefuteFrom 60144451584 INP_ALL 3 :=
  transportA [(34,35),(33,35),(32,35),(22,23),(21,23),(20,22),(19,21),(18,23),(17,22),(16,22),(15,22),(14,17),(13,21),(12,23),(11,16),(10,15),(9,22),(8,17),(7,21),(6,23),(5,22),(4,21),(3,23),(2,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls223 : List (ℕ × ℕ) := [(14913024,6),(60129775104,5),(60144451584,4)]
abbrev Is223 : List W := mkInpwA 60144455168 4393472 Ls223 INP_ALL
abbrev fs223 (k : ℕ) (s : St) : Bool := !noptF 60144455168 4393472 60140061696 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs223 : List St := (Is223.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22860 6)).map (fun l => ⟨0, Nat.sub 0x22860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs223 : checkNodeS 60144455168 4393472 60140061696 0x7ffffffff 0x20820 0x22860 6 Ls223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os223 : rs223.all (fs223 6) = true := by decide +kernel
lemma s223 : SubRefuteFrom 60144455168 INP_ALL 6 := prove_submatAS cs223 (bc s220 (bc s221 (bc s222 ball_nil))) os223
lemma s223_a3630 : SubRefuteFrom 60144455168 (inpA 3630) 6 :=
  subRefuteFrom_mono (by decide +kernel) s223
lemma s69 : SubRefuteFrom 55848209716 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(20,21),(16,20),(15,23),(14,17),(13,16),(12,15),(11,20),(10,23),(9,22),(8,14),(7,13),(6,12),(5,9),(4,7),(3,6),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s71 : SubRefuteFrom 56706993460 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(27,29),(26,29),(25,28),(24,26),(23,29),(22,28),(21,26),(16,26),(15,29),(14,17),(13,16),(12,15),(11,26),(10,29),(9,28),(8,14),(7,13),(6,12),(5,9),(4,7),(3,6),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s72 : SubRefuteFrom 22554084672 INP_ALL 5 :=
  transportA [(33,34),(31,34),(29,32),(28,34),(27,30),(26,30),(25,30),(23,34),(22,30),(21,23),(20,21),(19,32),(18,19),(11,22),(10,18),(9,11),(8,9),(7,20),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
abbrev Ls73 : List (ℕ × ℕ) := [(903089525,10),(52626194481,7),(52626197568,7),(55848209716,7),(56706993460,7),(22554084672,6)]
abbrev Is73 : List W := mkInpwA 57811406197 1431308641 Ls73 (inpA 3071)
abbrev fs73 (k : ℕ) (s : St) : Bool := !noptF 57811406197 1431308641 56380097556 0x7ffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs73 : List St := (Is73.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820 0x9238e38e0 10)).map (fun l => ⟨0, Nat.sub 0x9238e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs73 : checkNodeS 57811406197 1431308641 56380097556 0x7ffffffffffffffffffffffff 0x820820820 0x9238e38e0 10 Ls73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os73 : rs73.all (fs73 10) = true := by decide +kernel
lemma s72_a3071 : SubRefuteFrom 22554084672 (inpA 3071) 5 :=
  subRefuteFrom_mono (by decide +kernel) s72
lemma s71_a3071 : SubRefuteFrom 56706993460 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s71
lemma s69_a3071 : SubRefuteFrom 55848209716 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s69
lemma s73 : SubRefuteFrom 57811406197 (inpA 3071) 10 := prove_submatAS cs73 (bc s64 (bc s65 (bc s66 (bc s69_a3071 (bc s71_a3071 (bc s72_a3071 ball_nil)))))) os73
lemma s76 : SubRefuteFrom 835129393 (inpA 3071) 7 :=
  transportA [(28,29),(27,28),(26,28),(22,23),(21,22),(20,22),(18,23),(17,29),(16,24),(15,29),(14,24),(13,29),(12,28),(11,24),(10,29),(9,28),(8,24),(7,28),(6,28),(5,18),(4,23),(3,18),(2,18),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32_a1307
lemma s79 : SubRefuteFrom 835132480 (inpA 3071) 7 :=
  transportA [(27,29),(26,29),(24,28),(23,28),(22,29),(21,28),(20,28),(18,29),(17,24),(16,23),(15,24),(14,23),(13,24),(12,22),(11,18),(10,29),(9,23),(8,24),(7,22),(6,28),(5,18),(4,23),(3,22),(2,18),(1,22),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32_a1307
lemma s80 : SubRefuteFrom 5592384 (inpA 3071) 5 :=
  transportA [(27,28),(25,27),(24,27),(23,26),(21,25),(20,21),(19,24),(18,24),(17,23),(16,21),(15,19),(14,17),(13,15),(12,13),(10,18),(8,12),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
abbrev Ls81 : List (ℕ × ℕ) := [(5592384,6),(357827904,6),(5506389,6),(357826581,5)]
abbrev Is81 : List W := mkInpwA 357913941 357650753 Ls81 (inpA 3071)
abbrev fs81 (k : ℕ) (s : St) : Bool := !noptF 357913941 357650753 263188 0xfffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs81 : List St := (Is81.sublists.filter (okRoot 0xfffffffffff 0x820820 0x8a1861 7)).map (fun l => ⟨0, Nat.sub 0x8a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs81 : checkNodeS 357913941 357650753 263188 0xfffffffffff 0x820820 0x8a1861 7 Ls81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os81 : rs81.all (fs81 7) = true := by decide +kernel
lemma s81 : SubRefuteFrom 357913941 (inpA 3071) 7 := prove_submatAS cs81 (bc s80 (bc s61 (bc s62_a3071 (bc s63_a3071 ball_nil)))) os81
lemma s74 : SubRefuteFrom 13045809 (inpA 3071) 5 :=
  transportA [(27,28),(25,27),(24,26),(23,26),(22,23),(21,25),(20,22),(19,24),(18,23),(17,21),(16,20),(15,19),(14,15),(13,14),(12,13),(5,18),(4,23),(3,18),(2,18),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s30_a1305
lemma s82 : SubRefuteFrom 13847808 (inpA 3071) 5 :=
  transportA [(27,28),(26,27),(24,27),(23,26),(21,25),(20,23),(19,23),(18,24),(17,21),(16,19),(15,18),(14,15),(10,23),(9,11),(8,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s75 : SubRefuteFrom 822284337 (inpA 3071) 5 :=
  transportA [(28,29),(27,28),(26,28),(25,29),(24,25),(22,28),(21,22),(19,20),(18,21),(17,20),(16,19),(15,18),(14,15),(13,14),(12,13),(10,29),(9,10),(8,17),(7,8),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s83 : SubRefuteFrom 872631552 (inpA 3071) 5 :=
  transportA [(27,29),(26,28),(25,29),(22,28),(21,22),(20,29),(19,29),(18,21),(17,20),(16,19),(15,18),(14,15),(10,29),(9,11),(8,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s84 : SubRefuteFrom 5591061 INP_ALL 4 :=
  transportA [(27,29),(25,28),(24,27),(23,25),(22,23),(21,26),(20,23),(19,25),(18,24),(17,23),(16,21),(15,19),(14,17),(13,15),(12,13),(10,18),(9,11),(8,12),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
lemma s85 : SubRefuteFrom 13844532 INP_ALL 4 :=
  transportA [(28,29),(27,29),(26,28),(25,28),(24,27),(23,26),(22,24),(21,26),(20,24),(19,25),(18,24),(17,21),(16,19),(15,18),(14,15),(11,17),(10,23),(9,11),(8,17),(7,10),(6,9),(5,8),(4,7),(3,6),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls86 : List (ℕ × ℕ) := [(903089525,10),(835129393,8),(835132480,8),(357913941,8),(5592384,6),(13045809,6),(13847808,6),(822284337,6),(872631552,6),(5591061,5),(13844532,5)]
abbrev Is86 : List W := mkInpwA 903306613 357783905 Ls86 (inpA 3071)
abbrev fs86 (k : ℕ) (s : St) : Bool := !noptF 903306613 357783905 545522708 0xfffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs86 : List St := (Is86.sublists.filter (okRoot 0xfffffffffffffffffffff 0x20820820820820820 0x259649249248a28a0 10)).map (fun l => ⟨0, Nat.sub 0x259649249248a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs86 : checkNodeS 903306613 357783905 545522708 0xfffffffffffffffffffff 0x20820820820820820 0x259649249248a28a0 10 Ls86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os86 : rs86.all (fs86 10) = true := by decide +kernel
lemma s85_a3071 : SubRefuteFrom 13844532 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s85
lemma s84_a3071 : SubRefuteFrom 5591061 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s84
lemma s86 : SubRefuteFrom 903306613 (inpA 3071) 10 := prove_submatAS cs86 (bc s64 (bc s76 (bc s79 (bc s81 (bc s80 (bc s74 (bc s82 (bc s75 (bc s83 (bc s84_a3071 (bc s85_a3071 ball_nil))))))))))) os86
abbrev Ls87 : List (ℕ × ℕ) := [(57811406197,11),(903306613,11)]
abbrev Is87 : List W := mkInpwA 57811623285 1431525729 Ls87 (inpA 3071)
abbrev fs87 (k : ℕ) (s : St) : Bool := !noptF 57811623285 1431525729 56380097556 0x7fffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs87 : List St := (Is87.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 0x820 0x820 11)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs87 : checkNodeS 57811623285 1431525729 56380097556 0x7fffffffffffffffffffffffffffffffff 0x820 0x820 11 Ls87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os87 : rs87.all (fs87 11) = true := by decide +kernel
lemma s87 : SubRefuteFrom 57811623285 (inpA 3071) 11 := prove_submatAS cs87 (bc s73 (bc s86 ball_nil)) os87
lemma s16_a3475 : SubRefuteFrom 920128950 (inpA 3475) 9 :=
  subRefuteFrom_mono (by decide +kernel) s16
lemma s96 : SubRefuteFrom 869010675 (inpA 4094) 9 :=
  transportA [(24,26),(18,20),(11,28),(10,29),(8,24),(7,25),(6,8),(5,22),(4,23),(2,18),(1,19),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s16_a3475
lemma s92 : SubRefuteFrom 838864050 INP_ALL 5 :=
  transportA [(21,23),(20,22),(19,21),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,28),(10,29),(9,14),(8,13),(7,25),(6,12),(5,9),(4,8),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s94 : SubRefuteFrom 13110450 INP_ALL 5 :=
  transportA [(28,29),(27,28),(26,27),(25,27),(24,27),(22,26),(21,25),(20,22),(18,24),(17,21),(16,20),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(7,8),(5,22),(4,23),(3,23),(2,23),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
abbrev Ls97 : List (ℕ × ℕ) := [(838864050,6),(851971200,6),(13110450,6),(851968050,6)]
abbrev Is97 : List W := mkInpwA 851971250 306186400 Ls97 INP_ALL
abbrev fs97 (k : ℕ) (s : St) : Bool := !noptF 851971250 306186400 545784850 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs97 : List St := (Is97.sublists.filter (okRoot 0xfffffffff 0x820820 0x861861 7)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs97 : checkNodeS 851971250 306186400 545784850 0xfffffffff 0x820820 0x861861 7 Ls97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os97 : rs97.all (fs97 7) = true := by decide +kernel
lemma s97 : SubRefuteFrom 851971250 INP_ALL 7 := prove_submatAS cs97 (bc s92 (bc s11 (bc s94 (bc s13 ball_nil)))) os97
lemma s98 : SubRefuteFrom 14683704 INP_ALL 5 :=
  transportA [(28,29),(27,28),(25,27),(24,27),(22,26),(21,25),(20,22),(19,21),(18,24),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(5,22),(4,23),(3,21),(2,23),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s99 : SubRefuteFrom 939527736 INP_ALL 5 :=
  transportA [(27,29),(26,28),(25,29),(23,29),(22,23),(21,22),(20,28),(19,27),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(5,28),(4,29),(3,27),(2,29),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
abbrev Ls100 : List (ℕ × ℕ) := []
abbrev Is100 : List W := mkInpwA 954207744 272632320 Ls100 INP_ALL
abbrev fs100 (k : ℕ) (s : St) : Bool := !noptF 954207744 272632320 681575424 0xfffff 0 k s.ls s.pz s.ws
abbrev rs100 : List St := (Is100.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs100 : checkNodeS 954207744 272632320 681575424 0xfffff 0 0 3 Ls100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os100 : rs100.all (fs100 3) = true := by decide +kernel
lemma s100 : SubRefuteFrom 954207744 INP_ALL 3 := prove_submatAS cs100 ball_nil os100
abbrev Ls101 : List (ℕ × ℕ) := [(14683704,6),(939527736,6),(954207744,4)]
abbrev Is101 : List W := mkInpwA 954207800 272632352 Ls101 INP_ALL
abbrev fs101 (k : ℕ) (s : St) : Bool := !noptF 954207800 272632352 681575448 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs101 : List St := (Is101.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22820 6)).map (fun l => ⟨0, Nat.sub 0x22820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs101 : checkNodeS 954207800 272632352 681575448 0x7ffffffff 0x20820 0x22820 6 Ls101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os101 : rs101.all (fs101 6) = true := by decide +kernel
lemma s101 : SubRefuteFrom 954207800 INP_ALL 6 := prove_submatAS cs101 (bc s98 (bc s99 (bc s100 ball_nil))) os101
lemma s105 : SubRefuteFrom 443025050 INP_ALL 6 :=
  transportA [(34,35),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,26),(20,23),(19,20),(17,25),(16,28),(15,27),(14,17),(13,16),(12,15),(11,13),(8,14),(7,13),(6,12),(5,11),(4,8),(3,6),(2,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s102 : SubRefuteFrom 443025024 INP_ALL 5 :=
  transportA [(27,29),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
abbrev Ls106 : List (ℕ × ℕ) := [(851971250,8),(954207800,7),(443025050,7),(443025024,6),(14683704,6),(939527736,6)]
abbrev Is106 : List W := mkInpwA 988286650 306186912 Ls106 INP_ALL
abbrev fs106 (k : ℕ) (s : St) : Bool := !noptF 988286650 306186912 682099738 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs106 : List St := (Is106.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x8a28a1860 8)).map (fun l => ⟨0, Nat.sub 0x8a28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs106 : checkNodeS 988286650 306186912 682099738 0x7fffffffffffffff 0x820820820 0x8a28a1860 8 Ls106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os106 : rs106.all (fs106 8) = true := by decide +kernel
lemma s106 : SubRefuteFrom 988286650 INP_ALL 8 := prove_submatAS cs106 (bc s97 (bc s101 (bc s105 (bc s102 (bc s98 (bc s99 ball_nil)))))) os106
lemma s107 : SubRefuteFrom 971243577 (inpA 4094) 7 :=
  transportA [(28,29),(27,28),(26,29),(25,27),(24,25),(23,29),(22,27),(21,28),(20,29),(19,27),(18,24),(17,28),(16,29),(15,27),(14,24),(13,29),(5,22),(4,18),(3,21),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s128_a2949
lemma s89 : SubRefuteFrom 851968050 (inpA 4094) 6 :=
  transportA [(28,29),(27,28),(26,29),(25,29),(24,28),(23,28),(22,25),(21,22),(20,29),(19,25),(18,23),(17,28),(16,29),(15,25),(14,28),(13,29),(12,25),(11,28),(10,29),(9,25),(8,28),(7,28),(6,28),(5,19),(4,23),(3,19),(1,22),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
abbrev Ls131 : List (ℕ × ℕ) := [(596377635,6)]
abbrev Is131 : List W := mkInpwA 732692523 50331681 Ls131 (inpA 4079)
abbrev fs131 (k : ℕ) (s : St) : Bool := !noptF 732692523 50331681 682360842 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs131 : List St := (Is131.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs131 : checkNodeS 732692523 50331681 682360842 0xffffffff 0x20 0x20 6 Ls131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os131 : rs131.all (fs131 6) = true := by decide +kernel
lemma s131 : SubRefuteFrom 732692523 (inpA 4079) 6 := prove_submatAS cs131 (bc s124 ball_nil) os131
lemma s131_a2761 : SubRefuteFrom 732692523 (inpA 2761) 6 :=
  subRefuteFrom_mono (by decide +kernel) s131
lemma s108 : SubRefuteFrom 732692523 (inpA 4094) 6 :=
  transportA [(19,23),(5,25),(3,27),(1,29),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131_a2761
lemma s39 : SubRefuteFrom 6555225 INP_ALL 5 :=
  transportA [(28,29),(27,28),(25,27),(24,27),(23,26),(22,26),(21,25),(20,21),(19,24),(18,24),(17,23),(16,20),(15,19),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,8),(6,7),(5,22),(4,5),(3,18),(2,18),(1,21),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
abbrev Ls109 : List (ℕ × ℕ) := [(869010675,10),(988286650,9),(971243577,8),(851968050,7),(732692523,7),(443025050,7),(6555225,6),(939527736,6)]
abbrev Is109 : List W := mkInpwA 1005326075 322964193 Ls109 (inpA 4094)
abbrev fs109 (k : ℕ) (s : St) : Bool := !noptF 1005326075 322964193 682361882 0xfffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs109 : List St := (Is109.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820 0x9248e38e2860 10)).map (fun l => ⟨0, Nat.sub 0x9248e38e2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs109 : checkNodeS 1005326075 322964193 682361882 0xfffffffffffffffffffffffff 0x820820820820 0x9248e38e2860 10 Ls109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os109 : rs109.all (fs109 10) = true := by decide +kernel
lemma s99_a4094 : SubRefuteFrom 939527736 (inpA 4094) 5 :=
  subRefuteFrom_mono (by decide +kernel) s99
lemma s39_a4094 : SubRefuteFrom 6555225 (inpA 4094) 5 :=
  subRefuteFrom_mono (by decide +kernel) s39
lemma s105_a4094 : SubRefuteFrom 443025050 (inpA 4094) 6 :=
  subRefuteFrom_mono (by decide +kernel) s105
lemma s106_a4094 : SubRefuteFrom 988286650 (inpA 4094) 8 :=
  subRefuteFrom_mono (by decide +kernel) s106
lemma s109 : SubRefuteFrom 1005326075 (inpA 4094) 10 := prove_submatAS cs109 (bc s96 (bc s106_a4094 (bc s107 (bc s89 (bc s108 (bc s105_a4094 (bc s39_a4094 (bc s99_a4094 ball_nil)))))))) os109
lemma s64_a2395 : SubRefuteFrom 903089525 (inpA 2395) 9 :=
  subRefuteFrom_mono (by decide +kernel) s64
lemma s116 : SubRefuteFrom 903089525 (inpA 4094) 9 :=
  transportA [(18,29),(11,20),(6,26),(5,22),(2,10),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a2395
lemma s129 : SubRefuteFrom 221511693 INP_ALL 4 :=
  transportA [(33,35),(32,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,25),(21,26),(20,26),(19,20),(17,26),(16,20),(15,18),(14,18),(13,18),(11,24),(10,18),(9,11),(8,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls130 : List (ℕ × ℕ) := [(119304199,7),(221511693,5)]
abbrev Is130 : List W := mkInpwA 255651855 118509569 Ls130 (inpA 4079)
abbrev fs130 (k : ℕ) (s : St) : Bool := !noptF 255651855 118509569 137142286 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs130 : List St := (Is130.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x8a0 7)).map (fun l => ⟨0, Nat.sub 0x8a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs130 : checkNodeS 255651855 118509569 137142286 0x7fffffffffffffff 0x820 0x8a0 7 Ls130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os130 : rs130.all (fs130 7) = true := by decide +kernel
lemma s129_a4079 : SubRefuteFrom 221511693 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s129
lemma s130 : SubRefuteFrom 255651855 (inpA 4079) 7 := prove_submatAS cs130 (bc s122 (bc s129_a4079 ball_nil)) os130
lemma s132 : SubRefuteFrom 732868608 (inpA 4079) 6 :=
  transportA [(16,17),(14,17),(13,17),(12,13),(11,15),(10,12),(9,17),(8,13),(7,15),(6,12),(5,17),(4,13),(3,15),(2,12),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131_a2761
lemma s134 : SubRefuteFrom 766771245 INP_ALL 6 :=
  transportA [(33,35),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(23,29),(22,24),(21,23),(20,24),(19,24),(17,24),(16,18),(15,18),(14,15),(13,14),(12,13),(11,26),(9,20),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls135 : List (ℕ × ℕ) := [(221511693,5)]
abbrev Is135 : List W := mkInpwA 255590415 118489089 Ls135 INP_ALL
abbrev fs135 (k : ℕ) (s : St) : Bool := !noptF 255590415 118489089 137101326 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs135 : List St := (Is135.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs135 : checkNodeS 255590415 118489089 137101326 0x7ffffffff 0x20 0x20 5 Ls135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os135 : rs135.all (fs135 5) = true := by decide +kernel
lemma s135 : SubRefuteFrom 255590415 INP_ALL 5 := prove_submatAS cs135 (bc s129 ball_nil) os135
abbrev Ls136 : List (ℕ × ℕ) := [(664694823,10),(771940398,8),(255651855,8),(732692523,7),(732868608,7),(766771245,7),(255590415,6)]
abbrev Is136 : List W := mkInpwA 801042479 118640673 Ls136 (inpA 4079)
abbrev fs136 (k : ℕ) (s : St) : Bool := !noptF 801042479 118640673 682401806 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs136 : List St := (Is136.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e28a0 10)).map (fun l => ⟨0, Nat.sub 0x248e38e28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs136 : checkNodeS 801042479 118640673 682401806 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e28a0 10 Ls136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os136 : rs136.all (fs136 10) = true := by decide +kernel
lemma s135_a4079 : SubRefuteFrom 255590415 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s135
lemma s134_a4079 : SubRefuteFrom 766771245 (inpA 4079) 6 :=
  subRefuteFrom_mono (by decide +kernel) s134
lemma s136 : SubRefuteFrom 801042479 (inpA 4079) 10 := prove_submatAS cs136 (bc s127 (bc s128 (bc s130 (bc s131 (bc s132 (bc s134_a4079 (bc s135_a4079 ball_nil))))))) os136
lemma s147 : SubRefuteFrom 664694823 (inpA 3839) 9 :=
  transportA [(20,25),(14,24),(13,18),(2,29),(1,23),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127_a2509
lemma s142 : SubRefuteFrom 664694784 (inpA 3839) 6 :=
  transportA [(28,29),(27,29),(25,27),(24,26),(22,23),(21,23),(19,23),(18,20),(16,19),(15,18),(13,20),(12,19),(11,23),(10,13),(9,17),(8,12),(7,18),(6,14),(5,20),(4,19),(3,23),(2,18),(1,20),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s34_a1811
lemma s33_a1555 : SubRefuteFrom 419432025 (inpA 1555) 4 :=
  subRefuteFrom_mono (by decide +kernel) s33
lemma s141 : SubRefuteFrom 647651328 (inpA 3839) 4 :=
  transportA [(28,29),(27,29),(26,27),(25,26),(24,26),(22,23),(21,23),(20,23),(19,20),(18,19),(17,20),(16,23),(15,17),(14,19),(13,23),(12,14),(11,20),(10,13),(9,17),(8,19),(7,23),(6,14),(5,20),(4,19),(3,23),(2,20),(1,20),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33_a1555
abbrev Ls148 : List (ℕ × ℕ) := []
abbrev Is148 : List W := mkInpwA 238608384 101728256 Ls148 (inpA 3839)
abbrev fs148 (k : ℕ) (s : St) : Bool := !noptF 238608384 101728256 136880128 0xfffff 0 k s.ls s.pz s.ws
abbrev rs148 : List St := (Is148.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs148 : checkNodeS 238608384 101728256 136880128 0xfffff 0 0 3 Ls148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os148 : rs148.all (fs148 3) = true := by decide +kernel
lemma s148 : SubRefuteFrom 238608384 (inpA 3839) 3 := prove_submatAS cs148 ball_nil os148
lemma s148_a668 : SubRefuteFrom 238608384 (inpA 668) 3 :=
  subRefuteFrom_mono (by decide +kernel) s148
lemma s149 : SubRefuteFrom 749912064 (inpA 3839) 3 :=
  transportA [(28,29),(25,29),(23,29),(22,29),(21,27),(20,26),(19,29),(17,23),(16,23),(15,21),(14,20),(13,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148_a668
abbrev Ls150 : List (ℕ × ℕ) := [(647651328,5),(238608384,4),(749912064,4)]
abbrev Is150 : List W := mkInpwA 783998976 101859328 Ls150 (inpA 3839)
abbrev fs150 (k : ℕ) (s : St) : Bool := !noptF 783998976 101859328 682139648 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs150 : List St := (Is150.sublists.filter (okRoot 0x7ffffffff 0x20820 0x228a1 6)).map (fun l => ⟨0, Nat.sub 0x228a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs150 : checkNodeS 783998976 101859328 682139648 0x7ffffffff 0x20820 0x228a1 6 Ls150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os150 : rs150.all (fs150 6) = true := by decide +kernel
lemma s150 : SubRefuteFrom 783998976 (inpA 3839) 6 := prove_submatAS cs150 (bc s141 (bc s148 (bc s149 ball_nil))) os150
abbrev Ls151 : List (ℕ × ℕ) := [(238608384,4)]
abbrev Is151 : List W := mkInpwA 255651840 118509568 Ls151 (inpA 3839)
abbrev fs151 (k : ℕ) (s : St) : Bool := !noptF 255651840 118509568 137142272 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs151 : List St := (Is151.sublists.filter (okRoot 0xfffffffff 0x20 0x21 5)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs151 : checkNodeS 255651840 118509568 137142272 0xfffffffff 0x20 0x21 5 Ls151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os151 : rs151.all (fs151 5) = true := by decide +kernel
lemma s151 : SubRefuteFrom 255651840 (inpA 3839) 5 := prove_submatAS cs151 (bc s148 ball_nil) os151
lemma s151_a732 : SubRefuteFrom 255651840 (inpA 732) 5 :=
  subRefuteFrom_mono (by decide +kernel) s151
lemma s152 : SubRefuteFrom 766955520 (inpA 3839) 5 :=
  transportA [(28,29),(25,29),(22,23),(19,23),(17,29),(16,29),(15,27),(14,26),(13,29),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151_a732
abbrev Ls153 : List (ℕ × ℕ) := [(664694784,7),(783998976,7),(255651840,6),(766955520,6),(238608384,4),(749912064,4)]
abbrev Is153 : List W := mkInpwA 801042432 118640640 Ls153 (inpA 3839)
abbrev fs153 (k : ℕ) (s : St) : Bool := !noptF 801042432 118640640 682401792 0xffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs153 : List St := (Is153.sublists.filter (okRoot 0xffffffffffffff 0x820820820 0x9248a2861 8)).map (fun l => ⟨0, Nat.sub 0x9248a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs153 : checkNodeS 801042432 118640640 682401792 0xffffffffffffff 0x820820820 0x9248a2861 8 Ls153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os153 : rs153.all (fs153 8) = true := by decide +kernel
lemma s153 : SubRefuteFrom 801042432 (inpA 3839) 8 := prove_submatAS cs153 (bc s142 (bc s150 (bc s151 (bc s152 (bc s148 (bc s149 ball_nil)))))) os153
abbrev Ls154 : List (ℕ × ℕ) := [(647651328,5)]
abbrev Is154 : List W := mkInpwA 647653760 101861760 Ls154 (inpA 3839)
abbrev fs154 (k : ℕ) (s : St) : Bool := !noptF 647653760 101861760 545792000 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs154 : List St := (Is154.sublists.filter (okRoot 0xffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs154 : checkNodeS 647653760 101861760 545792000 0xffffffff 0x20 0x20 5 Ls154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os154 : rs154.all (fs154 5) = true := by decide +kernel
lemma s154 : SubRefuteFrom 647653760 (inpA 3839) 5 := prove_submatAS cs154 (bc s141 ball_nil) os154
abbrev Ls155 : List (ℕ × ℕ) := []
abbrev Is155 : List W := mkInpwA 771943296 100813696 Ls155 (inpA 3839)
abbrev fs155 (k : ℕ) (s : St) : Bool := !noptF 771943296 100813696 671129600 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs155 : List St := (Is155.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs155 : checkNodeS 771943296 100813696 671129600 0xffffffff 0 0 5 Ls155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os155 : rs155.all (fs155 5) = true := by decide +kernel
lemma s155 : SubRefuteFrom 771943296 (inpA 3839) 5 := prove_submatAS cs155 ball_nil os155
abbrev Ls156 : List (ℕ × ℕ) := [(783998976,7),(647653760,6),(771943296,6)]
abbrev Is156 : List W := mkInpwA 784001920 101862272 Ls156 (inpA 3839)
abbrev fs156 (k : ℕ) (s : St) : Bool := !noptF 784001920 101862272 682139648 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs156 : List St := (Is156.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs156 : checkNodeS 784001920 101862272 682139648 0x7fffffffffffffff 0x20820 0x21860 7 Ls156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os156 : rs156.all (fs156 7) = true := by decide +kernel
lemma s156 : SubRefuteFrom 784001920 (inpA 3839) 7 := prove_submatAS cs156 (bc s150 (bc s154 (bc s155 ball_nil))) os156
abbrev Ls157 : List (ℕ × ℕ) := []
abbrev Is157 : List W := mkInpwA 119304640 118510016 Ls157 (inpA 3839)
abbrev fs157 (k : ℕ) (s : St) : Bool := !noptF 119304640 118510016 794624 0x7ffffff 0 k s.ls s.pz s.ws
abbrev rs157 : List St := (Is157.sublists.filter (okRoot 0x7ffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs157 : checkNodeS 119304640 118510016 794624 0x7ffffff 0 0 4 Ls157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os157 : rs157.all (fs157 4) = true := by decide +kernel
lemma s157 : SubRefuteFrom 119304640 (inpA 3839) 4 := prove_submatAS cs157 ball_nil os157
lemma s157_a222 : SubRefuteFrom 119304640 (inpA 222) 4 :=
  subRefuteFrom_mono (by decide +kernel) s157
lemma s158 : SubRefuteFrom 630610240 (inpA 3839) 4 :=
  transportA [(28,29),(27,29),(25,29),(22,23),(21,23),(19,23),(17,29),(16,29),(15,29),(14,26),(13,29),(12,24),(10,11),(9,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157_a222
abbrev Ls159 : List (ℕ × ℕ) := [(664694784,7),(647653760,6),(119304640,5),(630610240,5)]
abbrev Is159 : List W := mkInpwA 664697280 118643136 Ls159 (inpA 3839)
abbrev fs159 (k : ℕ) (s : St) : Bool := !noptF 664697280 118643136 546054144 0x7fffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs159 : List St := (Is159.sublists.filter (okRoot 0x7fffffffffffff 0x820820 0x8a2860 7)).map (fun l => ⟨0, Nat.sub 0x8a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs159 : checkNodeS 664697280 118643136 546054144 0x7fffffffffffff 0x820820 0x8a2860 7 Ls159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os159 : rs159.all (fs159 7) = true := by decide +kernel
lemma s159 : SubRefuteFrom 664697280 (inpA 3839) 7 := prove_submatAS cs159 (bc s142 (bc s154 (bc s157 (bc s158 ball_nil)))) os159
abbrev Ls160 : List (ℕ × ℕ) := [(255651840,6)]
abbrev Is160 : List W := mkInpwA 255652800 118510528 Ls160 (inpA 3839)
abbrev fs160 (k : ℕ) (s : St) : Bool := !noptF 255652800 118510528 137142272 0xfffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs160 : List St := (Is160.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs160 : checkNodeS 255652800 118510528 137142272 0xfffffffffffffff 0x20 0x20 6 Ls160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os160 : rs160.all (fs160 6) = true := by decide +kernel
lemma s160 : SubRefuteFrom 255652800 (inpA 3839) 6 := prove_submatAS cs160 (bc s151 ball_nil) os160
lemma s160_a734 : SubRefuteFrom 255652800 (inpA 734) 6 :=
  subRefuteFrom_mono (by decide +kernel) s160
lemma s161 : SubRefuteFrom 766958400 (inpA 3839) 6 :=
  transportA [(28,29),(25,29),(22,23),(19,23),(17,29),(16,29),(15,27),(14,26),(13,29),(12,24),(10,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s160_a734
abbrev Ls162 : List (ℕ × ℕ) := [(801042432,9),(784001920,8),(664697280,8),(255652800,7),(766958400,7),(771943296,6),(119304640,5),(630610240,5)]
abbrev Is162 : List W := mkInpwA 801045440 118643648 Ls162 (inpA 3839)
abbrev fs162 (k : ℕ) (s : St) : Bool := !noptF 801045440 118643648 682401792 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs162 : List St := (Is162.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820 0x9248e28a1860 9)).map (fun l => ⟨0, Nat.sub 0x9248e28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs162 : checkNodeS 801045440 118643648 682401792 0xffffffffffffffffffffffff 0x820820820820 0x9248e28a1860 9 Ls162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os162 : rs162.all (fs162 9) = true := by decide +kernel
lemma s162 : SubRefuteFrom 801045440 (inpA 3839) 9 := prove_submatAS cs162 (bc s153 (bc s156 (bc s159 (bc s160 (bc s161 (bc s155 (bc s157 (bc s158 ball_nil)))))))) os162
lemma s165 : SubRefuteFrom 630458725 (inpA 3839) 7 :=
  transportA [(28,29),(22,23),(11,29),(10,29),(8,24),(6,26),(5,23),(4,23),(2,18),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32_a1307
lemma s146 : SubRefuteFrom 637689894 INP_ALL 5 :=
  transportA [(28,29),(27,28),(26,27),(25,26),(23,25),(22,29),(21,23),(20,22),(19,26),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(11,25),(10,29),(9,11),(8,10),(7,26),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s166 : SubRefuteFrom 637536678 INP_ALL 4 :=
  transportA [(28,29),(27,28),(26,29),(25,27),(22,25),(21,23),(20,22),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,29),(10,29),(9,14),(8,11),(7,13),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls167 : List (ℕ × ℕ) := [(637689894,6),(637536678,5)]
abbrev Is167 : List W := mkInpwA 637692326 100813216 Ls167 INP_ALL
abbrev fs167 (k : ℕ) (s : St) : Bool := !noptF 637692326 100813216 536879110 0xffffffff 0x820 k s.ls s.pz s.ws
abbrev rs167 : List St := (Is167.sublists.filter (okRoot 0xffffffff 0x820 0x860 6)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs167 : checkNodeS 637692326 100813216 536879110 0xffffffff 0x820 0x860 6 Ls167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os167 : rs167.all (fs167 6) = true := by decide +kernel
lemma s167 : SubRefuteFrom 637692326 INP_ALL 6 := prove_submatAS cs167 (bc s146 (bc s166 ball_nil)) os167
abbrev Ls168 : List (ℕ × ℕ) := [(637692326,7),(647495718,6)]
abbrev Is168 : List W := mkInpwA 647653798 101861792 Ls168 INP_ALL
abbrev fs168 (k : ℕ) (s : St) : Bool := !noptF 647653798 101861792 545792006 0x3fffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs168 : List St := (Is168.sublists.filter (okRoot 0x3fffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs168 : checkNodeS 647653798 101861792 545792006 0x3fffffffffffff 0x820 0x860 7 Ls168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os168 : rs168.all (fs168 7) = true := by decide +kernel
lemma s168 : SubRefuteFrom 647653798 INP_ALL 7 := prove_submatAS cs168 (bc s167 (bc s12 ball_nil)) os168
lemma s169 : SubRefuteFrom 1835463 (inpA 3839) 5 :=
  transportA [(19,21),(7,9),(6,8),(3,19),(2,18),(1,3),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s143 : SubRefuteFrom 119275527 (inpA 3839) 5 :=
  transportA [(25,26),(24,25),(23,24),(22,26),(21,25),(19,25),(17,24),(16,26),(15,25),(14,24),(13,26),(12,25),(11,24),(10,26),(9,25),(8,24),(7,26),(6,26),(3,19),(2,18),(1,3),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s144 : SubRefuteFrom 1863687 (inpA 3839) 5 :=
  transportA [(21,22),(20,21),(19,21),(18,21),(14,19),(13,18),(12,19),(11,12),(10,18),(9,19),(8,12),(7,19),(4,19),(3,4),(2,13),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a1411
abbrev Ls170 : List (ℕ × ℕ) := [(1835463,6),(119275527,6),(1863687,6),(119304640,5)]
abbrev Is170 : List W := mkInpwA 119304647 118510017 Ls170 (inpA 3839)
abbrev fs170 (k : ℕ) (s : St) : Bool := !noptF 119304647 118510017 794630 0x3ffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs170 : List St := (Is170.sublists.filter (okRoot 0x3ffffffffffff 0x820820 0x8a1861 7)).map (fun l => ⟨0, Nat.sub 0x8a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs170 : checkNodeS 119304647 118510017 794630 0x3ffffffffffff 0x820820 0x8a1861 7 Ls170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os170 : rs170.all (fs170 7) = true := by decide +kernel
lemma s170 : SubRefuteFrom 119304647 (inpA 3839) 7 := prove_submatAS cs170 (bc s169 (bc s143 (bc s144 (bc s157 ball_nil)))) os170
lemma s171 : SubRefuteFrom 11537196 (inpA 3839) 5 :=
  transportA [(22,23),(19,23),(18,23),(10,11),(8,11),(7,8),(6,8),(5,20),(4,20),(3,21),(2,23),(1,20),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s172 : SubRefuteFrom 3408717 (inpA 3839) 5 :=
  transportA [(6,8),(3,21),(2,18),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s173 : SubRefuteFrom 738200364 (inpA 3839) 5 :=
  transportA [(28,29),(25,29),(24,27),(23,26),(22,29),(21,27),(20,26),(19,29),(18,29),(10,11),(8,11),(7,8),(6,8),(5,26),(4,26),(3,27),(2,29),(1,26),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
abbrev Ls174 : List (ℕ × ℕ) := [(664694823,10),(801045440,10),(630458725,8),(647653798,8),(784001920,8),(119304647,8),(11537196,6),(3408717,6),(738200364,6),(255652800,7)]
abbrev Is174 : List W := mkInpwA 801045487 118643681 Ls174 (inpA 3839)
abbrev fs174 (k : ℕ) (s : St) : Bool := !noptF 801045487 118643681 682401806 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs174 : List St := (Is174.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9259658e38e3861 11)).map (fun l => ⟨0, Nat.sub 0x9259658e38e3861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs174 : checkNodeS 801045487 118643681 682401806 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9259658e38e3861 11 Ls174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os174 : rs174.all (fs174 11) = true := by decide +kernel
lemma s168_a3839 : SubRefuteFrom 647653798 (inpA 3839) 7 :=
  subRefuteFrom_mono (by decide +kernel) s168
lemma s174 : SubRefuteFrom 801045487 (inpA 3839) 11 := prove_submatAS cs174 (bc s147 (bc s162 (bc s165 (bc s168_a3839 (bc s156 (bc s170 (bc s171 (bc s172 (bc s173 (bc s160 ball_nil)))))))))) os174
lemma s175 : SubRefuteFrom 7635468288 (inpA 3839) 5 :=
  transportA [(31,32),(30,31),(29,30),(28,32),(27,31),(26,32),(25,30),(24,25),(23,24),(22,26),(21,31),(20,30),(19,26),(18,32),(17,18),(16,20),(15,25),(14,24),(13,19),(12,26),(11,18),(10,20),(9,25),(8,24),(7,19),(6,26),(5,18),(4,20),(3,19),(2,18),(1,20),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s176 : SubRefuteFrom 39738298368 (inpA 3839) 5 :=
  transportA [(34,35),(33,35),(31,35),(29,32),(28,35),(27,30),(26,32),(25,35),(24,30),(23,30),(22,32),(21,35),(20,30),(19,23),(18,32),(17,18),(16,20),(15,17),(13,23),(12,14),(11,18),(10,20),(9,17),(8,12),(7,23),(6,14),(5,18),(4,20),(3,23),(2,18),(1,20),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35_a779
lemma s177 : SubRefuteFrom 7518056448 (inpA 3839) 5 :=
  transportA [(30,32),(29,30),(28,31),(27,32),(26,30),(25,31),(24,32),(23,30),(22,31),(21,32),(20,31),(19,32),(18,19),(17,30),(16,18),(15,19),(14,31),(13,30),(12,31),(11,13),(10,18),(9,19),(8,12),(7,30),(6,31),(5,13),(4,19),(3,31),(2,13),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a1411
lemma s178 : SubRefuteFrom 40358903808 (inpA 3839) 5 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(30,35),(28,30),(27,32),(26,29),(25,35),(23,24),(22,26),(21,30),(20,26),(19,32),(18,35),(17,29),(16,18),(15,23),(14,24),(13,30),(12,35),(11,29),(10,18),(9,23),(8,24),(7,30),(6,35),(5,29),(4,23),(3,35),(2,29),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a1411
lemma s179 : SubRefuteFrom 41439879168 INP_ALL 4 :=
  transportA [(34,35),(33,34),(32,33),(31,35),(28,29),(27,29),(26,29),(25,29),(24,26),(23,25),(22,29),(21,26),(20,25),(19,29),(18,26),(17,26),(16,25),(15,29),(14,29),(13,29),(12,17),(11,14),(10,13),(9,17),(8,17),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls180 : List (ℕ × ℕ) := [(664694784,7),(7635468288,6),(39738298368,6),(7518056448,6),(40358903808,6),(647651328,5),(41439879168,5)]
abbrev Is180 : List W := mkInpwA 42540625920 1192382464 Ls180 (inpA 3839)
abbrev fs180 (k : ℕ) (s : St) : Bool := !noptF 42540625920 1192382464 41348243456 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs180 : List St := (Is180.sublists.filter (okRoot 0xffffffffffffffff 0x20820820820 0x238e28a28a1 8)).map (fun l => ⟨0, Nat.sub 0x238e28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs180 : checkNodeS 42540625920 1192382464 41348243456 0xffffffffffffffff 0x20820820820 0x238e28a28a1 8 Ls180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os180 : rs180.all (fs180 8) = true := by decide +kernel
lemma s179_a3839 : SubRefuteFrom 41439879168 (inpA 3839) 4 :=
  subRefuteFrom_mono (by decide +kernel) s179
lemma s180 : SubRefuteFrom 42540625920 (inpA 3839) 8 := prove_submatAS cs180 (bc s142 (bc s175 (bc s176 (bc s177 (bc s178 (bc s141 (bc s179_a3839 ball_nil))))))) os180
lemma s181 : SubRefuteFrom 39738146853 (inpA 3839) 6 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(29,35),(28,32),(27,30),(26,35),(25,32),(24,30),(22,35),(21,32),(20,35),(19,30),(18,35),(17,23),(16,18),(15,30),(14,23),(13,18),(12,30),(11,23),(10,18),(9,30),(8,23),(7,23),(6,23),(5,23),(4,23),(3,35),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a1603
abbrev Ls182 : List (ℕ × ℕ) := [(647495718,6)]
abbrev Is182 : List W := mkInpwA 41449685030 101711904 Ls182 (inpA 3839)
abbrev fs182 (k : ℕ) (s : St) : Bool := !noptF 41449685030 101711904 41347973126 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs182 : List St := (Is182.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs182 : checkNodeS 41449685030 101711904 41347973126 0xffffffff 0x20 0x20 6 Ls182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os182 : rs182.all (fs182 6) = true := by decide +kernel
lemma s12_a3839 : SubRefuteFrom 647495718 (inpA 3839) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
lemma s182 : SubRefuteFrom 41449685030 (inpA 3839) 6 := prove_submatAS cs182 (bc s12_a3839 ball_nil) os182
lemma s183 : SubRefuteFrom 40812306470 (inpA 3839) 6 :=
  transportA [(34,35),(33,35),(32,35),(31,35),(30,32),(29,31),(28,35),(27,32),(26,35),(25,35),(24,35),(22,24),(21,31),(20,22),(18,35),(17,21),(16,18),(15,16),(14,15),(13,35),(12,35),(11,35),(10,35),(9,35),(8,35),(7,35),(6,35),(4,35),(3,35),(2,17),(1,23),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131_a2761
lemma s185 : SubRefuteFrom 41439879206 INP_ALL 6 :=
  transportA [(34,35),(32,34),(31,33),(28,29),(27,29),(26,29),(25,26),(24,25),(23,29),(22,26),(21,25),(16,17),(14,16),(13,15),(11,26),(10,29),(9,25),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls186 : List (ℕ × ℕ) := [(664694823,10),(42540625920,9),(39738146853,7),(41449685030,7),(40812306470,7),(41439879206,7),(7518056448,6),(40358903808,6)]
abbrev Is186 : List W := mkInpwA 42540625959 1192382497 Ls186 (inpA 3839)
abbrev fs186 (k : ℕ) (s : St) : Bool := !noptF 42540625959 1192382497 41348243462 0xfffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs186 : List St := (Is186.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820 0x9248e38e3860 10)).map (fun l => ⟨0, Nat.sub 0x9248e38e3860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs186 : checkNodeS 42540625959 1192382497 41348243462 0xfffffffffffffffffffffffff 0x820820820820 0x9248e38e3860 10 Ls186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os186 : rs186.all (fs186 10) = true := by decide +kernel
lemma s185_a3839 : SubRefuteFrom 41439879206 (inpA 3839) 6 :=
  subRefuteFrom_mono (by decide +kernel) s185
lemma s186 : SubRefuteFrom 42540625959 (inpA 3839) 10 := prove_submatAS cs186 (bc s147 (bc s180 (bc s181 (bc s182 (bc s183 (bc s185_a3839 (bc s177 (bc s178 ball_nil)))))))) os186
lemma s167_a2455 : SubRefuteFrom 637692326 (inpA 2455) 6 :=
  subRefuteFrom_mono (by decide +kernel) s167
lemma s188 : SubRefuteFrom 630607909 INP_ALL 6 :=
  transportA [(24,25),(23,26),(22,26),(21,26),(20,24),(19,26),(18,29),(17,26),(16,24),(15,17),(14,24),(13,29),(12,17),(11,14),(10,12),(9,17),(8,12),(7,17),(5,20),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s189 : SubRefuteFrom 3461133 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,19),(17,20),(16,20),(15,17),(14,16),(13,18),(12,13),(11,12),(10,18),(9,11),(8,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s190 : SubRefuteFrom 738377772 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(26,28),(16,26),(15,16),(14,29),(13,29),(11,14),(10,26),(9,11),(8,10),(7,26),(6,9),(5,8),(4,7),(3,6),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls191 : List (ℕ × ℕ) := [(630607909,7),(766771245,7),(3461133,5),(738377772,5)]
abbrev Is191 : List W := mkInpwA 766955565 85086241 Ls191 INP_ALL
abbrev fs191 (k : ℕ) (s : St) : Bool := !noptF 766955565 85086241 681869324 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs191 : List St := (Is191.sublists.filter (okRoot 0xffffffffffffffff 0x820820 0x8a2820 7)).map (fun l => ⟨0, Nat.sub 0x8a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs191 : checkNodeS 766955565 85086241 681869324 0xffffffffffffffff 0x820820 0x8a2820 7 Ls191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os191 : rs191.all (fs191 7) = true := by decide +kernel
lemma s191 : SubRefuteFrom 766955565 INP_ALL 7 := prove_submatAS cs191 (bc s188 (bc s134 (bc s189 (bc s190 ball_nil)))) os191
lemma s192 : SubRefuteFrom 39738146853 INP_ALL 5 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(29,35),(28,32),(27,30),(26,32),(25,30),(23,32),(20,30),(19,35),(18,19),(5,20),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
abbrev Ls193 : List (ℕ × ℕ) := [(39738146853,6)]
abbrev Is193 : List W := mkInpwA 39738298405 1074941985 Ls193 INP_ALL
abbrev fs193 (k : ℕ) (s : St) : Bool := !noptF 39738298405 1074941985 38663356420 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs193 : List St := (Is193.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs193 : checkNodeS 39738298405 1074941985 38663356420 0x7ffffffff 0x20 0x20 6 Ls193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os193 : rs193.all (fs193 6) = true := by decide +kernel
lemma s193 : SubRefuteFrom 39738298405 INP_ALL 6 := prove_submatAS cs193 (bc s192 ball_nil) os193
lemma s194 : SubRefuteFrom 11714604 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22),(16,20),(15,16),(14,23),(13,23),(11,14),(10,20),(9,11),(8,10),(7,20),(6,9),(5,8),(4,7),(3,6),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s195 : SubRefuteFrom 13962104832 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,33),(30,31),(21,32),(20,32),(19,20),(18,32),(17,18),(16,20),(15,30),(14,18),(13,32),(12,30),(11,12),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s196 : SubRefuteFrom 44034330624 INP_ALL 3 :=
  transportA [(34,35),(33,34),(31,32),(30,31),(23,30),(22,30),(21,35),(20,30),(19,35),(18,33),(17,35),(16,30),(15,30),(14,17),(13,33),(12,35),(11,12),(10,15),(9,30),(8,17),(7,33),(6,35),(5,30),(4,33),(3,35),(2,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s197 : SubRefuteFrom 47244820524 INP_ALL 3 :=
  transportA [(33,34),(16,17),(15,17),(14,17),(13,15),(12,14),(11,17),(10,15),(9,14),(8,14),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls198 : List (ℕ × ℕ) := [(39738298405,7),(39738146853,6),(11714604,5),(13962104832,5),(44034330624,4),(47244820524,4)]
abbrev Is198 : List W := mkInpwA 48330362925 1074941985 Ls198 INP_ALL
abbrev fs198 (k : ℕ) (s : St) : Bool := !noptF 48330362925 1074941985 47255420940 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs198 : List St := (Is198.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x8e38a2860 7)).map (fun l => ⟨0, Nat.sub 0x8e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs198 : checkNodeS 48330362925 1074941985 47255420940 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Ls198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os198 : rs198.all (fs198 7) = true := by decide +kernel
lemma s198 : SubRefuteFrom 48330362925 INP_ALL 7 := prove_submatAS cs198 (bc s193 (bc s192 (bc s194 (bc s195 (bc s196 (bc s197 ball_nil)))))) os198
lemma s200 : SubRefuteFrom 771940398 INP_ALL 6 :=
  transportA [(33,34),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(24,25),(23,25),(22,25),(21,26),(20,22),(19,21),(18,20),(17,19),(16,26),(15,29),(14,19),(13,18),(12,16),(11,17),(10,29),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s201 : SubRefuteFrom 187432971 INP_ALL 3 :=
  transportA [(34,35),(33,35),(32,33),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,26),(21,24),(20,24),(19,27),(18,25),(17,24),(16,27),(15,25),(14,24),(13,27),(12,25),(11,24),(10,27),(9,25),(8,25),(4,5),(3,5),(2,4),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s202 : SubRefuteFrom 238551054 INP_ALL 3 :=
  transportA [(33,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(21,25),(20,26),(19,27),(18,25),(17,26),(16,27),(15,25),(14,26),(13,27),(12,25),(11,26),(10,27),(9,25),(8,25),(5,20),(4,21),(3,5),(2,19),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls203 : List (ℕ × ℕ) := [(221511693,5),(187432971,4),(238551054,4)]
abbrev Is203 : List W := mkInpwA 255590415 118489089 Ls203 (inpA 3583)
abbrev fs203 (k : ℕ) (s : St) : Bool := !noptF 255590415 118489089 137101326 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs203 : List St := (Is203.sublists.filter (okRoot 0x7ffffffff 0x20820 0x228a1 6)).map (fun l => ⟨0, Nat.sub 0x228a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs203 : checkNodeS 255590415 118489089 137101326 0x7ffffffff 0x20820 0x228a1 6 Ls203 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os203 : rs203.all (fs203 6) = true := by decide +kernel
lemma s202_a3583 : SubRefuteFrom 238551054 (inpA 3583) 3 :=
  subRefuteFrom_mono (by decide +kernel) s202
lemma s201_a3583 : SubRefuteFrom 187432971 (inpA 3583) 3 :=
  subRefuteFrom_mono (by decide +kernel) s201
lemma s129_a3583 : SubRefuteFrom 221511693 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s129
lemma s203 : SubRefuteFrom 255590415 (inpA 3583) 6 := prove_submatAS cs203 (bc s129_a3583 (bc s201_a3583 (bc s202_a3583 ball_nil))) os203
lemma s203_a473 : SubRefuteFrom 255590415 (inpA 473) 6 :=
  subRefuteFrom_mono (by decide +kernel) s203
lemma s207 : SubRefuteFrom 16361717760 (inpA 3583) 6 :=
  transportA [(31,33),(30,32),(29,31),(28,30),(24,26),(23,33),(22,32),(21,33),(20,30),(19,31),(18,32),(17,19),(16,20),(15,21),(14,18),(13,19),(12,20),(11,21),(10,18),(9,19),(8,20),(7,21),(6,18),(5,19),(4,20),(3,21),(2,18),(1,19),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s203_a473
lemma s209 : SubRefuteFrom 48330362880 (inpA 3583) 6 :=
  transportA [(34,35),(33,35),(31,33),(29,35),(28,32),(27,33),(26,30),(25,35),(24,32),(23,35),(22,35),(21,33),(20,30),(19,35),(18,32),(17,23),(16,23),(15,21),(14,18),(13,23),(12,20),(11,21),(10,18),(9,23),(8,20),(7,21),(6,18),(5,23),(4,20),(3,21),(2,18),(1,23),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s203_a473
lemma s210 : SubRefuteFrom 15267323904 INP_ALL 3 :=
  transportA [(34,35),(33,35),(32,34),(31,34),(25,27),(24,25),(23,26),(22,27),(21,25),(20,26),(19,27),(18,25),(17,26),(16,27),(15,25),(14,25),(13,15),(12,13),(11,26),(10,27),(9,14),(8,25),(7,15),(6,13),(5,14),(4,15),(3,13),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s211 : SubRefuteFrom 187478016 INP_ALL 3 :=
  transportA [(34,35),(33,35),(32,33),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,26),(21,24),(20,24),(19,27),(18,25),(17,24),(16,27),(14,25),(13,15),(12,13),(11,24),(10,27),(9,12),(8,25),(7,15),(6,13),(5,12),(4,15),(3,13),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s199 : SubRefuteFrom 234938382 INP_ALL 3 :=
  transportA [(33,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(15,25),(14,26),(13,27),(12,25),(11,26),(10,27),(9,25),(8,25),(5,14),(4,15),(3,5),(2,13),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls212 : List (ℕ × ℕ) := [(766955565,8),(48330362925,8),(766771245,7),(771940398,7),(255590415,7),(16361717760,7),(48330362880,7),(15267323904,4),(3461133,5),(738377772,5),(187478016,4),(234938382,4)]
abbrev Is212 : List W := mkInpwA 51266908207 1192382497 Ls212 (inpA 3583)
abbrev fs212 (k : ℕ) (s : St) : Bool := !noptF 51266908207 1192382497 50074525710 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs212 : List St := (Is212.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x9a69659a38e38e38a2 10)).map (fun l => ⟨0, Nat.sub 0x9a69659a38e38e38a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs212 : checkNodeS 51266908207 1192382497 50074525710 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x9a69659a38e38e38a2 10 Ls212 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js212_0 : (rs212.take 5).all (fs212 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js212_1 : (rs212.drop 5).all (fs212 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os212 : rs212.all (fs212 10) = true :=
  all_first rs212 (fs212 10) 5 js212_0 js212_1
lemma s199_a3583 : SubRefuteFrom 234938382 (inpA 3583) 3 :=
  subRefuteFrom_mono (by decide +kernel) s199
lemma s211_a3583 : SubRefuteFrom 187478016 (inpA 3583) 3 :=
  subRefuteFrom_mono (by decide +kernel) s211
lemma s190_a3583 : SubRefuteFrom 738377772 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s190
lemma s189_a3583 : SubRefuteFrom 3461133 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s189
lemma s210_a3583 : SubRefuteFrom 15267323904 (inpA 3583) 3 :=
  subRefuteFrom_mono (by decide +kernel) s210
lemma s200_a3583 : SubRefuteFrom 771940398 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s200
lemma s134_a3583 : SubRefuteFrom 766771245 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s134
lemma s198_a3583 : SubRefuteFrom 48330362925 (inpA 3583) 7 :=
  subRefuteFrom_mono (by decide +kernel) s198
lemma s191_a3583 : SubRefuteFrom 766955565 (inpA 3583) 7 :=
  subRefuteFrom_mono (by decide +kernel) s191
lemma s212 : SubRefuteFrom 51266908207 (inpA 3583) 10 := prove_submatAS cs212 (bc s191_a3583 (bc s198_a3583 (bc s134_a3583 (bc s200_a3583 (bc s203 (bc s207 (bc s209 (bc s210_a3583 (bc s189_a3583 (bc s190_a3583 (bc s211_a3583 (bc s199_a3583 ball_nil)))))))))))) os212
lemma s204 : SubRefuteFrom 14180155392 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,33),(30,31),(27,30),(25,30),(24,32),(23,26),(22,30),(21,24),(20,30),(19,32),(18,30),(17,26),(16,20),(15,24),(14,18),(13,32),(12,30),(11,24),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls213 : List (ℕ × ℕ) := [(14180155392,5)]
abbrev Is213 : List W := mkInpwA 14180156224 1158677312 Ls213 INP_ALL
abbrev fs213 (k : ℕ) (s : St) : Bool := !noptF 14180156224 1158677312 13021478912 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs213 : List St := (Is213.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs213 : checkNodeS 14180156224 1158677312 13021478912 0x7ffffffff 0x20 0x20 5 Ls213 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os213 : rs213.all (fs213 5) = true := by decide +kernel
lemma s213 : SubRefuteFrom 14180156224 INP_ALL 5 := prove_submatAS cs213 (bc s204 ball_nil) os213
abbrev Ls214 : List (ℕ × ℕ) := [(16361717760,7),(14180156224,6)]
abbrev Is214 : List W := mkInpwA 16361718720 1192231872 Ls214 (inpA 3583)
abbrev fs214 (k : ℕ) (s : St) : Bool := !noptF 16361718720 1192231872 15169486848 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs214 : List St := (Is214.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs214 : checkNodeS 16361718720 1192231872 15169486848 0x7fffffffffffffff 0x820 0x860 7 Ls214 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os214 : rs214.all (fs214 7) = true := by decide +kernel
lemma s213_a3583 : SubRefuteFrom 14180156224 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s213
lemma s214 : SubRefuteFrom 16361718720 (inpA 3583) 7 := prove_submatAS cs214 (bc s207 (bc s213_a3583 ball_nil)) os214
lemma s214_a506 : SubRefuteFrom 16361718720 (inpA 506) 7 :=
  subRefuteFrom_mono (by decide +kernel) s214
lemma s216 : SubRefuteFrom 48330365760 (inpA 3583) 7 :=
  transportA [(34,35),(31,35),(26,27),(23,27),(22,26),(19,23),(17,25),(16,24),(15,22),(14,19),(13,16),(12,13),(10,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s214_a506
lemma s213_a890 : SubRefuteFrom 14180156224 (inpA 890) 5 :=
  subRefuteFrom_mono (by decide +kernel) s213
lemma s217 : SubRefuteFrom 738380588 INP_ALL 5 :=
  transportA [(31,33),(30,31),(29,32),(28,31),(27,30),(26,28),(25,30),(23,28),(22,25),(21,22),(20,24),(19,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,13),(8,11),(7,12),(6,8),(5,10),(4,7),(3,6),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls218 : List (ℕ × ℕ) := [(637692326,7),(771940398,7),(738380588,6)]
abbrev Is218 : List W := mkInpwA 771943342 100813728 Ls218 INP_ALL
abbrev fs218 (k : ℕ) (s : St) : Bool := !noptF 771943342 100813728 671129614 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs218 : List St := (Is218.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21820 7)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs218 : checkNodeS 771943342 100813728 671129614 0x7fffffffffffffff 0x20820 0x21820 7 Ls218 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os218 : rs218.all (fs218 7) = true := by decide +kernel
lemma s218 : SubRefuteFrom 771943342 INP_ALL 7 := prove_submatAS cs218 (bc s167 (bc s200 (bc s217 ball_nil))) os218
abbrev Ls219 : List (ℕ × ℕ) := [(51266908207,11),(16361718720,8),(48330365760,8),(771943342,8)]
abbrev Is219 : List W := mkInpwA 51266911215 1192385505 Ls219 (inpA 3583)
abbrev fs219 (k : ℕ) (s : St) : Bool := !noptF 51266911215 1192385505 50074525710 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs219 : List St := (Is219.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x8e38e0 11)).map (fun l => ⟨0, Nat.sub 0x8e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs219 : checkNodeS 51266911215 1192385505 50074525710 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820 0x8e38e0 11 Ls219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os219 : rs219.all (fs219 11) = true := by decide +kernel
lemma s218_a3583 : SubRefuteFrom 771943342 (inpA 3583) 7 :=
  subRefuteFrom_mono (by decide +kernel) s218
lemma s219 : SubRefuteFrom 51266911215 (inpA 3583) 11 := prove_submatAS cs219 (bc s212 (bc s214 (bc s216 (bc s218_a3583 ball_nil)))) os219
lemma s362 : SubRefuteFrom 460062747 (inpA 3583) 6 :=
  transportA [(26,28),(20,22),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s203_a473
lemma s38 : SubRefuteFrom 425985600 INP_ALL 5 :=
  transportA [(27,29),(24,25),(21,23),(18,19),(9,11),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s253 : SubRefuteFrom 425984025 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,26),(24,25),(22,28),(21,22),(20,28),(19,22),(17,28),(16,22),(15,18),(14,18),(13,18),(11,24),(10,18),(9,11),(8,10),(7,8),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls368 : List (ℕ × ℕ) := [(443025050,7),(460062747,7),(425985600,6),(6555225,6),(425984025,5),(187432971,4)]
abbrev Is368 : List W := mkInpwA 460064475 322962113 Ls368 (inpA 3583)
abbrev fs368 (k : ℕ) (s : St) : Bool := !noptF 460064475 322962113 137102362 0xffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs368 : List St := (Is368.sublists.filter (okRoot 0xffffffffffffffff 0x820820820 0x9238a2861 8)).map (fun l => ⟨0, Nat.sub 0x9238a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs368 : checkNodeS 460064475 322962113 137102362 0xffffffffffffffff 0x820820820 0x9238a2861 8 Ls368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os368 : rs368.all (fs368 8) = true := by decide +kernel
lemma s253_a3583 : SubRefuteFrom 425984025 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s253
lemma s39_a3583 : SubRefuteFrom 6555225 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s39
lemma s38_a3583 : SubRefuteFrom 425985600 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s38
lemma s105_a3583 : SubRefuteFrom 443025050 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s105
lemma s368 : SubRefuteFrom 460064475 (inpA 3583) 8 := prove_submatAS cs368 (bc s105_a3583 (bc s362 (bc s38_a3583 (bc s39_a3583 (bc s253_a3583 (bc s201_a3583 ball_nil)))))) os368
lemma s368_a1243 : SubRefuteFrom 460064475 (inpA 1243) 8 :=
  subRefuteFrom_mono (by decide +kernel) s368
lemma s228 : SubRefuteFrom 61218463296 (inpA 3583) 8 :=
  transportA [(32,35),(31,34),(30,34),(29,33),(28,35),(27,30),(26,34),(25,33),(24,34),(20,23),(19,23),(17,33),(16,35),(15,30),(14,33),(13,35),(12,34),(11,33),(8,30),(7,11),(5,35),(4,34),(3,33),(2,30),(1,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s368_a1243
lemma s226 : SubRefuteFrom 6657600 INP_ALL 5 :=
  transportA [(27,29),(26,28),(25,26),(24,27),(23,26),(21,26),(20,25),(19,24),(18,24),(17,23),(16,20),(15,19),(14,17),(13,14),(12,13),(9,11),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s227 : SubRefuteFrom 26850100800 INP_ALL 5 :=
  transportA [(32,34),(31,33),(30,33),(29,34),(28,30),(27,33),(26,30),(25,33),(23,34),(22,23),(21,30),(20,30),(19,33),(18,19),(10,22),(9,18),(8,22),(7,18),(6,21),(5,22),(4,18),(3,21),(2,18),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s229 : SubRefuteFrom 469878528 INP_ALL 4 :=
  transportA [(27,29),(21,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls230 : List (ℕ × ℕ) := [(6657600,6),(425985600,6),(26850100800,6),(14180155392,5),(469878528,5)]
abbrev Is230 : List W := mkInpwA 31632774976 1431393088 Ls230 (inpA 3583)
abbrev fs230 (k : ℕ) (s : St) : Bool := !noptF 31632774976 1431393088 30201381888 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs230 : List St := (Is230.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820 0x238e28a2 8)).map (fun l => ⟨0, Nat.sub 0x238e28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs230 : checkNodeS 31632774976 1431393088 30201381888 0xffffffffffffffffffffffff 0x20820820 0x238e28a2 8 Ls230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os230 : rs230.all (fs230 8) = true := by decide +kernel
lemma s229_a3583 : SubRefuteFrom 469878528 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s229
lemma s204_a3583 : SubRefuteFrom 14180155392 (inpA 3583) 4 :=
  subRefuteFrom_mono (by decide +kernel) s204
lemma s227_a3583 : SubRefuteFrom 26850100800 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s227
lemma s226_a3583 : SubRefuteFrom 6657600 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s226
lemma s230 : SubRefuteFrom 31632774976 (inpA 3583) 8 := prove_submatAS cs230 (bc s226_a3583 (bc s38_a3583 (bc s227_a3583 (bc s204_a3583 (bc s229_a3583 ball_nil))))) os230
lemma s232 : SubRefuteFrom 494143296 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,28),(25,26),(23,24),(22,26),(21,26),(20,26),(19,24),(17,21),(16,20),(15,26),(14,24),(13,18),(12,20),(11,26),(10,27),(9,27),(8,26),(7,20),(6,21),(5,9),(4,27),(3,21),(2,27),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s235 : SubRefuteFrom 61069299200 INP_ALL 6 :=
  transportA [(26,29),(25,28),(24,27),(23,29),(22,28),(21,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls236 : List (ℕ × ℕ) := [(61218463296,9),(31632774976,9),(494143296,7),(61069299200,7),(48330362880,7)]
abbrev Is236 : List W := mkInpwA 66537905984 1431526208 Ls236 (inpA 3583)
abbrev fs236 (k : ℕ) (s : St) : Bool := !noptF 66537905984 1431526208 65106379776 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs236 : List St := (Is236.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e3861 10)).map (fun l => ⟨0, Nat.sub 0x238e3861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs236 : checkNodeS 66537905984 1431526208 65106379776 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e3861 10 Ls236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os236 : rs236.all (fs236 10) = true := by decide +kernel
lemma s235_a3583 : SubRefuteFrom 61069299200 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s235
lemma s232_a3583 : SubRefuteFrom 494143296 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s232
lemma s236 : SubRefuteFrom 66537905984 (inpA 3583) 10 := prove_submatAS cs236 (bc s228 (bc s230 (bc s232_a3583 (bc s235_a3583 (bc s209 ball_nil))))) os236
lemma s236_a3454 : SubRefuteFrom 66537905984 (inpA 3454) 10 :=
  subRefuteFrom_mono (by decide +kernel) s236
lemma s248 : SubRefuteFrom 33814345664 (inpA 3583) 10 :=
  transportA [(31,35),(25,29),(19,23),(17,25),(16,28),(15,27),(14,26),(13,17),(12,24),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s236_a3454
lemma s193_a2413 : SubRefuteFrom 39738298405 (inpA 2413) 6 :=
  subRefuteFrom_mono (by decide +kernel) s193
lemma s249 : SubRefuteFrom 956305017 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(30,31),(29,32),(28,31),(27,30),(24,28),(23,28),(20,28),(19,20),(17,19),(16,19),(15,18),(14,24),(13,17),(12,13),(11,16),(10,15),(9,14),(8,13),(7,12),(6,8),(4,7),(3,29),(2,29),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s60_a3355 : SubRefuteFrom 886050100 (inpA 3355) 6 :=
  subRefuteFrom_mono (by decide +kernel) s60
lemma s252 : SubRefuteFrom 834931825 INP_ALL 6 :=
  transportA [(25,26),(24,25),(19,20),(18,19),(11,28),(10,29),(8,24),(7,8),(6,7),(5,22),(4,23),(2,18),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60_a3355
lemma s254 : SubRefuteFrom 971243577 INP_ALL 6 :=
  transportA [(33,35),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(23,29),(21,23),(20,24),(19,24),(17,24),(16,18),(15,18),(14,15),(13,14),(12,13),(11,28),(10,12),(9,22),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s251 : SubRefuteFrom 834931776 INP_ALL 5 :=
  transportA [(24,25),(18,19),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s15_a3353 : SubRefuteFrom 886046772 (inpA 3353) 3 :=
  subRefuteFrom_mono (by decide +kernel) s15
lemma s95 : SubRefuteFrom 12848241 INP_ALL 3 :=
  transportA [(27,29),(26,28),(25,28),(24,27),(21,26),(20,24),(19,25),(18,24),(17,21),(16,20),(15,19),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(7,8),(6,7),(5,22),(4,23),(2,18),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15_a3353
lemma s133 : SubRefuteFrom 698613801 INP_ALL 3 :=
  transportA [(34,35),(33,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(24,25),(23,29),(22,29),(21,27),(20,29),(19,27),(18,24),(17,29),(16,27),(15,24),(14,29),(13,27),(12,24),(11,29),(10,27),(9,24),(8,24),(5,24),(4,27),(3,4),(2,29),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls255 : List (ℕ × ℕ) := [(956305017,7),(834931825,7),(954207800,7),(971243577,7),(425985600,6),(834931776,6),(6555225,6),(14683704,6),(939527736,6),(822086769,5),(12848241,4),(954207744,4),(698613801,4)]
abbrev Is255 : List W := mkInpwA 971247225 289409633 Ls255 INP_ALL
abbrev fs255 (k : ℕ) (s : St) : Bool := !noptF 971247225 289409633 681837592 0xffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs255 : List St := (Is255.sublists.filter (okRoot 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8)).map (fun l => ⟨0, Nat.sub 0x249248e28a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs255 : checkNodeS 971247225 289409633 681837592 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8 Ls255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os255 : rs255.all (fs255 8) = true := by decide +kernel
lemma s255 : SubRefuteFrom 971247225 INP_ALL 8 := prove_submatAS cs255 (bc s249 (bc s252 (bc s101 (bc s254 (bc s38 (bc s251 (bc s39 (bc s98 (bc s99 (bc s56 (bc s95 (bc s100 (bc s133 ball_nil))))))))))))) os255
lemma s191_a2909 : SubRefuteFrom 766955565 (inpA 2909) 7 :=
  subRefuteFrom_mono (by decide +kernel) s191
lemma s260 : SubRefuteFrom 971477049 INP_ALL 7 :=
  transportA [(26,28),(20,22),(14,16),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191_a2909
lemma s262 : SubRefuteFrom 835132480 INP_ALL 6 :=
  transportA [(28,29),(27,29),(26,29),(25,29),(24,25),(23,24),(22,28),(21,24),(20,28),(19,24),(18,29),(17,28),(16,18),(15,17),(14,24),(13,29),(12,17),(11,16),(10,22),(9,18),(8,12),(7,17),(6,23),(5,22),(4,18),(3,23),(2,18),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s264 : SubRefuteFrom 956538432 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(24,27),(23,27),(22,27),(21,27),(20,27),(19,27),(18,27),(17,27),(16,29),(15,24),(14,17),(13,29),(12,24),(11,27),(10,15),(9,15),(8,12),(7,24),(6,27),(5,9),(4,15),(3,27),(2,15),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s258 : SubRefuteFrom 6656025 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,20),(18,19),(17,22),(16,22),(15,17),(13,18),(12,13),(11,12),(10,18),(9,11),(8,10),(7,8),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s259 : SubRefuteFrom 939753528 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(16,28),(15,29),(14,29),(13,29),(11,16),(10,28),(9,11),(8,10),(7,28),(6,9),(5,8),(4,7),(3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s261 : SubRefuteFrom 13048896 INP_ALL 4 :=
  transportA [(27,29),(25,28),(24,27),(23,24),(22,25),(21,26),(20,25),(19,25),(18,24),(17,21),(16,20),(15,19),(14,15),(13,14),(12,13),(11,22),(8,16),(7,8),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
lemma s263 : SubRefuteFrom 419534400 INP_ALL 4 :=
  transportA [(27,29),(25,26),(24,25),(21,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,14),(12,13),(9,11),(7,8),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls265 : List (ℕ × ℕ) := [(971247225,9),(971477049,8),(835132480,7),(956538432,7),(6657600,6),(14913024,6),(6656025,5),(939753528,5),(13048896,5),(419534400,5)]
abbrev Is265 : List W := mkInpwA 971480697 289610337 Ls265 INP_ALL
abbrev fs265 (k : ℕ) (s : St) : Bool := !noptF 971480697 289610337 681870360 0x7ffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs265 : List St := (Is265.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249248e38a2860 9)).map (fun l => ⟨0, Nat.sub 0x9249248e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs265 : checkNodeS 971480697 289610337 681870360 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249248e38a2860 9 Ls265 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os265 : rs265.all (fs265 9) = true := by decide +kernel
lemma s265 : SubRefuteFrom 971480697 INP_ALL 9 := prove_submatAS cs265 (bc s255 (bc s260 (bc s262 (bc s264 (bc s226 (bc s220 (bc s258 (bc s259 (bc s261 (bc s263 ball_nil)))))))))) os265
lemma s266 : SubRefuteFrom 357827925 INP_ALL 6 :=
  transportA [(28,29),(26,28),(25,26),(24,25),(22,26),(21,26),(20,28),(19,26),(18,24),(17,28),(16,26),(15,24),(14,26),(13,24),(11,24),(10,11),(8,26),(7,28),(6,7),(4,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s267 : SubRefuteFrom 630458725 INP_ALL 6 :=
  transportA [(25,26),(24,25),(23,24),(22,24),(21,24),(20,26),(19,24),(18,29),(17,26),(16,24),(15,29),(14,24),(13,29),(8,11),(7,11),(6,7),(5,20),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s268 : SubRefuteFrom 889195893 INP_ALL 6 :=
  transportA [(27,28),(25,28),(24,26),(23,26),(22,26),(21,26),(20,26),(19,26),(18,26),(17,26),(12,14),(11,24),(10,13),(9,12),(8,9),(6,9),(5,28),(4,7),(2,10),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s269 : SubRefuteFrom 903089472 INP_ALL 6 :=
  transportA [(28,29),(27,29),(26,28),(25,29),(24,29),(23,24),(22,23),(21,29),(20,29),(19,24),(17,23),(16,20),(15,29),(14,24),(13,18),(12,20),(11,26),(10,11),(9,29),(8,26),(7,20),(6,23),(5,11),(4,29),(3,23),(2,29),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s270 : SubRefuteFrom 903086133 INP_ALL 6 :=
  transportA [(26,28),(23,29),(22,26),(21,24),(20,26),(19,24),(17,24),(16,18),(15,24),(14,18),(13,24),(12,18),(11,24),(10,18),(8,24),(7,8),(6,7),(4,23),(3,6),(2,29),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60_a3355
lemma s250 : SubRefuteFrom 834928689 INP_ALL 5 :=
  transportA [(24,25),(18,19),(10,11),(9,11),(8,10),(7,9),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s113 : SubRefuteFrom 9701733 INP_ALL 4 :=
  transportA [(27,29),(26,28),(25,28),(24,27),(23,24),(22,26),(21,26),(20,25),(19,25),(18,24),(17,22),(16,21),(15,19),(14,17),(13,16),(12,15),(11,20),(10,14),(9,14),(7,13),(6,12),(5,10),(4,9),(3,7),(2,4),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls271 : List (ℕ × ℕ) := [(357827925,7),(630458725,7),(889195893,7),(903089472,7),(886050100,7),(903086133,7),(5506389,6),(13634868,6),(630456357,6),(834928689,6),(834931776,6),(872418612,6),(9701733,5),(357826581,5),(822086769,5),(886050048,5)]
abbrev Is271 : List W := mkInpwA 903089525 357566817 Ls271 INP_ALL
abbrev fs271 (k : ℕ) (s : St) : Bool := !noptF 903089525 357566817 545522708 0xfffffffffffffff 0x820820820820820820820820 k s.ls s.pz s.ws
abbrev rs271 : List St := (Is271.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820820820820820 0x8e38e38a28a28a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8e38e38a28a28a2861861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs271 : checkNodeS 903089525 357566817 545522708 0xfffffffffffffff 0x820820820820820820820820 0x8e38e38a28a28a2861861861 8 Ls271 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os271 : rs271.all (fs271 8) = true := by decide +kernel
lemma s271 : SubRefuteFrom 903089525 INP_ALL 8 := prove_submatAS cs271 (bc s266 (bc s267 (bc s268 (bc s269 (bc s60 (bc s270 (bc s62 (bc s58 (bc s126 (bc s250 (bc s251 (bc s59 (bc s113 (bc s63 (bc s56 (bc s14 ball_nil)))))))))))))))) os271
lemma s272 : SubRefuteFrom 1006882560 INP_ALL 6 :=
  transportA [(27,29),(26,27),(25,28),(24,29),(23,29),(22,29),(21,29),(20,29),(19,29),(18,29),(16,27),(15,26),(14,17),(13,29),(12,27),(11,14),(10,15),(9,15),(8,14),(7,26),(6,27),(5,9),(4,15),(3,27),(2,15),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
abbrev Ls273 : List (ℕ × ℕ) := [(1006882560,7),(872418612,6),(939527736,6)]
abbrev Is273 : List W := mkInpwA 1006882620 335760160 Ls273 INP_ALL
abbrev fs273 (k : ℕ) (s : St) : Bool := !noptF 1006882620 335760160 671122460 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs273 : List St := (Is273.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs273 : checkNodeS 1006882620 335760160 671122460 0x7fffffffffffffff 0x20820 0x21860 7 Ls273 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os273 : rs273.all (fs273 7) = true := by decide +kernel
lemma s273 : SubRefuteFrom 1006882620 INP_ALL 7 := prove_submatAS cs273 (bc s272 (bc s59 (bc s99 ball_nil))) os273
lemma s244 : SubRefuteFrom 7722816 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(18,21),(17,21),(16,18),(15,20),(14,20),(13,18),(12,20),(11,14),(10,15),(9,15),(8,14),(7,20),(6,21),(5,9),(4,15),(3,21),(2,15),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s274 : SubRefuteFrom 15978240 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,23),(18,23),(16,21),(15,20),(14,17),(13,23),(12,21),(11,14),(10,15),(9,15),(8,14),(7,20),(6,21),(5,9),(4,15),(3,21),(2,15),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
abbrev Ls275 : List (ℕ × ℕ) := [(971480697,10),(903089525,9),(1006882620,8),(766955565,8),(7722816,7),(15978240,7)]
abbrev Is275 : List W := mkInpwA 1039654781 357784417 Ls275 INP_ALL
abbrev fs275 (k : ℕ) (s : St) : Bool := !noptF 1039654781 357784417 681870364 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs275 : List St := (Is275.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38a2860 10)).map (fun l => ⟨0, Nat.sub 0x8e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs275 : checkNodeS 1039654781 357784417 681870364 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38a2860 10 Ls275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os275 : rs275.all (fs275 10) = true := by decide +kernel
lemma s275 : SubRefuteFrom 1039654781 INP_ALL 10 := prove_submatAS cs275 (bc s265 (bc s271 (bc s273 (bc s191 (bc s244 (bc s274 ball_nil)))))) os275
lemma s255_a3675 : SubRefuteFrom 971247225 (inpA 3675) 8 :=
  subRefuteFrom_mono (by decide +kernel) s255
lemma s281 : SubRefuteFrom 56922213749 INP_ALL 8 :=
  transportA [(33,35),(32,34),(31,32),(29,35),(28,34),(27,32),(26,30),(25,30),(24,30),(21,34),(20,21),(10,18),(9,30),(8,9),(4,23),(3,35),(2,3),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s255_a3675
lemma s282 : SubRefuteFrom 52626395185 INP_ALL 6 :=
  transportA [(33,34),(32,34),(21,22),(20,22),(15,16),(14,16),(3,4),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s101_a3611 : SubRefuteFrom 954207800 (inpA 3611) 6 :=
  subRefuteFrom_mono (by decide +kernel) s101
lemma s279 : SubRefuteFrom 56922210357 INP_ALL 6 :=
  transportA [(33,35),(32,35),(31,34),(30,32),(29,30),(28,35),(27,34),(26,32),(25,32),(24,32),(23,30),(22,35),(21,32),(20,35),(19,35),(17,35),(16,18),(15,35),(14,18),(13,35),(12,18),(11,35),(10,18),(9,30),(8,9),(7,8),(6,7),(4,23),(3,35),(2,6),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a3611
lemma s283 : SubRefuteFrom 22554169344 INP_ALL 4 :=
  transportA [(33,34),(32,34),(31,32),(30,32),(29,34),(28,30),(27,32),(26,32),(23,32),(22,30),(21,23),(20,30),(19,21),(18,19),(16,18),(15,18),(14,30),(13,18),(11,30),(10,18),(9,12),(8,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls284 : List (ℕ × ℕ) := [(39738298405,7),(52626395185,7),(56922210357,7),(13844532,5),(22554169344,5)]
abbrev Is284 : List W := mkInpwA 56922427445 1079201825 Ls284 INP_ALL
abbrev fs284 (k : ℕ) (s : St) : Bool := !noptF 56922427445 1079201825 55843225620 0x7fffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs284 : List St := (Is284.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820 0x228a0820 7)).map (fun l => ⟨0, Nat.sub 0x228a0820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs284 : checkNodeS 56922427445 1079201825 55843225620 0x7fffffffffffffff 0x20820820 0x228a0820 7 Ls284 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os284 : rs284.all (fs284 7) = true := by decide +kernel
lemma s284 : SubRefuteFrom 56922427445 INP_ALL 7 := prove_submatAS cs284 (bc s193 (bc s282 (bc s279 (bc s85 (bc s283 ball_nil))))) os284
lemma s285 : SubRefuteFrom 52626398272 INP_ALL 6 :=
  transportA [(33,34),(32,34),(21,22),(20,22),(15,16),(14,16),(10,11),(9,10),(8,11),(7,10),(5,11),(4,10),(3,6),(2,10),(1,6),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s286 : SubRefuteFrom 5592405 INP_ALL 6 :=
  transportA [(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,19),(16,17),(12,13),(11,12),(10,11),(8,14),(7,16),(6,7),(4,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s287 : SubRefuteFrom 13847860 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,21),(15,16),(13,16),(11,17),(10,16),(9,16),(8,14),(7,16),(3,4),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s288 : SubRefuteFrom 22554170688 INP_ALL 6 :=
  transportA [(33,34),(31,34),(30,32),(29,30),(28,34),(27,32),(26,34),(25,32),(22,32),(21,32),(20,34),(19,32),(18,30),(17,34),(15,32),(13,30),(12,16),(11,12),(10,30),(9,32),(8,14),(7,16),(6,34),(5,30),(4,32),(3,34),(2,32),(1,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
abbrev Ls289 : List (ℕ × ℕ) := [(56922213749,9),(56922427445,8),(39738298405,7),(52626395185,7),(52626398272,7),(5592405,7),(13847860,7),(22554170688,7)]
abbrev Is289 : List W := mkInpwA 56922430837 1079204193 Ls289 INP_ALL
abbrev fs289 (k : ℕ) (s : St) : Bool := !noptF 56922430837 1079204193 55843226644 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs289 : List St := (Is289.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820 0x8a28a28a2860 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs289 : checkNodeS 56922430837 1079204193 55843226644 0xffffffffffffffffffffffff 0x820820820820 0x8a28a28a2860 9 Ls289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os289 : rs289.all (fs289 9) = true := by decide +kernel
lemma s289 : SubRefuteFrom 56922430837 INP_ALL 9 := prove_submatAS cs289 (bc s281 (bc s284 (bc s193 (bc s282 (bc s285 (bc s286 (bc s287 (bc s288 ball_nil)))))))) os289
lemma s276 : SubRefuteFrom 39738149221 INP_ALL 6 :=
  transportA [(16,17),(15,16),(14,15),(13,15),(11,14),(10,13),(9,12),(8,10),(7,9),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s290 : SubRefuteFrom 11717420 INP_ALL 5 :=
  transportA [(31,33),(30,31),(29,32),(28,31),(27,28),(25,30),(24,28),(23,29),(22,28),(21,25),(20,27),(19,27),(17,26),(16,25),(15,24),(14,22),(13,19),(12,18),(11,16),(10,13),(8,11),(7,12),(6,8),(5,10),(4,7),(3,6),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
lemma s215 : SubRefuteFrom 13962105664 INP_ALL 5 :=
  transportA [(25,27),(24,25),(23,26),(22,25),(19,24),(17,23),(16,22),(15,19),(14,17),(13,16),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls291 : List (ℕ × ℕ) := [(48330362925,8),(39738149221,7),(11717420,6),(13962105664,6)]
abbrev Is291 : List W := mkInpwA 48330365805 1074944865 Ls291 INP_ALL
abbrev fs291 (k : ℕ) (s : St) : Bool := !noptF 48330365805 1074944865 47255420940 0x7ffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs291 : List St := (Is291.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820 0x8a2860 8)).map (fun l => ⟨0, Nat.sub 0x8a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs291 : checkNodeS 48330365805 1074944865 47255420940 0x7ffffffffffffffffffffffff 0x820820 0x8a2860 8 Ls291 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os291 : rs291.all (fs291 8) = true := by decide +kernel
lemma s291 : SubRefuteFrom 48330365805 INP_ALL 8 := prove_submatAS cs291 (bc s198 (bc s276 (bc s290 (bc s215 ball_nil)))) os291
lemma s293 : SubRefuteFrom 64440487680 INP_ALL 7 :=
  transportA [(31,35),(30,34),(29,33),(28,32),(27,35),(26,34),(25,32),(24,32),(23,33),(22,32),(21,33),(20,22),(19,32),(18,32),(17,20),(15,32),(14,16),(13,14),(12,14),(11,34),(9,22),(8,16),(7,34),(6,10),(5,22),(4,16),(3,34),(2,10),(1,16),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191_a2909
lemma s198_a2925 : SubRefuteFrom 48330362925 (inpA 2925) 7 :=
  subRefuteFrom_mono (by decide +kernel) s198
lemma s296 : SubRefuteFrom 61218459705 INP_ALL 7 :=
  transportA [(32,34),(20,22),(14,16),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s198_a2925
abbrev Ls297 : List (ℕ × ℕ) := [(5506389,6),(6555225,6)]
abbrev Is297 : List W := mkInpwA 7604061 5243713 Ls297 INP_ALL
abbrev fs297 (k : ℕ) (s : St) : Bool := !noptF 7604061 5243713 2360348 0xfffffffff 0x820 k s.ls s.pz s.ws
abbrev rs297 : List St := (Is297.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs297 : checkNodeS 7604061 5243713 2360348 0xfffffffff 0x820 0x820 6 Ls297 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os297 : rs297.all (fs297 6) = true := by decide +kernel
lemma s297 : SubRefuteFrom 7604061 INP_ALL 6 := prove_submatAS cs297 (bc s62 (bc s39 ball_nil)) os297
lemma s297_a1867 : SubRefuteFrom 7604061 (inpA 1867) 6 :=
  subRefuteFrom_mono (by decide +kernel) s297
lemma s298 : SubRefuteFrom 14913080 INP_ALL 6 :=
  transportA [(20,23),(18,23),(17,18),(16,17),(15,17),(14,15),(13,17),(12,15),(10,23),(8,17),(7,15),(6,11),(5,9),(4,21),(2,15),(1,9),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297_a1867
lemma s299 : SubRefuteFrom 26850203200 INP_ALL 6 :=
  transportA [(32,34),(31,33),(30,34),(29,30),(28,33),(27,34),(26,30),(25,33),(24,34),(23,30),(21,34),(20,33),(19,21),(17,30),(16,33),(15,21),(14,15),(13,30),(12,21),(11,33),(10,18),(9,30),(8,12),(7,15),(5,9),(4,21),(3,33),(2,15),(1,9),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297_a1867
lemma s300 : SubRefuteFrom 31146116928 INP_ALL 6 :=
  transportA [(33,34),(32,34),(31,33),(30,32),(29,30),(28,34),(27,33),(26,32),(25,30),(24,34),(23,33),(19,32),(17,30),(16,34),(15,33),(14,32),(13,30),(12,34),(11,33),(7,32),(5,30),(4,34),(3,33),(2,32),(1,30),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297_a1867
abbrev Ls301 : List (ℕ × ℕ) := [(56922430837,10),(48330365805,9),(64440487680,8),(61218459705,8),(7604061,7),(14913080,7),(26850203200,7),(31146116928,7)]
abbrev Is301 : List W := mkInpwA 65514495869 1079204705 Ls301 INP_ALL
abbrev fs301 (k : ℕ) (s : St) : Bool := !noptF 65514495869 1079204705 64435291164 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs301 : List St := (Is301.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a2860 10)).map (fun l => ⟨0, Nat.sub 0x8e38e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs301 : checkNodeS 65514495869 1079204705 64435291164 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a2860 10 Ls301 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os301 : rs301.all (fs301 10) = true := by decide +kernel
lemma s301 : SubRefuteFrom 65514495869 INP_ALL 10 := prove_submatAS cs301 (bc s289 (bc s291 (bc s293 (bc s296 (bc s297 (bc s298 (bc s299 (bc s300 ball_nil)))))))) os301
lemma s348 : SubRefuteFrom 872631604 INP_ALL 6 :=
  transportA [(27,28),(25,28),(15,16),(13,16),(11,17),(10,16),(9,16),(8,14),(7,16),(3,4),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s349 : SubRefuteFrom 839065650 INP_ALL 5 :=
  transportA [(28,29),(25,28),(23,25),(22,29),(21,23),(20,22),(19,28),(18,21),(17,20),(16,19),(15,18),(14,15),(13,14),(11,25),(10,29),(9,11),(8,10),(7,28),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s351 : SubRefuteFrom 224694 INP_ALL 5 :=
  transportA [(32,33),(31,33),(29,32),(28,31),(27,28),(26,28),(25,30),(24,29),(23,29),(22,28),(21,24),(20,22),(19,27),(18,22),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,20),(10,19),(9,15),(8,11),(7,18),(6,17),(5,15),(4,12),(3,9),(2,6),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
lemma s350 : SubRefuteFrom 91542 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,19),(15,20),(14,19),(12,18),(11,15),(9,17),(8,15),(6,12),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls352 : List (ℕ × ℕ) := [(637692326,7),(872631604,7),(637689894,6),(838864050,6),(839065650,6),(872418612,6),(839068800,6),(224694,6),(91542,5)]
abbrev Is352 : List W := mkInpwA 906194358 369314208 Ls352 INP_ALL
abbrev fs352 (k : ℕ) (s : St) : Bool := !noptF 906194358 369314208 536880150 0xfffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs352 : List St := (Is352.sublists.filter (okRoot 0xfffffffffffffff 0x20820820820820 0x238a28a28a2861 8)).map (fun l => ⟨0, Nat.sub 0x238a28a28a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs352 : checkNodeS 906194358 369314208 536880150 0xfffffffffffffff 0x20820820820820 0x238a28a28a2861 8 Ls352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os352 : rs352.all (fs352 8) = true := by decide +kernel
lemma s352 : SubRefuteFrom 906194358 INP_ALL 8 := prove_submatAS cs352 (bc s167 (bc s348 (bc s146 (bc s92 (bc s349 (bc s59 (bc s19 (bc s351 (bc s350 ball_nil))))))))) os352
lemma s352_a3479 : SubRefuteFrom 906194358 (inpA 3479) 8 :=
  subRefuteFrom_mono (by decide +kernel) s352
lemma s307 : SubRefuteFrom 869219520 INP_ALL 8 :=
  transportA [(24,26),(23,24),(22,24),(21,22),(20,24),(19,23),(18,19),(17,28),(16,25),(15,22),(14,24),(13,29),(12,19),(11,16),(10,13),(9,23),(8,12),(7,17),(6,18),(5,22),(4,19),(3,23),(2,18),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s352_a3479
lemma s245 : SubRefuteFrom 436315776 INP_ALL 5 :=
  transportA [(27,29),(21,23),(20,22),(19,20),(18,21),(17,20),(16,19),(15,18),(14,17),(13,14),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s233 : SubRefuteFrom 939757056 INP_ALL 5 :=
  transportA [(28,29),(27,28),(26,28),(25,28),(23,27),(22,28),(21,23),(20,22),(19,29),(18,21),(17,20),(16,19),(15,18),(9,11),(8,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s308 : SubRefuteFrom 698781696 INP_ALL 3 :=
  transportA [(33,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(24,25),(23,24),(22,24),(21,29),(20,24),(19,29),(18,27),(17,29),(16,24),(15,24),(14,17),(13,27),(12,29),(11,12),(10,15),(9,24),(8,17),(7,27),(6,29),(5,24),(4,27),(3,29),(2,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls309 : List (ℕ × ℕ) := [(698781696,4)]
abbrev Is309 : List W := mkInpwA 698784320 16915008 Ls309 INP_ALL
abbrev fs309 (k : ℕ) (s : St) : Bool := !noptF 698784320 16915008 681869312 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs309 : List St := (Is309.sublists.filter (okRoot 0xfffffffff 0x20 0x20 4)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs309 : checkNodeS 698784320 16915008 681869312 0xfffffffff 0x20 0x20 4 Ls309 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os309 : rs309.all (fs309 4) = true := by decide +kernel
lemma s309 : SubRefuteFrom 698784320 INP_ALL 4 := prove_submatAS cs309 (bc s308 ball_nil) os309
abbrev Ls310 : List (ℕ × ℕ) := [(869219520,9),(6657600,6),(425985600,6),(436315776,6),(443025024,6),(939757056,6),(698784320,5)]
abbrev Is310 : List W := mkInpwA 1005567680 323164864 Ls310 INP_ALL
abbrev fs310 (k : ℕ) (s : St) : Bool := !noptF 1005567680 323164864 682402816 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs310 : List St := (Is310.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e38e0 9)).map (fun l => ⟨0, Nat.sub 0x248e38e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs310 : checkNodeS 1005567680 323164864 682402816 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e38e0 9 Ls310 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os310 : rs310.all (fs310 9) = true := by decide +kernel
lemma s310 : SubRefuteFrom 1005567680 INP_ALL 9 := prove_submatAS cs310 (bc s307 (bc s226 (bc s38 (bc s245 (bc s102 (bc s233 (bc s309 ball_nil))))))) os310
lemma s311 : SubRefuteFrom 54761045184 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,35),(31,35),(30,31),(29,35),(28,35),(27,35),(25,26),(23,25),(22,24),(21,31),(19,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,15),(11,14),(10,30),(9,30),(8,12),(7,8),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
lemma s312 : SubRefuteFrom 55616474304 INP_ALL 5 :=
  transportA [(33,35),(32,34),(29,34),(28,34),(27,31),(26,28),(25,28),(23,34),(22,28),(21,34),(20,28),(18,30),(17,18),(16,17),(15,16),(14,15),(13,14),(12,13),(11,12),(10,30),(9,30),(8,24),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
lemma s313 : SubRefuteFrom 55616679936 INP_ALL 5 :=
  transportA [(33,35),(32,34),(31,34),(29,31),(28,31),(27,34),(26,28),(23,31),(22,25),(21,31),(20,25),(18,30),(17,18),(16,24),(15,24),(14,24),(13,30),(12,30),(11,24),(10,12),(9,30),(8,24),(7,12),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls314 : List (ℕ × ℕ) := [(54526160000,7),(54761045184,6),(55616474304,6),(55616679936,6)]
abbrev Is314 : List W := mkInpwA 55616683200 1392711872 Ls314 INP_ALL
abbrev fs314 (k : ℕ) (s : St) : Bool := !noptF 55616683200 1392711872 54223971328 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs314 : List St := (Is314.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861860 7)).map (fun l => ⟨0, Nat.sub 0x861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs314 : checkNodeS 55616683200 1392711872 54223971328 0xfffffffffffffff 0x820820 0x861860 7 Ls314 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os314 : rs314.all (fs314 7) = true := by decide +kernel
lemma s314 : SubRefuteFrom 55616683200 INP_ALL 7 := prove_submatAS cs314 (bc s26 (bc s311 (bc s312 (bc s313 ball_nil)))) os314
abbrev Ls315 : List (ℕ × ℕ) := []
abbrev Is315 : List W := mkInpwA 55630049280 1396903936 Ls315 INP_ALL
abbrev fs315 (k : ℕ) (s : St) : Bool := !noptF 55630049280 1396903936 54233145344 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs315 : List St := (Is315.sublists.filter (okRoot 0xffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs315 : checkNodeS 55630049280 1396903936 54233145344 0xffffffffffffffff 0 0 7 Ls315 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os315 : rs315.all (fs315 7) = true := by decide +kernel
lemma s315 : SubRefuteFrom 55630049280 INP_ALL 7 := prove_submatAS cs315 ball_nil os315
lemma s317 : SubRefuteFrom 53700406400 INP_ALL 6 :=
  transportA [(32,33),(31,32),(20,21),(19,20),(14,15),(13,14),(8,9),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s319 : SubRefuteFrom 54539062400 INP_ALL 6 :=
  transportA [(33,35),(32,33),(31,32),(27,29),(26,28),(24,29),(23,28),(21,23),(20,25),(19,28),(18,29),(17,25),(16,28),(15,29),(9,11),(8,9),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s51 : SubRefuteFrom 20406076608 INP_ALL 5 :=
  transportA [(33,34),(32,34),(29,34),(28,31),(27,30),(26,31),(25,30),(23,34),(22,23),(20,30),(19,31),(18,20),(10,22),(9,22),(8,22),(7,18),(6,19),(5,22),(4,18),(3,19),(2,18),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s280 : SubRefuteFrom 52626197568 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,35),(29,30),(28,34),(27,35),(26,34),(25,35),(23,34),(22,30),(21,30),(20,30),(19,35),(18,19),(11,18),(10,22),(9,18),(8,22),(7,18),(6,23),(5,22),(4,18),(3,23),(2,18),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s135_a985 : SubRefuteFrom 255590415 (inpA 985) 5 :=
  subRefuteFrom_mono (by decide +kernel) s135
lemma s320 : SubRefuteFrom 38177484800 INP_ALL 5 :=
  transportA [(34,35),(33,35),(32,35),(29,31),(28,35),(27,29),(26,30),(25,30),(23,35),(22,31),(21,23),(20,35),(19,35),(18,29),(17,19),(16,31),(15,19),(14,31),(13,31),(12,25),(11,19),(10,13),(9,31),(8,25),(7,19),(6,13),(5,31),(4,25),(3,19),(2,13),(1,31),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135_a985
abbrev Ls321 : List (ℕ × ℕ) := [(869219520,9),(55616683200,8),(55630049280,8),(53700406400,7),(54539062400,7),(20406076608,6),(52626197568,6),(38177484800,6)]
abbrev Is321 : List W := mkInpwA 55630052544 1396906176 Ls321 INP_ALL
abbrev fs321 (k : ℕ) (s : St) : Bool := !noptF 55630052544 1396906176 54233146368 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs321 : List St := (Is321.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38e28a1860 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs321 : checkNodeS 55630052544 1396906176 54233146368 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38e28a1860 9 Ls321 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os321 : rs321.all (fs321 9) = true := by decide +kernel
lemma s321 : SubRefuteFrom 55630052544 INP_ALL 9 := prove_submatAS cs321 (bc s307 (bc s314 (bc s315 (bc s317 (bc s319 (bc s51 (bc s280 (bc s320 ball_nil)))))))) os321
lemma s224 : SubRefuteFrom 26850201600 INP_ALL 4 :=
  transportA [(33,35),(31,33),(30,31),(21,34),(20,22),(19,34),(18,34),(17,22),(16,22),(15,30),(14,18),(13,34),(12,30),(11,12),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s240 : SubRefuteFrom 27269529600 INP_ALL 4 :=
  transportA [(33,35),(31,33),(30,31),(27,30),(26,28),(25,30),(24,34),(23,28),(21,24),(20,30),(19,34),(18,30),(17,28),(16,22),(15,24),(14,18),(13,34),(12,30),(11,24),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s309_a2654 : SubRefuteFrom 698784320 (inpA 2654) 4 :=
  subRefuteFrom_mono (by decide +kernel) s309
lemma s322 : SubRefuteFrom 62159818752 INP_ALL 4 :=
  transportA [(34,35),(32,34),(31,35),(30,34),(28,33),(27,35),(26,28),(25,30),(24,28),(23,27),(22,34),(21,33),(20,24),(19,30),(18,34),(17,28),(16,24),(15,34),(14,16),(13,30),(12,16),(11,24),(10,12),(9,30),(8,12),(7,12),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309_a2654
lemma s246 : SubRefuteFrom 28353601536 INP_ALL 3 :=
  transportA [(34,35),(33,35),(31,32),(26,28),(24,27),(23,28),(22,25),(21,27),(20,28),(19,25),(18,27),(17,28),(16,27),(15,16),(14,25),(13,15),(12,13),(11,28),(10,27),(9,16),(8,25),(7,15),(6,13),(5,16),(4,15),(3,13),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls323 : List (ℕ × ℕ) := [(55630049280,8),(26850201600,5),(27269529600,5),(62159818752,5),(187478016,4),(698781696,4),(28353601536,4)]
abbrev Is323 : List W := mkInpwA 64356331520 1396903936 Ls323 INP_ALL
abbrev fs323 (k : ℕ) (s : St) : Bool := !noptF 64356331520 1396903936 62959427584 0xffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs323 : List St := (Is323.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820820 0x249248e38e0 8)).map (fun l => ⟨0, Nat.sub 0x249248e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs323 : checkNodeS 64356331520 1396903936 62959427584 0xffffffffffffffffffffffff 0x20820820820 0x249248e38e0 8 Ls323 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os323 : rs323.all (fs323 8) = true := by decide +kernel
lemma s323 : SubRefuteFrom 64356331520 INP_ALL 8 := prove_submatAS cs323 (bc s315 (bc s224 (bc s240 (bc s322 (bc s211 (bc s308 (bc s246 ball_nil))))))) os323
lemma s218_a2967 : SubRefuteFrom 771943342 (inpA 2967) 7 :=
  subRefuteFrom_mono (by decide +kernel) s218
lemma s325 : SubRefuteFrom 62159822400 INP_ALL 7 :=
  transportA [(32,35),(31,34),(30,33),(29,33),(28,35),(27,34),(26,30),(25,28),(24,29),(23,27),(22,24),(21,35),(20,29),(19,27),(18,24),(17,35),(16,30),(15,35),(14,17),(13,29),(12,27),(11,15),(10,33),(9,30),(8,12),(7,24),(6,15),(5,9),(4,27),(3,33),(2,15),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s328 : SubRefuteFrom 29444126400 INP_ALL 7 :=
  transportA [(32,34),(31,34),(29,33),(28,31),(27,34),(26,28),(25,30),(24,25),(23,27),(22,24),(21,31),(20,25),(19,27),(18,24),(17,31),(16,30),(15,31),(14,25),(12,15),(11,27),(10,33),(9,30),(8,24),(7,12),(6,27),(5,9),(4,15),(3,33),(2,27),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s247 : SubRefuteFrom 28353603200 INP_ALL 6 :=
  transportA [(32,35),(31,32),(26,28),(25,28),(24,27),(23,25),(22,28),(21,27),(17,25),(16,28),(15,27),(14,17),(13,14),(8,11),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls329 : List (ℕ × ℕ) := [(61069299200,7),(28353603200,7)]
abbrev Is329 : List W := mkInpwA 63250345600 302189184 Ls329 INP_ALL
abbrev fs329 (k : ℕ) (s : St) : Bool := !noptF 63250345600 302189184 62948156416 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs329 : List St := (Is329.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs329 : checkNodeS 63250345600 302189184 62948156416 0x7fffffffffffffff 0x820 0x820 7 Ls329 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os329 : rs329.all (fs329 7) = true := by decide +kernel
lemma s329 : SubRefuteFrom 63250345600 INP_ALL 7 := prove_submatAS cs329 (bc s235 (bc s247 ball_nil)) os329
lemma s330 : SubRefuteFrom 27269531200 INP_ALL 6 :=
  transportA [(33,34),(32,33),(31,34),(30,33),(29,30),(27,30),(26,34),(25,33),(23,27),(21,34),(20,28),(19,30),(17,21),(16,33),(15,24),(14,27),(13,30),(12,21),(11,33),(10,18),(9,30),(8,24),(7,27),(5,9),(4,21),(3,33),(2,27),(1,9),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s297_a1867
abbrev Ls331 : List (ℕ × ℕ) := [(1005567680,10),(55630052544,10),(64356331520,9),(62159822400,8),(29444126400,8),(63250345600,8),(26850203200,7),(27269531200,7)]
abbrev Is331 : List W := mkInpwA 64356335296 1396906688 Ls331 INP_ALL
abbrev fs331 (k : ℕ) (s : St) : Bool := !noptF 64356335296 1396906688 62959428608 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs331 : List St := (Is331.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a28a1820 10)).map (fun l => ⟨0, Nat.sub 0x8e38a28a1820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs331 : checkNodeS 64356335296 1396906688 62959428608 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a28a1820 10 Ls331 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os331 : rs331.all (fs331 10) = true := by decide +kernel
lemma s331 : SubRefuteFrom 64356335296 INP_ALL 10 := prove_submatAS cs331 (bc s310 (bc s321 (bc s323 (bc s325 (bc s328 (bc s329 (bc s299 (bc s330 ball_nil)))))))) os331
lemma s411 : SubRefuteFrom 647498150 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(29,32),(28,31),(27,30),(26,28),(25,27),(23,26),(20,25),(19,29),(18,29),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,10),(7,9),(5,25),(2,29),(1,26),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s412 : SubRefuteFrom 920128896 INP_ALL 6 :=
  transportA [(28,29),(27,29),(26,28),(25,29),(24,25),(23,25),(22,29),(21,23),(20,29),(19,25),(18,19),(17,20),(16,23),(15,29),(14,25),(13,19),(12,23),(11,26),(10,11),(9,29),(8,26),(7,20),(6,23),(5,11),(4,29),(3,23),(2,29),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
abbrev Ls413 : List (ℕ × ℕ) := [(851971250,8),(647498150,7),(920128896,7),(886050100,7),(13634868,6),(872418612,6),(647495718,6),(886050048,5)]
abbrev Is413 : List W := mkInpwA 920128950 374344096 Ls413 INP_ALL
abbrev fs413 (k : ℕ) (s : St) : Bool := !noptF 920128950 374344096 545784854 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs413 : List St := (Is413.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8)).map (fun l => ⟨0, Nat.sub 0x8e28a2861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs413 : checkNodeS 920128950 374344096 545784854 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8 Ls413 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os413 : rs413.all (fs413 8) = true := by decide +kernel
lemma s413 : SubRefuteFrom 920128950 INP_ALL 8 := prove_submatAS cs413 (bc s97 (bc s411 (bc s412 (bc s60 (bc s58 (bc s59 (bc s12 (bc s14 ball_nil)))))))) os413
lemma s413_a3483 : SubRefuteFrom 920128950 (inpA 3483) 8 :=
  subRefuteFrom_mono (by decide +kernel) s413
lemma s334 : SubRefuteFrom 869010675 INP_ALL 8 :=
  transportA [(24,26),(18,20),(11,28),(10,29),(8,24),(7,25),(6,8),(5,22),(4,23),(2,18),(1,19),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s413_a3483
lemma s337 : SubRefuteFrom 55616474355 INP_ALL 7 :=
  transportA [(33,35),(32,34),(27,35),(26,34),(25,28),(24,34),(23,31),(22,30),(21,25),(20,34),(19,31),(18,30),(17,25),(16,34),(15,31),(14,30),(13,34),(11,24),(10,30),(9,30),(7,10),(6,8),(5,28),(4,34),(3,34),(2,10),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s277 : SubRefuteFrom 52626194481 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(29,35),(28,34),(27,30),(26,34),(25,30),(23,34),(22,30),(21,30),(20,30),(19,35),(18,19),(5,22),(4,18),(3,18),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s339 : SubRefuteFrom 38177341475 INP_ALL 5 :=
  transportA [(34,35),(33,35),(32,35),(29,31),(28,35),(27,29),(26,30),(25,30),(23,35),(22,31),(21,23),(20,35),(19,35),(18,29),(17,31),(16,31),(15,31),(14,31),(13,31),(12,31),(11,31),(10,31),(9,31),(8,31),(7,31),(6,31),(5,19),(4,31),(3,19),(2,31),(1,31),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135_a985
abbrev Ls340 : List (ℕ × ℕ) := [(869010675,9),(55616474355,8),(54539062400,7),(20406076608,6),(52626194481,6),(52626197568,6),(38177341475,6)]
abbrev Is340 : List W := mkInpwA 55629843699 1396705505 Ls340 INP_ALL
abbrev fs340 (k : ℕ) (s : St) : Bool := !noptF 55629843699 1396705505 54233138194 0xfffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs340 : List St := (Is340.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9)).map (fun l => ⟨0, Nat.sub 0x238e38e2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs340 : checkNodeS 55629843699 1396705505 54233138194 0xfffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Ls340 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os340 : rs340.all (fs340 9) = true := by decide +kernel
lemma s340 : SubRefuteFrom 55629843699 INP_ALL 9 := prove_submatAS cs340 (bc s334 (bc s337 (bc s319 (bc s51 (bc s277 (bc s280 (bc s339 ball_nil))))))) os340
lemma s342 : SubRefuteFrom 55629840384 INP_ALL 5 :=
  transportA [(33,35),(32,34),(31,35),(29,31),(28,34),(27,29),(26,28),(24,28),(22,34),(21,35),(20,30),(19,31),(18,34),(17,19),(16,22),(15,23),(14,18),(13,19),(12,22),(11,23),(10,18),(9,19),(8,22),(7,23),(6,18),(5,19),(4,22),(3,23),(2,18),(1,19),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135_a985
lemma s343 : SubRefuteFrom 38177341440 INP_ALL 3 :=
  transportA [(34,35),(33,34),(32,35),(31,33),(30,32),(28,29),(27,29),(26,29),(25,30),(24,25),(23,24),(22,29),(21,30),(20,25),(19,35),(18,31),(17,24),(16,29),(15,30),(14,25),(13,35),(12,31),(11,24),(10,29),(9,30),(8,25),(7,35),(6,31),(5,30),(4,35),(3,31),(2,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s318 : SubRefuteFrom 54539059200 INP_ALL 3 :=
  transportA [(34,35),(31,32),(28,29),(27,28),(26,29),(24,28),(23,28),(22,29),(21,22),(20,25),(19,23),(18,19),(17,28),(16,29),(15,22),(14,25),(13,23),(12,19),(11,28),(10,29),(9,22),(8,25),(7,23),(6,19),(5,22),(4,23),(3,19),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls344 : List (ℕ × ℕ) := [(55629840384,6),(27269529600,5),(38177341440,4),(54539059200,4)]
abbrev Is344 : List W := mkInpwA 64356089856 1396703232 Ls344 INP_ALL
abbrev fs344 (k : ℕ) (s : St) : Bool := !noptF 64356089856 1396703232 62959386624 0x3ffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs344 : List St := (Is344.sublists.filter (okRoot 0x3ffffffffffff 0x820820 0x8a2860 6)).map (fun l => ⟨0, Nat.sub 0x8a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs344 : checkNodeS 64356089856 1396703232 62959386624 0x3ffffffffffff 0x820820 0x8a2860 6 Ls344 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os344 : rs344.all (fs344 6) = true := by decide +kernel
lemma s344 : SubRefuteFrom 64356089856 INP_ALL 6 := prove_submatAS cs344 (bc s342 (bc s240 (bc s343 (bc s318 ball_nil)))) os344
lemma s341 : SubRefuteFrom 53448278016 INP_ALL 4 :=
  transportA [(31,35),(30,31),(29,30),(28,34),(27,30),(26,34),(25,30),(24,34),(23,28),(21,24),(20,30),(19,34),(18,30),(17,28),(16,22),(15,24),(14,18),(13,34),(12,30),(11,24),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls345 : List (ℕ × ℕ) := [(54539062400,7),(443025024,6),(834931776,6),(26850100800,6),(64356089856,7),(53448278016,5),(38177341440,4)]
abbrev Is345 : List W := mkInpwA 64356093632 1396705984 Ls345 INP_ALL
abbrev fs345 (k : ℕ) (s : St) : Bool := !noptF 64356093632 1396705984 62959387648 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs345 : List St := (Is345.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x248e18a28a1 8)).map (fun l => ⟨0, Nat.sub 0x248e18a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs345 : checkNodeS 64356093632 1396705984 62959387648 0x7ffffffffffffffffffffffff 0x20820820820 0x248e18a28a1 8 Ls345 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os345 : rs345.all (fs345 8) = true := by decide +kernel
lemma s345 : SubRefuteFrom 64356093632 INP_ALL 8 := prove_submatAS cs345 (bc s319 (bc s102 (bc s251 (bc s227 (bc s344 (bc s341 (bc s343 ball_nil))))))) os345
lemma s239 : SubRefuteFrom 28360312448 INP_ALL 6 :=
  transportA [(32,35),(31,32),(26,28),(24,27),(23,28),(20,25),(19,28),(18,27),(17,25),(16,28),(15,27),(8,11),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls346 : List (ℕ × ℕ) := [(55629843699,10),(64356093632,9),(971247225,9),(64356089856,7),(28360312448,7),(26850100800,6)]
abbrev Is346 : List W := mkInpwA 64356093691 1396706017 Ls346 INP_ALL
abbrev fs346 (k : ℕ) (s : St) : Bool := !noptF 64356093691 1396706017 62959387674 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs346 : List St := (Is346.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820 0x9238e1860 10)).map (fun l => ⟨0, Nat.sub 0x9238e1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs346 : checkNodeS 64356093691 1396706017 62959387674 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820 0x9238e1860 10 Ls346 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os346 : rs346.all (fs346 10) = true := by decide +kernel
lemma s346 : SubRefuteFrom 64356093691 INP_ALL 10 := prove_submatAS cs346 (bc s340 (bc s345 (bc s255 (bc s344 (bc s239 (bc s227 ball_nil)))))) os346
lemma s354 : SubRefuteFrom 973316154 INP_ALL 6 :=
  transportA [(33,34),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(24,25),(23,25),(22,25),(21,29),(20,22),(19,21),(18,20),(17,28),(16,28),(15,19),(14,19),(13,18),(12,14),(11,17),(10,29),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s355 : SubRefuteFrom 436315802 INP_ALL 6 :=
  transportA [(34,35),(32,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,26),(23,28),(22,28),(21,27),(20,23),(19,22),(18,21),(17,25),(16,28),(15,27),(14,20),(13,19),(12,18),(11,14),(8,17),(7,14),(6,12),(5,11),(4,8),(3,6),(2,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
abbrev Ls356 : List (ℕ × ℕ) := [(906194358,9),(771943342,8),(973316154,7),(436315802,7),(939757056,6),(939527736,6)]
abbrev Is356 : List W := mkInpwA 1040445374 369314720 Ls356 INP_ALL
abbrev fs356 (k : ℕ) (s : St) : Bool := !noptF 1040445374 369314720 671130654 0x7ffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs356 : List St := (Is356.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820 0x8e38a2860 9)).map (fun l => ⟨0, Nat.sub 0x8e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs356 : checkNodeS 1040445374 369314720 671130654 0x7ffffffffffffffffffffffff 0x820820820 0x8e38a2860 9 Ls356 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os356 : rs356.all (fs356 9) = true := by decide +kernel
lemma s356 : SubRefuteFrom 1040445374 INP_ALL 9 := prove_submatAS cs356 (bc s352 (bc s218 (bc s354 (bc s355 (bc s233 (bc s99 ball_nil)))))) os356
lemma s336 : SubRefuteFrom 54525955250 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,32),(28,29),(27,28),(26,29),(25,28),(24,25),(23,29),(22,28),(21,25),(17,25),(16,25),(15,29),(14,17),(13,16),(12,15),(11,25),(10,29),(9,28),(8,14),(7,13),(6,12),(5,9),(4,8),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s358 : SubRefuteFrom 54526156850 INP_ALL 6 :=
  transportA [(34,35),(32,33),(31,32),(28,29),(27,28),(26,29),(25,28),(24,25),(23,29),(22,28),(21,25),(16,17),(14,15),(13,14),(11,28),(10,29),(9,25),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223_a3630
lemma s359 : SubRefuteFrom 23622411648 INP_ALL 4 :=
  transportA [(33,35),(32,33),(15,17),(14,15),(9,11),(8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s70 : SubRefuteFrom 56706993408 INP_ALL 4 :=
  transportA [(32,35),(31,35),(27,29),(25,28),(24,29),(23,26),(22,28),(21,29),(20,26),(19,28),(18,29),(17,26),(16,28),(15,29),(14,29),(13,29),(8,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
abbrev Ls360 : List (ℕ × ℕ) := [(906194358,9),(54526160000,7),(41439879206,7),(54525955250,7),(54526156850,7),(56706993460,7),(23622411648,5),(41439879168,5),(53687299200,5),(56706993408,5)]
abbrev Is360 : List W := mkInpwA 58888252854 369314208 Ls360 INP_ALL
abbrev fs360 (k : ℕ) (s : St) : Bool := !noptF 58888252854 369314208 58518938646 0xfffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs360 : List St := (Is360.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820 0x9249248a28a28a0 9)).map (fun l => ⟨0, Nat.sub 0x9249248a28a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs360 : checkNodeS 58888252854 369314208 58518938646 0xfffffffffffffffffffffffff 0x820820820820820 0x9249248a28a28a0 9 Ls360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os360 : rs360.all (fs360 9) = true := by decide +kernel
lemma s360 : SubRefuteFrom 58888252854 INP_ALL 9 := prove_submatAS cs360 (bc s352 (bc s26 (bc s185 (bc s336 (bc s358 (bc s71 (bc s359 (bc s179 (bc s23 (bc s70 ball_nil)))))))))) os360
abbrev Ls361 : List (ℕ × ℕ) := [(1040445374,10),(58888252854,10),(61069299200,7),(28353603200,7),(41439879206,7),(15267323904,4),(47244820524,4)]
abbrev Is361 : List W := mkInpwA 67612438462 369314720 Ls361 INP_ALL
abbrev fs361 (k : ℕ) (s : St) : Bool := !noptF 67612438462 369314720 67243123742 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs361 : List St := (Is361.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x269a38e3820 10)).map (fun l => ⟨0, Nat.sub 0x269a38e3820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs361 : checkNodeS 67612438462 369314720 67243123742 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x269a38e3820 10 Ls361 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os361 : rs361.all (fs361 10) = true := by decide +kernel
lemma s361 : SubRefuteFrom 67612438462 INP_ALL 10 := prove_submatAS cs361 (bc s356 (bc s360 (bc s235 (bc s247 (bc s185 (bc s210 (bc s197 ball_nil))))))) os361
lemma s212_a2557 : SubRefuteFrom 51266908207 (inpA 2557) 10 :=
  subRefuteFrom_mono (by decide +kernel) s212
lemma s364 : SubRefuteFrom 64356331579 (inpA 3583) 10 :=
  transportA [(32,34),(26,28),(20,22),(14,16),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s212_a2557
abbrev Ls365 : List (ℕ × ℕ) := [(436315776,6),(939757056,6)]
abbrev Is365 : List W := mkInpwA 973319808 302189184 Ls365 (inpA 3583)
abbrev fs365 (k : ℕ) (s : St) : Bool := !noptF 973319808 302189184 671130624 0x7ffffffff 0x820 k s.ls s.pz s.ws
abbrev rs365 : List St := (Is365.sublists.filter (okRoot 0x7ffffffff 0x820 0x861 7)).map (fun l => ⟨0, Nat.sub 0x861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs365 : checkNodeS 973319808 302189184 671130624 0x7ffffffff 0x820 0x861 7 Ls365 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os365 : rs365.all (fs365 7) = true := by decide +kernel
lemma s233_a3583 : SubRefuteFrom 939757056 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s233
lemma s245_a3583 : SubRefuteFrom 436315776 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s245
lemma s365 : SubRefuteFrom 973319808 (inpA 3583) 7 := prove_submatAS cs365 (bc s245_a3583 (bc s233_a3583 ball_nil)) os365
abbrev Ls366 : List (ℕ × ℕ) := [(973319808,8),(973316154,7),(436315802,7),(939527736,6)]
abbrev Is366 : List W := mkInpwA 973319866 302189216 Ls366 (inpA 3583)
abbrev fs366 (k : ℕ) (s : St) : Bool := !noptF 973319866 302189216 671130650 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs366 : List St := (Is366.sublists.filter (okRoot 0xffffffffffffffff 0x820820 0x8a1860 8)).map (fun l => ⟨0, Nat.sub 0x8a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs366 : checkNodeS 973319866 302189216 671130650 0xffffffffffffffff 0x820820 0x8a1860 8 Ls366 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os366 : rs366.all (fs366 8) = true := by decide +kernel
lemma s99_a3583 : SubRefuteFrom 939527736 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s99
lemma s355_a3583 : SubRefuteFrom 436315802 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s355
lemma s354_a3583 : SubRefuteFrom 973316154 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s354
lemma s366 : SubRefuteFrom 973319866 (inpA 3583) 8 := prove_submatAS cs366 (bc s365 (bc s354_a3583 (bc s355_a3583 (bc s99_a3583 ball_nil)))) os366
abbrev Ls367 : List (ℕ × ℕ) := [(973319866,9)]
abbrev Is367 : List W := mkInpwA 990101243 318970593 Ls367 (inpA 3583)
abbrev fs367 (k : ℕ) (s : St) : Bool := !noptF 990101243 318970593 671130650 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs367 : List St := (Is367.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20 0x20 9)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs367 : checkNodeS 990101243 318970593 671130650 0xffffffffffffffffffffffff 0x20 0x20 9 Ls367 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os367 : rs367.all (fs367 9) = true := by decide +kernel
lemma s367 : SubRefuteFrom 990101243 (inpA 3583) 9 := prove_submatAS cs367 (bc s366 ball_nil) os367
abbrev Ls369 : List (ℕ × ℕ) := [(460064475,9)]
abbrev Is369 : List W := mkInpwA 528222175 391119809 Ls369 (inpA 3583)
abbrev fs369 (k : ℕ) (s : St) : Bool := !noptF 528222175 391119809 137102366 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs369 : List St := (Is369.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20 0x20 9)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs369 : checkNodeS 528222175 391119809 137102366 0x7ffffffffffffffffffffffff 0x20 0x20 9 Ls369 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os369 : rs369.all (fs369 9) = true := by decide +kernel
lemma s369 : SubRefuteFrom 528222175 (inpA 3583) 9 := prove_submatAS cs369 (bc s368 ball_nil) os369
lemma s332 : SubRefuteFrom 323749075 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,27),(24,26),(22,23),(20,22),(19,20),(17,25),(16,17),(15,16),(14,28),(13,15),(12,24),(11,14),(10,13),(9,12),(8,11),(7,9),(6,8),(5,7),(4,5),(2,10),(1,2),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193_a2413
lemma s93 : SubRefuteFrom 4981971 INP_ALL 5 :=
  transportA [(28,29),(27,28),(25,27),(24,27),(23,26),(22,26),(21,25),(20,24),(18,24),(17,23),(16,21),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,9),(6,8),(5,22),(4,5),(2,18),(1,19),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2457
lemma s370 : SubRefuteFrom 460062747 INP_ALL 5 :=
  transportA [(26,28),(20,22),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135_a985
lemma s103 : SubRefuteFrom 436209306 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,26),(17,25),(16,28),(15,17),(14,16),(13,27),(12,15),(11,14),(9,14),(8,13),(7,9),(6,12),(5,11),(4,8),(3,6),(2,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s302 : SubRefuteFrom 323749056 INP_ALL 4 :=
  transportA [(27,29),(26,27),(25,27),(24,26),(23,24),(22,28),(21,23),(20,24),(19,21),(18,20),(11,22),(9,11),(8,28),(7,9),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls371 : List (ℕ × ℕ) := [(323749075,7),(443025050,7),(443025024,6),(4981971,6),(460062747,6),(436209306,5),(323749056,5)]
abbrev Is371 : List W := mkInpwA 460064475 322962113 Ls371 (inpA 3967)
abbrev fs371 (k : ℕ) (s : St) : Bool := !noptF 460064475 322962113 137102362 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs371 : List St := (Is371.sublists.filter (okRoot 0xffffffffffffffff 0x20820820820 0x238e28a2861 8)).map (fun l => ⟨0, Nat.sub 0x238e28a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs371 : checkNodeS 460064475 322962113 137102362 0xffffffffffffffff 0x20820820820 0x238e28a2861 8 Ls371 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os371 : rs371.all (fs371 8) = true := by decide +kernel
lemma s302_a3967 : SubRefuteFrom 323749056 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s302
lemma s103_a3967 : SubRefuteFrom 436209306 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s103
lemma s370_a3967 : SubRefuteFrom 460062747 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s370
lemma s93_a3967 : SubRefuteFrom 4981971 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s93
lemma s102_a3967 : SubRefuteFrom 443025024 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s102
lemma s105_a3967 : SubRefuteFrom 443025050 (inpA 3967) 6 :=
  subRefuteFrom_mono (by decide +kernel) s105
lemma s332_a3967 : SubRefuteFrom 323749075 (inpA 3967) 6 :=
  subRefuteFrom_mono (by decide +kernel) s332
lemma s371 : SubRefuteFrom 460064475 (inpA 3967) 8 := prove_submatAS cs371 (bc s332_a3967 (bc s105_a3967 (bc s102_a3967 (bc s93_a3967 (bc s370_a3967 (bc s103_a3967 (bc s302_a3967 ball_nil))))))) os371
lemma s372 : SubRefuteFrom 318846144 (inpA 3967) 5 :=
  transportA [(24,26),(21,22),(20,25),(19,21),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(12,14),(8,28),(7,16),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s50 : SubRefuteFrom 5059776 INP_ALL 5 :=
  transportA [(27,29),(26,28),(25,27),(24,27),(23,24),(21,26),(20,25),(19,24),(18,24),(17,23),(16,21),(15,20),(14,17),(13,15),(12,14),(9,11),(8,9),(7,8),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11_a3226
lemma s373 : SubRefuteFrom 5058579 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,20),(17,22),(16,22),(15,17),(14,15),(13,18),(12,14),(11,12),(10,18),(9,11),(8,10),(7,8),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s100_a3610 : SubRefuteFrom 954207744 (inpA 3610) 3 :=
  subRefuteFrom_mono (by decide +kernel) s100
lemma s374 : SubRefuteFrom 6923904 INP_ALL 3 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(24,27),(23,24),(22,26),(21,23),(20,26),(19,25),(18,24),(17,23),(16,20),(15,18),(14,17),(13,14),(9,11),(8,11),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s100_a3610
abbrev Ls375 : List (ℕ × ℕ) := [(6923904,4)]
abbrev Is375 : List W := mkInpwA 6923930 4260480 Ls375 INP_ALL
abbrev fs375 (k : ℕ) (s : St) : Bool := !noptF 6923930 4260480 2663450 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs375 : List St := (Is375.sublists.filter (okRoot 0xffffffff 0x20 0x20 4)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs375 : checkNodeS 6923930 4260480 2663450 0xffffffff 0x20 0x20 4 Ls375 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os375 : rs375.all (fs375 4) = true := by decide +kernel
lemma s375 : SubRefuteFrom 6923930 INP_ALL 4 := prove_submatAS cs375 (bc s374 ball_nil) os375
abbrev Ls376 : List (ℕ × ℕ) := [(460064475,9),(318846144,6),(5059776,6),(436315776,6),(5058579,5),(6923930,5)]
abbrev Is376 : List W := mkInpwA 460175067 323031745 Ls376 (inpA 3967)
abbrev fs376 (k : ℕ) (s : St) : Bool := !noptF 460175067 323031745 137143322 0xfffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs376 : List St := (Is376.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820 0x9248e38e0 9)).map (fun l => ⟨0, Nat.sub 0x9248e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs376 : checkNodeS 460175067 323031745 137143322 0xfffffffffffffffffffffffff 0x820820820 0x9248e38e0 9 Ls376 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os376 : rs376.all (fs376 9) = true := by decide +kernel
lemma s375_a3967 : SubRefuteFrom 6923930 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s375
lemma s373_a3967 : SubRefuteFrom 5058579 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s373
lemma s245_a3967 : SubRefuteFrom 436315776 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s245
lemma s50_a3967 : SubRefuteFrom 5059776 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s50
lemma s376 : SubRefuteFrom 460175067 (inpA 3967) 9 := prove_submatAS cs376 (bc s371 (bc s372 (bc s50_a3967 (bc s245_a3967 (bc s373_a3967 (bc s375_a3967 ball_nil)))))) os376
abbrev Ls377 : List (ℕ × ℕ) := [(460175067,10)]
abbrev Is377 : List W := mkInpwA 528349151 391205825 Ls377 (inpA 3967)
abbrev fs377 (k : ℕ) (s : St) : Bool := !noptF 528349151 391205825 137143326 0x3ffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs377 : List St := (Is377.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs377 : checkNodeS 528349151 391205825 137143326 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls377 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os377 : rs377.all (fs377 10) = true := by decide +kernel
lemma s377 : SubRefuteFrom 528349151 (inpA 3967) 10 := prove_submatAS cs377 (bc s376 ball_nil) os377
lemma s377_a1887 : SubRefuteFrom 528349151 (inpA 1887) 10 :=
  subRefuteFrom_mono (by decide +kernel) s377
lemma s384 : SubRefuteFrom 33814345664 (inpA 3967) 10 :=
  transportA [(29,34),(23,33),(17,32),(11,31),(5,30),(4,34),(3,33),(2,32),(1,31),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s377_a1887
lemma s388 : SubRefuteFrom 41886314496 (inpA 3967) 6 :=
  transportA [(34,35),(33,35),(29,35),(28,32),(27,31),(26,30),(25,35),(24,32),(23,31),(22,31),(21,31),(20,30),(19,35),(18,32),(17,19),(16,19),(15,19),(14,18),(13,23),(12,20),(11,19),(10,18),(9,23),(8,20),(7,19),(6,18),(5,23),(4,20),(3,19),(2,18),(1,23),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s203_a473
lemma s390 : SubRefuteFrom 42540466176 INP_ALL 5 :=
  transportA [(34,35),(33,35),(31,32),(30,35),(29,31),(28,30),(27,29),(24,26),(22,32),(21,35),(20,30),(19,31),(18,32),(17,19),(16,20),(15,23),(14,18),(13,19),(12,20),(11,23),(10,18),(9,19),(8,20),(7,23),(6,18),(5,19),(4,20),(3,23),(2,18),(1,19),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135_a985
lemma s385 : SubRefuteFrom 7518056448 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(30,33),(20,30),(19,20),(18,30),(17,18),(16,20),(15,30),(14,18),(13,32),(12,30),(11,12),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s386 : SubRefuteFrom 37590282240 INP_ALL 3 :=
  transportA [(33,34),(32,33),(31,33),(30,32),(23,31),(22,31),(21,31),(20,31),(19,30),(18,35),(17,35),(16,31),(15,30),(14,17),(13,31),(12,35),(11,12),(10,13),(9,30),(8,17),(7,31),(6,35),(5,30),(4,31),(3,35),(2,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
lemma s387 : SubRefuteFrom 40812306432 INP_ALL 3 :=
  transportA [(33,34),(32,35),(31,33),(22,23),(21,23),(19,20),(18,23),(16,19),(15,20),(14,17),(13,19),(12,23),(11,14),(10,13),(9,20),(8,17),(7,19),(6,23),(5,20),(4,19),(3,23),(2,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls391 : List (ℕ × ℕ) := [(41886314496,7),(42540466176,6),(7518056448,5),(37590282240,4),(40812306432,4)]
abbrev Is391 : List W := mkInpwA 42540625920 1192382464 Ls391 (inpA 3967)
abbrev fs391 (k : ℕ) (s : St) : Bool := !noptF 42540625920 1192382464 41348243456 0xffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs391 : List St := (Is391.sublists.filter (okRoot 0xffffffffffffffff 0x20820820 0x249238a1 8)).map (fun l => ⟨0, Nat.sub 0x249238a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs391 : checkNodeS 42540625920 1192382464 41348243456 0xffffffffffffffff 0x20820820 0x249238a1 8 Ls391 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os391 : rs391.all (fs391 8) = true := by decide +kernel
lemma s387_a3967 : SubRefuteFrom 40812306432 (inpA 3967) 3 :=
  subRefuteFrom_mono (by decide +kernel) s387
lemma s386_a3967 : SubRefuteFrom 37590282240 (inpA 3967) 3 :=
  subRefuteFrom_mono (by decide +kernel) s386
lemma s385_a3967 : SubRefuteFrom 7518056448 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s385
lemma s390_a3967 : SubRefuteFrom 42540466176 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s390
lemma s391 : SubRefuteFrom 42540625920 (inpA 3967) 8 := prove_submatAS cs391 (bc s388 (bc s390_a3967 (bc s385_a3967 (bc s386_a3967 (bc s387_a3967 ball_nil))))) os391
lemma s393 : SubRefuteFrom 41886316992 (inpA 3967) 7 :=
  transportA [(34,35),(33,35),(31,35),(26,27),(24,26),(23,27),(22,26),(21,23),(19,23),(17,25),(16,24),(15,22),(14,21),(13,16),(12,15),(10,11),(9,11),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s214_a506
lemma s394 : SubRefuteFrom 587348160 (inpA 3967) 5 :=
  transportA [(28,29),(26,29),(24,26),(22,25),(21,22),(19,21),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(12,14),(11,29),(10,29),(8,11),(7,17),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s395 : SubRefuteFrom 637692288 (inpA 3967) 5 :=
  transportA [(28,29),(26,29),(22,25),(21,22),(19,21),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(11,29),(10,29),(8,11),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a1426
lemma s396 : SubRefuteFrom 40358906176 INP_ALL 5 :=
  transportA [(34,35),(33,35),(28,29),(27,29),(22,23),(21,23),(10,11),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls397 : List (ℕ × ℕ) := []
abbrev Is397 : List W := mkInpwA 7635468736 1192231360 Ls397 INP_ALL
abbrev fs397 (k : ℕ) (s : St) : Bool := !noptF 7635468736 1192231360 6443237376 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs397 : List St := (Is397.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs397 : checkNodeS 7635468736 1192231360 6443237376 0xffffffff 0 0 4 Ls397 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os397 : rs397.all (fs397 4) = true := by decide +kernel
lemma s397 : SubRefuteFrom 7635468736 INP_ALL 4 := prove_submatAS cs397 ball_nil os397
abbrev Ls398 : List (ℕ × ℕ) := [(40358906176,6),(42540466176,6),(7635468736,5)]
abbrev Is398 : List W := mkInpwA 42540468672 1192233408 Ls398 INP_ALL
abbrev fs398 (k : ℕ) (s : St) : Bool := !noptF 42540468672 1192233408 41348235264 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs398 : List St := (Is398.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21820 6)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs398 : checkNodeS 42540468672 1192233408 41348235264 0x7fffffffffffffff 0x20820 0x21820 6 Ls398 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os398 : rs398.all (fs398 6) = true := by decide +kernel
lemma s398 : SubRefuteFrom 42540468672 INP_ALL 6 := prove_submatAS cs398 (bc s396 (bc s390 (bc s397 ball_nil))) os398
lemma s392 : SubRefuteFrom 7518056896 INP_ALL 5 :=
  transportA [(31,33),(25,27),(23,26),(22,25),(21,24),(19,24),(17,23),(16,22),(15,21),(14,17),(13,16),(12,15),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls399 : List (ℕ × ℕ) := [(42540625920,9),(41886316992,8),(587348160,6),(637692288,6),(42540468672,7),(7518056896,6)]
abbrev Is399 : List W := mkInpwA 42540628416 1192384960 Ls399 (inpA 3967)
abbrev fs399 (k : ℕ) (s : St) : Bool := !noptF 42540628416 1192384960 41348243456 0xffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs399 : List St := (Is399.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820 0x8e28e3860 9)).map (fun l => ⟨0, Nat.sub 0x8e28e3860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs399 : checkNodeS 42540628416 1192384960 41348243456 0xffffffffffffffffffffffff 0x820820820 0x8e28e3860 9 Ls399 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os399 : rs399.all (fs399 9) = true := by decide +kernel
lemma s392_a3967 : SubRefuteFrom 7518056896 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s392
lemma s398_a3967 : SubRefuteFrom 42540468672 (inpA 3967) 6 :=
  subRefuteFrom_mono (by decide +kernel) s398
lemma s399 : SubRefuteFrom 42540628416 (inpA 3967) 9 := prove_submatAS cs399 (bc s391 (bc s393 (bc s394 (bc s395 (bc s398_a3967 (bc s392_a3967 ball_nil)))))) os399
abbrev Ls400 : List (ℕ × ℕ) := [(42540628416,10)]
abbrev Is400 : List W := mkInpwA 51266911168 1192385472 Ls400 (inpA 3967)
abbrev fs400 (k : ℕ) (s : St) : Bool := !noptF 51266911168 1192385472 50074525696 0xfffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs400 : List St := (Is400.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs400 : checkNodeS 51266911168 1192385472 50074525696 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os400 : rs400.all (fs400 10) = true := by decide +kernel
lemma s400 : SubRefuteFrom 51266911168 (inpA 3967) 10 := prove_submatAS cs400 (bc s399 ball_nil) os400
abbrev Ls401 : List (ℕ × ℕ) := [(1005567680,10),(971247225,9),(851971250,8)]
abbrev Is401 : List W := mkInpwA 1005567739 323164897 Ls401 INP_ALL
abbrev fs401 (k : ℕ) (s : St) : Bool := !noptF 1005567739 323164897 682402842 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs401 : List St := (Is401.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x22860 10)).map (fun l => ⟨0, Nat.sub 0x22860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs401 : checkNodeS 1005567739 323164897 682402842 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x22860 10 Ls401 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os401 : rs401.all (fs401 10) = true := by decide +kernel
lemma s401 : SubRefuteFrom 1005567739 INP_ALL 10 := prove_submatAS cs401 (bc s310 (bc s255 (bc s97 ball_nil))) os401
abbrev Ls402 : List (ℕ × ℕ) := [(903089525,9),(906194358,9),(869219520,9)]
abbrev Is402 : List W := mkInpwA 937393655 391338465 Ls402 INP_ALL
abbrev fs402 (k : ℕ) (s : St) : Bool := !noptF 937393655 391338465 546055190 0xffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs402 : List St := (Is402.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs402 : checkNodeS 937393655 391338465 546055190 0xffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Ls402 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os402 : rs402.all (fs402 10) = true := by decide +kernel
lemma s402 : SubRefuteFrom 937393655 INP_ALL 10 := prove_submatAS cs402 (bc s271 (bc s352 (bc s307 ball_nil))) os402
lemma s405 : SubRefuteFrom 55616679987 INP_ALL 7 :=
  transportA [(33,35),(32,34),(30,31),(28,34),(27,35),(26,28),(24,30),(23,24),(22,31),(21,34),(20,30),(19,24),(18,31),(17,28),(16,30),(15,34),(14,16),(13,31),(11,24),(10,13),(9,30),(8,12),(7,13),(5,25),(4,31),(3,31),(2,13),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s407 : SubRefuteFrom 54774411315 INP_ALL 7 :=
  transportA [(33,34),(32,34),(31,32),(21,22),(20,22),(19,20),(15,16),(14,16),(13,14),(3,4),(2,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s198_a2925
lemma s257 : SubRefuteFrom 835129393 INP_ALL 6 :=
  transportA [(27,28),(26,28),(25,28),(24,25),(23,24),(22,28),(21,24),(20,28),(19,24),(18,29),(17,28),(15,17),(14,24),(13,29),(12,17),(11,16),(10,12),(9,17),(8,12),(7,17),(5,22),(4,18),(3,18),(2,18),(1,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s406 : SubRefuteFrom 13312050 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,21),(19,20),(16,22),(13,23),(11,16),(10,22),(9,11),(8,10),(7,22),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s381 : SubRefuteFrom 20406153216 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,33),(30,32),(21,22),(20,22),(19,30),(17,22),(16,22),(15,30),(14,18),(13,34),(12,30),(11,12),(10,18),(9,30),(8,30),(7,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s403 : SubRefuteFrom 587345955 INP_ALL 4 :=
  transportA [(28,29),(27,28),(25,27),(24,26),(23,25),(22,24),(21,23),(20,29),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(12,14),(11,25),(10,29),(9,11),(8,24),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14_a3354
abbrev Ls408 : List (ℕ × ℕ) := [(55616679987,8),(54774411315,8),(55630049280,8),(835129393,7),(54526156850,7),(834928689,6),(839065650,6),(851968050,6),(52626194481,6),(38177484800,6),(5058579,5),(13312050,5),(20406153216,5),(587345955,5)]
abbrev Is408 : List W := mkInpwA 55630049331 1396903969 Ls408 INP_ALL
abbrev fs408 (k : ℕ) (s : St) : Bool := !noptF 55630049331 1396903969 54233145362 0xfffffffffffffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rs408 : List St := (Is408.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820 0x9249248e38e38e28a1861 9)).map (fun l => ⟨0, Nat.sub 0x9249248e38e38e28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs408 : checkNodeS 55630049331 1396903969 54233145362 0xfffffffffffffffffffffffff 0x820820820820820820820 0x9249248e38e38e28a1861 9 Ls408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js408_0 : (rs408.take 21).all (fs408 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js408_1 : (rs408.drop 21).all (fs408 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os408 : rs408.all (fs408 9) = true :=
  all_first rs408 (fs408 9) 21 js408_0 js408_1
lemma s408 : SubRefuteFrom 55630049331 INP_ALL 9 := prove_submatAS cs408 (bc s405 (bc s407 (bc s315 (bc s257 (bc s358 (bc s250 (bc s349 (bc s13 (bc s277 (bc s320 (bc s373 (bc s406 (bc s381 (bc s403 ball_nil)))))))))))))) os408
abbrev Ls409 : List (ℕ × ℕ) := [(55630049331,10)]
abbrev Is409 : List W := mkInpwA 59993190455 1465077793 Ls409 (inpA 3967)
abbrev fs409 (k : ℕ) (s : St) : Bool := !noptF 59993190455 1465077793 58528112662 0xfffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs409 : List St := (Is409.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs409 : checkNodeS 59993190455 1465077793 58528112662 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os409 : rs409.all (fs409 10) = true := by decide +kernel
lemma s408_a3967 : SubRefuteFrom 55630049331 (inpA 3967) 9 :=
  subRefuteFrom_mono (by decide +kernel) s408
lemma s409 : SubRefuteFrom 59993190455 (inpA 3967) 10 := prove_submatAS cs409 (bc s408_a3967 ball_nil) os409
abbrev Ls410 : List (ℕ × ℕ) := [(55630049331,10)]
abbrev Is410 : List W := mkInpwA 64356331579 1396903969 Ls410 (inpA 3967)
abbrev fs410 (k : ℕ) (s : St) : Bool := !noptF 64356331579 1396903969 62959427610 0x3fffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs410 : List St := (Is410.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs410 : checkNodeS 64356331579 1396903969 62959427610 0x3fffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls410 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os410 : rs410.all (fs410 10) = true := by decide +kernel
lemma s410 : SubRefuteFrom 64356331579 (inpA 3967) 10 := prove_submatAS cs410 (bc s408_a3967 ball_nil) os410
lemma s415 : SubRefuteFrom 58902187392 INP_ALL 7 :=
  transportA [(33,35),(32,34),(31,35),(30,32),(29,32),(28,32),(27,31),(26,34),(25,26),(24,25),(22,32),(21,35),(20,22),(19,28),(18,29),(17,20),(16,26),(15,32),(14,28),(13,26),(12,26),(11,22),(9,22),(8,28),(7,34),(6,10),(5,22),(4,28),(3,34),(2,10),(1,28),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191_a2909
abbrev Ls416 : List (ℕ × ℕ) := [(851968050,6)]
abbrev Is416 : List W := mkInpwA 58902183990 374341664 Ls416 INP_ALL
abbrev fs416 (k : ℕ) (s : St) : Bool := !noptF 58902183990 374341664 58527842326 0xfffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs416 : List St := (Is416.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs416 : checkNodeS 58902183990 374341664 58527842326 0xfffffffffffffff 0x20 0x20 6 Ls416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os416 : rs416.all (fs416 6) = true := by decide +kernel
lemma s416 : SubRefuteFrom 58902183990 INP_ALL 6 := prove_submatAS cs416 (bc s13 ball_nil) os416
lemma s414 : SubRefuteFrom 23628088704 INP_ALL 4 :=
  transportA [(33,35),(32,33),(21,22),(19,22),(18,19),(17,20),(16,22),(15,19),(14,19),(13,19),(9,11),(8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s23_a3238
lemma s417 : SubRefuteFrom 41449684992 INP_ALL 3 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(28,29),(27,29),(26,29),(24,26),(23,26),(22,29),(21,25),(20,25),(19,23),(18,19),(17,26),(16,29),(15,20),(14,25),(13,23),(12,19),(11,26),(10,29),(9,20),(8,25),(7,23),(6,19),(5,20),(4,23),(3,19),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68_a3363
abbrev Ls418 : List (ℕ × ℕ) := [(920128950,9),(58902187392,8),(54525955250,7),(54539062400,7),(55848209716,7),(56706993460,7),(647495718,6),(58902183990,7),(23628088704,5),(56706993408,5),(41449684992,4)]
abbrev Is418 : List W := mkInpwA 58902187446 374344096 Ls418 INP_ALL
abbrev fs418 (k : ℕ) (s : St) : Bool := !noptF 58902187446 374344096 58527843350 0x7ffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs418 : List St := (Is418.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820820820 0x259248a38a28a2860 9)).map (fun l => ⟨0, Nat.sub 0x259248a38a28a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs418 : checkNodeS 58902187446 374344096 58527843350 0x7ffffffffffffffffffffffff 0x20820820820820820 0x259248a38a28a2860 9 Ls418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os418 : rs418.all (fs418 9) = true := by decide +kernel
lemma s418 : SubRefuteFrom 58902187446 INP_ALL 9 := prove_submatAS cs418 (bc s413 (bc s415 (bc s336 (bc s319 (bc s69 (bc s71 (bc s12 (bc s416 (bc s414 (bc s70 (bc s417 ball_nil))))))))))) os418
abbrev Ls419 : List (ℕ × ℕ) := [(58902187446,10),(903089525,9),(56922213749,9)]
abbrev Is419 : List W := mkInpwA 59992968695 1464863201 Ls419 INP_ALL
abbrev fs419 (k : ℕ) (s : St) : Bool := !noptF 59992968695 1464863201 58528105494 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs419 : List St := (Is419.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs419 : checkNodeS 59992968695 1464863201 58528105494 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10 Ls419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os419 : rs419.all (fs419 10) = true := by decide +kernel
lemma s419 : SubRefuteFrom 59992968695 INP_ALL 10 := prove_submatAS cs419 (bc s418 (bc s271 (bc s281 ball_nil))) os419
lemma s437 : SubRefuteFrom 6124992 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,19),(17,19),(16,18),(15,18),(14,18),(13,18),(12,13),(11,14),(10,20),(9,13),(8,14),(7,20),(6,19),(5,7),(4,13),(3,19),(2,13),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s438 : SubRefuteFrom 14380416 INP_ALL 6 :=
  transportA [(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(20,21),(19,23),(18,23),(16,19),(15,23),(14,17),(13,23),(12,19),(11,14),(10,20),(9,13),(8,14),(7,20),(6,19),(5,7),(4,13),(3,19),(2,13),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
lemma s421 : SubRefuteFrom 95703 INP_ALL 5 :=
  transportA [(32,33),(31,33),(29,32),(28,31),(27,28),(25,30),(24,29),(23,29),(22,28),(21,26),(20,22),(19,27),(18,22),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,20),(10,19),(9,11),(8,12),(7,18),(6,12),(5,17),(4,15),(3,11),(2,9),(1,5),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
lemma s397_a506 : SubRefuteFrom 7635468736 (inpA 506) 4 :=
  subRefuteFrom_mono (by decide +kernel) s397
lemma s422 : SubRefuteFrom 212211 INP_ALL 4 :=
  transportA [(31,32),(29,32),(28,31),(27,30),(26,27),(25,26),(24,26),(23,29),(22,28),(21,27),(20,21),(19,22),(18,22),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,20),(10,19),(9,18),(8,12),(7,8),(6,12),(5,15),(4,14),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s397_a506
abbrev Ls423 : List (ℕ × ℕ) := [(95703,6),(224694,6),(212211,5)]
abbrev Is423 : List W := mkInpwA 228855 219617 Ls423 INP_ALL
abbrev fs423 (k : ℕ) (s : St) : Bool := !noptF 228855 219617 9238 0x3ffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs423 : List St := (Is423.sublists.filter (okRoot 0x3ffffffffffff 0x20820 0x21820 6)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs423 : checkNodeS 228855 219617 9238 0x3ffffffffffff 0x20820 0x21820 6 Ls423 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os423 : rs423.all (fs423 6) = true := by decide +kernel
lemma s423 : SubRefuteFrom 228855 INP_ALL 6 := prove_submatAS cs423 (bc s421 (bc s351 (bc s422 ball_nil))) os423
lemma s423_a3527 : SubRefuteFrom 228855 (inpA 3527) 6 :=
  subRefuteFrom_mono (by decide +kernel) s423
lemma s441 : SubRefuteFrom 937390080 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,29),(25,29),(24,26),(23,26),(22,28),(21,24),(20,22),(18,20),(17,28),(16,25),(15,18),(14,24),(13,29),(12,26),(11,16),(10,13),(9,23),(8,12),(7,17),(6,14),(5,22),(4,19),(3,20),(2,18),(1,23),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s423_a3527
lemma s439 : SubRefuteFrom 664694784 INP_ALL 5 :=
  transportA [(31,33),(29,32),(28,31),(27,30),(26,30),(25,30),(24,25),(23,28),(22,27),(21,22),(20,25),(19,22),(18,26),(17,21),(14,26),(13,14),(12,20),(11,26),(10,14),(9,20),(8,26),(7,14),(6,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls442 : List (ℕ × ℕ) := [(869219520,9),(6124992,7),(14380416,7),(903089472,7),(920128896,7),(937390080,7),(664694784,6)]
abbrev Is442 : List W := mkInpwA 937393600 391338432 Ls442 INP_ALL
abbrev fs442 (k : ℕ) (s : St) : Bool := !noptF 937393600 391338432 546055168 0xfffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs442 : List St := (Is442.sublists.filter (okRoot 0xfffffffffffffffffffff 0x20820820820 0x238a28a28a0 9)).map (fun l => ⟨0, Nat.sub 0x238a28a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs442 : checkNodeS 937393600 391338432 546055168 0xfffffffffffffffffffff 0x20820820820 0x238a28a28a0 9 Ls442 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os442 : rs442.all (fs442 9) = true := by decide +kernel
lemma s442 : SubRefuteFrom 937393600 INP_ALL 9 := prove_submatAS cs442 (bc s307 (bc s437 (bc s438 (bc s269 (bc s412 (bc s441 (bc s439 ball_nil))))))) os442
lemma s442_a3550 : SubRefuteFrom 937393600 (inpA 3550) 9 :=
  subRefuteFrom_mono (by decide +kernel) s442
lemma s424 : SubRefuteFrom 922975735 INP_ALL 9 :=
  transportA [(24,26),(21,23),(20,22),(18,22),(17,28),(16,25),(15,22),(14,26),(13,29),(12,24),(11,25),(10,29),(9,21),(8,24),(7,28),(6,26),(5,20),(4,19),(3,18),(2,15),(1,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s442_a3550
lemma s426 : SubRefuteFrom 42530402343 INP_ALL 7 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(30,31),(28,30),(27,35),(24,32),(23,24),(22,31),(21,30),(20,32),(19,24),(18,31),(17,26),(16,30),(15,32),(11,24),(10,31),(9,30),(8,12),(7,31),(5,25),(3,31),(2,13),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s428 : SubRefuteFrom 57797512565 INP_ALL 7 :=
  transportA [(33,35),(32,34),(31,32),(30,34),(28,30),(27,35),(26,30),(25,28),(24,30),(23,32),(22,34),(21,26),(20,30),(19,32),(18,34),(17,26),(16,30),(15,32),(14,34),(13,30),(11,24),(10,30),(9,30),(8,34),(7,34),(6,7),(5,28),(4,34),(3,34),(2,10),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218_a2967
lemma s398_a2554 : SubRefuteFrom 42540468672 (inpA 2554) 6 :=
  subRefuteFrom_mono (by decide +kernel) s398
lemma s430 : SubRefuteFrom 54761045235 INP_ALL 6 :=
  transportA [(34,35),(33,35),(32,35),(31,35),(30,31),(29,35),(28,29),(27,28),(26,30),(25,31),(24,25),(23,31),(22,27),(21,26),(19,21),(18,21),(17,25),(16,24),(15,23),(14,22),(13,21),(12,20),(11,30),(10,19),(9,18),(8,12),(7,8),(6,12),(5,15),(4,14),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s398_a2554
lemma s431 : SubRefuteFrom 24696157632 INP_ALL 5 :=
  transportA [(33,34),(31,32),(30,31),(29,32),(28,32),(27,32),(25,26),(24,25),(23,25),(22,24),(21,31),(20,30),(19,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,17),(11,15),(10,11),(9,30),(8,12),(7,9),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a890
abbrev Ls432 : List (ℕ × ℕ) := [(58888252854,10),(922975735,10),(55616683200,8),(42530402343,8),(57797512565,8),(54761045235,7),(24696157632,6)]
abbrev Is432 : List W := mkInpwA 59978776055 1459837409 Ls432 INP_ALL
abbrev fs432 (k : ℕ) (s : St) : Bool := !noptF 59978776055 1459837409 58518938646 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs432 : List St := (Is432.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x248e28a2820 10)).map (fun l => ⟨0, Nat.sub 0x248e28a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs432 : checkNodeS 59978776055 1459837409 58518938646 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x248e28a2820 10 Ls432 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os432 : rs432.all (fs432 10) = true := by decide +kernel
lemma s432 : SubRefuteFrom 59978776055 INP_ALL 10 := prove_submatAS cs432 (bc s360 (bc s424 (bc s314 (bc s426 (bc s428 (bc s430 (bc s431 ball_nil))))))) os432
lemma s369_a1499 : SubRefuteFrom 528222175 (inpA 1499) 9 :=
  subRefuteFrom_mono (by decide +kernel) s369
lemma s435 : SubRefuteFrom 59070447040 (inpA 3967) 9 :=
  transportA [(33,35),(32,34),(31,34),(29,32),(28,35),(27,31),(26,34),(25,30),(24,32),(21,23),(19,23),(17,30),(16,35),(15,30),(14,34),(13,31),(12,32),(11,35),(9,11),(7,11),(5,30),(4,34),(3,31),(2,32),(1,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s369_a1499
lemma s443 : SubRefuteFrom 57996438912 INP_ALL 7 :=
  transportA [(34,35),(33,34),(32,34),(31,35),(30,31),(29,32),(28,34),(27,35),(26,31),(25,34),(24,34),(23,32),(22,31),(21,31),(20,34),(19,32),(18,32),(17,20),(16,32),(15,32),(14,16),(13,14),(12,14),(11,22),(9,22),(8,16),(7,34),(6,10),(5,22),(4,16),(3,34),(2,10),(1,16),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191_a2909
lemma s315_a3324 : SubRefuteFrom 55630049280 (inpA 3324) 7 :=
  subRefuteFrom_mono (by decide +kernel) s315
lemma s444 : SubRefuteFrom 42540625920 INP_ALL 7 :=
  transportA [(33,34),(32,33),(27,28),(26,27),(21,22),(20,21),(15,16),(14,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s315_a3324
abbrev Ls445 : List (ℕ × ℕ) := [(55630052544,10),(937393600,10),(57996438912,8),(58902187392,8),(42540625920,8),(54526160000,7),(22554170688,7)]
abbrev Is445 : List W := mkInpwA 59993193920 1465080256 Ls445 INP_ALL
abbrev fs445 (k : ℕ) (s : St) : Bool := !noptF 59993193920 1465080256 58528113664 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs445 : List St := (Is445.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2820 10)).map (fun l => ⟨0, Nat.sub 0x238e28a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs445 : checkNodeS 59993193920 1465080256 58528113664 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2820 10 Ls445 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os445 : rs445.all (fs445 10) = true := by decide +kernel
lemma s445 : SubRefuteFrom 59993193920 INP_ALL 10 := prove_submatAS cs445 (bc s321 (bc s442 (bc s443 (bc s415 (bc s444 (bc s26 (bc s288 ball_nil))))))) os445
lemma s408_a3325 : SubRefuteFrom 55630049331 (inpA 3325) 9 :=
  subRefuteFrom_mono (by decide +kernel) s408
lemma s449 : SubRefuteFrom 42540625959 INP_ALL 9 :=
  transportA [(33,34),(32,33),(27,28),(26,27),(21,22),(20,21),(15,16),(14,15),(3,4),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s408_a3325
lemma s291_a2927 : SubRefuteFrom 48330365805 (inpA 2927) 8 :=
  subRefuteFrom_mono (by decide +kernel) s291
lemma s451 : SubRefuteFrom 41886317031 INP_ALL 8 :=
  transportA [(31,33),(19,21),(13,15),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s291_a2927
abbrev Ls452 : List (ℕ × ℕ) := [(38177484800,6)]
abbrev Is452 : List W := mkInpwA 38177487040 1124210880 Ls452 INP_ALL
abbrev fs452 (k : ℕ) (s : St) : Bool := !noptF 38177487040 1124210880 37053276160 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs452 : List St := (Is452.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs452 : checkNodeS 38177487040 1124210880 37053276160 0xffffffffffffff 0x20 0x20 6 Ls452 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os452 : rs452.all (fs452 6) = true := by decide +kernel
lemma s452 : SubRefuteFrom 38177487040 INP_ALL 6 := prove_submatAS cs452 (bc s320 ball_nil) os452
lemma s452_a2302 : SubRefuteFrom 38177487040 (inpA 2302) 6 :=
  subRefuteFrom_mono (by decide +kernel) s452
lemma s454 : SubRefuteFrom 41449843072 INP_ALL 6 :=
  transportA [(30,32),(24,26),(23,35),(20,32),(19,31),(18,32),(12,14),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s452_a2302
lemma s456 : SubRefuteFrom 7635497408 INP_ALL 6 :=
  transportA [(30,31),(29,32),(28,30),(27,31),(24,32),(23,24),(22,30),(21,31),(20,25),(18,30),(17,26),(16,20),(15,32),(13,32),(11,24),(10,18),(9,31),(8,12),(7,30),(5,25),(4,19),(3,7),(2,13),(1,31),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s423_a3527
lemma s459 : SubRefuteFrom 40359057728 INP_ALL 6 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(30,35),(29,35),(28,30),(27,32),(25,29),(24,32),(23,24),(22,35),(21,30),(20,26),(19,23),(18,24),(17,26),(16,20),(15,29),(14,26),(13,32),(12,24),(11,12),(10,18),(9,35),(8,24),(7,30),(5,17),(4,23),(3,11),(2,29),(1,35),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s423_a3527
abbrev Ls460 : List (ℕ × ℕ) := [(42540625920,8),(38177487040,7),(41449843072,7),(7635497408,7),(40359057728,7)]
abbrev Is460 : List W := mkInpwA 42540628416 1192384960 Ls460 INP_ALL
abbrev fs460 (k : ℕ) (s : St) : Bool := !noptF 42540628416 1192384960 41348243456 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs460 : List St := (Is460.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820 0x21861860 8)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs460 : checkNodeS 42540628416 1192384960 41348243456 0xffffffffffffffffffffffff 0x20820820 0x21861860 8 Ls460 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os460 : rs460.all (fs460 8) = true := by decide +kernel
lemma s460 : SubRefuteFrom 42540628416 INP_ALL 8 := prove_submatAS cs460 (bc s444 (bc s452 (bc s454 (bc s456 (bc s459 ball_nil))))) os460
abbrev Ls461 : List (ℕ × ℕ) := []
abbrev Is461 : List W := mkInpwA 40349358437 1157781857 Ls461 INP_ALL
abbrev fs461 (k : ℕ) (s : St) : Bool := !noptF 40349358437 1157781857 39191576580 0xfffffffffff 0 k s.ls s.pz s.ws
abbrev rs461 : List St := (Is461.sublists.filter (okRoot 0xfffffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs461 : checkNodeS 40349358437 1157781857 39191576580 0xfffffffffff 0 0 5 Ls461 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os461 : rs461.all (fs461 5) = true := by decide +kernel
lemma s461 : SubRefuteFrom 40349358437 INP_ALL 5 := prove_submatAS cs461 ball_nil os461
abbrev Ls462 : List (ℕ × ℕ) := [(42530402343,8),(637692326,7),(40349358437,6)]
abbrev Is462 : List W := mkInpwA 42530404839 1191336417 Ls462 INP_ALL
abbrev fs462 (k : ℕ) (s : St) : Bool := !noptF 42530404839 1191336417 41339068422 0x7ffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs462 : List St := (Is462.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20820 0x22860 8)).map (fun l => ⟨0, Nat.sub 0x22860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs462 : checkNodeS 42530404839 1191336417 41339068422 0x7ffffffffffffffffffffff 0x20820 0x22860 8 Ls462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os462 : rs462.all (fs462 8) = true := by decide +kernel
lemma s462 : SubRefuteFrom 42530404839 INP_ALL 8 := prove_submatAS cs462 (bc s426 (bc s167 (bc s461 ball_nil))) os462
lemma s463 : SubRefuteFrom 38177343715 INP_ALL 6 :=
  transportA [(16,17),(15,16),(14,15),(12,13),(10,14),(9,13),(8,12),(5,10),(4,9),(3,8),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s452_a2302
abbrev Ls464 : List (ℕ × ℕ) := [(42540625959,10),(41886317031,9),(42540628416,9),(42530404839,9),(38177343715,7),(7635497408,7),(647498150,7),(39738149221,7),(630458725,7)]
abbrev Is464 : List W := mkInpwA 42540628455 1192384993 Ls464 INP_ALL
abbrev fs464 (k : ℕ) (s : St) : Bool := !noptF 42540628455 1192384993 41348243462 0xfffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs464 : List St := (Is464.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38e3861860 10)).map (fun l => ⟨0, Nat.sub 0x238e38e3861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs464 : checkNodeS 42540628455 1192384993 41348243462 0xfffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38e3861860 10 Ls464 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os464 : rs464.all (fs464 10) = true := by decide +kernel
lemma s464 : SubRefuteFrom 42540628455 INP_ALL 10 := prove_submatAS cs464 (bc s449 (bc s451 (bc s460 (bc s462 (bc s463 (bc s456 (bc s411 (bc s276 (bc s267 ball_nil))))))))) os464
abbrev Ls465 : List (ℕ × ℕ) := [(920128950,9),(988286650,9)]
abbrev Is465 : List W := mkInpwA 1056444350 374344608 Ls465 INP_ALL
abbrev fs465 (k : ℕ) (s : St) : Bool := !noptF 1056444350 374344608 682099742 0xfffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs465 : List St := (Is465.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820 0x820 9)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs465 : checkNodeS 1056444350 374344608 682099742 0xfffffffffffffffffffffffff 0x820 0x820 9 Ls465 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os465 : rs465.all (fs465 9) = true := by decide +kernel
lemma s465 : SubRefuteFrom 1056444350 INP_ALL 9 := prove_submatAS cs465 (bc s413 (bc s106 ball_nil)) os465
abbrev Ls466 : List (ℕ × ℕ) := [(903089525,9),(56922213749,9)]
abbrev Is466 : List W := mkInpwA 57811406197 1431308641 Ls466 INP_ALL
abbrev fs466 (k : ℕ) (s : St) : Bool := !noptF 57811406197 1431308641 56380097556 0x7ffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs466 : List St := (Is466.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820 0x820 9)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs466 : checkNodeS 57811406197 1431308641 56380097556 0x7ffffffffffffffffffffffff 0x820 0x820 9 Ls466 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os466 : rs466.all (fs466 9) = true := by decide +kernel
lemma s466 : SubRefuteFrom 57811406197 INP_ALL 9 := prove_submatAS cs466 (bc s271 (bc s281 ball_nil)) os466
abbrev Ls467 : List (ℕ × ℕ) := [(869010675,9),(869219520,9)]
abbrev Is467 : List W := mkInpwA 869219571 323164385 Ls467 INP_ALL
abbrev fs467 (k : ℕ) (s : St) : Bool := !noptF 869219571 323164385 546055186 0xffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs467 : List St := (Is467.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820 0x820 9)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs467 : checkNodeS 869219571 323164385 546055186 0xffffffffffffffffffffffff 0x820 0x820 9 Ls467 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os467 : rs467.all (fs467 9) = true := by decide +kernel
lemma s467 : SubRefuteFrom 869219571 INP_ALL 9 := prove_submatAS cs467 (bc s334 (bc s307 ball_nil)) os467
lemma s469 : SubRefuteFrom 22906406208 INP_ALL 6 :=
  transportA [(33,34),(32,34),(31,32),(29,34),(28,34),(27,32),(25,30),(24,30),(23,34),(22,24),(21,32),(20,26),(19,30),(18,28),(17,34),(16,24),(15,32),(14,26),(13,30),(12,28),(11,24),(10,30),(9,32),(8,26),(7,28),(6,34),(5,30),(4,32),(3,34),(2,32),(1,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167_a2455
abbrev Ls470 : List (ℕ × ℕ) := [(22554170688,7),(22906406208,7),(436315776,6),(20406076608,6),(26850100800,6)]
abbrev Is470 : List W := mkInpwA 33814345664 1464947648 Ls470 INP_ALL
abbrev fs470 (k : ℕ) (s : St) : Bool := !noptF 33814345664 1464947648 32349398016 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs470 : List St := (Is470.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e38a2 9)).map (fun l => ⟨0, Nat.sub 0x238e38a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs470 : checkNodeS 33814345664 1464947648 32349398016 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e38a2 9 Ls470 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os470 : rs470.all (fs470 9) = true := by decide +kernel
lemma s470 : SubRefuteFrom 33814345664 INP_ALL 9 := prove_submatAS cs470 (bc s288 (bc s469 (bc s245 (bc s51 (bc s227 ball_nil))))) os470
abbrev LFT_1 : List (ℕ × ℕ) := [(61218229881,10),(920128950,10)]
abbrev IFT_1 : List W := mkInpwA 68719476735 1465080801 LFT_1 (inpA 4087)
abbrev fFT_1 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_1 : List St := (IFT_1.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e3 13 l)).map (fun l => ⟨0, Nat.sub 0x8e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_1 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e3 13 LFT_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_1 : rFT_1.all (fFT_1 13) = true := by decide +kernel
lemma FT_1 : RootFree 68719476735 (inpA 4087) 13 [] := prove_rootFreeS cFT_1 (bc s6 (bc s16 ball_nil)) oFT_1
abbrev LFT_3 : List (ℕ × ℕ) := [(63250345658,11)]
abbrev IFT_3 : List W := mkInpwA 68719476735 1465080801 LFT_3 (inpA 2047)
abbrev fFT_3 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_3 : List St := (IFT_3.sublists.filter (fun l => reqIn 68719476735 [16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 l)).map (fun l => ⟨0, Nat.sub 0x22 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_3 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 LFT_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_3 : rFT_3.all (fFT_3 13) = true := by decide +kernel
lemma FT_3 : RootFree 68719476735 (inpA 2047) 13 [16515072] := prove_rootFreeS cFT_3 (bc s28 ball_nil) oFT_3
abbrev LFT_5 : List (ℕ × ℕ) := [(494143325,10),(24702186944,10)]
abbrev IFT_5 : List W := mkInpwA 68719476735 1465080801 LFT_5 (inpA 4031)
abbrev fFT_5 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_5 : List St := (IFT_5.sublists.filter (fun l => reqIn 68719476735 [34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e3 13 l)).map (fun l => ⟨0, Nat.sub 0x8e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_5 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e3 13 LFT_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_5 : rFT_5.all (fFT_5 13) = true := by decide +kernel
lemma FT_5 : RootFree 68719476735 (inpA 4031) 13 [34905131040,16515072] := prove_rootFreeS cFT_5 (bc s40 (bc s52 ball_nil)) oFT_5
abbrev LFT_7 : List (ℕ × ℕ) := [(57811623285,12)]
abbrev IFT_7 : List W := mkInpwA 68719476735 1465080801 LFT_7 (inpA 3071)
abbrev fFT_7 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_7 : List St := (IFT_7.sublists.filter (fun l => reqIn 68719476735 [1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 13 l)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_7 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 13 LFT_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_7 : rFT_7.all (fFT_7 13) = true := by decide +kernel
lemma FT_7 : RootFree 68719476735 (inpA 3071) 13 [1090785345,34905131040,16515072] := prove_rootFreeS cFT_7 (bc s87 ball_nil) oFT_7
abbrev LFT_9 : List (ℕ × ℕ) := [(1005326075,11),(903089525,10)]
abbrev IFT_9 : List W := mkInpwA 68719476735 1465080801 LFT_9 (inpA 4094)
abbrev fFT_9 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_9 : List St := (IFT_9.sublists.filter (fun l => reqIn 68719476735 [17452565520,1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e2 13 l)).map (fun l => ⟨0, Nat.sub 0x8e2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_9 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e2 13 LFT_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_9 : rFT_9.all (fFT_9 13) = true := by decide +kernel
lemma FT_9 : RootFree 68719476735 (inpA 4094) 13 [17452565520,1090785345,34905131040,16515072] := prove_rootFreeS cFT_9 (bc s109 (bc s116 ball_nil)) oFT_9
abbrev LFT_11 : List (ℕ × ℕ) := [(801042479,11)]
abbrev IFT_11 : List W := mkInpwA 68719476735 1465080801 LFT_11 (inpA 4079)
abbrev fFT_11 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_11 : List St := (IFT_11.sublists.filter (fun l => reqIn 68719476735 [63,17452565520,1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 l)).map (fun l => ⟨0, Nat.sub 0x22 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_11 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 LFT_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_11 : rFT_11.all (fFT_11 13) = true := by decide +kernel
lemma FT_11 : RootFree 68719476735 (inpA 4079) 13 [63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeS cFT_11 (bc s136 ball_nil) oFT_11
abbrev LFT_13 : List (ℕ × ℕ) := [(801045487,12),(42540625959,11)]
abbrev IFT_13 : List W := mkInpwA 68719476735 1465080801 LFT_13 (inpA 3839)
abbrev fFT_13 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_13 : List St := (IFT_13.sublists.filter (fun l => reqIn 68719476735 [1056964608,63,17452565520,1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a1 13 l)).map (fun l => ⟨0, Nat.sub 0x8a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_13 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a1 13 LFT_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_13 : rFT_13.all (fFT_13 13) = true := by decide +kernel
lemma FT_13 : RootFree 68719476735 (inpA 3839) 13 [1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeS cFT_13 (bc s174 (bc s186 ball_nil)) oFT_13
abbrev LFT_15 : List (ℕ × ℕ) := [(51266911215,12),(66537905984,11),(33814345664,11),(1039654781,11),(65514495869,11),(64356335296,11),(64356093691,11),(67612438462,11),(64356331579,11),(990101243,10),(528222175,10)]
abbrev IFT_15 : List W := mkInpwA 68719476735 1465080801 LFT_15 (inpA 3583)
abbrev fFT_15 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rFT_15 : List St := (IFT_15.sublists.filter (fun l => reqIn 68719476735 [4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e28a28a28a28a1 13 l)).map (fun l => ⟨0, Nat.sub 0x238e28a28a28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_15 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e28a28a28a28a1 13 LFT_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_15_0 : (rFT_15.take 1).all (fFT_15 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_15_1 : ((rFT_15.drop 1).take 1).all (fFT_15 13) = true := by decide +kernel
abbrev Hx1 : List St := ((rFT_15.drop 2).take 1)
abbrev Cx1 : List St := (Hx1.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 12))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_0 : (Cx1.take 3).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_1 : ((Cx1.drop 3).take 1).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_2 : (Cx1.drop 4).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fFT_15 12) = true :=
  all_first Cx1 (fFT_15 12) 3 jx1c_0 (all_next Cx1 (fFT_15 12) 3 1 jx1c_1 jx1c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx1 : Hx1.all (fun s => !isGoalW 1465080801 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fFT_15 13) = true :=
  expand_refute 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 10 Hx1 gx1 hx1
abbrev Hx2 : List St := (rFT_15.drop 3)
abbrev Cx2 : List St := (Hx2.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 12))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_0 : (Cx2.take 2).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_1 : ((Cx2.drop 2).take 1).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_2 : ((Cx2.drop 3).take 5).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_3 : ((Cx2.drop 8).take 6).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_4 : (Cx2.drop 14).all (fFT_15 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fFT_15 12) = true :=
  all_first Cx2 (fFT_15 12) 2 jx2c_0 (all_next Cx2 (fFT_15 12) 2 1 jx2c_1 (all_next Cx2 (fFT_15 12) 3 5 jx2c_2 (all_next Cx2 (fFT_15 12) 8 6 jx2c_3 jx2c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx2 : Hx2.all (fun s => !isGoalW 1465080801 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fFT_15 13) = true :=
  expand_refute 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820 10 Hx2 gx2 hx2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_15 : rFT_15.all (fFT_15 13) = true :=
  all_first rFT_15 (fFT_15 13) 1 jFT_15_0 (all_next rFT_15 (fFT_15 13) 1 1 jFT_15_1 (all_next rFT_15 (fFT_15 13) 2 1 ex1 ex2))
lemma s361_a3583 : SubRefuteFrom 67612438462 (inpA 3583) 10 :=
  subRefuteFrom_mono (by decide +kernel) s361
lemma s346_a3583 : SubRefuteFrom 64356093691 (inpA 3583) 10 :=
  subRefuteFrom_mono (by decide +kernel) s346
lemma s331_a3583 : SubRefuteFrom 64356335296 (inpA 3583) 10 :=
  subRefuteFrom_mono (by decide +kernel) s331
lemma s301_a3583 : SubRefuteFrom 65514495869 (inpA 3583) 10 :=
  subRefuteFrom_mono (by decide +kernel) s301
lemma s275_a3583 : SubRefuteFrom 1039654781 (inpA 3583) 10 :=
  subRefuteFrom_mono (by decide +kernel) s275
lemma FT_15 : RootFree 68719476735 (inpA 3583) 13 [4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeS cFT_15 (bc s219 (bc s236 (bc s248 (bc s275_a3583 (bc s301_a3583 (bc s331_a3583 (bc s346_a3583 (bc s361_a3583 (bc s364 (bc s367 (bc s369 ball_nil))))))))))) oFT_15
abbrev LFT_17 : List (ℕ × ℕ) := [(528349151,11),(33814345664,11),(51266911168,11),(1005567739,11),(937393655,11),(59993190455,11),(64356331579,11),(64356335296,11),(59992968695,11),(59978776055,11),(67612438462,11),(59070447040,10)]
abbrev IFT_17 : List W := mkInpwA 68719476735 1465080801 LFT_17 (inpA 3967)
abbrev fFT_17 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rFT_17 : List St := (IFT_17.sublists.filter (fun l => reqIn 68719476735 [8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e28a28a28a28a28a2 13 l)).map (fun l => ⟨0, Nat.sub 0x8e28a28a28a28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_17 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e28a28a28a28a28a2 13 LFT_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_17_0 : (rFT_17.take 1).all (fFT_17 13) = true := by decide +kernel
abbrev Hx3 : List St := ((rFT_17.drop 1).take 1)
abbrev Cx3 : List St := (Hx3.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_0 : (Cx3.take 1).all (fFT_17 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_1 : ((Cx3.drop 1).take 1).all (fFT_17 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_2 : ((Cx3.drop 2).take 5).all (fFT_17 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_3 : ((Cx3.drop 7).take 1).all (fFT_17 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_4 : (Cx3.drop 8).all (fFT_17 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fFT_17 12) = true :=
  all_first Cx3 (fFT_17 12) 1 jx3c_0 (all_next Cx3 (fFT_17 12) 1 1 jx3c_1 (all_next Cx3 (fFT_17 12) 2 5 jx3c_2 (all_next Cx3 (fFT_17 12) 7 1 jx3c_3 jx3c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx3 : Hx3.all (fun s => !isGoalW 1465080801 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fFT_17 13) = true :=
  expand_refute 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 Hx3 gx3 hx3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_17_2 : ((rFT_17.drop 2).take 1).all (fFT_17 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_17_3 : (rFT_17.drop 3).all (fFT_17 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_17 : rFT_17.all (fFT_17 13) = true :=
  all_first rFT_17 (fFT_17 13) 1 jFT_17_0 (all_next rFT_17 (fFT_17 13) 1 1 ex3 (all_next rFT_17 (fFT_17 13) 2 1 jFT_17_2 jFT_17_3))
lemma s361_a3967 : SubRefuteFrom 67612438462 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s361
lemma s432_a3967 : SubRefuteFrom 59978776055 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s432
lemma s419_a3967 : SubRefuteFrom 59992968695 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s419
lemma s331_a3967 : SubRefuteFrom 64356335296 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s331
lemma s402_a3967 : SubRefuteFrom 937393655 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s402
lemma s401_a3967 : SubRefuteFrom 1005567739 (inpA 3967) 10 :=
  subRefuteFrom_mono (by decide +kernel) s401
lemma FT_17 : RootFree 68719476735 (inpA 3967) 13 [8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeS cFT_17 (bc s377 (bc s384 (bc s400 (bc s401_a3967 (bc s402_a3967 (bc s409 (bc s410 (bc s331_a3967 (bc s419_a3967 (bc s432_a3967 (bc s361_a3967 (bc s435 ball_nil)))))))))))) oFT_17
theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem prove_rootFreeExactReq {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hAreq : A.all (fun a => req.contains a) = true)
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K req := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ req, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    have hr' : r ∈ req := List.contains_iff_mem.mp (List.all_eq_true.mp hAreq r hr)
    exact heq ▸ hreq' r hr'
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1Req {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit (k + 3) lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hAreq : A.all (fun a => req.contains a) = true)
    (h1 : !isGoalW target (mkInpwA M target lanes A) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) req := by
  apply prove_rootFreeExactReq hchk hL hAreq
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl
    
abbrev LFT_18 : List (ℕ × ℕ) := [(64356335296,11),(59978776055,11),(59993193920,11),(67612438462,11),(42540628455,11),(1056444350,10),(57811406197,10),(869219571,10),(1040445374,10),(56922430837,10),(971480697,10),(55629843699,10),(42540625959,10),(33814345664,10)]
abbrev fFT_18 (k : ℕ) (s : St) : Bool := !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_18 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8e38e38e38e38e28a28a2 13 LFT_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_18_0 : checkNodeS 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
abbrev IFT_18_m4057 : List W := mkInpwA 68719476735 1465080801 [] (inpA 4057)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4057 : (let inpw := IFT_18_m4057; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4057 : RootFree 68719476735 (inpA 4057) 13 [2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4057
abbrev IFT_18_m4089 : List W := mkInpwA 68719476735 1465080801 [] (inpA 4089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4089 : (let inpw := IFT_18_m4089; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4089_r10 : RootFree 68719476735 (inpA 4089) 13 [67645734912,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4089
lemma FT_18_s4089 : RootFree 68719476735 (inpA 4089) 13 [2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 67645734912 (by decide +kernel) FT_18_s4057 FT_18_s4089_r10
abbrev IFT_18_m4061 : List W := mkInpwA 68719476735 1465080801 [] (inpA 4061)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4061 : (let inpw := IFT_18_m4061; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4061 : RootFree 68719476735 (inpA 4061) 13 [258048,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4061
abbrev IFT_18_m4093 : List W := mkInpwA 68719476735 1465080801 LFT_18 (inpA 4093)
lemma s470_a4093 : SubRefuteFrom 33814345664 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s470
lemma s449_a4093 : SubRefuteFrom 42540625959 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s340_a4093 : SubRefuteFrom 55629843699 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s340
lemma s265_a4093 : SubRefuteFrom 971480697 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s265
lemma s289_a4093 : SubRefuteFrom 56922430837 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s289
lemma s356_a4093 : SubRefuteFrom 1040445374 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s356
lemma s467_a4093 : SubRefuteFrom 869219571 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s467
lemma s466_a4093 : SubRefuteFrom 57811406197 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s466
lemma s465_a4093 : SubRefuteFrom 1056444350 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s465
lemma s464_a4093 : SubRefuteFrom 42540628455 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s464
lemma s361_a4093 : SubRefuteFrom 67612438462 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s361
lemma s445_a4093 : SubRefuteFrom 59993193920 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s445
lemma s432_a4093 : SubRefuteFrom 59978776055 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s432
lemma s331_a4093 : SubRefuteFrom 64356335296 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4093 : (let inpw := IFT_18_m4093; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8e38e38e38e38e28a28a2 13 inpw then !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 13 0 (Nat.sub 0x8e38e38e38e38e28a28a2 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4093_r11 : RootFree 68719476735 (inpA 4093) 13 [67645734912,258048,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactReq cFT_18 (bc s331_a4093 (bc s432_a4093 (bc s445_a4093 (bc s361_a4093 (bc s464_a4093 (bc s465_a4093 (bc s466_a4093 (bc s467_a4093 (bc s356_a4093 (bc s289_a4093 (bc s265_a4093 (bc s340_a4093 (bc s449_a4093 (bc s470_a4093 ball_nil)))))))))))))) (by decide +kernel) oFT_18_m4093
lemma FT_18_s4093_r10 : RootFree 68719476735 (inpA 4093) 13 [258048,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 67645734912 (by decide +kernel) FT_18_s4061 FT_18_s4093_r11
lemma FT_18_s4093 : RootFree 68719476735 (inpA 4093) 13 [2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4089 FT_18_s4093_r10
abbrev IFT_18_m4059 : List W := mkInpwA 68719476735 1465080801 [] (inpA 4059)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4059 : (let inpw := IFT_18_m4059; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 1465080801 67254395934 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4059 : RootFree 68719476735 (inpA 4059) 13 [4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4059
abbrev IFT_18_m4091 : List W := mkInpwA 68719476735 1465080801 LFT_18 (inpA 4091)
lemma s470_a4091 : SubRefuteFrom 33814345664 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s470
lemma s449_a4091 : SubRefuteFrom 42540625959 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s340_a4091 : SubRefuteFrom 55629843699 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s340
lemma s265_a4091 : SubRefuteFrom 971480697 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s265
lemma s289_a4091 : SubRefuteFrom 56922430837 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s289
lemma s356_a4091 : SubRefuteFrom 1040445374 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s356
lemma s467_a4091 : SubRefuteFrom 869219571 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s467
lemma s466_a4091 : SubRefuteFrom 57811406197 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s466
lemma s465_a4091 : SubRefuteFrom 1056444350 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s465
lemma s464_a4091 : SubRefuteFrom 42540628455 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s464
lemma s361_a4091 : SubRefuteFrom 67612438462 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s361
lemma s445_a4091 : SubRefuteFrom 59993193920 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s445
lemma s432_a4091 : SubRefuteFrom 59978776055 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s432
lemma s331_a4091 : SubRefuteFrom 64356335296 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s331
abbrev KFT_18_m4091 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e38e38e28a28a2 (sumC IFT_18_m4091), IFT_18_m4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_0 : (KFT_18_m4091.take 5).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_1 : ((KFT_18_m4091.drop 5).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_2 : ((KFT_18_m4091.drop 6).take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_3 : ((KFT_18_m4091.drop 10).take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_4 : ((KFT_18_m4091.drop 13).take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_5 : (KFT_18_m4091.drop 16).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4091 : KFT_18_m4091.all (fFT_18 12) = true :=
  all_first KFT_18_m4091 (fFT_18 12) 5 jFT_18_m4091_0 (all_next KFT_18_m4091 (fFT_18 12) 5 1 jFT_18_m4091_1 (all_next KFT_18_m4091 (fFT_18 12) 6 4 jFT_18_m4091_2 (all_next KFT_18_m4091 (fFT_18 12) 10 3 jFT_18_m4091_3 (all_next KFT_18_m4091 (fFT_18 12) 13 3 jFT_18_m4091_4 jFT_18_m4091_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4091 : !isGoalW 1465080801 IFT_18_m4091 = true := by decide +kernel
lemma FT_18_s4091_r11 : RootFree 68719476735 (inpA 4091) 13 [67645734912,4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s331_a4091 (bc s432_a4091 (bc s445_a4091 (bc s361_a4091 (bc s464_a4091 (bc s465_a4091 (bc s466_a4091 (bc s467_a4091 (bc s356_a4091 (bc s289_a4091 (bc s265_a4091 (bc s340_a4091 (bc s449_a4091 (bc s470_a4091 ball_nil)))))))))))))) (by decide +kernel) gFT_18_m4091 oFT_18_m4091
lemma FT_18_s4091 : RootFree 68719476735 (inpA 4091) 13 [4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 67645734912 (by decide +kernel) FT_18_s4059 FT_18_s4091_r11
abbrev IFT_18_m4063 : List W := mkInpwA 68719476735 1465080801 LFT_18 (inpA 4063)
lemma s470_a4063 : SubRefuteFrom 33814345664 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s470
lemma s449_a4063 : SubRefuteFrom 42540625959 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s340_a4063 : SubRefuteFrom 55629843699 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s340
lemma s265_a4063 : SubRefuteFrom 971480697 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s265
lemma s289_a4063 : SubRefuteFrom 56922430837 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s289
lemma s356_a4063 : SubRefuteFrom 1040445374 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s356
lemma s467_a4063 : SubRefuteFrom 869219571 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s467
lemma s466_a4063 : SubRefuteFrom 57811406197 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s466
lemma s465_a4063 : SubRefuteFrom 1056444350 (inpA 4063) 9 :=
  subRefuteFrom_mono (by decide +kernel) s465
lemma s464_a4063 : SubRefuteFrom 42540628455 (inpA 4063) 10 :=
  subRefuteFrom_mono (by decide +kernel) s464
lemma s361_a4063 : SubRefuteFrom 67612438462 (inpA 4063) 10 :=
  subRefuteFrom_mono (by decide +kernel) s361
lemma s445_a4063 : SubRefuteFrom 59993193920 (inpA 4063) 10 :=
  subRefuteFrom_mono (by decide +kernel) s445
lemma s432_a4063 : SubRefuteFrom 59978776055 (inpA 4063) 10 :=
  subRefuteFrom_mono (by decide +kernel) s432
lemma s331_a4063 : SubRefuteFrom 64356335296 (inpA 4063) 10 :=
  subRefuteFrom_mono (by decide +kernel) s331
abbrev KFT_18_m4063 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e38e38e28a28a2 (sumC IFT_18_m4063), IFT_18_m4063⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_0 : (KFT_18_m4063.take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_1 : ((KFT_18_m4063.drop 4).take 2).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_2 : ((KFT_18_m4063.drop 6).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_3 : ((KFT_18_m4063.drop 7).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_4 : ((KFT_18_m4063.drop 8).take 2).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_5 : ((KFT_18_m4063.drop 10).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_6 : ((KFT_18_m4063.drop 11).take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_7 : ((KFT_18_m4063.drop 14).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4063_8 : (KFT_18_m4063.drop 15).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4063 : KFT_18_m4063.all (fFT_18 12) = true :=
  all_first KFT_18_m4063 (fFT_18 12) 4 jFT_18_m4063_0 (all_next KFT_18_m4063 (fFT_18 12) 4 2 jFT_18_m4063_1 (all_next KFT_18_m4063 (fFT_18 12) 6 1 jFT_18_m4063_2 (all_next KFT_18_m4063 (fFT_18 12) 7 1 jFT_18_m4063_3 (all_next KFT_18_m4063 (fFT_18 12) 8 2 jFT_18_m4063_4 (all_next KFT_18_m4063 (fFT_18 12) 10 1 jFT_18_m4063_5 (all_next KFT_18_m4063 (fFT_18 12) 11 3 jFT_18_m4063_6 (all_next KFT_18_m4063 (fFT_18 12) 14 1 jFT_18_m4063_7 jFT_18_m4063_8)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4063 : !isGoalW 1465080801 IFT_18_m4063 = true := by decide +kernel
lemma FT_18_s4063 : RootFree 68719476735 (inpA 4063) 13 [258048,4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s331_a4063 (bc s432_a4063 (bc s445_a4063 (bc s361_a4063 (bc s464_a4063 (bc s465_a4063 (bc s466_a4063 (bc s467_a4063 (bc s356_a4063 (bc s289_a4063 (bc s265_a4063 (bc s340_a4063 (bc s449_a4063 (bc s470_a4063 ball_nil)))))))))))))) (by decide +kernel) gFT_18_m4063 oFT_18_m4063
abbrev IFT_18_m4095 : List W := mkInpwA 68719476735 1465080801 LFT_18 INP_ALL
abbrev KFT_18_m4095 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e38e38e28a28a2 (sumC IFT_18_m4095), IFT_18_m4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_0 : (KFT_18_m4095.take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_1 : ((KFT_18_m4095.drop 3).take 5).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_2 : ((KFT_18_m4095.drop 8).take 13).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_3 : ((KFT_18_m4095.drop 21).take 9).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_4 : (KFT_18_m4095.drop 30).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4095 : KFT_18_m4095.all (fFT_18 12) = true :=
  all_first KFT_18_m4095 (fFT_18 12) 3 jFT_18_m4095_0 (all_next KFT_18_m4095 (fFT_18 12) 3 5 jFT_18_m4095_1 (all_next KFT_18_m4095 (fFT_18 12) 8 13 jFT_18_m4095_2 (all_next KFT_18_m4095 (fFT_18 12) 21 9 jFT_18_m4095_3 jFT_18_m4095_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4095 : !isGoalW 1465080801 IFT_18_m4095 = true := by decide +kernel
lemma FT_18_s4095_r12 : RootFree 68719476735 INP_ALL 13 [67645734912,258048,4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s331 (bc s432 (bc s445 (bc s361 (bc s464 (bc s465 (bc s466 (bc s467 (bc s356 (bc s289 (bc s265 (bc s340 (bc s449 (bc s470 ball_nil)))))))))))))) (by decide +kernel) gFT_18_m4095 oFT_18_m4095
lemma FT_18_s4095_r11 : RootFree 68719476735 INP_ALL 13 [258048,4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 67645734912 (by decide +kernel) FT_18_s4063 FT_18_s4095_r12
lemma FT_18_s4095_r10 : RootFree 68719476735 INP_ALL 13 [4032,2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4091 FT_18_s4095_r11
lemma FT_18 : RootFree 68719476735 INP_ALL 13 [2181570690,8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 4032 (by decide +kernel) FT_18_s4093 FT_18_s4095_r10
lemma tT_16 : RootFree 68719476735 INP_ALL 13 [8726282760,4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 2181570690 (by decide +kernel) FT_17 FT_18
lemma tT_14 : RootFree 68719476735 INP_ALL 13 [4363141380,1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 8726282760 (by decide +kernel) FT_15 tT_16
lemma tT_12 : RootFree 68719476735 INP_ALL 13 [1056964608,63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 4363141380 (by decide +kernel) FT_13 tT_14
lemma tT_10 : RootFree 68719476735 INP_ALL 13 [63,17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 1056964608 (by decide +kernel) FT_11 tT_12
lemma tT_8 : RootFree 68719476735 INP_ALL 13 [17452565520,1090785345,34905131040,16515072] :=
  rootFree_split 63 (by decide +kernel) FT_9 tT_10
lemma tT_6 : RootFree 68719476735 INP_ALL 13 [1090785345,34905131040,16515072] :=
  rootFree_split 17452565520 (by decide +kernel) FT_7 tT_8
lemma tT_4 : RootFree 68719476735 INP_ALL 13 [34905131040,16515072] :=
  rootFree_split 1090785345 (by decide +kernel) FT_5 tT_6
lemma tT_2 : RootFree 68719476735 INP_ALL 13 [16515072] :=
  rootFree_split 34905131040 (by decide +kernel) FT_3 tT_4
lemma tT_0 : RootFree 68719476735 INP_ALL 13 [] :=
  rootFree_split 16515072 (by decide +kernel) FT_1 tT_2
lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all (subRefuteFrom_of_rootFree tT_0)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1465080801 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124680__k14_aux

namespace PEqualNP.Outside.V_meta_124680__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [10, 3]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [14, 18]⟩,
    ⟨GateOp.or, [19, 15]⟩,
    ⟨GateOp.and, [21, 17]⟩,
    ⟨GateOp.and, [16, 11]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide
end PEqualNP.Outside.V_meta_124680__k14.Wit

open PEqualNP.Outside.V_meta_124680__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124680__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 14 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1465080801 (6 * i.val + j.val)) C) ∧ (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C → PEqualNP.NotBracket.notCount C ≤ 1 → PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1465080801 (6 * i.val + j.val)) C → 14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124680__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
