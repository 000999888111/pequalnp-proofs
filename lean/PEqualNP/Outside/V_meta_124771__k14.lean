import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_124771__k14_aux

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
def TARGET_FULL : ℕ := 5213736605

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
lemma hGOAL_eq : enc (allCells.map (fun p => (5213736605 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev Is0 : List W := mkInpwA 11537196 8391180 Ls0 (inpA 2047)
abbrev fs0 (k : ℕ) (s : St) : Bool := !noptF 11537196 8391180 3146016 0xfffff 0 k s.ls s.pz s.ws
abbrev rs0 : List St := (Is0.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs0 : checkNodeS 11537196 8391180 3146016 0xfffff 0 0 6 Ls0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os0 : rs0.all (fs0 6) = true := by decide +kernel
lemma s0 : SubRefuteFrom 11537196 (inpA 2047) 6 := prove_submatAS cs0 ball_nil os0
lemma s0_a779 : SubRefuteFrom 11537196 (inpA 779) 6 :=
  subRefuteFrom_mono (by decide +kernel) s0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s5 : SubRefuteFrom 11714604 (inpA 2047) 6 :=
  transportA [(20,21),(16,17),(15,17),(14,17),(13,15),(12,14),(11,17),(10,15),(9,14),(8,15),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a779
abbrev Ls2 : List (ℕ × ℕ) := []
abbrev Is2 : List W := mkInpwA 738200364 603982348 Ls2 INP_ALL
abbrev fs2 (k : ℕ) (s : St) : Bool := !noptF 738200364 603982348 134218016 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs2 : List St := (Is2.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs2 : checkNodeS 738200364 603982348 134218016 0x3ffff 0 0 5 Ls2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os2 : rs2.all (fs2 5) = true := by decide +kernel
lemma s2 : SubRefuteFrom 738200364 INP_ALL 5 := prove_submatAS cs2 ball_nil os2
lemma s2_a2835 : SubRefuteFrom 738200364 (inpA 2835) 5 :=
  subRefuteFrom_mono (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s6 : SubRefuteFrom 183084 INP_ALL 5 :=
  transportA [(28,29),(26,28),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2_a2835
abbrev Ls7 : List (ℕ × ℕ) := [(11537196,7),(11714604,7),(183084,6)]
abbrev Is7 : List W := mkInpwA 11717420 8538636 Ls7 (inpA 2047)
abbrev fs7 (k : ℕ) (s : St) : Bool := !noptF 11717420 8538636 3178784 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs7 : List St := (Is7.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs7 : checkNodeS 11717420 8538636 3178784 0x7ffffffff 0x20820 0x22861 8 Ls7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os7 : rs7.all (fs7 8) = true := by decide +kernel
lemma s6_a2047 : SubRefuteFrom 183084 (inpA 2047) 5 :=
  subRefuteFrom_mono (by decide +kernel) s6
lemma s7 : SubRefuteFrom 11717420 (inpA 2047) 8 := prove_submatAS cs7 (bc s0 (bc s5 (bc s6_a2047 ball_nil))) os7
lemma s7_a783 : SubRefuteFrom 11717420 (inpA 783) 8 :=
  subRefuteFrom_mono (by decide +kernel) s7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3 : SubRefuteFrom 749734700 (inpA 2047) 8 :=
  transportA [(28,29),(26,29),(25,26),(24,27),(22,29),(19,26),(18,27),(17,29),(16,26),(15,27),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7_a783
abbrev Ls4 : List (ℕ × ℕ) := [(749734700,9)]
abbrev Is4 : List W := mkInpwA 1056444350 918556316 Ls4 (inpA 2047)
abbrev fs4 (k : ℕ) (s : St) : Bool := !noptF 1056444350 918556316 137888034 0x7ffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs4 : List St := (Is4.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20 0x21 10)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs4 : checkNodeS 1056444350 918556316 137888034 0x7ffffffffffffffffffffff 0x20 0x21 10 Ls4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os4 : rs4.all (fs4 10) = true := by decide +kernel
lemma s4 : SubRefuteFrom 1056444350 (inpA 2047) 10 := prove_submatAS cs4 (bc s3 ball_nil) os4
abbrev Ls8 : List (ℕ × ℕ) := []
abbrev Is8 : List W := mkInpwA 47256174636 4303355916 Ls8 (inpA 2047)
abbrev fs8 (k : ℕ) (s : St) : Bool := !noptF 47256174636 4303355916 42952818720 0xfffff 0 k s.ls s.pz s.ws
abbrev rs8 : List St := (Is8.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs8 : checkNodeS 47256174636 4303355916 42952818720 0xfffff 0 0 6 Ls8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os8 : rs8.all (fs8 6) = true := by decide +kernel
lemma s8 : SubRefuteFrom 47256174636 (inpA 2047) 6 := prove_submatAS cs8 ball_nil os8
abbrev Ls9 : List (ℕ × ℕ) := []
abbrev Is9 : List W := mkInpwA 47256354816 4303503360 Ls9 (inpA 2047)
abbrev fs9 (k : ℕ) (s : St) : Bool := !noptF 47256354816 4303503360 42952851456 0xfffff 0 k s.ls s.pz s.ws
abbrev rs9 : List St := (Is9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs9 : checkNodeS 47256354816 4303503360 42952851456 0xfffff 0 0 5 Ls9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os9 : rs9.all (fs9 5) = true := by decide +kernel
lemma s9 : SubRefuteFrom 47256354816 (inpA 2047) 5 := prove_submatAS cs9 ball_nil os9
abbrev Ls10 : List (ℕ × ℕ) := []
abbrev Is10 : List W := mkInpwA 47244643116 4294969868 Ls10 INP_ALL
abbrev fs10 (k : ℕ) (s : St) : Bool := !noptF 47244643116 4294969868 42949673248 0xfffff 0 k s.ls s.pz s.ws
abbrev rs10 : List St := (Is10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs10 : checkNodeS 47244643116 4294969868 42949673248 0xfffff 0 0 5 Ls10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os10 : rs10.all (fs10 5) = true := by decide +kernel
lemma s10 : SubRefuteFrom 47244643116 INP_ALL 5 := prove_submatAS cs10 ball_nil os10
lemma s10_a2851 : SubRefuteFrom 47244643116 (inpA 2851) 5 :=
  subRefuteFrom_mono (by decide +kernel) s10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s11 : SubRefuteFrom 47244823296 INP_ALL 5 :=
  transportA [(33,35),(16,17),(15,17),(14,15),(13,14),(12,17),(10,15),(9,11),(7,14),(6,17),(5,15),(4,14),(3,17),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls12 : List (ℕ × ℕ) := []
abbrev Is12 : List W := mkInpwA 47256177408 4303358464 Ls12 INP_ALL
abbrev fs12 (k : ℕ) (s : St) : Bool := !noptF 47256177408 4303358464 42952818944 0xfffff 0 k s.ls s.pz s.ws
abbrev rs12 : List St := (Is12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs12 : checkNodeS 47256177408 4303358464 42952818944 0xfffff 0 0 5 Ls12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os12 : rs12.all (fs12 5) = true := by decide +kernel
lemma s12 : SubRefuteFrom 47256177408 INP_ALL 5 := prove_submatAS cs12 ball_nil os12
abbrev Ls13 : List (ℕ × ℕ) := [(11717420,9),(47256174636,7),(47256354816,6),(47244643116,6),(47244823296,6),(47256177408,6)]
abbrev Is13 : List W := mkInpwA 47256357676 4303505932 Ls13 (inpA 2047)
abbrev fs13 (k : ℕ) (s : St) : Bool := !noptF 47256357676 4303505932 42952851744 0xffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs13 : List St := (Is13.sublists.filter (okRoot 0xffffffffffffff 0x820820820 0x8e38e38a0 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs13 : checkNodeS 47256357676 4303505932 42952851744 0xffffffffffffff 0x820820820 0x8e38e38a0 9 Ls13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os13 : rs13.all (fs13 9) = true := by decide +kernel
lemma s12_a2047 : SubRefuteFrom 47256177408 (inpA 2047) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
lemma s11_a2047 : SubRefuteFrom 47244823296 (inpA 2047) 5 :=
  subRefuteFrom_mono (by decide +kernel) s11
lemma s10_a2047 : SubRefuteFrom 47244643116 (inpA 2047) 5 :=
  subRefuteFrom_mono (by decide +kernel) s10
lemma s13 : SubRefuteFrom 47256357676 (inpA 2047) 9 := prove_submatAS cs13 (bc s7 (bc s8 (bc s9 (bc s10_a2047 (bc s11_a2047 (bc s12_a2047 ball_nil)))))) os13
abbrev Ls14 : List (ℕ × ℕ) := [(47256357676,10)]
abbrev Is14 : List W := mkInpwA 48330365805 4303505933 Ls14 (inpA 2047)
abbrev fs14 (k : ℕ) (s : St) : Bool := !noptF 48330365805 4303505933 44026859872 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs14 : List St := (Is14.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20 0x20 10)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs14 : checkNodeS 48330365805 4303505933 44026859872 0x7ffffffffffffffffffffffff 0x20 0x20 10 Ls14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os14 : rs14.all (fs14 10) = true := by decide +kernel
lemma s14 : SubRefuteFrom 48330365805 (inpA 2047) 10 := prove_submatAS cs14 (bc s13 ball_nil) os14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s15 : SubRefuteFrom 117440967 (inpA 3967) 6 :=
  transportA [(25,26),(23,25),(22,26),(21,24),(20,26),(11,25),(10,11),(9,26),(8,24),(7,10),(6,9),(4,5),(2,3),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s16 : SubRefuteFrom 184550091 (inpA 3967) 6 :=
  transportA [(26,27),(25,27),(24,27),(23,25),(22,24),(21,27),(20,24),(10,11),(7,10),(6,8),(4,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0_a779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s17 : SubRefuteFrom 234881934 INP_ALL 5 :=
  transportA [(28,29),(25,28),(10,11),(7,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2_a2835
abbrev Ls18 : List (ℕ × ℕ) := [(117440967,7),(184550091,7),(234881934,6)]
abbrev Is18 : List W := mkInpwA 251659215 100663949 Ls18 (inpA 3967)
abbrev fs18 (k : ℕ) (s : St) : Bool := !noptF 251659215 100663949 150995266 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs18 : List St := (Is18.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs18 : checkNodeS 251659215 100663949 150995266 0x7ffffffff 0x20820 0x22861 8 Ls18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os18 : rs18.all (fs18 8) = true := by decide +kernel
lemma s17_a3967 : SubRefuteFrom 234881934 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s17
lemma s18 : SubRefuteFrom 251659215 (inpA 3967) 8 := prove_submatAS cs18 (bc s15 (bc s16 (bc s17_a3967 ball_nil))) os18
abbrev Ls24 : List (ℕ × ℕ) := [(184550091,7)]
abbrev Is24 : List W := mkInpwA 187433675 33555081 Ls24 (inpA 3967)
abbrev fs24 (k : ℕ) (s : St) : Bool := !noptF 187433675 33555081 153878594 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs24 : List St := (Is24.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs24 : checkNodeS 187433675 33555081 153878594 0x7ffffffff 0x20 0x20 7 Ls24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os24 : rs24.all (fs24 7) = true := by decide +kernel
lemma s24 : SubRefuteFrom 187433675 (inpA 3967) 7 := prove_submatAS cs24 (bc s16 ball_nil) os24
lemma s24_a603 : SubRefuteFrom 187433675 (inpA 603) 7 :=
  subRefuteFrom_mono (by decide +kernel) s24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s19 : SubRefuteFrom 11995710155 (inpA 3967) 7 :=
  transportA [(32,33),(30,33),(29,30),(28,31),(26,33),(23,30),(22,31),(21,33),(20,30),(19,31),(18,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s24_a603
lemma s8_a809 : SubRefuteFrom 47256174636 (inpA 809) 6 :=
  subRefuteFrom_mono (by decide +kernel) s8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s20 : SubRefuteFrom 7516193223 (inpA 3967) 6 :=
  transportA [(34,35),(31,34),(30,33),(22,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(4,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s21 : SubRefuteFrom 15032386446 INP_ALL 5 :=
  transportA [(34,35),(31,34),(10,11),(7,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s22 : SubRefuteFrom 15267267456 INP_ALL 5 :=
  transportA [(34,35),(33,34),(31,34),(25,27),(24,25),(23,26),(22,27),(21,25),(20,26),(19,27),(18,25),(17,26),(16,27),(15,25),(14,26),(13,27),(12,25),(11,26),(10,27),(9,26),(7,26),(6,25),(5,27),(4,26),(3,25),(2,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls23 : List (ℕ × ℕ) := [(251659215,9),(11995710155,8),(7516193223,7),(15032386446,6),(15267267456,6)]
abbrev Is23 : List W := mkInpwA 16357786575 4395631245 Ls23 (inpA 3967)
abbrev fs23 (k : ℕ) (s : St) : Bool := !noptF 16357786575 4395631245 11962155330 0xffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs23 : List St := (Is23.sublists.filter (okRoot 0xffffffffffffffff 0x20820820 0x238e2860 9)).map (fun l => ⟨0, Nat.sub 0x238e2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs23 : checkNodeS 16357786575 4395631245 11962155330 0xffffffffffffffff 0x20820820 0x238e2860 9 Ls23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os23 : rs23.all (fs23 9) = true := by decide +kernel
lemma s22_a3967 : SubRefuteFrom 15267267456 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s22
lemma s21_a3967 : SubRefuteFrom 15032386446 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s21
lemma s23 : SubRefuteFrom 16357786575 (inpA 3967) 9 := prove_submatAS cs23 (bc s18 (bc s19 (bc s20 (bc s21_a3967 (bc s22_a3967 ball_nil))))) os23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s25 : SubRefuteFrom 119275975 (inpA 3967) 7 :=
  transportA [(26,27),(20,21),(9,26),(8,9),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s24_a603
abbrev Ls26 : List (ℕ × ℕ) := []
abbrev Is26 : List W := mkInpwA 3670926 652 Ls26 INP_ALL
abbrev fs26 (k : ℕ) (s : St) : Bool := !noptF 3670926 652 3670274 0xfffff 0 k s.ls s.pz s.ws
abbrev rs26 : List St := (Is26.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs26 : checkNodeS 3670926 652 3670274 0xfffff 0 0 4 Ls26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os26 : rs26.all (fs26 4) = true := by decide +kernel
lemma s26 : SubRefuteFrom 3670926 INP_ALL 4 := prove_submatAS cs26 ball_nil os26
lemma s26_a907 : SubRefuteFrom 3670926 (inpA 907) 4 :=
  subRefuteFrom_mono (by decide +kernel) s26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s27 : SubRefuteFrom 238551054 INP_ALL 4 :=
  transportA [(26,27),(24,26),(23,27),(22,25),(20,21),(18,26),(17,27),(16,25),(15,26),(14,27),(13,25),(12,26),(11,27),(10,25),(9,26),(8,27),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s28 : SubRefuteFrom 238551936 INP_ALL 4 :=
  transportA [(26,27),(25,27),(24,26),(23,25),(22,27),(20,21),(19,20),(18,26),(17,25),(16,27),(15,26),(14,25),(13,27),(12,26),(11,25),(10,27),(9,25),(8,27),(7,26),(6,7),(5,9),(4,8),(3,7),(2,9),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
abbrev Ls29 : List (ℕ × ℕ) := [(234881934,6),(3670926,5),(238551054,5),(238551936,5)]
abbrev Is29 : List W := mkInpwA 238551950 100663948 Ls29 INP_ALL
abbrev fs29 (k : ℕ) (s : St) : Bool := !noptF 238551950 100663948 137888002 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs29 : List St := (Is29.sublists.filter (okRoot 0xfffffffff 0x820820 0x861860 6)).map (fun l => ⟨0, Nat.sub 0x861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs29 : checkNodeS 238551950 100663948 137888002 0xfffffffff 0x820820 0x861860 6 Ls29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os29 : rs29.all (fs29 6) = true := by decide +kernel
lemma s29 : SubRefuteFrom 238551950 INP_ALL 6 := prove_submatAS cs29 (bc s17 (bc s26 (bc s27 (bc s28 ball_nil)))) os29
abbrev Ls30 : List (ℕ × ℕ) := [(251659215,9),(187433675,8),(119275975,8),(238551950,7)]
abbrev Is30 : List W := mkInpwA 255591375 100663949 Ls30 (inpA 3967)
abbrev fs30 (k : ℕ) (s : St) : Bool := !noptF 255591375 100663949 154927426 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs30 : List St := (Is30.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x8a1860 9)).map (fun l => ⟨0, Nat.sub 0x8a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs30 : checkNodeS 255591375 100663949 154927426 0x7fffffffffffffff 0x820820 0x8a1860 9 Ls30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os30 : rs30.all (fs30 9) = true := by decide +kernel
lemma s29_a3967 : SubRefuteFrom 238551950 (inpA 3967) 6 :=
  subRefuteFrom_mono (by decide +kernel) s29
lemma s30 : SubRefuteFrom 255591375 (inpA 3967) 9 := prove_submatAS cs30 (bc s18 (bc s24 (bc s25 (bc s29_a3967 ball_nil)))) os30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s31 : SubRefuteFrom 29127 (inpA 3967) 6 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,26),(20,23),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,16),(9,15),(8,11),(7,10),(6,9),(4,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
abbrev Ls32 : List (ℕ × ℕ) := []
abbrev Is32 : List W := mkInpwA 637692288 637683840 Ls32 (inpA 3967)
abbrev fs32 (k : ℕ) (s : St) : Bool := !noptF 637692288 637683840 8448 0x3fff 0 k s.ls s.pz s.ws
abbrev rs32 : List St := (Is32.sublists.filter (okRoot 0x3fff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs32 : checkNodeS 637692288 637683840 8448 0x3fff 0 0 5 Ls32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os32 : rs32.all (fs32 5) = true := by decide +kernel
lemma s32 : SubRefuteFrom 637692288 (inpA 3967) 5 := prove_submatAS cs32 ball_nil os32
lemma s9_a812 : SubRefuteFrom 47256354816 (inpA 812) 5 :=
  subRefuteFrom_mono (by decide +kernel) s9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s33 : SubRefuteFrom 117469632 (inpA 3967) 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,25),(22,23),(21,24),(20,25),(19,22),(18,21),(17,25),(16,20),(15,24),(14,26),(13,19),(12,18),(11,17),(10,16),(9,15),(8,11),(7,10),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s34 : SubRefuteFrom 158118 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(9,11),(7,9),(5,13),(3,17),(2,14),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
lemma s12_a2858 : SubRefuteFrom 47256177408 (inpA 2858) 5 :=
  subRefuteFrom_mono (by decide +kernel) s12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s35 : SubRefuteFrom 145635 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(22,26),(21,25),(20,24),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(10,16),(9,15),(8,14),(7,15),(6,14),(5,10),(4,9),(3,8),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s36 : SubRefuteFrom 587345955 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,26),(22,23),(20,22),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(12,14),(11,29),(10,11),(9,25),(8,24),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
abbrev Ls37 : List (ℕ × ℕ) := []
abbrev Is37 : List W := mkInpwA 637536678 637536388 Ls37 INP_ALL
abbrev fs37 (k : ℕ) (s : St) : Bool := !noptF 637536678 637536388 290 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs37 : List St := (Is37.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs37 : checkNodeS 637536678 637536388 290 0x3ffff 0 0 4 Ls37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os37 : rs37.all (fs37 4) = true := by decide +kernel
lemma s37 : SubRefuteFrom 637536678 INP_ALL 4 := prove_submatAS cs37 ball_nil os37
abbrev Ls38 : List (ℕ × ℕ) := []
abbrev Is38 : List W := mkInpwA 587204835 570427521 Ls38 INP_ALL
abbrev fs38 (k : ℕ) (s : St) : Bool := !noptF 587204835 570427521 16777314 0xfffff 0 k s.ls s.pz s.ws
abbrev rs38 : List St := (Is38.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs38 : checkNodeS 587204835 570427521 16777314 0xfffff 0 0 3 Ls38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os38 : rs38.all (fs38 3) = true := by decide +kernel
lemma s38 : SubRefuteFrom 587204835 INP_ALL 3 := prove_submatAS cs38 ball_nil os38
abbrev Ls39 : List (ℕ × ℕ) := [(29127,7),(117440967,7),(637692288,6),(117469632,6),(158118,6),(145635,6),(587345955,6),(637536678,5),(587204835,4)]
abbrev Is39 : List W := mkInpwA 654473703 637683845 Ls39 (inpA 3967)
abbrev fs39 (k : ℕ) (s : St) : Bool := !noptF 654473703 637683845 16789858 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs39 : List St := (Is39.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820820 0x259238e38e38a2 9)).map (fun l => ⟨0, Nat.sub 0x259238e38e38a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs39 : checkNodeS 654473703 637683845 16789858 0x7fffffffffffffff 0x20820820820820 0x259238e38e38a2 9 Ls39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js39_0 : (rs39.take 3).all (fs39 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js39_1 : (rs39.drop 3).all (fs39 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os39 : rs39.all (fs39 9) = true :=
  all_first rs39 (fs39 9) 3 js39_0 js39_1
lemma s38_a3967 : SubRefuteFrom 587204835 (inpA 3967) 3 :=
  subRefuteFrom_mono (by decide +kernel) s38
lemma s37_a3967 : SubRefuteFrom 637536678 (inpA 3967) 4 :=
  subRefuteFrom_mono (by decide +kernel) s37
lemma s36_a3967 : SubRefuteFrom 587345955 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s36
lemma s35_a3967 : SubRefuteFrom 145635 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s35
lemma s34_a3967 : SubRefuteFrom 158118 (inpA 3967) 5 :=
  subRefuteFrom_mono (by decide +kernel) s34
lemma s39 : SubRefuteFrom 654473703 (inpA 3967) 9 := prove_submatAS cs39 (bc s31 (bc s15 (bc s32 (bc s33 (bc s34_a3967 (bc s35_a3967 (bc s36_a3967 (bc s37_a3967 (bc s38_a3967 ball_nil))))))))) os39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s149 : SubRefuteFrom 704815146 (inpA 3583) 6 :=
  transportA [(34,35),(33,34),(32,33),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(23,25),(22,23),(21,29),(20,27),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,14),(5,27),(3,25),(2,29),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
abbrev Ls41 : List (ℕ × ℕ) := []
abbrev Is41 : List W := mkInpwA 647495718 645922820 Ls41 (inpA 3839)
abbrev fs41 (k : ℕ) (s : St) : Bool := !noptF 647495718 645922820 1572898 0xfffff 0 k s.ls s.pz s.ws
abbrev rs41 : List St := (Is41.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs41 : checkNodeS 647495718 645922820 1572898 0xfffff 0 0 5 Ls41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os41 : rs41.all (fs41 5) = true := by decide +kernel
lemma s41 : SubRefuteFrom 647495718 (inpA 3839) 5 := prove_submatAS cs41 ball_nil os41
lemma s41_a2201 : SubRefuteFrom 647495718 (inpA 2201) 5 :=
  subRefuteFrom_mono (by decide +kernel) s41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s163 : SubRefuteFrom 174762 (inpA 3583) 5 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(22,26),(21,25),(20,21),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,14),(9,12),(8,10),(7,8),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41_a2201
abbrev Ls42 : List (ℕ × ℕ) := []
abbrev Is42 : List W := mkInpwA 637536678 637536388 Ls42 (inpA 3839)
abbrev fs42 (k : ℕ) (s : St) : Bool := !noptF 637536678 637536388 290 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs42 : List St := (Is42.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs42 : checkNodeS 637536678 637536388 290 0x3ffff 0 0 5 Ls42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os42 : rs42.all (fs42 5) = true := by decide +kernel
lemma s42 : SubRefuteFrom 637536678 (inpA 3839) 5 := prove_submatAS cs42 ball_nil os42
lemma s42_a2195 : SubRefuteFrom 637536678 (inpA 2195) 5 :=
  subRefuteFrom_mono (by decide +kernel) s42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s164 : SubRefuteFrom 704645802 (inpA 3583) 5 :=
  transportA [(26,27),(11,29),(9,27),(8,27),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42_a2195
abbrev Ls165 : List (ℕ × ℕ) := [(704815146,7),(174762,6),(704645802,6)]
abbrev Is165 : List W := mkInpwA 704817834 570559112 Ls165 (inpA 3583)
abbrev fs165 (k : ℕ) (s : St) : Bool := !noptF 704817834 570559112 134258722 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs165 : List St := (Is165.sublists.filter (okRoot 0x7ffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs165 : checkNodeS 704817834 570559112 134258722 0x7ffffffff 0x20820 0x21860 7 Ls165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os165 : rs165.all (fs165 7) = true := by decide +kernel
lemma s165 : SubRefuteFrom 704817834 (inpA 3583) 7 := prove_submatAS cs165 (bc s149 (bc s163 (bc s164 ball_nil))) os165
lemma s165_a2199 : SubRefuteFrom 704817834 (inpA 2199) 7 :=
  subRefuteFrom_mono (by decide +kernel) s165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s176 : SubRefuteFrom 715655850 (inpA 3583) 7 :=
  transportA [(22,23),(20,23),(18,21),(17,23),(16,19),(15,21),(14,19),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165_a2199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s174 : SubRefuteFrom 715653162 (inpA 3583) 6 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(23,25),(21,29),(20,27),(19,20),(5,27),(3,25),(2,29),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s44 : SubRefuteFrom 11537196 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22),(5,8),(3,9),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s45 : SubRefuteFrom 749731884 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,33),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(23,27),(22,27),(21,29),(20,26),(19,27),(18,29),(17,26),(16,27),(15,29),(14,26),(13,27),(12,29),(11,26),(10,27),(9,29),(8,27),(5,27),(3,26),(2,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls177 : List (ℕ × ℕ) := [(715655850,8),(715653162,7),(238551950,7),(704645802,6),(11537196,6),(749731884,6),(234881934,6),(738200364,6)]
abbrev Is177 : List W := mkInpwA 783813550 645925516 Ls177 (inpA 3583)
abbrev fs177 (k : ℕ) (s : St) : Bool := !noptF 783813550 645925516 137888034 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs177 : List St := (Is177.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8e38e38e28a1 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs177 : checkNodeS 783813550 645925516 137888034 0x7fffffffffffffff 0x820820820820 0x8e38e38e28a1 9 Ls177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js177_0 : (rs177.take 3).all (fs177 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js177_1 : (rs177.drop 3).all (fs177 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os177 : rs177.all (fs177 9) = true :=
  all_first rs177 (fs177 9) 3 js177_0 js177_1
lemma s2_a3583 : SubRefuteFrom 738200364 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s2
lemma s17_a3583 : SubRefuteFrom 234881934 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s17
lemma s45_a3583 : SubRefuteFrom 749731884 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s45
lemma s44_a3583 : SubRefuteFrom 11537196 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s44
lemma s29_a3583 : SubRefuteFrom 238551950 (inpA 3583) 6 :=
  subRefuteFrom_mono (by decide +kernel) s29
lemma s177 : SubRefuteFrom 783813550 (inpA 3583) 9 := prove_submatAS cs177 (bc s176 (bc s174 (bc s29_a3583 (bc s164 (bc s44_a3583 (bc s45_a3583 (bc s17_a3583 (bc s2_a3583 ball_nil)))))))) os177
lemma s177_a2459 : SubRefuteFrom 783813550 (inpA 2459) 9 :=
  subRefuteFrom_mono (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s46 : SubRefuteFrom 783813550 (inpA 3839) 9 :=
  transportA [(20,21),(11,29),(9,26),(8,27),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177_a2459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s49 : SubRefuteFrom 47982840620 (inpA 3839) 8 :=
  transportA [(34,35),(32,35),(31,32),(30,33),(29,32),(28,35),(27,33),(26,35),(25,29),(24,27),(23,32),(22,26),(21,33),(20,35),(19,29),(18,27),(17,26),(16,29),(15,27),(14,29),(5,8),(3,9),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7_a783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s52 : SubRefuteFrom 234939278 (inpA 3839) 8 :=
  transportA [(25,26),(24,27),(23,25),(22,26),(21,27),(20,26),(17,26),(16,17),(15,27),(14,25),(13,16),(10,11),(7,10),(5,8),(4,5),(3,9),(2,7),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7_a783
abbrev Ls53 : List (ℕ × ℕ) := [(783813550,10),(47982840620,9),(234939278,9)]
abbrev Is53 : List W := mkInpwA 50176125870 4941040268 Ls53 (inpA 3839)
abbrev fs53 (k : ℕ) (s : St) : Bool := !noptF 50176125870 4941040268 45235085602 0xffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs53 : List St := (Is53.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 0x20820 0x228a1 11)).map (fun l => ⟨0, Nat.sub 0x228a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs53 : checkNodeS 50176125870 4941040268 45235085602 0xffffffffffffffffffffffffffffffffffff 0x20820 0x228a1 11 Ls53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os53 : rs53.all (fs53 11) = true := by decide +kernel
lemma s53 : SubRefuteFrom 50176125870 (inpA 3839) 11 := prove_submatAS cs53 (bc s46 (bc s49 (bc s52 ball_nil))) os53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s54 : SubRefuteFrom 117440967 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(11,26),(10,11),(9,25),(8,24),(7,10),(6,9),(5,24),(4,5),(3,26),(2,25),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s55 : SubRefuteFrom 184550091 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,26),(10,11),(7,10),(6,8),(5,6),(4,5),(3,9),(2,7),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls56 : List (ℕ × ℕ) := [(117440967,6),(184550091,6)]
abbrev Is56 : List W := mkInpwA 251659215 100663949 Ls56 (inpA 4031)
abbrev fs56 (k : ℕ) (s : St) : Bool := !noptF 251659215 100663949 150995266 0x7ffffffff 0x820 k s.ls s.pz s.ws
abbrev rs56 : List St := (Is56.sublists.filter (okRoot 0x7ffffffff 0x820 0x861 7)).map (fun l => ⟨0, Nat.sub 0x861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs56 : checkNodeS 251659215 100663949 150995266 0x7ffffffff 0x820 0x861 7 Ls56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os56 : rs56.all (fs56 7) = true := by decide +kernel
lemma s55_a4031 : SubRefuteFrom 184550091 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s55
lemma s54_a4031 : SubRefuteFrom 117440967 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s54
lemma s56 : SubRefuteFrom 251659215 (inpA 4031) 7 := prove_submatAS cs56 (bc s54_a4031 (bc s55_a4031 ball_nil)) os56
lemma s56_a915 : SubRefuteFrom 251659215 (inpA 915) 7 :=
  subRefuteFrom_mono (by decide +kernel) s56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s59 : SubRefuteFrom 754977645 (inpA 4031) 7 :=
  transportA [(28,29),(25,29),(10,11),(7,11),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56_a915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s60 : SubRefuteFrom 9177315 (inpA 4031) 6 :=
  transportA [(34,35),(33,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,26),(20,21),(19,25),(18,24),(17,22),(16,21),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,10),(7,9),(6,8),(5,6),(3,7),(2,11),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s61 : SubRefuteFrom 596377635 (inpA 4031) 6 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,26),(23,29),(21,25),(20,24),(19,21),(18,20),(5,24),(3,25),(2,29),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s62 : SubRefuteFrom 2884299 INP_ALL 4 :=
  transportA [(18,20),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
abbrev Ls63 : List (ℕ × ℕ) := []
abbrev Is63 : List W := mkInpwA 187433664 33555072 Ls63 INP_ALL
abbrev fs63 (k : ℕ) (s : St) : Bool := !noptF 187433664 33555072 153878592 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs63 : List St := (Is63.sublists.filter (okRoot 0x3ffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs63 : checkNodeS 187433664 33555072 153878592 0x3ffff 0 0 3 Ls63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os63 : rs63.all (fs63 3) = true := by decide +kernel
lemma s63 : SubRefuteFrom 187433664 INP_ALL 3 := prove_submatAS cs63 ball_nil os63
abbrev Ls64 : List (ℕ × ℕ) := [(184550091,6),(2884299,5),(187433664,4)]
abbrev Is64 : List W := mkInpwA 187433675 33555081 Ls64 INP_ALL
abbrev fs64 (k : ℕ) (s : St) : Bool := !noptF 187433675 33555081 153878594 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs64 : List St := (Is64.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22860 6)).map (fun l => ⟨0, Nat.sub 0x22860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs64 : checkNodeS 187433675 33555081 153878594 0x7ffffffff 0x20820 0x22860 6 Ls64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os64 : rs64.all (fs64 6) = true := by decide +kernel
lemma s64 : SubRefuteFrom 187433675 INP_ALL 6 := prove_submatAS cs64 (bc s55 (bc s62 (bc s63 ball_nil))) os64
lemma s64_a731 : SubRefuteFrom 187433675 (inpA 731) 6 :=
  subRefuteFrom_mono (by decide +kernel) s64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s67 : SubRefuteFrom 119275975 INP_ALL 6 :=
  transportA [(26,27),(20,21),(9,26),(8,9),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s68 : SubRefuteFrom 10750569 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22),(19,20),(18,19),(7,8),(6,7),(5,6),(3,9),(2,11),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s57 : SubRefuteFrom 620759397 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,25),(11,26),(9,29),(8,24),(7,9),(6,7),(5,24),(3,26),(2,29),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s69 : SubRefuteFrom 630456357 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,33),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,25),(23,24),(22,24),(21,24),(20,26),(19,24),(18,29),(17,26),(16,24),(15,29),(14,26),(13,24),(12,29),(11,26),(10,24),(9,29),(8,24),(5,24),(3,26),(2,29),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s58 : SubRefuteFrom 687868521 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(24,25),(7,8),(6,7),(5,6),(3,9),(2,11),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls70 : List (ℕ × ℕ) := []
abbrev Is70 : List W := mkInpwA 587204835 570427521 Ls70 (inpA 4031)
abbrev fs70 (k : ℕ) (s : St) : Bool := !noptF 587204835 570427521 16777314 0xfffff 0 k s.ls s.pz s.ws
abbrev rs70 : List St := (Is70.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs70 : checkNodeS 587204835 570427521 16777314 0xfffff 0 0 4 Ls70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os70 : rs70.all (fs70 4) = true := by decide +kernel
lemma s70 : SubRefuteFrom 587204835 (inpA 4031) 4 := prove_submatAS cs70 ball_nil os70
abbrev Ls71 : List (ℕ × ℕ) := [(251659215,8),(754977645,8),(9177315,7),(596377635,7),(187433675,7),(119275975,7),(10750569,6),(620759397,6),(630456357,6),(687868521,6),(587204835,5),(238551936,5)]
abbrev Is71 : List W := mkInpwA 800852975 645925517 Ls71 (inpA 4031)
abbrev fs71 (k : ℕ) (s : St) : Bool := !noptF 800852975 645925517 154927458 0xfffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs71 : List St := (Is71.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820 0x9659249248e38e38a2 10)).map (fun l => ⟨0, Nat.sub 0x9659249248e38e38a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs71 : checkNodeS 800852975 645925517 154927458 0xfffffffffffffffffffffffff 0x820820820820820820 0x9659249248e38e38a2 10 Ls71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js71_0 : (rs71.take 2).all (fs71 10) = true := by decide +kernel
abbrev Hx1 : List St := ((rs71.drop 2).take 1)
abbrev Cx1 : List St := (Hx1.flatMap (kidsL 800852975 0xfffffffffffffffffffffffff 0x820820820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_0 : (Cx1.take 14).all (fs71 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_1 : (Cx1.drop 14).all (fs71 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fs71 9) = true :=
  all_first Cx1 (fs71 9) 14 jx1c_0 jx1c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx1 : Hx1.all (fun s => !isGoalW 645925517 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fs71 10) = true :=
  expand_refute 800852975 645925517 154927458 0xfffffffffffffffffffffffff 0x820820820820820820 7 Hx1 gx1 hx1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js71_2 : (rs71.drop 3).all (fs71 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os71 : rs71.all (fs71 10) = true :=
  all_first rs71 (fs71 10) 2 js71_0 (all_next rs71 (fs71 10) 2 1 ex1 js71_2)
lemma s28_a4031 : SubRefuteFrom 238551936 (inpA 4031) 4 :=
  subRefuteFrom_mono (by decide +kernel) s28
lemma s58_a4031 : SubRefuteFrom 687868521 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s58
lemma s69_a4031 : SubRefuteFrom 630456357 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s69
lemma s57_a4031 : SubRefuteFrom 620759397 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s57
lemma s68_a4031 : SubRefuteFrom 10750569 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s68
lemma s67_a4031 : SubRefuteFrom 119275975 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s67
lemma s64_a4031 : SubRefuteFrom 187433675 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s64
lemma s71 : SubRefuteFrom 800852975 (inpA 4031) 10 := prove_submatAS cs71 (bc s56 (bc s59 (bc s60 (bc s61 (bc s64_a4031 (bc s67_a4031 (bc s68_a4031 (bc s57_a4031 (bc s69_a4031 (bc s58_a4031 (bc s70 (bc s28_a4031 ball_nil)))))))))))) os71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s74 : SubRefuteFrom 11995710155 INP_ALL 6 :=
  transportA [(32,33),(30,33),(29,30),(28,31),(26,33),(23,30),(22,31),(21,33),(20,30),(19,31),(18,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s77 : SubRefuteFrom 44711283305 INP_ALL 6 :=
  transportA [(34,35),(32,35),(31,33),(29,30),(28,35),(26,33),(25,29),(23,30),(22,35),(21,33),(20,30),(19,35),(18,30),(10,11),(8,11),(7,11),(4,5),(2,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
abbrev Ls78 : List (ℕ × ℕ) := [(9177315,7),(596377635,7),(11995710155,7),(44711283305,7)]
abbrev Is78 : List W := mkInpwA 46903593707 578816649 Ls78 (inpA 4031)
abbrev fs78 (k : ℕ) (s : St) : Bool := !noptF 46903593707 578816649 46324777058 0xffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs78 : List St := (Is78.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820 0x8a28a2 9)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs78 : checkNodeS 46903593707 578816649 46324777058 0xffffffffffffffffffffffff 0x820820 0x8a28a2 9 Ls78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os78 : rs78.all (fs78 9) = true := by decide +kernel
lemma s77_a4031 : SubRefuteFrom 44711283305 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s77
lemma s74_a4031 : SubRefuteFrom 11995710155 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s74
lemma s78 : SubRefuteFrom 46903593707 (inpA 4031) 9 := prove_submatAS cs78 (bc s60 (bc s61 (bc s74_a4031 (bc s77_a4031 ball_nil)))) os78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s79 : SubRefuteFrom 7516193223 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(23,32),(22,23),(21,30),(20,31),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(10,14),(8,10),(7,13),(6,12),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s80 : SubRefuteFrom 39728449893 INP_ALL 5 :=
  transportA [(31,33),(30,31),(23,32),(22,23),(21,30),(20,35),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,13),(10,14),(9,13),(8,10),(7,13),(6,12),(5,10),(4,9),(3,7),(2,4),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s81 : SubRefuteFrom 39738146853 INP_ALL 5 :=
  transportA [(31,33),(30,31),(23,32),(21,30),(20,35),(19,21),(18,19),(10,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
abbrev Ls82 : List (ℕ × ℕ) := [(9177315,7),(7516193223,6),(39728449893,6),(39738146853,6)]
abbrev Is82 : List W := mkInpwA 41886157287 4303358085 Ls82 (inpA 4031)
abbrev fs82 (k : ℕ) (s : St) : Bool := !noptF 41886157287 4303358085 37582799202 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs82 : List St := (Is82.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a1 8)).map (fun l => ⟨0, Nat.sub 0x8a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs82 : checkNodeS 41886157287 4303358085 37582799202 0xfffffffffffffff 0x820820 0x8a28a1 8 Ls82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os82 : rs82.all (fs82 8) = true := by decide +kernel
lemma s81_a4031 : SubRefuteFrom 39738146853 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s81
lemma s80_a4031 : SubRefuteFrom 39728449893 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s80
lemma s79_a4031 : SubRefuteFrom 7516193223 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s79
lemma s82 : SubRefuteFrom 41886157287 (inpA 4031) 8 := prove_submatAS cs82 (bc s60 (bc s79_a4031 (bc s80_a4031 (bc s81_a4031 ball_nil)))) os82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s83 : SubRefuteFrom 40358903808 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(29,35),(28,29),(27,32),(26,32),(25,30),(24,29),(23,35),(22,23),(21,24),(20,30),(19,26),(18,26),(17,32),(16,20),(15,29),(14,35),(13,23),(12,26),(11,32),(10,20),(9,29),(8,35),(7,23),(6,26),(5,32),(4,20),(3,26),(2,32),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
lemma s63_a730 : SubRefuteFrom 187433664 (inpA 730) 3 :=
  subRefuteFrom_mono (by decide +kernel) s63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s84 : SubRefuteFrom 7635468288 INP_ALL 3 :=
  transportA [(31,32),(30,31),(29,30),(28,32),(27,31),(26,32),(25,32),(24,30),(23,24),(22,26),(21,25),(20,25),(19,20),(17,24),(16,26),(15,25),(14,24),(13,26),(12,25),(11,24),(10,26),(9,25),(8,24),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63_a730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s85 : SubRefuteFrom 38177341440 INP_ALL 3 :=
  transportA [(34,35),(33,35),(32,35),(31,35),(28,31),(27,35),(26,30),(25,30),(24,30),(23,24),(22,29),(21,31),(20,25),(19,35),(18,30),(17,24),(16,29),(15,25),(14,24),(13,29),(12,25),(11,24),(10,29),(9,25),(8,24),(7,29),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63_a730
abbrev Ls86 : List (ℕ × ℕ) := [(40358903808,5),(7635468288,4),(38177341440,4)]
abbrev Is86 : List W := mkInpwA 42540466176 4940890112 Ls86 (inpA 4031)
abbrev fs86 (k : ℕ) (s : St) : Bool := !noptF 42540466176 4940890112 37599576064 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs86 : List St := (Is86.sublists.filter (okRoot 0x7ffffffff 0x20820 0x228a1 6)).map (fun l => ⟨0, Nat.sub 0x228a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs86 : checkNodeS 42540466176 4940890112 37599576064 0x7ffffffff 0x20820 0x228a1 6 Ls86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os86 : rs86.all (fs86 6) = true := by decide +kernel
lemma s85_a4031 : SubRefuteFrom 38177341440 (inpA 4031) 3 :=
  subRefuteFrom_mono (by decide +kernel) s85
lemma s84_a4031 : SubRefuteFrom 7635468288 (inpA 4031) 3 :=
  subRefuteFrom_mono (by decide +kernel) s84
lemma s83_a4031 : SubRefuteFrom 40358903808 (inpA 4031) 4 :=
  subRefuteFrom_mono (by decide +kernel) s83
lemma s86 : SubRefuteFrom 42540466176 (inpA 4031) 6 := prove_submatAS cs86 (bc s83_a4031 (bc s84_a4031 (bc s85_a4031 ball_nil))) os86
abbrev Ls87 : List (ℕ × ℕ) := [(596377635,7),(42540466176,7),(39738146853,6)]
abbrev Is87 : List W := mkInpwA 42540466215 4940890117 Ls87 (inpA 4031)
abbrev fs87 (k : ℕ) (s : St) : Bool := !noptF 42540466215 4940890117 37599576098 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs87 : List St := (Is87.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x22861 8)).map (fun l => ⟨0, Nat.sub 0x22861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs87 : checkNodeS 42540466215 4940890117 37599576098 0x7fffffffffffffff 0x20820 0x22861 8 Ls87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os87 : rs87.all (fs87 8) = true := by decide +kernel
lemma s87 : SubRefuteFrom 42540466215 (inpA 4031) 8 := prove_submatAS cs87 (bc s61 (bc s86 (bc s81_a4031 ball_nil))) os87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s106 : SubRefuteFrom 184595147 INP_ALL 6 :=
  transportA [(20,21),(18,20),(17,20),(16,19),(15,18),(14,17),(13,16),(12,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s109 : SubRefuteFrom 251720640 INP_ALL 6 :=
  transportA [(24,26),(23,24),(22,24),(21,24),(19,26),(18,26),(17,19),(16,18),(15,17),(14,16),(13,14),(12,26),(11,14),(10,26),(9,25),(8,26),(6,13),(5,14),(4,8),(3,26),(2,14),(1,8),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s110 : SubRefuteFrom 29127 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,25),(22,26),(21,24),(20,25),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(10,17),(8,10),(7,16),(6,15),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
abbrev Ls111 : List (ℕ × ℕ) := [(251659215,8),(184595147,7),(251720640,7),(29127,6)]
abbrev Is111 : List W := mkInpwA 251720655 100680333 Ls111 (inpA 4031)
abbrev fs111 (k : ℕ) (s : St) : Bool := !noptF 251720655 100680333 151040322 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs111 : List St := (Is111.sublists.filter (okRoot 0xffffffffffffffff 0x820820 0x8a1860 8)).map (fun l => ⟨0, Nat.sub 0x8a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs111 : checkNodeS 251720655 100680333 151040322 0xffffffffffffffff 0x820820 0x8a1860 8 Ls111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os111 : rs111.all (fs111 8) = true := by decide +kernel
lemma s110_a4031 : SubRefuteFrom 29127 (inpA 4031) 5 :=
  subRefuteFrom_mono (by decide +kernel) s110
lemma s109_a4031 : SubRefuteFrom 251720640 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s109
lemma s106_a4031 : SubRefuteFrom 184595147 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s106
lemma s111 : SubRefuteFrom 251720655 (inpA 4031) 8 := prove_submatAS cs111 (bc s56 (bc s106_a4031 (bc s109_a4031 (bc s110_a4031 ball_nil)))) os111
lemma s111_a919 : SubRefuteFrom 251720655 (inpA 919) 8 :=
  subRefuteFrom_mono (by decide +kernel) s111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s90 : SubRefuteFrom 16357786575 (inpA 4031) 8 :=
  transportA [(31,33),(30,32),(29,31),(28,30),(23,33),(22,32),(21,31),(20,30),(19,33),(18,32),(17,31),(16,30),(15,33),(14,32),(13,31),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111_a919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s94 : SubRefuteFrom 49073359725 (inpA 4031) 8 :=
  transportA [(34,35),(33,35),(32,35),(31,33),(30,32),(29,35),(28,30),(25,29),(23,33),(22,32),(21,35),(20,30),(19,33),(18,32),(17,35),(16,30),(15,33),(14,32),(13,35),(12,30),(10,11),(7,11),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111_a919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s93 : SubRefuteFrom 49073359680 INP_ALL 6 :=
  transportA [(34,35),(32,33),(31,35),(30,35),(29,33),(28,32),(26,35),(25,29),(24,33),(23,30),(22,26),(21,24),(20,32),(19,35),(18,30),(17,26),(16,32),(15,26),(14,32),(13,26),(12,32),(11,32),(10,26),(9,29),(8,26),(7,11),(6,35),(5,32),(4,8),(3,26),(2,32),(1,8),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
abbrev Ls95 : List (ℕ × ℕ) := [(49073359680,7)]
abbrev Is95 : List W := mkInpwA 51254397888 4932504192 Ls95 (inpA 4031)
abbrev fs95 (k : ℕ) (s : St) : Bool := !noptF 51254397888 4932504192 46321893696 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs95 : List St := (Is95.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs95 : checkNodeS 51254397888 4932504192 46321893696 0xffffffffffffff 0x20 0x20 7 Ls95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os95 : rs95.all (fs95 7) = true := by decide +kernel
lemma s93_a4031 : SubRefuteFrom 49073359680 (inpA 4031) 6 :=
  subRefuteFrom_mono (by decide +kernel) s93
lemma s95 : SubRefuteFrom 51254397888 (inpA 4031) 7 := prove_submatAS cs95 (bc s93_a4031 ball_nil) os95
abbrev Ls96 : List (ℕ × ℕ) := [(117440967,6),(620759397,6),(637536678,5),(587204835,4)]
abbrev Is96 : List W := mkInpwA 654313959 637536389 Ls96 INP_ALL
abbrev fs96 (k : ℕ) (s : St) : Bool := !noptF 654313959 637536389 16777570 0x7ffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs96 : List St := (Is96.sublists.filter (okRoot 0x7ffffffff 0x820820 0x8a1820 6)).map (fun l => ⟨0, Nat.sub 0x8a1820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs96 : checkNodeS 654313959 637536389 16777570 0x7ffffffff 0x820820 0x8a1820 6 Ls96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os96 : rs96.all (fs96 6) = true := by decide +kernel
lemma s96 : SubRefuteFrom 654313959 INP_ALL 6 := prove_submatAS cs96 (bc s54 (bc s57 (bc s37 (bc s38 ball_nil)))) os96
abbrev Ls97 : List (ℕ × ℕ) := []
abbrev Is97 : List W := mkInpwA 40802191782 4294969476 Ls97 INP_ALL
abbrev fs97 (k : ℕ) (s : St) : Bool := !noptF 40802191782 4294969476 36507222306 0xfffff 0 k s.ls s.pz s.ws
abbrev rs97 : List St := (Is97.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs97 : checkNodeS 40802191782 4294969476 36507222306 0xfffff 0 0 3 Ls97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os97 : rs97.all (fs97 3) = true := by decide +kernel
lemma s97 : SubRefuteFrom 40802191782 INP_ALL 3 := prove_submatAS cs97 ball_nil os97
abbrev Ls98 : List (ℕ × ℕ) := [(7516193223,6),(39728449893,6),(40802191782,4)]
abbrev Is98 : List W := mkInpwA 41875933671 4294969477 Ls98 INP_ALL
abbrev fs98 (k : ℕ) (s : St) : Bool := !noptF 41875933671 4294969477 37580964194 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs98 : List St := (Is98.sublists.filter (okRoot 0x7ffffffff 0x20820 0x22820 6)).map (fun l => ⟨0, Nat.sub 0x22820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs98 : checkNodeS 41875933671 4294969477 37580964194 0x7ffffffff 0x20820 0x22820 6 Ls98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os98 : rs98.all (fs98 6) = true := by decide +kernel
lemma s98 : SubRefuteFrom 41875933671 INP_ALL 6 := prove_submatAS cs98 (bc s79 (bc s80 (bc s97 ball_nil))) os98
abbrev Ls99 : List (ℕ × ℕ) := [(654313959,7),(41875933671,7)]
abbrev Is99 : List W := mkInpwA 42530245095 4932503685 Ls99 INP_ALL
abbrev fs99 (k : ℕ) (s : St) : Bool := !noptF 42530245095 4932503685 37597741410 0xffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs99 : List St := (Is99.sublists.filter (okRoot 0xffffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs99 : checkNodeS 42530245095 4932503685 37597741410 0xffffffffffffffff 0x820 0x820 7 Ls99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os99 : rs99.all (fs99 7) = true := by decide +kernel
lemma s99 : SubRefuteFrom 42530245095 INP_ALL 7 := prove_submatAS cs99 (bc s96 (bc s98 ball_nil)) os99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s100 : SubRefuteFrom 40812153216 INP_ALL 5 :=
  transportA [(31,33),(19,21),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
abbrev Ls101 : List (ℕ × ℕ) := [(40812153216,6)]
abbrev Is101 : List W := mkInpwA 41449687424 4940892288 Ls101 INP_ALL
abbrev fs101 (k : ℕ) (s : St) : Bool := !noptF 41449687424 4940892288 36508795136 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs101 : List St := (Is101.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs101 : checkNodeS 41449687424 4940892288 36508795136 0x7ffffffff 0x20 0x20 6 Ls101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os101 : rs101.all (fs101 6) = true := by decide +kernel
lemma s101 : SubRefuteFrom 41449687424 INP_ALL 6 := prove_submatAS cs101 (bc s100 ball_nil) os101
lemma s101_a2490 : SubRefuteFrom 41449687424 (inpA 2490) 6 :=
  subRefuteFrom_mono (by decide +kernel) s101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s361 : SubRefuteFrom 212211 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,32),(30,33),(28,32),(27,31),(24,30),(23,26),(22,29),(21,28),(20,22),(19,22),(18,27),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(10,20),(9,19),(8,15),(7,17),(6,18),(5,15),(4,14),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s425 : SubRefuteFrom 20401095891 INP_ALL 4 :=
  transportA [(33,34),(32,34),(30,34),(29,30),(28,31),(27,34),(26,30),(25,31),(24,34),(23,30),(22,31),(21,34),(20,30),(19,31),(9,10),(6,8),(3,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s429 : SubRefuteFrom 52613550129 INP_ALL 4 :=
  transportA [(33,35),(32,34),(31,35),(30,34),(29,30),(28,35),(27,34),(26,30),(25,35),(24,34),(23,30),(22,35),(21,34),(20,30),(19,35),(15,17),(14,16),(13,17),(12,16),(11,12),(10,17),(9,16),(8,12),(7,17),(4,5),(3,4),(2,5),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s412 : SubRefuteFrom 20401173696 INP_ALL 3 :=
  transportA [(33,34),(32,34),(31,34),(29,31),(28,34),(27,30),(26,31),(25,34),(24,31),(21,31),(20,21),(19,34),(18,30),(17,20),(16,19),(15,18),(14,17),(13,15),(12,14),(9,10),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63_a730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s388 : SubRefuteFrom 53687296050 INP_ALL 3 :=
  transportA [(33,35),(32,34),(31,34),(30,35),(29,31),(28,34),(27,35),(26,31),(25,34),(24,31),(21,35),(20,21),(19,34),(18,31),(17,20),(16,19),(15,18),(14,15),(13,14),(9,17),(8,9),(7,16),(6,13),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63_a730
abbrev Ls430 : List (ℕ × ℕ) := [(212211,7),(145635,6),(20401095891,5),(52613550129,5),(20401173696,4),(53687296050,4)]
abbrev Is430 : List W := mkInpwA 54761045235 199825 Ls430 INP_ALL
abbrev fs430 (k : ℕ) (s : St) : Bool := !noptF 54761045235 199825 54760845410 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs430 : List St := (Is430.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x8e38a2860 7)).map (fun l => ⟨0, Nat.sub 0x8e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs430 : checkNodeS 54761045235 199825 54760845410 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Ls430 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os430 : rs430.all (fs430 7) = true := by decide +kernel
lemma s430 : SubRefuteFrom 54761045235 INP_ALL 7 := prove_submatAS cs430 (bc s361 (bc s35 (bc s425 (bc s429 (bc s412 (bc s388 ball_nil)))))) os430
lemma s430_a3303 : SubRefuteFrom 54761045235 (inpA 3303) 7 :=
  subRefuteFrom_mono (by decide +kernel) s430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s102 : SubRefuteFrom 42540468672 INP_ALL 7 :=
  transportA [(33,34),(32,33),(28,29),(27,29),(26,29),(25,32),(24,25),(23,32),(22,26),(21,29),(20,31),(19,29),(18,20),(17,23),(16,25),(15,32),(14,26),(13,19),(12,31),(10,29),(9,20),(8,32),(7,23),(6,35),(5,8),(4,26),(3,20),(2,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s430_a3303
abbrev Ls103 : List (ℕ × ℕ) := [(800852975,11),(46903593707,10),(41886157287,9),(42540466215,9),(16357786575,9),(49073359725,9),(51254397888,8),(42530245095,8),(42540468672,8)]
abbrev Is103 : List W := mkInpwA 51266718703 4940892813 Ls103 (inpA 4031)
abbrev fs103 (k : ℕ) (s : St) : Bool := !noptF 51266718703 4940892813 46325825890 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs103 : List St := (Is103.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38a28a2860 11)).map (fun l => ⟨0, Nat.sub 0x238e38a28a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs103 : checkNodeS 51266718703 4940892813 46325825890 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38a28a2860 11 Ls103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os103 : rs103.all (fs103 11) = true := by decide +kernel
lemma s102_a4031 : SubRefuteFrom 42540468672 (inpA 4031) 7 :=
  subRefuteFrom_mono (by decide +kernel) s102
lemma s99_a4031 : SubRefuteFrom 42530245095 (inpA 4031) 7 :=
  subRefuteFrom_mono (by decide +kernel) s99
lemma s103 : SubRefuteFrom 51266718703 (inpA 4031) 11 := prove_submatAS cs103 (bc s71 (bc s78 (bc s82 (bc s87 (bc s90 (bc s94 (bc s95 (bc s99_a4031 (bc s102_a4031 ball_nil))))))))) os103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s114 : SubRefuteFrom 187245 (inpA 4031) 7 :=
  transportA [(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,16),(12,13),(10,11),(7,11),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56_a915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s115 : SubRefuteFrom 145635 (inpA 4031) 6 :=
  transportA [(34,35),(33,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,26),(20,21),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,15),(9,14),(8,10),(7,9),(6,8),(5,6),(3,7),(2,11),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s116 : SubRefuteFrom 587345955 (inpA 4031) 6 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,26),(23,29),(22,23),(21,25),(20,24),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(12,14),(5,24),(3,25),(2,29),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
abbrev Ls117 : List (ℕ × ℕ) := [(251720655,9),(187245,8),(754977645,8),(145635,7),(587345955,7),(251720640,7),(620759397,6)]
abbrev Is117 : List W := mkInpwA 788724719 637684365 Ls117 (inpA 4031)
abbrev fs117 (k : ℕ) (s : St) : Bool := !noptF 788724719 637684365 151040354 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs117 : List St := (Is117.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e28a1 10)).map (fun l => ⟨0, Nat.sub 0x248e38e28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs117 : checkNodeS 788724719 637684365 151040354 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e28a1 10 Ls117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os117 : rs117.all (fs117 10) = true := by decide +kernel
lemma s117 : SubRefuteFrom 788724719 (inpA 4031) 10 := prove_submatAS cs117 (bc s111 (bc s114 (bc s59 (bc s115 (bc s116 (bc s109_a4031 (bc s57_a4031 ball_nil))))))) os117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s119 : SubRefuteFrom 704817834 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(30,33),(28,32),(27,31),(24,30),(22,28),(21,26),(20,21),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,29),(10,16),(9,14),(8,27),(7,25),(6,12),(5,10),(4,8),(3,6),(2,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s120 : SubRefuteFrom 771940398 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,33),(30,33),(29,30),(28,32),(27,31),(26,30),(24,30),(23,25),(22,28),(21,24),(20,29),(19,23),(18,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,16),(11,29),(10,12),(9,11),(8,9),(7,17),(6,10),(5,9),(4,8),(3,7),(2,6),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
abbrev Ls121 : List (ℕ × ℕ) := [(158118,6),(637536678,5)]
abbrev Is121 : List W := mkInpwA 637692326 637683844 Ls121 INP_ALL
abbrev fs121 (k : ℕ) (s : St) : Bool := !noptF 637692326 637683844 8482 0xffffffff 0x820 k s.ls s.pz s.ws
abbrev rs121 : List St := (Is121.sublists.filter (okRoot 0xffffffff 0x820 0x860 6)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs121 : checkNodeS 637692326 637683844 8482 0xffffffff 0x820 0x860 6 Ls121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os121 : rs121.all (fs121 6) = true := by decide +kernel
lemma s121 : SubRefuteFrom 637692326 INP_ALL 6 := prove_submatAS cs121 (bc s34 (bc s37 ball_nil)) os121
lemma s121_a2455 : SubRefuteFrom 637692326 (inpA 2455) 6 :=
  subRefuteFrom_mono (by decide +kernel) s121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s123 : SubRefuteFrom 771943296 INP_ALL 6 :=
  transportA [(24,27),(23,27),(22,27),(21,27),(20,27),(19,27),(18,27),(17,25),(16,27),(15,27),(12,15),(11,26),(10,27),(7,14),(6,15),(5,27),(4,9),(3,15),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s124 : SubRefuteFrom 58254 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(10,11),(7,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s107 : SubRefuteFrom 234939264 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(15,25),(14,26),(13,27),(12,25),(11,26),(10,27),(9,26),(7,26),(6,25),(5,27),(4,26),(3,25),(2,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
lemma s37_a2451 : SubRefuteFrom 637536678 (inpA 2451) 4 :=
  subRefuteFrom_mono (by decide +kernel) s37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s125 : SubRefuteFrom 704645802 INP_ALL 4 :=
  transportA [(26,27),(11,29),(9,27),(8,27),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s126 : SubRefuteFrom 738377772 INP_ALL 4 :=
  transportA [(27,29),(26,27),(25,29),(17,27),(16,27),(15,17),(14,29),(13,27),(12,17),(11,29),(10,27),(9,17),(8,27),(7,17),(5,27),(3,15),(2,3),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s122 : SubRefuteFrom 738380544 INP_ALL 4 :=
  transportA [(25,27),(17,27),(16,27),(14,27),(13,14),(12,15),(11,26),(10,27),(7,14),(6,15),(5,27),(4,9),(3,15),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls127 : List (ℕ × ℕ) := [(704817834,7),(771940398,7),(637692326,7),(771943296,7),(58254,6),(158118,6),(234939264,6),(183084,6),(234881934,6),(738200364,6),(637536678,5),(704645802,5),(738377772,5),(738380544,5)]
abbrev Is127 : List W := mkInpwA 771943342 637684364 Ls127 INP_ALL
abbrev fs127 (k : ℕ) (s : St) : Bool := !noptF 771943342 637684364 134258978 0xfffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rs127 : List St := (Is127.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820820820820 0x8e38e38a28a28a2861861 8)).map (fun l => ⟨0, Nat.sub 0x8e38e38a28a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs127 : checkNodeS 771943342 637684364 134258978 0xfffffffffffffff 0x820820820820820820820 0x8e38e38a28a28a2861861 8 Ls127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os127 : rs127.all (fs127 8) = true := by decide +kernel
lemma s127 : SubRefuteFrom 771943342 INP_ALL 8 := prove_submatAS cs127 (bc s119 (bc s120 (bc s121 (bc s123 (bc s124 (bc s34 (bc s107 (bc s6 (bc s17 (bc s2 (bc s37 (bc s125 (bc s126 (bc s122 ball_nil)))))))))))))) os127
abbrev Ls128 : List (ℕ × ℕ) := [(234939264,6),(15032386446,6)]
abbrev Is128 : List W := mkInpwA 15267324814 4395647628 Ls128 INP_ALL
abbrev fs128 (k : ℕ) (s : St) : Bool := !noptF 15267324814 4395647628 10871677186 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs128 : List St := (Is128.sublists.filter (okRoot 0xffffffffffffff 0x820 0x861 7)).map (fun l => ⟨0, Nat.sub 0x861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs128 : checkNodeS 15267324814 4395647628 10871677186 0xffffffffffffff 0x820 0x861 7 Ls128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os128 : rs128.all (fs128 7) = true := by decide +kernel
lemma s128 : SubRefuteFrom 15267324814 INP_ALL 7 := prove_submatAS cs128 (bc s107 (bc s21 ball_nil)) os128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s129 : SubRefuteFrom 40802347392 INP_ALL 5 :=
  transportA [(33,35),(31,33),(16,17),(15,17),(13,14),(12,17),(11,14),(10,13),(9,11),(7,14),(6,17),(5,13),(4,14),(3,17),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s91 : SubRefuteFrom 47982840576 INP_ALL 5 :=
  transportA [(33,35),(28,29),(27,29),(26,27),(25,26),(24,29),(23,27),(22,26),(21,29),(20,27),(19,26),(18,29),(17,27),(16,26),(15,29),(14,27),(13,26),(12,29),(10,27),(9,11),(7,26),(6,29),(5,27),(4,26),(3,29),(2,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls130 : List (ℕ × ℕ) := [(771943342,9),(15267324814,8),(771940398,7),(15267267456,6),(40802347392,6),(47244823296,6),(47982840576,6)]
abbrev Is130 : List W := mkInpwA 50164067246 4932651660 Ls130 INP_ALL
abbrev fs130 (k : ℕ) (s : St) : Bool := !noptF 50164067246 4932651660 45231415586 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs130 : List St := (Is130.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9)).map (fun l => ⟨0, Nat.sub 0x238e38e2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs130 : checkNodeS 50164067246 4932651660 45231415586 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Ls130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os130 : rs130.all (fs130 9) = true := by decide +kernel
lemma s130 : SubRefuteFrom 50164067246 INP_ALL 9 := prove_submatAS cs130 (bc s127 (bc s128 (bc s120 (bc s22 (bc s129 (bc s11 (bc s91 ball_nil))))))) os130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s133 : SubRefuteFrom 23991420310 INP_ALL 6 :=
  transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,34),(27,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(16,32),(15,31),(14,32),(13,31),(10,11),(5,34),(4,5),(2,32),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s136 : SubRefuteFrom 30534534940 INP_ALL 6 :=
  transportA [(33,34),(32,34),(31,33),(30,32),(29,34),(27,32),(26,32),(25,33),(24,27),(23,28),(22,26),(21,27),(20,28),(19,26),(18,27),(17,28),(16,26),(15,27),(14,26),(13,27),(10,11),(7,9),(5,34),(4,5),(3,33),(2,32),(1,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s131 : SubRefuteFrom 23622321558 INP_ALL 5 :=
  transportA [(34,35),(33,34),(31,33),(10,11),(9,10),(7,9),(4,5),(3,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s134 : SubRefuteFrom 30534534912 INP_ALL 5 :=
  transportA [(34,35),(33,34),(27,28),(26,27),(25,26),(24,28),(23,27),(22,26),(21,28),(20,27),(19,26),(18,28),(17,27),(16,26),(15,28),(14,27),(13,26),(12,28),(11,27),(10,27),(9,10),(7,26),(6,28),(5,27),(4,26),(3,28),(2,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s137 : SubRefuteFrom 28353495066 INP_ALL 4 :=
  transportA [(32,34),(31,33),(30,31),(29,34),(28,31),(27,34),(26,33),(25,31),(24,28),(23,27),(22,25),(21,34),(20,33),(19,31),(18,28),(17,27),(16,25),(15,28),(14,27),(13,25),(12,28),(11,27),(10,25),(9,28),(8,27),(7,25),(3,4),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
abbrev Ls138 : List (ℕ × ℕ) := [(28353495066,5)]
abbrev Is138 : List W := mkInpwA 32715571230 4664066076 Ls138 INP_ALL
abbrev fs138 (k : ℕ) (s : St) : Bool := !noptF 32715571230 4664066076 28051505154 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs138 : List St := (Is138.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs138 : checkNodeS 32715571230 4664066076 28051505154 0x7ffffffff 0x20 0x20 5 Ls138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os138 : rs138.all (fs138 5) = true := by decide +kernel
lemma s138 : SubRefuteFrom 32715571230 INP_ALL 5 := prove_submatAS cs138 (bc s137 ball_nil) os138
abbrev Ls139 : List (ℕ × ℕ) := [(23991420310,7),(30534534940,7),(15032386446,6),(15267267456,6),(23622321558,6),(30534534912,6),(234881934,6),(32715571230,6),(28353495066,5)]
abbrev Is139 : List W := mkInpwA 32715573150 4664067740 Ls139 INP_ALL
abbrev fs139 (k : ℕ) (s : St) : Bool := !noptF 32715573150 4664067740 28051505410 0xfffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs139 : List St := (Is139.sublists.filter (okRoot 0xfffffffffffffff 0x20820820820820 0x238a28a28a2861 8)).map (fun l => ⟨0, Nat.sub 0x238a28a28a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs139 : checkNodeS 32715573150 4664067740 28051505410 0xfffffffffffffff 0x20820820820820 0x238a28a28a2861 8 Ls139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os139 : rs139.all (fs139 8) = true := by decide +kernel
lemma s139 : SubRefuteFrom 32715573150 INP_ALL 8 := prove_submatAS cs139 (bc s133 (bc s136 (bc s21 (bc s22 (bc s131 (bc s134 (bc s17 (bc s138 (bc s137 ball_nil))))))))) os139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s141 : SubRefuteFrom 503441280 INP_ALL 6 :=
  transportA [(28,29),(26,27),(25,26),(24,25),(23,25),(22,25),(21,25),(20,25),(19,25),(18,25),(17,25),(16,26),(15,26),(12,15),(11,26),(10,27),(7,14),(6,15),(5,27),(4,9),(3,15),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s142 : SubRefuteFrom 23622411648 INP_ALL 5 :=
  transportA [(34,35),(33,34),(31,33),(15,16),(12,16),(11,14),(10,13),(9,10),(7,14),(6,16),(5,13),(4,14),(3,16),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s143 : SubRefuteFrom 30064887552 INP_ALL 5 :=
  transportA [(34,35),(33,34),(15,16),(14,15),(13,14),(12,16),(11,15),(10,15),(9,10),(7,14),(6,16),(5,15),(4,14),(3,16),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls144 : List (ℕ × ℕ) := [(28353495066,5)]
abbrev Is144 : List W := mkInpwA 28353601562 302055448 Ls144 INP_ALL
abbrev fs144 (k : ℕ) (s : St) : Bool := !noptF 28353601562 302055448 28051546114 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs144 : List St := (Is144.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs144 : checkNodeS 28353601562 302055448 28051546114 0x7ffffffff 0x20 0x20 5 Ls144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os144 : rs144.all (fs144 5) = true := by decide +kernel
lemma s144 : SubRefuteFrom 28353601562 INP_ALL 5 := prove_submatAS cs144 (bc s137 ball_nil) os144
abbrev Ls145 : List (ℕ × ℕ) := []
abbrev Is145 : List W := mkInpwA 503439390 369180700 Ls145 INP_ALL
abbrev fs145 (k : ℕ) (s : St) : Bool := !noptF 503439390 369180700 134258690 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs145 : List St := (Is145.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs145 : checkNodeS 503439390 369180700 134258690 0xffffffff 0 0 4 Ls145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os145 : rs145.all (fs145 4) = true := by decide +kernel
lemma s145 : SubRefuteFrom 503439390 INP_ALL 4 := prove_submatAS cs145 ball_nil os145
abbrev Ls146 : List (ℕ × ℕ) := [(32715571230,6),(28353601562,6),(503439390,5)]
abbrev Is146 : List W := mkInpwA 32715694110 4664147996 Ls146 INP_ALL
abbrev fs146 (k : ℕ) (s : St) : Bool := !noptF 32715694110 4664147996 28051546114 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs146 : List St := (Is146.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21820 6)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs146 : checkNodeS 32715694110 4664147996 28051546114 0x7fffffffffffffff 0x20820 0x21820 6 Ls146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os146 : rs146.all (fs146 6) = true := by decide +kernel
lemma s146 : SubRefuteFrom 32715694110 INP_ALL 6 := prove_submatAS cs146 (bc s138 (bc s144 (bc s145 ball_nil))) os146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s147 : SubRefuteFrom 91542 INP_ALL 4 :=
  transportA [(28,29),(27,28),(25,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(11,14),(10,11),(5,13),(4,5),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s140 : SubRefuteFrom 469878528 INP_ALL 4 :=
  transportA [(28,29),(26,27),(25,26),(16,26),(14,26),(13,14),(12,15),(11,26),(10,27),(7,14),(6,15),(5,27),(4,9),(3,15),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls148 : List (ℕ × ℕ) := [(32715573150,9),(503441280,7),(58254,6),(234939264,6),(23622411648,6),(30064887552,6),(32715694110,7),(28353601562,6),(91542,5),(469878528,5)]
abbrev Is148 : List W := mkInpwA 32715696030 4664149660 Ls148 INP_ALL
abbrev fs148 (k : ℕ) (s : St) : Bool := !noptF 32715696030 4664149660 28051546370 0xffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs148 : List St := (Is148.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820 0x9248e28e38e38a0 9)).map (fun l => ⟨0, Nat.sub 0x9248e28e38e38a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs148 : checkNodeS 32715696030 4664149660 28051546370 0xffffffffffffffffffffffff 0x820820820820820 0x9248e28e38e38a0 9 Ls148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os148 : rs148.all (fs148 9) = true := by decide +kernel
lemma s148 : SubRefuteFrom 32715696030 INP_ALL 9 := prove_submatAS cs148 (bc s139 (bc s141 (bc s124 (bc s107 (bc s142 (bc s143 (bc s146 (bc s144 (bc s147 (bc s140 ball_nil)))))))))) os148
abbrev Ls150 : List (ℕ × ℕ) := [(704815146,7)]
abbrev Is150 : List W := mkInpwA 63250341946 839057432 Ls150 (inpA 3583)
abbrev fs150 (k : ℕ) (s : St) : Bool := !noptF 63250341946 839057432 62411284514 0x7fffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs150 : List St := (Is150.sublists.filter (okRoot 0x7fffffffffffffff 0x20 0x21 8)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs150 : checkNodeS 63250341946 839057432 62411284514 0x7fffffffffffffff 0x20 0x21 8 Ls150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os150 : rs150.all (fs150 8) = true := by decide +kernel
lemma s150 : SubRefuteFrom 63250341946 (inpA 3583) 8 := prove_submatAS cs150 (bc s149 ball_nil) os150
lemma s139_a1971 : SubRefuteFrom 32715573150 (inpA 1971) 8 :=
  subRefuteFrom_mono (by decide +kernel) s139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s157 : SubRefuteFrom 64424759100 INP_ALL 8 :=
  transportA [(31,35),(24,28),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s139_a1971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s162 : SubRefuteFrom 65431146300 INP_ALL 8 :=
  transportA [(31,35),(25,29),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s139_a1971
abbrev Ls166 : List (ℕ × ℕ) := [(234939264,6)]
abbrev Is166 : List W := mkInpwA 1040445312 906186368 Ls166 (inpA 3583)
abbrev fs166 (k : ℕ) (s : St) : Bool := !noptF 1040445312 906186368 134258944 0xfffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs166 : List St := (Is166.sublists.filter (okRoot 0xfffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs166 : checkNodeS 1040445312 906186368 134258944 0xfffffffffff 0x20 0x21 7 Ls166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os166 : rs166.all (fs166 7) = true := by decide +kernel
lemma s107_a3583 : SubRefuteFrom 234939264 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s107
lemma s166 : SubRefuteFrom 1040445312 (inpA 3583) 7 := prove_submatAS cs166 (bc s107_a3583 ball_nil) os166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s167 : SubRefuteFrom 124830 INP_ALL 6 :=
  transportA [(28,29),(27,28),(25,26),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,19),(16,20),(15,19),(14,18),(13,15),(12,18),(11,14),(10,17),(9,12),(7,14),(6,11),(5,13),(4,6),(3,5),(2,7),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
abbrev Ls168 : List (ℕ × ℕ) := [(124830,7),(503441280,7)]
abbrev Is168 : List W := mkInpwA 503441310 369182364 Ls168 INP_ALL
abbrev fs168 (k : ℕ) (s : St) : Bool := !noptF 503441310 369182364 134258946 0x7fffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs168 : List St := (Is168.sublists.filter (okRoot 0x7fffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs168 : checkNodeS 503441310 369182364 134258946 0x7fffffffffffff 0x820 0x820 7 Ls168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os168 : rs168.all (fs168 7) = true := by decide +kernel
lemma s168 : SubRefuteFrom 503441310 INP_ALL 7 := prove_submatAS cs168 (bc s167 (bc s141 ball_nil)) os168
abbrev Ls169 : List (ℕ × ℕ) := [(15267267456,6),(40802347392,6),(47244823296,6),(47982840576,6)]
abbrev Is169 : List W := mkInpwA 50164067200 4932651648 Ls169 INP_ALL
abbrev fs169 (k : ℕ) (s : St) : Bool := !noptF 50164067200 4932651648 45231415552 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs169 : List St := (Is169.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x861861 7)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs169 : checkNodeS 50164067200 4932651648 45231415552 0x7fffffffffffffff 0x820820 0x861861 7 Ls169 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os169 : rs169.all (fs169 7) = true := by decide +kernel
lemma s169 : SubRefuteFrom 50164067200 INP_ALL 7 := prove_submatAS cs169 (bc s22 (bc s129 (bc s11 (bc s91 ball_nil)))) os169
abbrev Ls170 : List (ℕ × ℕ) := [(47982840576,6)]
abbrev Is170 : List W := mkInpwA 50163878784 4932504192 Ls170 (inpA 3583)
abbrev fs170 (k : ℕ) (s : St) : Bool := !noptF 50163878784 4932504192 45231374592 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs170 : List St := (Is170.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs170 : checkNodeS 50163878784 4932504192 45231374592 0x7ffffffff 0x20 0x20 6 Ls170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os170 : rs170.all (fs170 6) = true := by decide +kernel
lemma s91_a3583 : SubRefuteFrom 47982840576 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s91
lemma s170 : SubRefuteFrom 50163878784 (inpA 3583) 6 := prove_submatAS cs170 (bc s91_a3583 ball_nil) os170
lemma s170_a2482 : SubRefuteFrom 50163878784 (inpA 2482) 6 :=
  subRefuteFrom_mono (by decide +kernel) s170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s171 : SubRefuteFrom 64424759040 (inpA 3583) 6 :=
  transportA [(31,34),(28,29),(25,28),(24,28),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170_a2482
abbrev Ls172 : List (ℕ × ℕ) := [(183084,6)]
abbrev Is172 : List W := mkInpwA 249660 216604 Ls172 (inpA 3583)
abbrev fs172 (k : ℕ) (s : St) : Bool := !noptF 249660 216604 33056 0x7ffffff 0x20 k s.ls s.pz s.ws
abbrev rs172 : List St := (Is172.sublists.filter (okRoot 0x7ffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs172 : checkNodeS 249660 216604 33056 0x7ffffff 0x20 0x20 6 Ls172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os172 : rs172.all (fs172 6) = true := by decide +kernel
lemma s6_a3583 : SubRefuteFrom 183084 (inpA 3583) 5 :=
  subRefuteFrom_mono (by decide +kernel) s6
lemma s172 : SubRefuteFrom 249660 (inpA 3583) 6 := prove_submatAS cs172 (bc s6_a3583 ball_nil) os172
abbrev Ls173 : List (ℕ × ℕ) := [(50164067246,10),(32715696030,10),(63250341946,9),(64424759100,9),(65431146300,9),(704817834,8),(704815146,7),(1040445312,8),(503441310,8),(50164067200,8),(50163878784,7),(64424759040,7),(249660,7)]
abbrev Is173 : List W := mkInpwA 67612438462 5201153692 Ls173 (inpA 3583)
abbrev fs173 (k : ℕ) (s : St) : Bool := !noptF 67612438462 5201153692 62411284770 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs173 : List St := (Is173.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x249248e38e48e28a2861 11)).map (fun l => ⟨0, Nat.sub 0x249248e38e48e28a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs173 : checkNodeS 67612438462 5201153692 62411284770 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x249248e38e48e28a2861 11 Ls173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js173_0 : (rs173.take 5).all (fs173 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js173_1 : (rs173.drop 5).all (fs173 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os173 : rs173.all (fs173 11) = true :=
  all_first rs173 (fs173 11) 5 js173_0 js173_1
lemma s169_a3583 : SubRefuteFrom 50164067200 (inpA 3583) 7 :=
  subRefuteFrom_mono (by decide +kernel) s169
lemma s168_a3583 : SubRefuteFrom 503441310 (inpA 3583) 7 :=
  subRefuteFrom_mono (by decide +kernel) s168
lemma s162_a3583 : SubRefuteFrom 65431146300 (inpA 3583) 8 :=
  subRefuteFrom_mono (by decide +kernel) s162
lemma s157_a3583 : SubRefuteFrom 64424759100 (inpA 3583) 8 :=
  subRefuteFrom_mono (by decide +kernel) s157
lemma s148_a3583 : SubRefuteFrom 32715696030 (inpA 3583) 9 :=
  subRefuteFrom_mono (by decide +kernel) s148
lemma s130_a3583 : SubRefuteFrom 50164067246 (inpA 3583) 9 :=
  subRefuteFrom_mono (by decide +kernel) s130
lemma s173 : SubRefuteFrom 67612438462 (inpA 3583) 11 := prove_submatAS cs173 (bc s130_a3583 (bc s148_a3583 (bc s150 (bc s157_a3583 (bc s162_a3583 (bc s165 (bc s149 (bc s166 (bc s168_a3583 (bc s169_a3583 (bc s170 (bc s171 (bc s172 ball_nil))))))))))))) os173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s178 : SubRefuteFrom 30072112896 (inpA 4063) 6 :=
  transportA [(34,35),(33,34),(23,32),(22,23),(21,34),(20,34),(9,22),(8,34),(7,10),(6,22),(5,34),(4,10),(3,22),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s179 : SubRefuteFrom 47256177408 (inpA 4063) 6 :=
  transportA [(33,35),(23,32),(21,35),(20,35),(10,11),(9,23),(8,35),(7,11),(6,23),(5,35),(4,11),(3,23),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8_a809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s152 : SubRefuteFrom 55834578228 INP_ALL 5 :=
  transportA [(33,34),(9,10),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s180 : SubRefuteFrom 55848206388 INP_ALL 5 :=
  transportA [(33,34),(22,23),(21,22),(20,23),(19,20),(18,22),(17,23),(16,20),(15,22),(14,23),(13,20),(12,22),(11,23),(10,20),(9,22),(8,20),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s181 : SubRefuteFrom 47256174636 INP_ALL 5 :=
  transportA [(23,32),(21,33),(20,35),(10,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
lemma s138_a1969 : SubRefuteFrom 32715571230 (inpA 1969) 5 :=
  subRefuteFrom_mono (by decide +kernel) s138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s161 : SubRefuteFrom 65431142460 INP_ALL 5 :=
  transportA [(31,35),(25,29),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
abbrev Ls182 : List (ℕ × ℕ) := [(65431146300,9),(30072112896,7),(47256177408,7),(55834578228,6),(55848206388,6),(47256174636,6),(65431142460,6)]
abbrev Is182 : List W := mkInpwA 65446874940 5179969052 Ls182 (inpA 4063)
abbrev fs182 (k : ℕ) (s : St) : Bool := !noptF 65446874940 5179969052 60266905888 0xffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs182 : List St := (Is182.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x20820820820 0x249249238e1 10)).map (fun l => ⟨0, Nat.sub 0x249249238e1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs182 : checkNodeS 65446874940 5179969052 60266905888 0xffffffffffffffffffffffff 0x20820820820 0x249249238e1 10 Ls182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js182_0 : (rs182.take 4).all (fs182 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js182_1 : (rs182.drop 4).all (fs182 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os182 : rs182.all (fs182 10) = true :=
  all_first rs182 (fs182 10) 4 js182_0 js182_1
lemma s161_a4063 : SubRefuteFrom 65431142460 (inpA 4063) 5 :=
  subRefuteFrom_mono (by decide +kernel) s161
lemma s181_a4063 : SubRefuteFrom 47256174636 (inpA 4063) 5 :=
  subRefuteFrom_mono (by decide +kernel) s181
lemma s180_a4063 : SubRefuteFrom 55848206388 (inpA 4063) 5 :=
  subRefuteFrom_mono (by decide +kernel) s180
lemma s152_a4063 : SubRefuteFrom 55834578228 (inpA 4063) 5 :=
  subRefuteFrom_mono (by decide +kernel) s152
lemma s162_a4063 : SubRefuteFrom 65431146300 (inpA 4063) 8 :=
  subRefuteFrom_mono (by decide +kernel) s162
lemma s182 : SubRefuteFrom 65446874940 (inpA 4063) 10 := prove_submatAS cs182 (bc s162_a4063 (bc s178 (bc s179 (bc s152_a4063 (bc s180_a4063 (bc s181_a4063 (bc s161_a4063 ball_nil))))))) os182
lemma s39_a2391 : SubRefuteFrom 654473703 (inpA 2391) 9 :=
  subRefuteFrom_mono (by decide +kernel) s39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s190 : SubRefuteFrom 64440241980 (inpA 4087) 9 :=
  transportA [(34,35),(31,34),(30,35),(29,33),(28,32),(27,34),(26,35),(25,32),(24,34),(23,33),(22,32),(21,35),(20,21),(19,33),(18,32),(17,35),(16,21),(15,33),(14,32),(13,21),(12,33),(10,23),(9,35),(7,23),(6,35),(5,8),(4,20),(3,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s39_a2391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s192 : SubRefuteFrom 647498150 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(30,33),(28,32),(27,31),(24,30),(22,28),(21,27),(18,24),(17,22),(16,21),(15,18),(14,17),(13,16),(12,15),(10,14),(9,13),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s194 : SubRefuteFrom 715655850 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(30,33),(28,32),(27,31),(24,30),(22,28),(21,26),(20,21),(18,24),(17,22),(16,20),(15,18),(14,17),(13,16),(12,15),(11,29),(10,14),(9,13),(8,27),(7,25),(6,12),(5,10),(4,8),(3,6),(2,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s191 : SubRefuteFrom 9963942 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(22,26),(21,25),(19,25),(18,24),(17,22),(16,21),(15,18),(14,17),(13,16),(12,15),(10,14),(9,13),(7,13),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s193 : SubRefuteFrom 715653162 INP_ALL 5 :=
  transportA [(34,35),(33,34),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(20,21),(19,20),(11,29),(10,11),(9,25),(8,27),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
abbrev Ls195 : List (ℕ × ℕ) := [(647498150,7),(715655850,7),(238551950,7),(11537196,6),(749731884,6),(234881934,6),(738200364,6),(9963942,6),(715653162,6),(238551936,5),(637536678,5),(704645802,5)]
abbrev Is195 : List W := mkInpwA 783813550 645925516 Ls195 INP_ALL
abbrev fs195 (k : ℕ) (s : St) : Bool := !noptF 783813550 645925516 137888034 0x7fffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs195 : List St := (Is195.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820820820 0x8e38e28a28a28a1861 8)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs195 : checkNodeS 783813550 645925516 137888034 0x7fffffffffffffff 0x820820820820820820 0x8e38e28a28a28a1861 8 Ls195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os195 : rs195.all (fs195 8) = true := by decide +kernel
lemma s195 : SubRefuteFrom 783813550 INP_ALL 8 := prove_submatAS cs195 (bc s192 (bc s194 (bc s29 (bc s44 (bc s45 (bc s17 (bc s2 (bc s191 (bc s193 (bc s28 (bc s37 (bc s125 ball_nil)))))))))))) os195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s196 : SubRefuteFrom 7866270 INP_ALL 5 :=
  transportA [(33,34),(32,34),(31,32),(30,34),(29,33),(28,31),(27,32),(25,31),(24,32),(23,31),(22,30),(21,29),(20,28),(19,27),(18,26),(17,25),(16,24),(15,23),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(3,4),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s197 : SubRefuteFrom 511180830 INP_ALL 5 :=
  transportA [(32,34),(30,34),(29,33),(26,28),(24,32),(23,31),(22,30),(21,29),(20,24),(19,23),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s198 : SubRefuteFrom 511182720 INP_ALL 5 :=
  transportA [(32,34),(31,32),(30,34),(29,33),(26,28),(25,26),(24,32),(23,31),(22,30),(21,29),(20,24),(19,23),(8,9),(7,9),(6,10),(5,8),(4,7),(3,9),(2,10),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
abbrev Ls199 : List (ℕ × ℕ) := [(238551950,7),(7866270,6),(511180830,6),(511182720,6)]
abbrev Is199 : List W := mkInpwA 511182750 373294748 Ls199 INP_ALL
abbrev fs199 (k : ℕ) (s : St) : Bool := !noptF 511182750 373294748 137888002 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs199 : List St := (Is199.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x861860 7)).map (fun l => ⟨0, Nat.sub 0x861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs199 : checkNodeS 511182750 373294748 137888002 0xfffffffffffffff 0x820820 0x861860 7 Ls199 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os199 : rs199.all (fs199 7) = true := by decide +kernel
lemma s199 : SubRefuteFrom 511182750 INP_ALL 7 := prove_submatAS cs199 (bc s29 (bc s196 (bc s197 (bc s198 ball_nil)))) os199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s200 : SubRefuteFrom 988282938 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,33),(30,33),(29,32),(28,32),(27,31),(26,29),(25,26),(24,30),(23,25),(22,26),(21,24),(18,20),(17,18),(16,17),(15,16),(14,15),(13,14),(12,13),(11,29),(10,12),(9,11),(8,9),(7,23),(6,10),(5,9),(4,8),(3,7),(2,6),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
abbrev Ls201 : List (ℕ × ℕ) := [(715655850,7),(988282938,7)]
abbrev Is201 : List W := mkInpwA 988286650 851447448 Ls201 INP_ALL
abbrev fs201 (k : ℕ) (s : St) : Bool := !noptF 988286650 851447448 136839202 0x7fffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs201 : List St := (Is201.sublists.filter (okRoot 0x7fffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs201 : checkNodeS 988286650 851447448 136839202 0x7fffffffffffff 0x820 0x820 7 Ls201 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os201 : rs201.all (fs201 7) = true := by decide +kernel
lemma s201 : SubRefuteFrom 988286650 INP_ALL 7 := prove_submatAS cs201 (bc s194 (bc s200 ball_nil)) os201
lemma s201_a3739 : SubRefuteFrom 988286650 (inpA 3739) 7 :=
  subRefuteFrom_mono (by decide +kernel) s201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s203 : SubRefuteFrom 920128950 INP_ALL 7 :=
  transportA [(26,27),(20,21),(11,29),(10,28),(9,26),(8,9),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201_a3739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s204 : SubRefuteFrom 15732540 INP_ALL 6 :=
  transportA [(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(19,20),(18,20),(17,20),(14,20),(13,21),(12,14),(10,13),(9,12),(7,23),(6,7),(5,8),(4,6),(3,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s206 : SubRefuteFrom 1022361660 INP_ALL 6 :=
  transportA [(28,29),(26,29),(25,26),(24,27),(23,29),(22,26),(21,27),(20,29),(19,21),(18,20),(17,26),(16,27),(15,29),(14,21),(13,20),(12,27),(11,29),(10,27),(9,27),(8,27),(7,23),(6,7),(5,27),(4,6),(3,21),(2,3),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s207 : SubRefuteFrom 783813504 INP_ALL 5 :=
  transportA [(31,32),(30,34),(29,33),(28,29),(26,29),(25,26),(24,32),(23,31),(22,30),(21,28),(20,24),(19,22),(10,11),(8,9),(7,9),(6,11),(5,8),(4,7),(3,9),(2,11),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
lemma s145_a1941 : SubRefuteFrom 503439390 (inpA 1941) 4 :=
  subRefuteFrom_mono (by decide +kernel) s145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s208 : SubRefuteFrom 1022365440 INP_ALL 4 :=
  transportA [(28,29),(26,28),(25,26),(21,23),(20,23),(19,21),(18,22),(17,20),(16,23),(15,21),(14,22),(13,20),(9,11),(8,11),(7,9),(6,10),(5,8),(4,11),(3,9),(2,10),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145_a1941
abbrev Ls209 : List (ℕ × ℕ) := [(511182720,6),(783813504,6),(1022365440,5)]
abbrev Is209 : List W := mkInpwA 1056444288 918556288 Ls209 INP_ALL
abbrev fs209 (k : ℕ) (s : St) : Bool := !noptF 1056444288 918556288 137888000 0x3ffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs209 : List St := (Is209.sublists.filter (okRoot 0x3ffffffffffff 0x20820 0x21820 6)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs209 : checkNodeS 1056444288 918556288 137888000 0x3ffffffffffff 0x20820 0x21820 6 Ls209 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os209 : rs209.all (fs209 6) = true := by decide +kernel
lemma s209 : SubRefuteFrom 1056444288 INP_ALL 6 := prove_submatAS cs209 (bc s198 (bc s207 (bc s208 ball_nil))) os209
abbrev Ls210 : List (ℕ × ℕ) := [(783813550,9),(511182750,8),(988286650,8),(920128950,8),(15732540,7),(1022361660,7),(1056444288,7)]
abbrev Is210 : List W := mkInpwA 1056444350 918556316 Ls210 INP_ALL
abbrev fs210 (k : ℕ) (s : St) : Bool := !noptF 1056444350 918556316 137888034 0x7ffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs210 : List St := (Is210.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20820820820 0x228a2861860 9)).map (fun l => ⟨0, Nat.sub 0x228a2861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs210 : checkNodeS 1056444350 918556316 137888034 0x7ffffffffffffffffffffff 0x20820820820 0x228a2861860 9 Ls210 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os210 : rs210.all (fs210 9) = true := by decide +kernel
lemma s210 : SubRefuteFrom 1056444350 INP_ALL 9 := prove_submatAS cs210 (bc s195 (bc s199 (bc s201 (bc s203 (bc s204 (bc s206 (bc s209 ball_nil))))))) os210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s211 : SubRefuteFrom 15267266574 (inpA 4079) 5 :=
  transportA [(30,33),(29,32),(28,31),(25,32),(24,33),(23,31),(22,27),(21,33),(20,27),(19,33),(5,31),(4,5),(3,4),(2,25),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41_a2201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s212 : SubRefuteFrom 47982837804 (inpA 4079) 5 :=
  transportA [(34,35),(32,35),(31,32),(30,33),(28,35),(25,32),(24,33),(23,35),(22,27),(21,33),(20,27),(19,33),(3,35),(2,29),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41_a2201
abbrev Ls213 : List (ℕ × ℕ) := []
abbrev Is213 : List W := mkInpwA 41449684992 4940890112 Ls213 (inpA 4079)
abbrev fs213 (k : ℕ) (s : St) : Bool := !noptF 41449684992 4940890112 36508794880 0xfffff 0 k s.ls s.pz s.ws
abbrev rs213 : List St := (Is213.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs213 : checkNodeS 41449684992 4940890112 36508794880 0xfffff 0 0 4 Ls213 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os213 : rs213.all (fs213 4) = true := by decide +kernel
lemma s213 : SubRefuteFrom 41449684992 (inpA 4079) 4 := prove_submatAS cs213 ball_nil os213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s214 : SubRefuteFrom 47994372096 INP_ALL 4 :=
  transportA [(34,35),(33,35),(31,33),(30,35),(29,35),(28,32),(27,32),(26,32),(25,33),(24,29),(23,35),(22,23),(21,27),(20,33),(19,21),(18,26),(17,32),(16,20),(15,29),(14,35),(13,23),(12,26),(11,32),(10,20),(9,29),(8,35),(7,23),(6,26),(5,32),(4,20),(3,26),(2,32),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
abbrev Ls215 : List (ℕ × ℕ) := [(15267266574,6),(47982837804,6),(749731884,6),(715653162,6),(41449684992,5),(47994372096,5)]
abbrev Is215 : List W := mkInpwA 50175934510 4940890124 Ls215 (inpA 4079)
abbrev fs215 (k : ℕ) (s : St) : Bool := !noptF 50175934510 4940890124 45235044386 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs215 : List St := (Is215.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x8e38a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8e38a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs215 : checkNodeS 50175934510 4940890124 45235044386 0x7fffffffffffffff 0x820820820 0x8e38a28a2 8 Ls215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os215 : rs215.all (fs215 8) = true := by decide +kernel
lemma s214_a4079 : SubRefuteFrom 47994372096 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s214
lemma s193_a4079 : SubRefuteFrom 715653162 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s193
lemma s45_a4079 : SubRefuteFrom 749731884 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s45
lemma s215 : SubRefuteFrom 50175934510 (inpA 4079) 8 := prove_submatAS cs215 (bc s211 (bc s212 (bc s45_a4079 (bc s193_a4079 (bc s213 (bc s214_a4079 ball_nil)))))) os215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s217 : SubRefuteFrom 23997187456 INP_ALL 6 :=
  transportA [(34,35),(28,29),(22,23),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s218 : SubRefuteFrom 477103872 (inpA 4079) 5 :=
  transportA [(28,29),(26,28),(25,27),(23,27),(22,23),(20,27),(19,21),(10,26),(9,20),(7,26),(6,20),(5,8),(4,26),(3,20),(2,26),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41_a2201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s219 : SubRefuteFrom 238551936 (inpA 4079) 5 :=
  transportA [(34,35),(33,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(23,26),(22,23),(21,25),(20,25),(19,22),(17,25),(16,17),(15,19),(14,16),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a812
lemma s213_a2472 : SubRefuteFrom 41449684992 (inpA 2472) 4 :=
  subRefuteFrom_mono (by decide +kernel) s213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s220 : SubRefuteFrom 23997186048 (inpA 4079) 4 :=
  transportA [(34,35),(28,29),(22,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s221 : SubRefuteFrom 30541873152 INP_ALL 4 :=
  transportA [(33,34),(32,34),(31,33),(30,32),(29,34),(28,32),(27,32),(26,32),(25,33),(24,28),(23,34),(21,27),(20,33),(19,21),(18,26),(17,32),(16,20),(15,28),(14,34),(13,22),(12,26),(11,32),(10,20),(9,28),(8,34),(7,22),(6,26),(5,32),(4,20),(3,26),(2,32),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s132 : SubRefuteFrom 23991420288 INP_ALL 4 :=
  transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,34),(27,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(16,32),(15,31),(14,34),(13,32),(12,31),(11,34),(10,34),(9,32),(6,31),(5,34),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls222 : List (ℕ × ℕ) := [(23997187456,7),(477103872,6),(238551936,6),(15267267456,6),(30534534912,6),(23997186048,5),(30541873152,5),(23991420288,5)]
abbrev Is222 : List W := mkInpwA 32723437440 4668262016 Ls222 (inpA 4079)
abbrev fs222 (k : ℕ) (s : St) : Bool := !noptF 32723437440 4668262016 28055175424 0xffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs222 : List St := (Is222.sublists.filter (okRoot 0xffffffffffffffff 0x820820820820 0x8e38e28a28a1 8)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs222 : checkNodeS 32723437440 4668262016 28055175424 0xffffffffffffffff 0x820820820820 0x8e38e28a28a1 8 Ls222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os222 : rs222.all (fs222 8) = true := by decide +kernel
lemma s132_a4079 : SubRefuteFrom 23991420288 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s132
lemma s221_a4079 : SubRefuteFrom 30541873152 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s221
lemma s134_a4079 : SubRefuteFrom 30534534912 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s134
lemma s22_a4079 : SubRefuteFrom 15267267456 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s22
lemma s217_a4079 : SubRefuteFrom 23997187456 (inpA 4079) 6 :=
  subRefuteFrom_mono (by decide +kernel) s217
lemma s222 : SubRefuteFrom 32723437440 (inpA 4079) 8 := prove_submatAS cs222 (bc s217_a4079 (bc s218 (bc s219 (bc s22_a4079 (bc s134_a4079 (bc s220 (bc s221_a4079 (bc s132_a4079 ball_nil)))))))) os222
lemma s222_a1962 : SubRefuteFrom 32723437440 (inpA 1962) 8 :=
  subRefuteFrom_mono (by decide +kernel) s222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s225 : SubRefuteFrom 50175937408 (inpA 4079) 8 :=
  transportA [(34,35),(28,29),(22,23),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s222_a1962
abbrev Ls226 : List (ℕ × ℕ) := [(23997186048,5)]
abbrev Is226 : List W := mkInpwA 23997186070 4668260372 Ls226 (inpA 4079)
abbrev fs226 (k : ℕ) (s : St) : Bool := !noptF 23997186070 4668260372 19328925698 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs226 : List St := (Is226.sublists.filter (okRoot 0x7ffffffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs226 : checkNodeS 23997186070 4668260372 19328925698 0x7ffffffff 0x20 0x21 6 Ls226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os226 : rs226.all (fs226 6) = true := by decide +kernel
lemma s226 : SubRefuteFrom 23997186070 (inpA 4079) 6 := prove_submatAS cs226 (bc s220 ball_nil) os226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s227 : SubRefuteFrom 443023386 (inpA 4079) 5 :=
  transportA [(28,29),(27,28),(26,28),(23,25),(22,23),(21,27),(20,27),(19,21),(5,19),(4,5),(3,25),(2,25),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41_a2201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s228 : SubRefuteFrom 238551054 (inpA 4079) 5 :=
  transportA [(34,35),(33,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(23,25),(22,23),(21,22),(20,26),(19,22),(17,26),(16,17),(15,20),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s229 : SubRefuteFrom 28353495066 (inpA 4079) 5 :=
  transportA [(34,35),(32,34),(31,32),(27,31),(26,28),(25,28),(24,31),(23,25),(22,28),(21,31),(20,28),(17,28),(16,17),(15,34),(14,16),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9_a812
abbrev Ls230 : List (ℕ × ℕ) := [(23997186070,7),(443023386,6),(15267266574,6),(238551054,6),(28353495066,6),(23997186048,5),(30541873152,5)]
abbrev Is230 : List W := mkInpwA 32723435550 4668260380 Ls230 (inpA 4079)
abbrev fs230 (k : ℕ) (s : St) : Bool := !noptF 32723435550 4668260380 28055175170 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs230 : List St := (Is230.sublists.filter (okRoot 0xffffffffffffffff 0x20820820820 0x238e28a28a1 8)).map (fun l => ⟨0, Nat.sub 0x238e28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs230 : checkNodeS 32723435550 4668260380 28055175170 0xffffffffffffffff 0x20820820820 0x238e28a28a1 8 Ls230 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os230 : rs230.all (fs230 8) = true := by decide +kernel
lemma s230 : SubRefuteFrom 32723435550 (inpA 4079) 8 := prove_submatAS cs230 (bc s226 (bc s227 (bc s211 (bc s228 (bc s229 (bc s220 (bc s221_a4079 ball_nil))))))) os230
lemma s226_a1449 : SubRefuteFrom 23997186070 (inpA 1449) 6 :=
  subRefuteFrom_mono (by decide +kernel) s226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s308 : SubRefuteFrom 391905303 (inpA 3071) 6 :=
  transportA [(33,34),(31,32),(30,33),(29,32),(27,31),(26,28),(25,27),(24,30),(23,29),(22,27),(21,27),(20,24),(19,23),(18,23),(17,21),(16,17),(15,16),(14,15),(13,14),(12,13),(11,12),(10,11),(9,10),(8,9),(7,8),(6,7),(5,6),(4,26),(3,5),(2,26),(1,20),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226_a1449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s276 : SubRefuteFrom 385877463 INP_ALL 6 :=
  transportA [(28,29),(24,26),(23,26),(22,26),(21,26),(20,26),(19,26),(18,26),(17,26),(14,24),(13,25),(12,14),(11,25),(10,13),(9,12),(8,11),(6,11),(5,24),(4,9),(3,5),(2,3),(1,6),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s233 : SubRefuteFrom 647495718 (inpA 4079) 4 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(30,33),(28,32),(27,31),(26,29),(24,30),(23,27),(22,28),(21,27),(20,22),(19,24),(18,24),(17,22),(16,21),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
abbrev Ls234 : List (ℕ × ℕ) := [(647495718,5)]
abbrev Is234 : List W := mkInpwA 920125494 918552596 Ls234 (inpA 4079)
abbrev fs234 (k : ℕ) (s : St) : Bool := !noptF 920125494 918552596 1572898 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs234 : List St := (Is234.sublists.filter (okRoot 0xffffffff 0x20 0x20 5)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs234 : checkNodeS 920125494 918552596 1572898 0xffffffff 0x20 0x20 5 Ls234 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os234 : rs234.all (fs234 5) = true := by decide +kernel
lemma s234 : SubRefuteFrom 920125494 (inpA 4079) 5 := prove_submatAS cs234 (bc s233 ball_nil) os234
lemma s234_a3465 : SubRefuteFrom 920125494 (inpA 3465) 5 :=
  subRefuteFrom_mono (by decide +kernel) s234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s321 : SubRefuteFrom 374867350 (inpA 3071) 5 :=
  transportA [(27,29),(26,27),(25,26),(24,27),(23,24),(22,26),(21,24),(20,21),(19,20),(18,23),(17,21),(16,18),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,11),(8,9),(7,19),(6,19),(5,19),(4,25),(2,7),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s234_a3465
abbrev Ls235 : List (ℕ × ℕ) := []
abbrev Is235 : List W := mkInpwA 54525952050 838860816 Ls235 (inpA 4079)
abbrev fs235 (k : ℕ) (s : St) : Bool := !noptF 54525952050 838860816 53687091234 0xfffff 0 k s.ls s.pz s.ws
abbrev rs235 : List St := (Is235.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs235 : checkNodeS 54525952050 838860816 53687091234 0xfffff 0 0 3 Ls235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os235 : rs235.all (fs235 3) = true := by decide +kernel
lemma s235 : SubRefuteFrom 54525952050 (inpA 4079) 3 := prove_submatAS cs235 ball_nil os235
abbrev Ls236 : List (ℕ × ℕ) := [(54525952050,4)]
abbrev Is236 : List W := mkInpwA 54539059250 851443728 Ls236 (inpA 4079)
abbrev fs236 (k : ℕ) (s : St) : Bool := !noptF 54539059250 851443728 53687615522 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs236 : List St := (Is236.sublists.filter (okRoot 0xfffffffff 0x20 0x21 5)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs236 : checkNodeS 54539059250 851443728 53687615522 0xfffffffff 0x20 0x21 5 Ls236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os236 : rs236.all (fs236 5) = true := by decide +kernel
lemma s236 : SubRefuteFrom 54539059250 (inpA 4079) 5 := prove_submatAS cs236 (bc s235 ball_nil) os236
lemma s236_a3241 : SubRefuteFrom 54539059250 (inpA 3241) 5 :=
  subRefuteFrom_mono (by decide +kernel) s236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s318 : SubRefuteFrom 391906752 (inpA 3071) 5 :=
  transportA [(34,35),(33,35),(32,34),(30,33),(27,32),(26,31),(24,30),(23,26),(22,25),(21,29),(20,27),(18,23),(17,21),(16,17),(15,16),(14,15),(13,14),(12,13),(11,12),(10,11),(7,26),(6,20),(5,8),(4,26),(3,20),(2,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s236_a3241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s310 : SubRefuteFrom 4981971 (inpA 3071) 4 :=
  transportA [(34,35),(33,34),(30,33),(29,30),(28,32),(27,31),(26,29),(25,29),(24,30),(23,26),(22,29),(21,28),(19,27),(18,27),(17,26),(16,25),(15,24),(14,23),(13,21),(12,20),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,8),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s314 : SubRefuteFrom 5768598 (inpA 3071) 4 :=
  transportA [(34,35),(33,34),(32,33),(30,33),(28,32),(27,31),(26,30),(25,29),(24,30),(23,28),(22,29),(21,28),(20,27),(18,27),(17,26),(16,25),(15,24),(14,23),(13,21),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s307 : SubRefuteFrom 323747859 (inpA 3071) 4 :=
  transportA [(34,35),(33,34),(31,32),(30,33),(29,31),(28,32),(27,31),(26,28),(25,29),(24,30),(22,29),(21,27),(20,24),(19,26),(18,26),(17,23),(16,21),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s261 : SubRefuteFrom 318768339 INP_ALL 4 :=
  transportA [(28,29),(24,26),(11,25),(10,11),(6,8),(5,24),(4,5),(1,6),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
lemma s235_a3233 : SubRefuteFrom 54525952050 (inpA 3233) 3 :=
  subRefuteFrom_mono (by decide +kernel) s235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s296 : SubRefuteFrom 357827904 (inpA 3071) 3 :=
  transportA [(34,35),(33,35),(32,34),(31,32),(30,33),(29,32),(27,32),(26,31),(25,26),(24,30),(23,29),(22,27),(21,25),(20,23),(19,21),(18,19),(10,26),(9,26),(8,20),(7,26),(6,8),(5,20),(4,26),(3,8),(2,8),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s235_a3233
abbrev Ls322 : List (ℕ × ℕ) := [(391905303,7),(385877463,7),(374867350,6),(391906752,6),(4981971,5),(5768598,5),(323747859,5),(318768339,5),(357827904,4)]
abbrev Is322 : List W := mkInpwA 391906775 373294229 Ls322 (inpA 3071)
abbrev fs322 (k : ℕ) (s : St) : Bool := !noptF 391906775 373294229 18612546 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs322 : List St := (Is322.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820820 0x248e38e38a2861 8)).map (fun l => ⟨0, Nat.sub 0x248e38e38a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs322 : checkNodeS 391906775 373294229 18612546 0x7fffffffffffffff 0x20820820820820 0x248e38e38a2861 8 Ls322 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os322 : rs322.all (fs322 8) = true := by decide +kernel
lemma s261_a3071 : SubRefuteFrom 318768339 (inpA 3071) 4 :=
  subRefuteFrom_mono (by decide +kernel) s261
lemma s276_a3071 : SubRefuteFrom 385877463 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s276
lemma s322 : SubRefuteFrom 391906775 (inpA 3071) 8 := prove_submatAS cs322 (bc s308 (bc s276_a3071 (bc s321 (bc s318 (bc s310 (bc s314 (bc s307 (bc s261_a3071 (bc s296 ball_nil))))))))) os322
lemma s322_a475 : SubRefuteFrom 391906775 (inpA 475) 8 :=
  subRefuteFrom_mono (by decide +kernel) s322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s237 : SubRefuteFrom 58902183990 (inpA 4079) 8 :=
  transportA [(34,35),(33,34),(32,34),(31,35),(30,31),(29,35),(27,32),(24,34),(22,25),(21,29),(18,31),(17,35),(16,32),(15,23),(14,29),(13,35),(12,32),(11,23),(10,29),(9,35),(8,32),(7,23),(6,35),(5,32),(4,26),(3,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s322_a475
abbrev Ls238 : List (ℕ × ℕ) := [(28353495066,6)]
abbrev Is238 : List W := mkInpwA 28360312474 306185880 Ls238 (inpA 4079)
abbrev fs238 (k : ℕ) (s : St) : Bool := !noptF 28360312474 306185880 28054126594 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs238 : List St := (Is238.sublists.filter (okRoot 0xffffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs238 : checkNodeS 28360312474 306185880 28054126594 0xffffffffffffff 0x20 0x21 7 Ls238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os238 : rs238.all (fs238 7) = true := by decide +kernel
lemma s238 : SubRefuteFrom 28360312474 (inpA 4079) 7 := prove_submatAS cs238 (bc s229 ball_nil) os238
abbrev Ls239 : List (ℕ × ℕ) := [(715653162,6)]
abbrev Is239 : List W := mkInpwA 45812812458 578816648 Ls239 (inpA 4079)
abbrev fs239 (k : ℕ) (s : St) : Bool := !noptF 45812812458 578816648 45233995810 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs239 : List St := (Is239.sublists.filter (okRoot 0xffffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs239 : checkNodeS 45812812458 578816648 45233995810 0xffffffffffffff 0x20 0x21 7 Ls239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os239 : rs239.all (fs239 7) = true := by decide +kernel
lemma s239 : SubRefuteFrom 45812812458 (inpA 4079) 7 := prove_submatAS cs239 (bc s193_a4079 ball_nil) os239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s224 : SubRefuteFrom 41439725952 INP_ALL 4 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(30,31),(28,35),(27,32),(24,31),(23,35),(22,32),(21,31),(20,35),(19,32),(18,31),(17,35),(16,32),(15,31),(14,35),(13,32),(12,31),(10,35),(9,32),(6,31),(5,35),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls240 : List (ℕ × ℕ) := [(15267267456,6),(47982840576,6),(41439725952,5)]
abbrev Is240 : List W := mkInpwA 50163878784 4932504192 Ls240 (inpA 4079)
abbrev fs240 (k : ℕ) (s : St) : Bool := !noptF 50163878784 4932504192 45231374592 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs240 : List St := (Is240.sublists.filter (okRoot 0x7ffffffff 0x20820 0x21820 6)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs240 : checkNodeS 50163878784 4932504192 45231374592 0x7ffffffff 0x20820 0x21820 6 Ls240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os240 : rs240.all (fs240 6) = true := by decide +kernel
lemma s224_a4079 : SubRefuteFrom 41439725952 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s224
lemma s91_a4079 : SubRefuteFrom 47982840576 (inpA 4079) 5 :=
  subRefuteFrom_mono (by decide +kernel) s91
lemma s240 : SubRefuteFrom 50163878784 (inpA 4079) 6 := prove_submatAS cs240 (bc s22_a4079 (bc s91_a4079 (bc s224_a4079 ball_nil))) os240
abbrev Ls241 : List (ℕ × ℕ) := [(50163878784,7)]
abbrev Is241 : List W := mkInpwA 50163878830 4932504204 Ls241 (inpA 4079)
abbrev fs241 (k : ℕ) (s : St) : Bool := !noptF 50163878830 4932504204 45231374626 0x7fffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs241 : List St := (Is241.sublists.filter (okRoot 0x7fffffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs241 : checkNodeS 50163878830 4932504204 45231374626 0x7fffffffffffffff 0x20 0x20 7 Ls241 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os241 : rs241.all (fs241 7) = true := by decide +kernel
lemma s241 : SubRefuteFrom 50163878830 (inpA 4079) 7 := prove_submatAS cs241 (bc s240 ball_nil) os241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s232 : SubRefuteFrom 56720621620 INP_ALL 6 :=
  transportA [(33,35),(32,34),(31,32),(30,35),(29,32),(28,32),(27,34),(25,29),(24,35),(23,35),(21,32),(20,32),(19,34),(18,23),(17,35),(16,22),(15,20),(14,32),(13,34),(12,23),(11,22),(10,20),(9,23),(8,20),(7,23),(5,34),(4,35),(3,35),(2,32),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
abbrev Ls242 : List (ℕ × ℕ) := [(56720621620,7),(749731884,6),(47256174636,6)]
abbrev Is242 : List W := mkInpwA 65446871100 5179965468 Ls242 INP_ALL
abbrev fs242 (k : ℕ) (s : St) : Bool := !noptF 65446871100 5179965468 60266905632 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs242 : List St := (Is242.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs242 : checkNodeS 65446871100 5179965468 60266905632 0x7fffffffffffffff 0x20820 0x21860 7 Ls242 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os242 : rs242.all (fs242 7) = true := by decide +kernel
lemma s242 : SubRefuteFrom 65446871100 INP_ALL 7 := prove_submatAS cs242 (bc s232 (bc s45 (bc s181 ball_nil))) os242
abbrev Ls243 : List (ℕ × ℕ) := [(1056444350,10),(50175934510,9),(32723437440,9),(50175937408,9),(32723435550,9),(58902183990,9),(32715573150,9),(65431146300,9),(28360312474,8),(45812812458,8),(50163878830,8),(65446871100,8)]
abbrev Is243 : List W := mkInpwA 67628437438 5213523612 Ls243 (inpA 4079)
abbrev fs243 (k : ℕ) (s : St) : Bool := !noptF 67628437438 5213523612 62414913826 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs243 : List St := (Is243.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38a28a28a28a1 11)).map (fun l => ⟨0, Nat.sub 0x8e38e38a28a28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs243 : checkNodeS 67628437438 5213523612 62414913826 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38a28a28a28a1 11 Ls243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js243_0 : (rs243.take 4).all (fs243 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js243_1 : (rs243.drop 4).all (fs243 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os243 : rs243.all (fs243 11) = true :=
  all_first rs243 (fs243 11) 4 js243_0 js243_1
lemma s242_a4079 : SubRefuteFrom 65446871100 (inpA 4079) 7 :=
  subRefuteFrom_mono (by decide +kernel) s242
lemma s162_a4079 : SubRefuteFrom 65431146300 (inpA 4079) 8 :=
  subRefuteFrom_mono (by decide +kernel) s162
lemma s139_a4079 : SubRefuteFrom 32715573150 (inpA 4079) 8 :=
  subRefuteFrom_mono (by decide +kernel) s139
lemma s210_a4079 : SubRefuteFrom 1056444350 (inpA 4079) 9 :=
  subRefuteFrom_mono (by decide +kernel) s210
lemma s243 : SubRefuteFrom 67628437438 (inpA 4079) 11 := prove_submatAS cs243 (bc s210_a4079 (bc s215 (bc s222 (bc s225 (bc s230 (bc s237 (bc s139_a4079 (bc s162_a4079 (bc s238 (bc s239 (bc s241 (bc s242_a4079 ball_nil)))))))))))) os243
abbrev Ls244 : List (ℕ × ℕ) := [(238551936,6)]
abbrev Is244 : List W := mkInpwA 255591360 100663936 Ls244 (inpA 4079)
abbrev fs244 (k : ℕ) (s : St) : Bool := !noptF 255591360 100663936 154927424 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs244 : List St := (Is244.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs244 : checkNodeS 255591360 100663936 154927424 0xffffffff 0x20 0x20 6 Ls244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os244 : rs244.all (fs244 6) = true := by decide +kernel
lemma s244 : SubRefuteFrom 255591360 (inpA 4079) 6 := prove_submatAS cs244 (bc s219 ball_nil) os244
abbrev Ls245 : List (ℕ × ℕ) := []
abbrev Is245 : List W := mkInpwA 46903590912 578813952 Ls245 (inpA 4079)
abbrev fs245 (k : ℕ) (s : St) : Bool := !noptF 46903590912 578813952 46324776960 0x7ffffff 0 k s.ls s.pz s.ws
abbrev rs245 : List St := (Is245.sublists.filter (okRoot 0x7ffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs245 : checkNodeS 46903590912 578813952 46324776960 0x7ffffff 0 0 4 Ls245 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os245 : rs245.all (fs245 4) = true := by decide +kernel
lemma s245 : SubRefuteFrom 46903590912 (inpA 4079) 4 := prove_submatAS cs245 ball_nil os245
abbrev Ls246 : List (ℕ × ℕ) := []
abbrev Is246 : List W := mkInpwA 46892321472 570428032 Ls246 (inpA 4079)
abbrev fs246 (k : ℕ) (s : St) : Bool := !noptF 46892321472 570428032 46321893440 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs246 : List St := (Is246.sublists.filter (okRoot 0x7ffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs246 : checkNodeS 46892321472 570428032 46321893440 0x7ffffffff 0 0 4 Ls246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os246 : rs246.all (fs246 4) = true := by decide +kernel
lemma s246 : SubRefuteFrom 46892321472 (inpA 4079) 4 := prove_submatAS cs246 ball_nil os246
abbrev Ls247 : List (ℕ × ℕ) := [(46903590912,5),(46892321472,5)]
abbrev Is247 : List W := mkInpwA 46903593664 578816640 Ls247 (inpA 4079)
abbrev fs247 (k : ℕ) (s : St) : Bool := !noptF 46903593664 578816640 46324777024 0xfffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs247 : List St := (Is247.sublists.filter (okRoot 0xfffffffffffffff 0x820 0x861 6)).map (fun l => ⟨0, Nat.sub 0x861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs247 : checkNodeS 46903593664 578816640 46324777024 0xfffffffffffffff 0x820 0x861 6 Ls247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os247 : rs247.all (fs247 6) = true := by decide +kernel
lemma s247 : SubRefuteFrom 46903593664 (inpA 4079) 6 := prove_submatAS cs247 (bc s245 (bc s246 ball_nil)) os247
abbrev Ls248 : List (ℕ × ℕ) := [(50175937408,9),(42540468672,8),(255591360,7),(49073359680,7),(46903593664,7),(40358903808,5)]
abbrev Is248 : List W := mkInpwA 51266718656 4940892800 Ls248 (inpA 4079)
abbrev fs248 (k : ℕ) (s : St) : Bool := !noptF 51266718656 4940892800 46325825856 0xffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs248 : List St := (Is248.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820 0x9228a2860 9)).map (fun l => ⟨0, Nat.sub 0x9228a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs248 : checkNodeS 51266718656 4940892800 46325825856 0xffffffffffffffffffffffff 0x820820820 0x9228a2860 9 Ls248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os248 : rs248.all (fs248 9) = true := by decide +kernel
lemma s83_a4079 : SubRefuteFrom 40358903808 (inpA 4079) 4 :=
  subRefuteFrom_mono (by decide +kernel) s83
lemma s93_a4079 : SubRefuteFrom 49073359680 (inpA 4079) 6 :=
  subRefuteFrom_mono (by decide +kernel) s93
lemma s102_a4079 : SubRefuteFrom 42540468672 (inpA 4079) 7 :=
  subRefuteFrom_mono (by decide +kernel) s102
lemma s248 : SubRefuteFrom 51266718656 (inpA 4079) 9 := prove_submatAS cs248 (bc s225 (bc s102_a4079 (bc s244 (bc s93_a4079 (bc s247 (bc s83_a4079 ball_nil)))))) os248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s251 : SubRefuteFrom 31625054016 INP_ALL 6 :=
  transportA [(32,34),(31,32),(30,32),(29,33),(28,34),(26,34),(25,28),(24,33),(23,30),(22,32),(21,24),(20,26),(19,34),(18,30),(17,32),(16,26),(15,32),(14,26),(13,32),(12,26),(11,32),(10,26),(9,28),(8,26),(7,10),(6,34),(5,32),(4,8),(3,26),(2,32),(1,8),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s252 : SubRefuteFrom 22900901205 INP_ALL 5 :=
  transportA [(32,34),(31,32),(30,33),(29,31),(27,34),(24,29),(23,27),(22,25),(21,23),(20,22),(19,21),(18,20),(17,19),(16,18),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,11),(8,9),(6,32),(5,32),(4,26),(3,32),(1,8),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
abbrev Ls253 : List (ℕ × ℕ) := [(30534534940,7),(31625054016,7),(22900901205,6)]
abbrev Is253 : List W := mkInpwA 31625054045 4630513181 Ls253 INP_ALL
abbrev fs253 (k : ℕ) (s : St) : Bool := !noptF 31625054045 4630513181 26994540864 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs253 : List St := (Is253.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21820 7)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs253 : checkNodeS 31625054045 4630513181 26994540864 0x7fffffffffffffff 0x20820 0x21820 7 Ls253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os253 : rs253.all (fs253 7) = true := by decide +kernel
lemma s253 : SubRefuteFrom 31625054045 INP_ALL 7 := prove_submatAS cs253 (bc s136 (bc s251 (bc s252 ball_nil))) os253
abbrev Ls254 : List (ℕ × ℕ) := [(65431146300,9),(31625054045,8),(49073359680,7),(44711283305,7),(620759397,6),(39728449893,6)]
abbrev Is254 : List W := mkInpwA 66521665405 5167386141 Ls254 INP_ALL
abbrev fs254 (k : ℕ) (s : St) : Bool := !noptF 66521665405 5167386141 61354279264 0x7ffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs254 : List St := (Is254.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820 0x8e38a2860 9)).map (fun l => ⟨0, Nat.sub 0x8e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs254 : checkNodeS 66521665405 5167386141 61354279264 0x7ffffffffffffffffffffffff 0x820820820 0x8e38a2860 9 Ls254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os254 : rs254.all (fs254 9) = true := by decide +kernel
lemma s254 : SubRefuteFrom 66521665405 INP_ALL 9 := prove_submatAS cs254 (bc s162 (bc s253 (bc s93 (bc s77 (bc s57 (bc s80 ball_nil)))))) os254
lemma s96_a2515 : SubRefuteFrom 654313959 (inpA 2515) 6 :=
  subRefuteFrom_mono (by decide +kernel) s96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s255 : SubRefuteFrom 721423083 INP_ALL 6 :=
  transportA [(26,27),(11,29),(9,27),(8,27),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96_a2515
lemma s98_a2531 : SubRefuteFrom 41875933671 (inpA 2531) 6 :=
  subRefuteFrom_mono (by decide +kernel) s98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s258 : SubRefuteFrom 732692523 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,32),(30,33),(29,33),(28,32),(27,31),(26,30),(25,28),(24,26),(23,27),(22,27),(21,24),(20,27),(19,29),(18,25),(17,24),(16,27),(15,29),(14,25),(13,24),(12,27),(11,29),(10,25),(9,24),(8,27),(7,25),(6,24),(5,27),(3,29),(2,29),(1,24),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98_a2531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s259 : SubRefuteFrom 9177315 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(22,26),(21,25),(20,24),(19,25),(18,24),(17,22),(16,21),(15,20),(14,17),(13,16),(12,15),(10,14),(9,13),(8,12),(7,13),(6,12),(5,10),(4,9),(3,8),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s256 : SubRefuteFrom 596377635 INP_ALL 5 :=
  transportA [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,27),(24,26),(19,21),(18,20),(11,29),(10,11),(9,25),(8,24),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
lemma s97_a2467 : SubRefuteFrom 40802191782 (inpA 2467) 3 :=
  subRefuteFrom_mono (by decide +kernel) s97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s257 : SubRefuteFrom 698613801 INP_ALL 3 :=
  transportA [(34,35),(33,34),(30,33),(29,32),(28,31),(27,30),(26,28),(25,26),(24,25),(22,23),(20,23),(19,21),(17,23),(16,21),(15,18),(14,23),(13,21),(12,18),(11,23),(10,21),(9,18),(8,21),(7,18),(5,21),(3,23),(2,23),(1,18),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s97_a2467
abbrev Ls260 : List (ℕ × ℕ) := [(715655850,7),(721423083,7),(732692523,7),(187433675,7),(10750569,6),(687868521,6),(9177315,6),(596377635,6),(715653162,6),(704645802,5),(587204835,4),(698613801,4),(187433664,4)]
abbrev Is260 : List W := mkInpwA 732695275 578816649 Ls260 INP_ALL
abbrev fs260 (k : ℕ) (s : St) : Bool := !noptF 732695275 578816649 153878626 0xffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs260 : List St := (Is260.sublists.filter (okRoot 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8)).map (fun l => ⟨0, Nat.sub 0x249248e28a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs260 : checkNodeS 732695275 578816649 153878626 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8 Ls260 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os260 : rs260.all (fs260 8) = true := by decide +kernel
lemma s260 : SubRefuteFrom 732695275 INP_ALL 8 := prove_submatAS cs260 (bc s194 (bc s255 (bc s258 (bc s64 (bc s68 (bc s58 (bc s259 (bc s256 (bc s193 (bc s125 (bc s38 (bc s257 (bc s63 ball_nil))))))))))))) os260
lemma s253_a1907 : SubRefuteFrom 31625054045 (inpA 1907) 7 :=
  subRefuteFrom_mono (by decide +kernel) s253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s264 : SubRefuteFrom 460064475 INP_ALL 7 :=
  transportA [(31,34),(30,32),(29,33),(28,32),(26,28),(25,32),(24,29),(23,31),(22,30),(21,29),(20,26),(19,23),(18,20),(9,25),(8,10),(7,8),(6,19),(4,10),(3,28),(2,4),(1,2),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s253_a1907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s265 : SubRefuteFrom 13372659 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(30,33),(28,32),(27,31),(25,29),(24,30),(22,29),(21,28),(20,24),(18,27),(17,26),(16,25),(15,24),(14,21),(13,20),(12,17),(10,16),(9,15),(8,13),(7,23),(6,14),(5,13),(4,12),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s266 : SubRefuteFrom 869007411 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,32),(30,33),(29,32),(28,32),(27,31),(26,29),(25,27),(24,30),(23,25),(22,27),(21,26),(20,23),(18,21),(17,20),(16,17),(15,16),(14,15),(13,14),(12,13),(11,29),(10,12),(9,11),(8,9),(7,23),(6,10),(5,9),(4,8),(3,7),(2,6),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s268 : SubRefuteFrom 14945913 INP_ALL 6 :=
  transportA [(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(17,18),(14,18),(13,21),(12,14),(10,13),(9,12),(7,23),(6,8),(5,6),(4,7),(3,18),(2,18),(1,18),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s262 : SubRefuteFrom 452986587 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,28),(25,28),(24,25),(23,25),(22,25),(21,25),(20,25),(19,25),(18,25),(17,25),(14,25),(13,27),(12,14),(11,25),(10,13),(9,12),(8,24),(7,25),(6,11),(5,6),(4,8),(3,5),(1,24),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s270 : SubRefuteFrom 956305017 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(23,24),(22,24),(21,24),(20,24),(19,24),(18,24),(17,24),(14,24),(13,27),(12,14),(10,13),(9,12),(7,29),(6,8),(5,6),(4,7),(3,24),(2,24),(1,24),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s263 : SubRefuteFrom 7079643 INP_ALL 5 :=
  transportA [(33,34),(32,34),(31,32),(30,34),(29,33),(28,31),(27,32),(26,28),(25,31),(24,32),(23,31),(22,30),(21,29),(20,28),(19,27),(18,26),(17,25),(16,24),(15,23),(14,20),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,8),(3,4),(2,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s138_a1969
abbrev Ls271 : List (ℕ × ℕ) := [(187433664,4)]
abbrev Is271 : List W := mkInpwA 1005326016 851447424 Ls271 INP_ALL
abbrev fs271 (k : ℕ) (s : St) : Bool := !noptF 1005326016 851447424 153878592 0x3fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs271 : List St := (Is271.sublists.filter (okRoot 0x3fffffffffffff 0x20 0x21 5)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs271 : checkNodeS 1005326016 851447424 153878592 0x3fffffffffffff 0x20 0x21 5 Ls271 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os271 : rs271.all (fs271 5) = true := by decide +kernel
lemma s271 : SubRefuteFrom 1005326016 INP_ALL 5 := prove_submatAS cs271 (bc s63 ball_nil) os271
abbrev Ls272 : List (ℕ × ℕ) := [(732695275,9),(460064475,8),(988286650,8),(13372659,7),(869007411,7),(14945913,7),(452986587,7),(956305017,7),(7079643,6),(1005326016,6)]
abbrev Is272 : List W := mkInpwA 1005326075 851447449 Ls272 INP_ALL
abbrev fs272 (k : ℕ) (s : St) : Bool := !noptF 1005326075 851447449 153878626 0xffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs272 : List St := (Is272.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820 0x8e38a28a28a1860 9)).map (fun l => ⟨0, Nat.sub 0x8e38a28a28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs272 : checkNodeS 1005326075 851447449 153878626 0xffffffffffffffffffffffff 0x820820820820820 0x8e38a28a28a1860 9 Ls272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os272 : rs272.all (fs272 9) = true := by decide +kernel
lemma s272 : SubRefuteFrom 1005326075 INP_ALL 9 := prove_submatAS cs272 (bc s260 (bc s264 (bc s201 (bc s265 (bc s266 (bc s268 (bc s262 (bc s270 (bc s263 (bc s271 ball_nil)))))))))) os272
lemma s272_a3803 : SubRefuteFrom 1005326075 (inpA 3803) 9 :=
  subRefuteFrom_mono (by decide +kernel) s272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s283 : SubRefuteFrom 937168375 INP_ALL 9 :=
  transportA [(26,27),(20,21),(11,29),(10,28),(9,26),(8,9),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s272_a3803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s459 : SubRefuteFrom 58902183990 INP_ALL 7 :=
  transportA [(33,35),(30,31),(27,29),(24,25),(21,23),(18,22),(17,23),(16,20),(15,19),(14,22),(13,23),(12,20),(11,19),(10,22),(9,23),(8,20),(7,19),(6,19),(5,29),(4,28),(3,29),(2,26),(1,25),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s253_a1907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s442 : SubRefuteFrom 63265308730 INP_ALL 7 :=
  transportA [(32,33),(30,33),(28,29),(27,29),(26,28),(24,27),(23,25),(22,27),(21,29),(20,21),(19,29),(18,28),(17,23),(16,22),(15,25),(14,27),(13,19),(12,21),(11,29),(10,28),(9,25),(8,27),(7,25),(6,27),(2,3),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s430_a3303
abbrev Ls287 : List (ℕ × ℕ) := []
abbrev Is287 : List W := mkInpwA 25087967255 4668260373 Ls287 INP_ALL
abbrev fs287 (k : ℕ) (s : St) : Bool := !noptF 25087967255 4668260373 20419706882 0xffffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs287 : List St := (Is287.sublists.filter (okRoot 0xffffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs287 : checkNodeS 25087967255 4668260373 20419706882 0xffffffffffffffff 0 0 7 Ls287 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os287 : rs287.all (fs287 7) = true := by decide +kernel
lemma s287 : SubRefuteFrom 25087967255 INP_ALL 7 := prove_submatAS cs287 ball_nil os287
lemma s287_a1529 : SubRefuteFrom 25087967255 (inpA 1529) 7 :=
  subRefuteFrom_mono (by decide +kernel) s287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s444 : SubRefuteFrom 32723435550 INP_ALL 7 :=
  transportA [(30,33),(24,27),(18,21),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s287_a1529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s394 : SubRefuteFrom 57996214326 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,35),(31,34),(30,32),(29,31),(28,35),(27,34),(26,32),(25,31),(24,35),(23,31),(22,32),(21,22),(20,22),(18,31),(17,32),(16,22),(15,32),(14,22),(13,32),(12,22),(11,32),(10,22),(9,32),(8,22),(7,22),(6,34),(5,6),(4,32),(3,32),(2,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
lemma s144_a1717 : SubRefuteFrom 28353601562 (inpA 1717) 5 :=
  subRefuteFrom_mono (by decide +kernel) s144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s460 : SubRefuteFrom 32723435520 INP_ALL 5 :=
  transportA [(30,32),(29,32),(27,34),(24,32),(23,26),(22,25),(21,31),(20,26),(18,32),(17,20),(16,25),(15,31),(14,26),(13,19),(12,32),(11,20),(10,26),(9,32),(8,20),(7,26),(6,32),(5,20),(4,26),(3,32),(2,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s144_a1717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s440 : SubRefuteFrom 60144222264 INP_ALL 4 :=
  transportA [(34,35),(33,34),(32,33),(31,35),(30,34),(29,33),(28,35),(27,34),(26,33),(25,35),(24,34),(23,34),(22,23),(21,34),(20,33),(19,35),(18,22),(17,21),(16,23),(15,22),(14,21),(13,23),(12,22),(11,21),(10,23),(9,22),(8,21),(7,23),(4,5),(3,4),(2,3),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s160 : SubRefuteFrom 61069066296 INP_ALL 4 :=
  transportA [(34,35),(33,34),(32,33),(31,35),(30,34),(29,34),(28,29),(27,34),(26,33),(25,35),(24,28),(23,27),(22,29),(21,34),(20,33),(19,35),(18,28),(17,27),(16,29),(15,28),(14,27),(13,29),(12,28),(11,27),(10,29),(9,28),(8,27),(7,29),(4,5),(3,4),(2,3),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s231 : SubRefuteFrom 56720621568 INP_ALL 4 :=
  transportA [(34,35),(33,34),(32,35),(31,32),(30,34),(28,32),(27,35),(25,28),(24,34),(22,35),(21,32),(19,22),(18,34),(17,23),(16,35),(15,32),(14,20),(13,22),(12,34),(11,23),(10,35),(9,32),(8,20),(7,22),(6,34),(5,35),(4,32),(3,34),(2,32),(1,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls461 : List (ℕ × ℕ) := [(58902183990,8),(63265308730,8),(32723435550,8),(1022361660,7),(57996214326,7),(749731884,6),(55848206388,6),(715653162,6),(47256174636,6),(32723435520,6),(28353495066,5),(60144222264,5),(61069066296,5),(56720621568,5)]
abbrev Is461 : List W := mkInpwA 67628433470 5213519900 Ls461 INP_ALL
abbrev fs461 (k : ℕ) (s : St) : Bool := !noptF 67628433470 5213519900 62414913570 0xfffffffffffffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rs461 : List St := (Is461.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820 0x9249248e38e38e28a1861 9)).map (fun l => ⟨0, Nat.sub 0x9249248e38e38e28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs461 : checkNodeS 67628433470 5213519900 62414913570 0xfffffffffffffffffffffffff 0x820820820820820820820 0x9249248e38e38e28a1861 9 Ls461 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js461_0 : (rs461.take 19).all (fs461 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js461_1 : (rs461.drop 19).all (fs461 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os461 : rs461.all (fs461 9) = true :=
  all_first rs461 (fs461 9) 19 js461_0 js461_1
lemma s461 : SubRefuteFrom 67628433470 INP_ALL 9 := prove_submatAS cs461 (bc s459 (bc s442 (bc s444 (bc s206 (bc s394 (bc s45 (bc s180 (bc s193 (bc s181 (bc s460 (bc s137 (bc s440 (bc s160 (bc s231 ball_nil)))))))))))))) os461
lemma s461_a4025 : SubRefuteFrom 67628433470 (inpA 4025) 9 :=
  subRefuteFrom_mono (by decide +kernel) s461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s290 : SubRefuteFrom 25087968727 INP_ALL 9 :=
  transportA [(34,35),(33,35),(30,35),(29,31),(27,34),(24,33),(23,31),(22,25),(21,31),(18,29),(17,27),(16,23),(15,21),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,9),(6,8),(5,8),(4,26),(3,32),(1,20),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s461_a4025
lemma s215_a2985 : SubRefuteFrom 50175934510 (inpA 2985) 8 :=
  subRefuteFrom_mono (by decide +kernel) s215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s293 : SubRefuteFrom 42540466215 (inpA 4079) 8 :=
  transportA [(30,33),(24,27),(18,21),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s215_a2985
abbrev Ls294 : List (ℕ × ℕ) := [(67628437438,12),(51266718656,10),(66521665405,10),(1005326075,10),(937168375,10),(25087968727,10),(42540466215,9)]
abbrev Is294 : List W := mkInpwA 68719218687 5213523613 Ls294 (inpA 4079)
abbrev fs294 (k : ℕ) (s : St) : Bool := !noptF 68719218687 5213523613 63505695074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs294 : List St := (Is294.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238a28a28a0 12)).map (fun l => ⟨0, Nat.sub 0x238a28a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs294 : checkNodeS 68719218687 5213523613 63505695074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238a28a28a0 12 Ls294 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os294 : rs294.all (fs294 12) = true := by decide +kernel
lemma s290_a4079 : SubRefuteFrom 25087968727 (inpA 4079) 9 :=
  subRefuteFrom_mono (by decide +kernel) s290
lemma s283_a4079 : SubRefuteFrom 937168375 (inpA 4079) 9 :=
  subRefuteFrom_mono (by decide +kernel) s283
lemma s272_a4079 : SubRefuteFrom 1005326075 (inpA 4079) 9 :=
  subRefuteFrom_mono (by decide +kernel) s272
lemma s254_a4079 : SubRefuteFrom 66521665405 (inpA 4079) 9 :=
  subRefuteFrom_mono (by decide +kernel) s254
lemma s294 : SubRefuteFrom 68719218687 (inpA 4079) 12 := prove_submatAS cs294 (bc s243 (bc s248 (bc s254_a4079 (bc s272_a4079 (bc s283_a4079 (bc s290_a4079 (bc s293 ball_nil))))))) os294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s295 : SubRefuteFrom 477103872 (inpA 3071) 4 :=
  transportA [(34,35),(33,34),(32,33),(31,32),(30,33),(29,32),(28,32),(27,31),(25,29),(24,30),(23,26),(22,29),(21,25),(20,23),(19,20),(18,24),(17,23),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213_a2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s297 : SubRefuteFrom 425985600 (inpA 3071) 3 :=
  transportA [(33,35),(32,34),(31,32),(30,33),(29,32),(28,32),(27,32),(26,31),(25,26),(24,30),(23,29),(22,26),(21,25),(20,23),(19,20),(18,19),(10,27),(8,27),(7,9),(6,21),(5,27),(4,9),(3,21),(2,21),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s235_a3233
abbrev Ls298 : List (ℕ × ℕ) := [(477103872,5),(357827904,4),(425985600,4)]
abbrev Is298 : List W := mkInpwA 494143296 339740160 Ls298 (inpA 3071)
abbrev fs298 (k : ℕ) (s : St) : Bool := !noptF 494143296 339740160 154403136 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs298 : List St := (Is298.sublists.filter (okRoot 0x7ffffffff 0x20820 0x228a1 6)).map (fun l => ⟨0, Nat.sub 0x228a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs298 : checkNodeS 494143296 339740160 154403136 0x7ffffffff 0x20820 0x228a1 6 Ls298 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os298 : rs298.all (fs298 6) = true := by decide +kernel
lemma s298 : SubRefuteFrom 494143296 (inpA 3071) 6 := prove_submatAS cs298 (bc s295 (bc s296 (bc s297 ball_nil))) os298
lemma s298_a858 : SubRefuteFrom 494143296 (inpA 858) 6 :=
  subRefuteFrom_mono (by decide +kernel) s298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s334 : SubRefuteFrom 7722816 (inpA 3071) 6 :=
  transportA [(25,28),(24,25),(23,27),(19,26),(17,25),(16,24),(15,23),(14,19),(13,17),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s298_a858
abbrev Ls300 : List (ℕ × ℕ) := []
abbrev Is300 : List W := mkInpwA 486541149 335545885 Ls300 (inpA 3071)
abbrev fs300 (k : ℕ) (s : St) : Bool := !noptF 486541149 335545885 150995264 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs300 : List St := (Is300.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs300 : checkNodeS 486541149 335545885 150995264 0xffffffff 0 0 5 Ls300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os300 : rs300.all (fs300 5) = true := by decide +kernel
lemma s300 : SubRefuteFrom 486541149 (inpA 3071) 5 := prove_submatAS cs300 ball_nil os300
lemma s300_a851 : SubRefuteFrom 486541149 (inpA 851) 5 :=
  subRefuteFrom_mono (by decide +kernel) s300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s335 : SubRefuteFrom 120669 (inpA 3071) 5 :=
  transportA [(25,28),(24,25),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s300_a851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s336 : SubRefuteFrom 7456540 (inpA 3071) 5 :=
  transportA [(28,29),(27,29),(26,28),(25,26),(24,28),(23,26),(22,23),(21,27),(20,23),(19,21),(18,26),(17,25),(16,24),(15,23),(14,19),(13,18),(12,17),(11,13),(10,12),(9,11),(7,8),(6,8),(5,8),(4,14),(3,20),(2,14),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s234_a3465
abbrev Ls337 : List (ℕ × ℕ) := [(7722816,7),(120669,6),(7456540,6)]
abbrev Is337 : List W := mkInpwA 7722845 4277789 Ls337 (inpA 3071)
abbrev fs337 (k : ℕ) (s : St) : Bool := !noptF 7722845 4277789 3445056 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs337 : List St := (Is337.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs337 : checkNodeS 7722845 4277789 3445056 0x7fffffffffffffff 0x20820 0x21860 7 Ls337 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os337 : rs337.all (fs337 7) = true := by decide +kernel
lemma s337 : SubRefuteFrom 7722845 (inpA 3071) 7 := prove_submatAS cs337 (bc s334 (bc s335 (bc s336 ball_nil))) os337
lemma s337_a847 : SubRefuteFrom 7722845 (inpA 847) 7 :=
  subRefuteFrom_mono (by decide +kernel) s337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s301 : SubRefuteFrom 494143325 (inpA 3071) 7 :=
  transportA [(25,28),(24,28),(23,27),(19,26),(17,24),(16,28),(15,27),(14,26),(13,24),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s337_a847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s279 : SubRefuteFrom 889195893 INP_ALL 6 :=
  transportA [(28,29),(27,29),(26,29),(25,26),(24,26),(23,26),(22,26),(21,26),(20,26),(19,26),(18,26),(17,26),(13,24),(12,14),(11,29),(10,13),(9,12),(8,24),(7,11),(6,9),(5,24),(4,7),(2,6),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s281 : SubRefuteFrom 903086133 INP_ALL 6 :=
  transportA [(28,29),(27,29),(26,29),(25,26),(23,29),(22,26),(21,24),(20,29),(19,20),(18,20),(17,26),(16,24),(15,29),(14,18),(13,20),(12,24),(11,29),(10,24),(9,24),(8,24),(7,23),(6,7),(5,24),(4,6),(2,18),(1,18),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
abbrev Ls302 : List (ℕ × ℕ) := [(494143325,8),(494143296,7),(14945913,7),(15732540,7),(889195893,7),(903086133,7),(956305017,7),(1022361660,7)]
abbrev Is302 : List W := mkInpwA 1039404925 885001757 Ls302 (inpA 3071)
abbrev fs302 (k : ℕ) (s : St) : Bool := !noptF 1039404925 885001757 154403168 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs302 : List St := (Is302.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820 0x8a28a28a28a1 9)).map (fun l => ⟨0, Nat.sub 0x8a28a28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs302 : checkNodeS 1039404925 885001757 154403168 0xffffffffffffffffffffffff 0x820820820820 0x8a28a28a28a1 9 Ls302 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os302 : rs302.all (fs302 9) = true := by decide +kernel
lemma s206_a3071 : SubRefuteFrom 1022361660 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s206
lemma s270_a3071 : SubRefuteFrom 956305017 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s270
lemma s281_a3071 : SubRefuteFrom 903086133 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s281
lemma s279_a3071 : SubRefuteFrom 889195893 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s279
lemma s204_a3071 : SubRefuteFrom 15732540 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s204
lemma s268_a3071 : SubRefuteFrom 14945913 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s268
lemma s302 : SubRefuteFrom 1039404925 (inpA 3071) 9 := prove_submatAS cs302 (bc s301 (bc s298 (bc s268_a3071 (bc s204_a3071 (bc s279_a3071 (bc s281_a3071 (bc s270_a3071 (bc s206_a3071 ball_nil)))))))) os302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s360 : SubRefuteFrom 95703 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,33),(30,33),(29,30),(28,32),(27,31),(26,27),(24,30),(23,28),(22,29),(21,28),(20,27),(19,21),(18,27),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,19),(10,20),(9,19),(7,14),(6,18),(5,17),(4,15),(3,11),(2,9),(1,5),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s364 : SubRefuteFrom 112347 (inpA 3071) 6 :=
  transportA [(33,34),(30,33),(29,32),(27,31),(26,28),(24,30),(23,29),(22,27),(21,28),(19,21),(18,27),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,20),(10,19),(9,18),(8,17),(7,14),(6,11),(5,8),(4,5),(3,5),(2,9),(1,15),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226_a1449
abbrev Ls365 : List (ℕ × ℕ) := [(95703,7),(112347,7),(124830,7),(120669,6)]
abbrev Is365 : List W := mkInpwA 128991 83613 Ls365 (inpA 3071)
abbrev fs365 (k : ℕ) (s : St) : Bool := !noptF 128991 83613 45378 0x3fffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs365 : List St := (Is365.sublists.filter (okRoot 0x3fffffffffffff 0x820820 0x8a1861 8)).map (fun l => ⟨0, Nat.sub 0x8a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs365 : checkNodeS 128991 83613 45378 0x3fffffffffffff 0x820820 0x8a1861 8 Ls365 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os365 : rs365.all (fs365 8) = true := by decide +kernel
lemma s167_a3071 : SubRefuteFrom 124830 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s167
lemma s360_a3071 : SubRefuteFrom 95703 (inpA 3071) 6 :=
  subRefuteFrom_mono (by decide +kernel) s360
lemma s365 : SubRefuteFrom 128991 (inpA 3071) 8 := prove_submatAS cs365 (bc s360_a3071 (bc s364 (bc s167_a3071 (bc s335 ball_nil)))) os365
lemma s365_a967 : SubRefuteFrom 128991 (inpA 967) 8 :=
  subRefuteFrom_mono (by decide +kernel) s365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s306 : SubRefuteFrom 1056440382 (inpA 3071) 8 :=
  transportA [(27,29),(26,29),(25,28),(24,27),(23,27),(22,29),(21,27),(20,28),(19,29),(18,25),(17,26),(16,22),(15,20),(14,23),(13,21),(12,19),(11,27),(10,28),(9,29),(8,25),(7,26),(6,27),(5,25),(4,28),(3,26),(2,29),(1,27),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365_a967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s309 : SubRefuteFrom 937164855 (inpA 3071) 8 :=
  transportA [(28,29),(27,28),(26,29),(25,28),(24,26),(23,26),(22,29),(21,24),(20,28),(19,29),(18,26),(17,25),(16,22),(15,20),(14,23),(13,18),(12,19),(11,24),(10,28),(9,29),(8,26),(7,25),(6,24),(5,26),(4,28),(3,26),(2,29),(1,24),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365_a967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s313 : SubRefuteFrom 15470331 (inpA 3071) 8 :=
  transportA [(22,23),(21,22),(20,21),(19,23),(17,19),(16,22),(15,21),(14,23),(13,18),(12,19),(8,11),(5,11),(4,10),(3,9),(2,11),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365_a967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s316 : SubRefuteFrom 16256958 (inpA 3071) 8 :=
  transportA [(22,23),(21,22),(20,21),(19,23),(18,20),(17,19),(16,22),(15,21),(14,23),(13,20),(12,19),(8,11),(7,11),(6,8),(5,7),(4,10),(3,9),(2,11),(1,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365_a967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s317 : SubRefuteFrom 511182720 (inpA 3071) 6 :=
  transportA [(33,34),(31,33),(30,33),(29,32),(27,31),(26,29),(25,26),(24,30),(23,29),(22,26),(21,24),(20,25),(19,20),(18,23),(17,18),(16,17),(15,16),(14,15),(13,14),(12,13),(11,12),(10,11),(9,19),(8,25),(7,25),(6,19),(5,7),(4,25),(3,19),(2,7),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226_a1449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s319 : SubRefuteFrom 460064448 (inpA 3071) 5 :=
  transportA [(33,35),(32,34),(31,32),(30,33),(29,31),(28,31),(27,32),(26,31),(25,27),(24,30),(23,25),(22,27),(21,29),(20,26),(18,23),(17,20),(16,17),(15,16),(14,15),(13,14),(12,13),(11,12),(10,11),(9,27),(8,27),(7,9),(6,21),(5,27),(4,9),(3,21),(2,21),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s236_a3241
abbrev Ls320 : List (ℕ × ℕ) := [(494143296,7),(511182720,7),(391906752,6),(460064448,6),(357827904,4),(425985600,4)]
abbrev Is320 : List W := mkInpwA 528222144 373294720 Ls320 (inpA 3071)
abbrev fs320 (k : ℕ) (s : St) : Bool := !noptF 528222144 373294720 154927424 0xffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs320 : List St := (Is320.sublists.filter (okRoot 0xffffffffffffff 0x820820820 0x9248a2861 8)).map (fun l => ⟨0, Nat.sub 0x9248a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs320 : checkNodeS 528222144 373294720 154927424 0xffffffffffffff 0x820820820 0x9248a2861 8 Ls320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os320 : rs320.all (fs320 8) = true := by decide +kernel
lemma s320 : SubRefuteFrom 528222144 (inpA 3071) 8 := prove_submatAS cs320 (bc s298 (bc s317 (bc s318 (bc s319 (bc s296 (bc s297 ball_nil)))))) os320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s324 : SubRefuteFrom 460064475 (inpA 3071) 8 :=
  transportA [(26,27),(20,21),(10,28),(9,27),(8,27),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s322_a475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s315 : SubRefuteFrom 7866270 (inpA 3071) 6 :=
  transportA [(33,34),(31,33),(30,33),(29,32),(28,30),(27,31),(26,29),(25,26),(24,30),(23,29),(22,26),(21,28),(20,21),(18,27),(17,26),(16,25),(15,24),(14,23),(13,18),(12,17),(11,16),(10,15),(9,14),(8,13),(7,12),(6,11),(5,6),(4,9),(3,5),(2,3),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226_a1449
abbrev Ls325 : List (ℕ × ℕ) := [(7866270,7)]
abbrev Is325 : List W := mkInpwA 8128479 4195997 Ls325 (inpA 3071)
abbrev fs325 (k : ℕ) (s : St) : Bool := !noptF 8128479 4195997 3932482 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs325 : List St := (Is325.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs325 : checkNodeS 8128479 4195997 3932482 0xffffffffffffff 0x20 0x20 7 Ls325 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os325 : rs325.all (fs325 7) = true := by decide +kernel
lemma s325 : SubRefuteFrom 8128479 (inpA 3071) 7 := prove_submatAS cs325 (bc s315 ball_nil) os325
lemma s325_a971 : SubRefuteFrom 8128479 (inpA 971) 7 :=
  subRefuteFrom_mono (by decide +kernel) s325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s326 : SubRefuteFrom 528220191 (inpA 3071) 7 :=
  transportA [(27,28),(25,28),(24,26),(23,27),(20,21),(17,25),(16,24),(15,28),(14,26),(13,27),(12,25),(11,24),(10,28),(9,26),(8,27),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s325_a971
abbrev Ls327 : List (ℕ × ℕ) := [(15732540,7)]
abbrev Is327 : List W := mkInpwA 15994749 12586525 Ls327 (inpA 3071)
abbrev fs327 (k : ℕ) (s : St) : Bool := !noptF 15994749 12586525 3408224 0x3fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs327 : List St := (Is327.sublists.filter (okRoot 0x3fffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs327 : checkNodeS 15994749 12586525 3408224 0x3fffffffffffff 0x20 0x20 7 Ls327 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os327 : rs327.all (fs327 7) = true := by decide +kernel
lemma s327 : SubRefuteFrom 15994749 (inpA 3071) 7 := prove_submatAS cs327 (bc s204_a3071 ball_nil) os327
lemma s327_a2891 : SubRefuteFrom 15994749 (inpA 2891) 7 :=
  subRefuteFrom_mono (by decide +kernel) s327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s328 : SubRefuteFrom 1039401021 (inpA 3071) 7 :=
  transportA [(28,29),(27,29),(26,29),(25,28),(24,26),(20,21),(19,27),(17,24),(16,29),(15,28),(14,26),(13,27),(12,24),(11,29),(10,28),(9,26),(8,27),(7,24),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s327_a2891
abbrev Ls329 : List (ℕ × ℕ) := [(452986587,7),(234881934,6)]
abbrev Is329 : List W := mkInpwA 520095711 369100445 Ls329 INP_ALL
abbrev fs329 (k : ℕ) (s : St) : Bool := !noptF 520095711 369100445 150995266 0x3ffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs329 : List St := (Is329.sublists.filter (okRoot 0x3ffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs329 : checkNodeS 520095711 369100445 150995266 0x3ffffffffffff 0x820 0x860 7 Ls329 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os329 : rs329.all (fs329 7) = true := by decide +kernel
lemma s329 : SubRefuteFrom 520095711 INP_ALL 7 := prove_submatAS cs329 (bc s262 (bc s17 ball_nil)) os329
abbrev Ls330 : List (ℕ × ℕ) := [(1039404925,10),(1056440382,9),(937164855,9),(15470331,9),(16256958,9),(528222144,9),(391906775,9),(460064475,9),(8128479,8),(528220191,8),(15994749,8),(1039401021,8),(520095711,8)]
abbrev Is330 : List W := mkInpwA 1073483775 918556317 Ls330 (inpA 3071)
abbrev fs330 (k : ℕ) (s : St) : Bool := !noptF 1073483775 918556317 154927458 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs330 : List St := (Is330.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x238e38e38a28a28a28a1 11)).map (fun l => ⟨0, Nat.sub 0x238e38e38a28a28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs330 : checkNodeS 1073483775 918556317 154927458 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x238e38e38a28a28a28a1 11 Ls330 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js330_0 : (rs330.take 4).all (fs330 11) = true := by decide +kernel
abbrev Hx2 : List St := (rs330.drop 4)
abbrev Cx2 : List St := (Hx2.flatMap (kidsL 1073483775 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_0 : (Cx2.take 7).all (fs330 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_1 : (Cx2.drop 7).all (fs330 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fs330 10) = true :=
  all_first Cx2 (fs330 10) 7 jx2c_0 jx2c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx2 : Hx2.all (fun s => !isGoalW 918556317 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fs330 11) = true :=
  expand_refute 1073483775 918556317 154927458 0xfffffffffffffffffffffffffffffffffff 0x20820820820820820820 8 Hx2 gx2 hx2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os330 : rs330.all (fs330 11) = true :=
  all_first rs330 (fs330 11) 4 js330_0 ex2
lemma s329_a3071 : SubRefuteFrom 520095711 (inpA 3071) 7 :=
  subRefuteFrom_mono (by decide +kernel) s329
lemma s330 : SubRefuteFrom 1073483775 (inpA 3071) 11 := prove_submatAS cs330 (bc s302 (bc s306 (bc s309 (bc s313 (bc s316 (bc s320 (bc s322 (bc s324 (bc s325 (bc s326 (bc s327 (bc s328 (bc s329_a3071 ball_nil))))))))))))) os330
lemma s302_a2907 : SubRefuteFrom 1039404925 (inpA 2907) 9 :=
  subRefuteFrom_mono (by decide +kernel) s302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s347 : SubRefuteFrom 16244605 (inpA 3071) 9 :=
  transportA [(27,29),(26,28),(25,29),(24,28),(19,28),(17,27),(16,26),(15,25),(14,24),(13,19),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302_a2907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s352 : SubRefuteFrom 511305600 (inpA 3071) 8 :=
  transportA [(25,26),(24,27),(19,20),(18,21),(14,15),(12,16),(11,14),(10,16),(9,14),(8,13),(7,14),(6,15),(5,8),(4,10),(3,9),(2,7),(1,8),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s322_a475
abbrev Ls353 : List (ℕ × ℕ) := [(511305600,9)]
abbrev Is353 : List W := mkInpwA 528349120 373376640 Ls353 (inpA 3071)
abbrev fs353 (k : ℕ) (s : St) : Bool := !noptF 528349120 373376640 154972480 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs353 : List St := (Is353.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20 0x20 9)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs353 : checkNodeS 528349120 373376640 154972480 0x7ffffffffffffffffffffffff 0x20 0x20 9 Ls353 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os353 : rs353.all (fs353 9) = true := by decide +kernel
lemma s353 : SubRefuteFrom 528349120 (inpA 3071) 9 := prove_submatAS cs353 (bc s352 ball_nil) os353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s355 : SubRefuteFrom 973319866 INP_ALL 7 :=
  transportA [(22,23),(21,22),(20,23),(19,22),(18,22),(17,21),(16,20),(15,19),(14,18),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201_a3739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s354 : SubRefuteFrom 973316154 INP_ALL 6 :=
  transportA [(34,35),(33,34),(31,33),(30,33),(29,32),(28,32),(27,31),(26,29),(25,30),(24,30),(23,25),(22,26),(21,24),(20,23),(19,23),(18,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,14),(11,29),(10,12),(9,11),(8,9),(7,17),(6,10),(5,9),(4,8),(3,7),(2,6),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s356 : SubRefuteFrom 224694 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(25,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(16,20),(15,19),(12,18),(11,14),(10,15),(9,12),(6,9),(5,13),(4,6),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s357 : SubRefuteFrom 939753528 INP_ALL 4 :=
  transportA [(28,29),(26,29),(25,27),(17,29),(16,27),(15,17),(14,29),(13,27),(12,17),(11,29),(10,27),(9,17),(8,27),(7,17),(5,27),(4,15),(3,15),(2,3),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls358 : List (ℕ × ℕ) := [(771943342,9),(973319866,8),(973316154,7),(124830,7),(224694,7),(503441280,7),(939753528,5)]
abbrev Is358 : List W := mkInpwA 1040445374 906186396 Ls358 INP_ALL
abbrev fs358 (k : ℕ) (s : St) : Bool := !noptF 1040445374 906186396 134258978 0xfffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs358 : List St := (Is358.sublists.filter (okRoot 0xfffffffffffffffffffff 0x20820820820 0x248a28a2860 9)).map (fun l => ⟨0, Nat.sub 0x248a28a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs358 : checkNodeS 1040445374 906186396 134258978 0xfffffffffffffffffffff 0x20820820820 0x248a28a2860 9 Ls358 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os358 : rs358.all (fs358 9) = true := by decide +kernel
lemma s358 : SubRefuteFrom 1040445374 INP_ALL 9 := prove_submatAS cs358 (bc s127 (bc s355 (bc s354 (bc s167 (bc s356 (bc s141 (bc s357 ball_nil))))))) os358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s112 : SubRefuteFrom 153957 INP_ALL 5 :=
  transportA [(34,35),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(12,13),(11,14),(9,17),(8,12),(7,9),(6,7),(5,12),(3,14),(2,17),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls359 : List (ℕ × ℕ) := [(153957,6),(158118,6),(29127,6),(145635,6)]
abbrev Is359 : List W := mkInpwA 162279 149637 Ls359 INP_ALL
abbrev fs359 (k : ℕ) (s : St) : Bool := !noptF 162279 149637 12642 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs359 : List St := (Is359.sublists.filter (okRoot 0xfffffffff 0x820820 0x861861 7)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs359 : checkNodeS 162279 149637 12642 0xfffffffff 0x820820 0x861861 7 Ls359 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os359 : rs359.all (fs359 7) = true := by decide +kernel
lemma s359 : SubRefuteFrom 162279 INP_ALL 7 := prove_submatAS cs359 (bc s112 (bc s34 (bc s110 (bc s35 ball_nil)))) os359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s339 : SubRefuteFrom 220533 INP_ALL 6 :=
  transportA [(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,18),(16,20),(15,19),(14,18),(13,18),(12,18),(11,17),(10,15),(9,13),(8,12),(7,11),(6,9),(5,12),(4,7),(2,6),(1,6),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
abbrev Ls362 : List (ℕ × ℕ) := [(162279,8),(95703,7),(212211,7),(220533,7),(224694,7)]
abbrev Is362 : List W := mkInpwA 228855 216213 Ls362 INP_ALL
abbrev fs362 (k : ℕ) (s : St) : Bool := !noptF 228855 216213 12642 0x3fffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs362 : List St := (Is362.sublists.filter (okRoot 0x3fffffffffffff 0x20820820 0x21861860 8)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs362 : checkNodeS 228855 216213 12642 0x3fffffffffffff 0x20820820 0x21861860 8 Ls362 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os362 : rs362.all (fs362 8) = true := by decide +kernel
lemma s362 : SubRefuteFrom 228855 INP_ALL 8 := prove_submatAS cs362 (bc s359 (bc s360 (bc s361 (bc s339 (bc s356 ball_nil))))) os362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s367 : SubRefuteFrom 245499 (inpA 3071) 8 :=
  transportA [(14,17),(12,13),(8,11),(5,11),(4,10),(3,9),(2,11),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365_a967
abbrev Ls368 : List (ℕ × ℕ) := [(1073483775,12),(16244605,10),(528349120,10),(1040445374,10),(228855,9),(128991,9),(937164855,9),(245499,9)]
abbrev Is368 : List W := mkInpwA 1073741823 918769309 Ls368 (inpA 3071)
abbrev fs368 (k : ℕ) (s : St) : Bool := !noptF 1073741823 918769309 154972514 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs368 : List St := (Is368.sublists.filter (okRoot 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a28a0 12)).map (fun l => ⟨0, Nat.sub 0x8e38e38a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs368 : checkNodeS 1073741823 918769309 154972514 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a28a0 12 Ls368 = true := by decide +kernel
abbrev Hx3 : List St := (rs368.drop 0)
abbrev Cx3 : List St := (Hx3.flatMap (kidsL 1073741823 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_0 : (Cx3.take 1).all (fs368 11) = true := by decide +kernel
abbrev Hx4 : List St := ((Cx3.drop 1).take 1)
abbrev Cx4 : List St := (Hx4.flatMap (kidsL 1073741823 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx4 : Cx4.all (fs368 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx4 : Hx4.all (fun s => !isGoalW 918769309 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex4 : Hx4.all (fs368 11) = true :=
  expand_refute 1073741823 918769309 154972514 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 8 Hx4 gx4 hx4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_2 : (Cx3.drop 2).all (fs368 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fs368 11) = true :=
  all_first Cx3 (fs368 11) 1 jx3c_0 (all_next Cx3 (fs368 11) 1 1 ex4 jx3c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx3 : Hx3.all (fun s => !isGoalW 918769309 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fs368 12) = true :=
  expand_refute 1073741823 918769309 154972514 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 Hx3 gx3 hx3
lemma os368 : rs368.all (fs368 12) = true := ex3
lemma s362_a3071 : SubRefuteFrom 228855 (inpA 3071) 8 :=
  subRefuteFrom_mono (by decide +kernel) s362
lemma s358_a3071 : SubRefuteFrom 1040445374 (inpA 3071) 9 :=
  subRefuteFrom_mono (by decide +kernel) s358
lemma s368 : SubRefuteFrom 1073741823 (inpA 3071) 12 := prove_submatAS cs368 (bc s330 (bc s347 (bc s353 (bc s358_a3071 (bc s362_a3071 (bc s365 (bc s309 (bc s367 ball_nil)))))))) os368
lemma s254_a3955 : SubRefuteFrom 66521665405 (inpA 3955) 9 :=
  subRefuteFrom_mono (by decide +kernel) s254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s378 : SubRefuteFrom 65498505085 INP_ALL 9 :=
  transportA [(27,29),(26,28),(25,29),(24,28),(23,28),(22,27),(21,26),(20,25),(19,24),(18,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254_a3955
lemma s359_a2503 : SubRefuteFrom 162279 (inpA 2503) 7 :=
  subRefuteFrom_mono (by decide +kernel) s359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s379 : SubRefuteFrom 47256177452 INP_ALL 7 :=
  transportA [(34,35),(32,35),(31,32),(30,33),(29,35),(28,32),(27,33),(26,35),(25,32),(24,33),(23,32),(22,35),(21,23),(20,32),(19,21),(18,33),(17,20),(16,35),(15,23),(14,32),(13,21),(12,33),(10,35),(9,20),(7,23),(6,35),(5,8),(4,20),(3,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359_a2503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s380 : SubRefuteFrom 30072112924 INP_ALL 6 :=
  transportA [(34,35),(31,33),(28,29),(27,28),(25,27),(24,27),(23,26),(22,26),(21,25),(19,21),(18,24),(17,23),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,14),(9,13),(7,9),(6,12),(5,11),(4,7),(3,6),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101_a2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s381 : SubRefuteFrom 55848209716 INP_ALL 6 :=
  transportA [(33,35),(31,34),(30,35),(29,32),(28,34),(27,35),(26,34),(25,35),(24,34),(23,24),(22,32),(21,32),(20,23),(19,32),(18,23),(17,32),(16,23),(15,32),(14,23),(13,32),(12,23),(11,23),(10,35),(9,32),(8,20),(7,11),(6,35),(5,20),(4,8),(3,32),(1,8),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96_a2515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s187 : SubRefuteFrom 30072112896 INP_ALL 5 :=
  transportA [(34,35),(22,23),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s188 : SubRefuteFrom 13634868 INP_ALL 4 :=
  transportA [(28,29),(27,28),(26,27),(25,26),(24,27),(23,26),(22,25),(21,24),(20,21),(11,23),(10,11),(9,11),(8,20),(7,11),(5,20),(4,8),(3,8),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37_a2451
abbrev Ls382 : List (ℕ × ℕ) := [(47256177452,8),(30072112924,7),(15732540,7),(55848209716,7),(55834578228,6),(55848206388,6),(30072112896,6),(13634868,5)]
abbrev Is382 : List W := mkInpwA 64440241980 4307553820 Ls382 INP_ALL
abbrev fs382 (k : ℕ) (s : St) : Bool := !noptF 64440241980 4307553820 60132688160 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs382 : List St := (Is382.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8)).map (fun l => ⟨0, Nat.sub 0x8e28a2861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs382 : checkNodeS 64440241980 4307553820 60132688160 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8 Ls382 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os382 : rs382.all (fs382 8) = true := by decide +kernel
lemma s382 : SubRefuteFrom 64440241980 INP_ALL 8 := prove_submatAS cs382 (bc s379 (bc s380 (bc s204 (bc s381 (bc s152 (bc s180 (bc s187 (bc s188 ball_nil)))))))) os382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s274 : SubRefuteFrom 10226151 INP_ALL 6 :=
  transportA [(34,35),(33,34),(32,33),(31,33),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,26),(21,25),(20,24),(19,22),(18,21),(5,8),(2,11),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98_a2531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s399 : SubRefuteFrom 10383399 INP_ALL 6 :=
  transportA [(26,27),(25,26),(23,26),(22,25),(20,24),(19,20),(18,19),(17,22),(16,21),(15,16),(14,15),(13,14),(12,17),(11,14),(10,17),(9,14),(8,17),(7,17),(6,20),(5,6),(3,17),(2,3),(1,5),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s341 : SubRefuteFrom 9850917 INP_ALL 5 :=
  transportA [(34,35),(33,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22),(19,21),(18,19),(16,17),(15,17),(13,17),(12,17),(11,14),(10,12),(9,17),(8,12),(5,12),(3,14),(2,17),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10_a2851
abbrev Ls400 : List (ℕ × ℕ) := [(162279,8),(10226151,7),(10383399,7),(9850917,6),(9177315,6),(9963942,6)]
abbrev Is400 : List W := mkInpwA 10385895 8538245 Ls400 INP_ALL
abbrev fs400 (k : ℕ) (s : St) : Bool := !noptF 10385895 8538245 1847650 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs400 : List St := (Is400.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820 0x8a28a1860 8)).map (fun l => ⟨0, Nat.sub 0x8a28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs400 : checkNodeS 10385895 8538245 1847650 0x7fffffffffffffff 0x820820820 0x8a28a1860 8 Ls400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os400 : rs400.all (fs400 8) = true := by decide +kernel
lemma s400 : SubRefuteFrom 10385895 INP_ALL 8 := prove_submatAS cs400 (bc s359 (bc s274 (bc s399 (bc s341 (bc s259 (bc s191 ball_nil)))))) os400
lemma s400_a2511 : SubRefuteFrom 10385895 (inpA 2511) 8 :=
  subRefuteFrom_mono (by decide +kernel) s400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s386 : SubRefuteFrom 48330181485 INP_ALL 8 :=
  transportA [(34,35),(33,35),(32,33),(31,32),(29,35),(28,33),(27,32),(26,30),(25,35),(24,33),(22,32),(21,32),(19,30),(17,35),(16,33),(15,21),(14,32),(13,33),(12,21),(9,32),(7,32),(6,20),(3,35),(2,11),(1,35),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s400_a2511
abbrev Ls387 : List (ℕ × ℕ) := [(65498505085,10),(64440241980,9),(48330181485,9)]
abbrev Is387 : List W := mkInpwA 65514495869 4307766813 Ls387 INP_ALL
abbrev fs387 (k : ℕ) (s : St) : Bool := !noptF 65514495869 4307766813 61206729056 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs387 : List St := (Is387.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs387 : checkNodeS 65514495869 4307766813 61206729056 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10 Ls387 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os387 : rs387.all (fs387 10) = true := by decide +kernel
lemma s387 : SubRefuteFrom 65514495869 INP_ALL 10 := prove_submatAS cs387 (bc s378 (bc s382 (bc s386 ball_nil))) os387
abbrev Ls389 : List (ℕ × ℕ) := [(53687296050,4)]
abbrev Is389 : List W := mkInpwA 53687299250 199824 Ls389 INP_ALL
abbrev fs389 (k : ℕ) (s : St) : Bool := !noptF 53687299250 199824 53687099426 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs389 : List St := (Is389.sublists.filter (okRoot 0xfffffffff 0x20 0x20 4)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs389 : checkNodeS 53687299250 199824 53687099426 0xfffffffff 0x20 0x20 4 Ls389 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os389 : rs389.all (fs389 4) = true := by decide +kernel
lemma s389 : SubRefuteFrom 53687299250 INP_ALL 4 := prove_submatAS cs389 (bc s388 ball_nil) os389
abbrev Ls390 : List (ℕ × ℕ) := [(64424759100,9),(58254,6),(158118,6),(23622321558,6),(23622411648,6),(40802347392,6),(53687299250,5)]
abbrev Is390 : List W := mkInpwA 66572251070 4295184028 Ls390 INP_ALL
abbrev fs390 (k : ℕ) (s : St) : Bool := !noptF 66572251070 4295184028 62277067042 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs390 : List St := (Is390.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e38e0 9)).map (fun l => ⟨0, Nat.sub 0x248e38e38e0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs390 : checkNodeS 66572251070 4295184028 62277067042 0x7ffffffffffffffffffffffff 0x20820820820 0x248e38e38e0 9 Ls390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os390 : rs390.all (fs390 9) = true := by decide +kernel
lemma s390 : SubRefuteFrom 66572251070 INP_ALL 9 := prove_submatAS cs390 (bc s157 (bc s124 (bc s34 (bc s131 (bc s142 (bc s129 (bc s389 ball_nil))))))) os390
lemma s260_a2779 : SubRefuteFrom 732695275 (inpA 2779) 8 :=
  subRefuteFrom_mono (by decide +kernel) s260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s395 : SubRefuteFrom 57996217782 INP_ALL 8 :=
  transportA [(34,35),(33,34),(32,34),(31,34),(30,35),(29,32),(28,31),(27,34),(26,35),(25,31),(24,35),(23,31),(22,31),(21,31),(20,31),(18,31),(11,32),(10,32),(9,32),(8,34),(7,22),(6,34),(5,8),(4,32),(3,32),(2,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s260_a2779
abbrev Ls396 : List (ℕ × ℕ) := [(66572251070,10),(57996217782,9),(47256177452,8)]
abbrev Is396 : List W := mkInpwA 66588503998 4307766940 Ls396 INP_ALL
abbrev fs396 (k : ℕ) (s : St) : Bool := !noptF 66588503998 4307766940 62280737058 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs396 : List St := (Is396.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x22860 10)).map (fun l => ⟨0, Nat.sub 0x22860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs396 : checkNodeS 66588503998 4307766940 62280737058 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x22860 10 Ls396 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os396 : rs396.all (fs396 10) = true := by decide +kernel
lemma s396 : SubRefuteFrom 66588503998 INP_ALL 10 := prove_submatAS cs396 (bc s390 (bc s395 (bc s379 ball_nil))) os396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s403 : SubRefuteFrom 41876093415 INP_ALL 8 :=
  transportA [(34,35),(33,35),(32,35),(31,32),(29,31),(28,35),(27,32),(26,30),(25,31),(24,35),(23,32),(22,30),(21,31),(20,35),(19,30),(18,31),(14,17),(12,13),(5,8),(2,11),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s400_a2511
abbrev Ls404 : List (ℕ × ℕ) := [(228855,9),(10385895,9),(41876093415,9),(57996217782,9)]
abbrev Is404 : List W := mkInpwA 59070447095 4307766421 Ls404 INP_ALL
abbrev fs404 (k : ℕ) (s : St) : Bool := !noptF 59070447095 4307766421 54762680674 0xfffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs404 : List St := (Is404.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 10)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs404 : checkNodeS 59070447095 4307766421 54762680674 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 10 Ls404 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os404 : rs404.all (fs404 10) = true := by decide +kernel
lemma s404 : SubRefuteFrom 59070447095 INP_ALL 10 := prove_submatAS cs404 (bc s362 (bc s400 (bc s403 (bc s395 ball_nil)))) os404
abbrev Ls405 : List (ℕ × ℕ) := [(771943342,9),(32715573150,9),(64424759100,9)]
abbrev Is405 : List W := mkInpwA 67612438462 5201153692 Ls405 INP_ALL
abbrev fs405 (k : ℕ) (s : St) : Bool := !noptF 67612438462 5201153692 62411284770 0x3fffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs405 : List St := (Is405.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs405 : checkNodeS 67612438462 5201153692 62411284770 0x3fffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Ls405 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os405 : rs405.all (fs405 10) = true := by decide +kernel
lemma s405 : SubRefuteFrom 67612438462 INP_ALL 10 := prove_submatAS cs405 (bc s127 (bc s139 (bc s157 ball_nil))) os405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s408 : SubRefuteFrom 49404185518 INP_ALL 8 :=
  transportA [(34,35),(33,35),(31,33),(30,31),(29,35),(28,32),(27,33),(26,31),(25,35),(24,32),(22,33),(21,32),(18,31),(17,35),(16,21),(15,33),(14,32),(13,21),(12,33),(9,35),(7,23),(6,35),(5,8),(3,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s400_a2511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s275 : SubRefuteFrom 664537575 INP_ALL 8 :=
  transportA [(26,27),(20,21),(11,29),(9,26),(8,9),(7,25),(6,24),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s260_a2779
abbrev Ls409 : List (ℕ × ℕ) := [(49404185518,9),(48330181485,9),(732695275,9),(664537575,9)]
abbrev Is409 : List W := mkInpwA 51266718703 4940892813 Ls409 INP_ALL
abbrev fs409 (k : ℕ) (s : St) : Bool := !noptF 51266718703 4940892813 46325825890 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs409 : List St := (Is409.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 10)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs409 : checkNodeS 51266718703 4940892813 46325825890 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 10 Ls409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os409 : rs409.all (fs409 10) = true := by decide +kernel
lemma s409 : SubRefuteFrom 51266718703 INP_ALL 10 := prove_submatAS cs409 (bc s408 (bc s386 (bc s260 (bc s275 ball_nil)))) os409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s410 : SubRefuteFrom 33806092255 INP_ALL 9 :=
  transportA [(31,35),(25,29),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254_a3955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s411 : SubRefuteFrom 23991510400 INP_ALL 6 :=
  transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,34),(27,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(16,34),(15,32),(12,31),(11,34),(10,34),(9,32),(6,31),(5,34),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121_a2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s413 : SubRefuteFrom 24696157632 INP_ALL 6 :=
  transportA [(33,34),(31,32),(29,34),(28,31),(27,32),(26,30),(25,34),(24,31),(23,30),(22,30),(21,30),(19,34),(18,30),(17,19),(16,18),(15,17),(14,15),(13,32),(12,16),(11,32),(10,14),(9,16),(8,14),(7,10),(6,34),(5,32),(4,8),(3,14),(2,32),(1,8),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s108 : SubRefuteFrom 117469632 INP_ALL 4 :=
  transportA [(25,26),(23,25),(22,26),(21,24),(20,25),(19,26),(12,26),(11,14),(10,13),(9,26),(7,14),(6,25),(5,7),(4,13),(3,25),(2,7),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s249 : SubRefuteFrom 22900901184 INP_ALL 4 :=
  transportA [(33,34),(31,34),(29,32),(27,34),(26,30),(25,26),(24,34),(23,32),(22,28),(21,24),(20,30),(19,26),(18,34),(17,32),(16,28),(15,34),(14,32),(13,28),(12,34),(11,32),(10,34),(9,28),(8,34),(7,10),(6,26),(5,32),(4,8),(3,26),(2,32),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26_a907
abbrev Ls414 : List (ℕ × ℕ) := [(23991510400,7),(24696157632,7),(117469632,5),(22900901184,5)]
abbrev Is414 : List W := mkInpwA 25082033600 4664149120 Ls414 INP_ALL
abbrev fs414 (k : ℕ) (s : St) : Bool := !noptF 25082033600 4664149120 20417884480 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs414 : List St := (Is414.sublists.filter (okRoot 0xffffffffffffffff 0x820820 0x8a2820 7)).map (fun l => ⟨0, Nat.sub 0x8a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs414 : checkNodeS 25082033600 4664149120 20417884480 0xffffffffffffffff 0x820820 0x8a2820 7 Ls414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os414 : rs414.all (fs414 7) = true := by decide +kernel
lemma s414 : SubRefuteFrom 25082033600 INP_ALL 7 := prove_submatAS cs414 (bc s411 (bc s413 (bc s108 (bc s249 ball_nil)))) os414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s416 : SubRefuteFrom 453097179 INP_ALL 7 :=
  transportA [(33,34),(31,34),(29,33),(28,32),(26,28),(25,32),(24,31),(23,31),(22,30),(21,29),(20,26),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,14),(9,25),(8,10),(7,8),(6,13),(4,10),(3,28),(2,4),(1,2),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s253_a1907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s373 : SubRefuteFrom 31138633565 INP_ALL 7 :=
  transportA [(25,28),(24,25),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s253_a1907
abbrev Ls417 : List (ℕ × ℕ) := [(117440967,6),(29127,6)]
abbrev Is417 : List W := mkInpwA 117469639 100679813 Ls417 INP_ALL
abbrev fs417 (k : ℕ) (s : St) : Bool := !noptF 117469639 100679813 16789826 0xfffffffff 0x820 k s.ls s.pz s.ws
abbrev rs417 : List St := (Is417.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs417 : checkNodeS 117469639 100679813 16789826 0xfffffffff 0x820 0x820 6 Ls417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os417 : rs417.all (fs417 6) = true := by decide +kernel
lemma s417 : SubRefuteFrom 117469639 INP_ALL 6 := prove_submatAS cs417 (bc s54 (bc s110 ball_nil)) os417
abbrev Ls418 : List (ℕ × ℕ) := [(33806092255,10),(32715696030,10),(25082033600,8),(453097179,8),(31138633565,8),(117469639,7),(95703,7)]
abbrev Is418 : List W := mkInpwA 33806219231 4664149661 Ls418 INP_ALL
abbrev fs418 (k : ℕ) (s : St) : Bool := !noptF 33806219231 4664149661 29142069570 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs418 : List St := (Is418.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2820 10)).map (fun l => ⟨0, Nat.sub 0x238e28a2820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs418 : checkNodeS 33806219231 4664149661 29142069570 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2820 10 Ls418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os418 : rs418.all (fs418 10) = true := by decide +kernel
lemma s418 : SubRefuteFrom 33806219231 INP_ALL 10 := prove_submatAS cs418 (bc s410 (bc s148 (bc s414 (bc s416 (bc s373 (bc s417 (bc s360 ball_nil))))))) os418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s424 : SubRefuteFrom 990101243 INP_ALL 9 :=
  transportA [(22,23),(21,23),(20,23),(18,19),(17,22),(16,21),(15,20),(14,19),(13,18),(12,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s272_a3803
lemma s414_a1526 : SubRefuteFrom 25082033600 (inpA 1526) 7 :=
  subRefuteFrom_mono (by decide +kernel) s414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s426 : SubRefuteFrom 29444015835 INP_ALL 7 :=
  transportA [(32,33),(31,34),(27,33),(26,33),(25,28),(24,34),(15,16),(14,15),(13,27),(12,33),(11,15),(10,25),(9,14),(8,13),(7,25),(6,31),(5,13),(4,12),(3,11),(2,8),(1,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s414_a1526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s428 : SubRefuteFrom 62159588985 INP_ALL 7 :=
  transportA [(34,35),(33,34),(32,33),(31,34),(29,33),(27,28),(26,33),(25,28),(24,34),(16,27),(15,16),(14,27),(13,27),(12,33),(11,15),(10,11),(9,14),(8,13),(7,29),(6,35),(5,13),(4,12),(3,8),(2,7),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s414_a1526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s432 : SubRefuteFrom 55616679987 INP_ALL 7 :=
  transportA [(27,29),(26,28),(23,29),(22,28),(21,25),(20,24),(19,29),(18,28),(15,25),(14,24),(11,29),(10,28),(9,25),(8,24),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s430_a3303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s434 : SubRefuteFrom 63250341946 INP_ALL 7 :=
  transportA [(32,33),(30,33),(28,29),(27,29),(26,28),(25,27),(24,25),(23,29),(22,28),(21,27),(20,25),(19,29),(18,28),(15,25),(14,27),(12,15),(11,29),(10,28),(9,25),(8,27),(7,25),(6,27),(2,3),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s430_a3303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s377 : SubRefuteFrom 44023585385 INP_ALL 6 :=
  transportA [(34,35),(32,35),(31,33),(29,35),(28,33),(27,30),(26,35),(25,33),(24,35),(21,33),(20,21),(19,35),(18,30),(17,20),(16,19),(15,18),(14,16),(13,14),(12,13),(10,11),(8,11),(7,11),(4,5),(2,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
abbrev Ls435 : List (ℕ × ℕ) := [(990101243,10),(29444015835,8),(62159588985,8),(54761045235,8),(55616679987,8),(63250341946,8),(11995710155,7),(44023585385,7)]
abbrev Is435 : List W := mkInpwA 64340868859 839061145 Ls435 INP_ALL
abbrev fs435 (k : ℕ) (s : St) : Bool := !noptF 64340868859 839061145 63501807714 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs435 : List St := (Is435.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a28a28a0 10)).map (fun l => ⟨0, Nat.sub 0x8e38a28a28a0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs435 : checkNodeS 64340868859 839061145 63501807714 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a28a28a0 10 Ls435 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os435 : rs435.all (fs435 10) = true := by decide +kernel
lemma s435 : SubRefuteFrom 64340868859 INP_ALL 10 := prove_submatAS cs435 (bc s424 (bc s426 (bc s428 (bc s430 (bc s432 (bc s434 (bc s74 (bc s377 ball_nil)))))))) os435
lemma s435_a3831 : SubRefuteFrom 64340868859 (inpA 3831) 10 :=
  subRefuteFrom_mono (by decide +kernel) s435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s443 : SubRefuteFrom 64356093691 INP_ALL 10 :=
  transportA [(22,23),(21,22),(20,21),(18,19),(17,23),(16,22),(15,21),(14,18),(13,19),(12,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s435_a3831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s407 : SubRefuteFrom 15036056462 INP_ALL 6 :=
  transportA [(31,32),(30,33),(29,31),(28,32),(27,33),(26,31),(25,32),(24,31),(19,20),(18,19),(6,8),(3,9),(2,7),(1,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s446 : SubRefuteFrom 15270937472 INP_ALL 6 :=
  transportA [(30,33),(29,32),(28,31),(27,31),(26,27),(25,32),(24,33),(23,25),(22,26),(21,27),(20,27),(19,20),(18,21),(17,25),(16,26),(15,27),(14,25),(13,26),(12,27),(11,25),(10,26),(9,25),(8,26),(7,26),(6,27),(5,9),(4,8),(3,7),(2,9),(1,8),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64_a731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s216 : SubRefuteFrom 23628088704 INP_ALL 5 :=
  transportA [(34,35),(31,33),(22,23),(19,21),(10,11),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12_a2858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s447 : SubRefuteFrom 28360310810 INP_ALL 5 :=
  transportA [(20,22),(19,22),(18,21),(17,19),(16,22),(15,21),(14,19),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s144_a1717
abbrev Ls448 : List (ℕ × ℕ) := [(32715573150,9),(511182750,8),(32723435550,8),(15036056462,7),(15270937472,7),(23628088704,6),(30072112896,6),(28360310810,6)]
abbrev Is448 : List W := mkInpwA 32723437470 4668262044 Ls448 INP_ALL
abbrev fs448 (k : ℕ) (s : St) : Bool := !noptF 32723437470 4668262044 28055175426 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs448 : List St := (Is448.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38e28a1860 9)).map (fun l => ⟨0, Nat.sub 0x8e38e28a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs448 : checkNodeS 32723437470 4668262044 28055175426 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38e28a1860 9 Ls448 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os448 : rs448.all (fs448 9) = true := by decide +kernel
lemma s448 : SubRefuteFrom 32723437470 INP_ALL 9 := prove_submatAS cs448 (bc s139 (bc s199 (bc s444 (bc s407 (bc s446 (bc s216 (bc s187 (bc s447 ball_nil)))))))) os448
abbrev Ls449 : List (ℕ × ℕ) := [(32723437470,10),(25087968727,10)]
abbrev Is449 : List W := mkInpwA 33814218719 4668262045 Ls449 INP_ALL
abbrev fs449 (k : ℕ) (s : St) : Bool := !noptF 33814218719 4668262045 29145956674 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs449 : List St := (Is449.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x820 10)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs449 : checkNodeS 33814218719 4668262045 29145956674 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x820 10 Ls449 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os449 : rs449.all (fs449 10) = true := by decide +kernel
lemma s449 : SubRefuteFrom 33814218719 INP_ALL 10 := prove_submatAS cs449 (bc s448 (bc s290 ball_nil)) os449
abbrev Ls450 : List (ℕ × ℕ) := [(25087968727,10),(664537575,9),(57996217782,9)]
abbrev Is450 : List W := mkInpwA 59992968695 5213523093 Ls450 INP_ALL
abbrev fs450 (k : ℕ) (s : St) : Bool := !noptF 59992968695 5213523093 54779445602 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs450 : List St := (Is450.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs450 : checkNodeS 59992968695 5213523093 54779445602 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 10 Ls450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os450 : rs450.all (fs450 10) = true := by decide +kernel
lemma s450 : SubRefuteFrom 59992968695 INP_ALL 10 := prove_submatAS cs450 (bc s290 (bc s275 (bc s395 ball_nil))) os450
lemma s382_a3883 : SubRefuteFrom 64440241980 (inpA 3883) 8 :=
  subRefuteFrom_mono (by decide +kernel) s382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s452 : SubRefuteFrom 654473703 INP_ALL 8 :=
  transportA [(34,35),(31,35),(30,34),(29,33),(28,32),(27,31),(26,30),(25,28),(24,27),(23,29),(22,25),(21,26),(20,26),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,16),(12,15),(10,29),(9,17),(7,10),(6,9),(5,8),(4,26),(3,14),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s382_a3883
abbrev Ls453 : List (ℕ × ℕ) := [(654473703,9),(41876093415,9)]
abbrev Is453 : List W := mkInpwA 42530404839 4932651141 Ls453 INP_ALL
abbrev fs453 (k : ℕ) (s : St) : Bool := !noptF 42530404839 4932651141 37597753698 0xfffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs453 : List St := (Is453.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820 0x820 9)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs453 : checkNodeS 42530404839 4932651141 37597753698 0xfffffffffffffffffffffffff 0x820 0x820 9 Ls453 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os453 : rs453.all (fs453 9) = true := by decide +kernel
lemma s453 : SubRefuteFrom 42530404839 INP_ALL 9 := prove_submatAS cs453 (bc s452 (bc s403 ball_nil)) os453
lemma s453_a2551 : SubRefuteFrom 42530404839 (inpA 2551) 9 :=
  subRefuteFrom_mono (by decide +kernel) s453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s454 : SubRefuteFrom 65514246013 INP_ALL 9 :=
  transportA [(33,34),(31,33),(29,34),(24,34),(23,26),(22,25),(21,24),(20,33),(19,33),(18,20),(17,33),(16,20),(15,20),(14,20),(13,21),(12,33),(10,13),(9,12),(7,23),(6,35),(5,8),(4,7),(3,20),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s453_a2551
abbrev Ls455 : List (ℕ × ℕ) := [(771943342,9),(783813550,9)]
abbrev Is455 : List W := mkInpwA 784001966 646072972 Ls455 INP_ALL
abbrev fs455 (k : ℕ) (s : St) : Bool := !noptF 784001966 646072972 137928994 0x7ffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs455 : List St := (Is455.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820 0x820 9)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs455 : checkNodeS 784001966 646072972 137928994 0x7ffffffffffffffffffffffff 0x820 0x820 9 Ls455 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os455 : rs455.all (fs455 9) = true := by decide +kernel
lemma s455 : SubRefuteFrom 784001966 INP_ALL 9 := prove_submatAS cs455 (bc s127 (bc s195 ball_nil)) os455
abbrev Ls456 : List (ℕ × ℕ) := [(664537575,9),(162279,8)]
abbrev Is456 : List W := mkInpwA 664697319 646072453 Ls456 INP_ALL
abbrev fs456 (k : ℕ) (s : St) : Bool := !noptF 664697319 646072453 18624866 0xfffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs456 : List St := (Is456.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820 0x860 9)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs456 : checkNodeS 664697319 646072453 18624866 0xfffffffffffffffffffffffff 0x820 0x860 9 Ls456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os456 : rs456.all (fs456 9) = true := by decide +kernel
lemma s456 : SubRefuteFrom 664697319 INP_ALL 9 := prove_submatAS cs456 (bc s275 (bc s359 ball_nil)) os456
lemma s456_a2527 : SubRefuteFrom 664697319 (inpA 2527) 9 :=
  subRefuteFrom_mono (by decide +kernel) s456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s457 : SubRefuteFrom 66588250046 INP_ALL 9 :=
  transportA [(34,35),(33,34),(32,35),(31,35),(30,33),(29,32),(28,34),(27,31),(26,35),(25,33),(24,34),(22,33),(21,32),(18,31),(17,33),(16,32),(15,32),(14,32),(13,21),(12,33),(10,13),(9,12),(7,23),(6,35),(5,8),(4,6),(3,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s456_a2527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s286 : SubRefuteFrom 25087968704 INP_ALL 7 :=
  transportA [(34,35),(33,35),(32,33),(28,32),(27,32),(26,28),(25,26),(24,25),(23,32),(22,26),(21,28),(20,31),(19,28),(18,20),(17,22),(16,25),(15,32),(14,26),(13,19),(12,31),(11,28),(10,28),(9,20),(8,32),(7,22),(6,34),(5,8),(4,26),(3,20),(2,32),(1,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s430_a3303
abbrev Ls462 : List (ℕ × ℕ) := [(25087968704,8),(251720640,7),(30064887552,6),(30072112896,6)]
abbrev Is462 : List W := mkInpwA 33814345664 4668343936 Ls462 INP_ALL
abbrev fs462 (k : ℕ) (s : St) : Bool := !noptF 33814345664 4668343936 29146001728 0x3fffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs462 : List St := (Is462.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820 0x8e38a1 9)).map (fun l => ⟨0, Nat.sub 0x8e38a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cs462 : checkNodeS 33814345664 4668343936 29146001728 0x3fffffffffffffffffffffffffffffffffffff 0x820820 0x8e38a1 9 Ls462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os462 : rs462.all (fs462 9) = true := by decide +kernel
lemma s462 : SubRefuteFrom 33814345664 INP_ALL 9 := prove_submatAS cs462 (bc s286 (bc s109 (bc s143 (bc s187 ball_nil)))) os462
abbrev LFT_1 : List (ℕ × ℕ) := [(1056444350,11),(48330365805,11)]
abbrev IFT_1 : List W := mkInpwA 68719476735 5213736605 LFT_1 (inpA 2047)
abbrev fFT_1 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_1 : List St := (IFT_1.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a2 13 l)).map (fun l => ⟨0, Nat.sub 0x8a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_1 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a2 13 LFT_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_1 : rFT_1.all (fFT_1 13) = true := by decide +kernel
lemma FT_1 : RootFree 68719476735 (inpA 2047) 13 [] := prove_rootFreeS cFT_1 (bc s4 (bc s14 ball_nil)) oFT_1
abbrev LFT_3 : List (ℕ × ℕ) := [(16357786575,10),(255591375,10),(654473703,10)]
abbrev IFT_3 : List W := mkInpwA 68719476735 5213736605 LFT_3 (inpA 3967)
abbrev fFT_3 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rFT_3 : List St := (IFT_3.sublists.filter (fun l => reqIn 68719476735 [34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 0x238e3 13 l)).map (fun l => ⟨0, Nat.sub 0x238e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_3 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820 0x238e3 13 LFT_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_3 : rFT_3.all (fFT_3 13) = true := by decide +kernel
lemma FT_3 : RootFree 68719476735 (inpA 3967) 13 [34905131040] := prove_rootFreeS cFT_3 (bc s23 (bc s30 (bc s39 ball_nil))) oFT_3
abbrev LFT_5 : List (ℕ × ℕ) := [(50176125870,12)]
abbrev IFT_5 : List W := mkInpwA 68719476735 5213736605 LFT_5 (inpA 3839)
abbrev fFT_5 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_5 : List St := (IFT_5.sublists.filter (fun l => reqIn 68719476735 [2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 13 l)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_5 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x21 13 LFT_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_5 : rFT_5.all (fFT_5 13) = true := by decide +kernel
lemma FT_5 : RootFree 68719476735 (inpA 3839) 13 [2181570690,34905131040] := prove_rootFreeS cFT_5 (bc s53 ball_nil) oFT_5
abbrev LFT_7 : List (ℕ × ℕ) := [(51266718703,12),(788724719,11)]
abbrev IFT_7 : List W := mkInpwA 68719476735 5213736605 LFT_7 (inpA 4031)
abbrev fFT_7 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_7 : List St := (IFT_7.sublists.filter (fun l => reqIn 68719476735 [4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a1 13 l)).map (fun l => ⟨0, Nat.sub 0x8a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_7 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8a1 13 LFT_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_7 : rFT_7.all (fFT_7 13) = true := by decide +kernel
lemma FT_7 : RootFree 68719476735 (inpA 4031) 13 [4363141380,2181570690,34905131040] := prove_rootFreeS cFT_7 (bc s103 (bc s117 ball_nil)) oFT_7
abbrev LFT_9 : List (ℕ × ℕ) := [(67612438462,12),(783813550,10)]
abbrev IFT_9 : List W := mkInpwA 68719476735 5213736605 LFT_9 (inpA 3583)
abbrev fFT_9 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rFT_9 : List St := (IFT_9.sublists.filter (fun l => reqIn 68719476735 [1090785345,4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e1 13 l)).map (fun l => ⟨0, Nat.sub 0x8e1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_9 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820 0x8e1 13 LFT_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_9 : rFT_9.all (fFT_9 13) = true := by decide +kernel
lemma FT_9 : RootFree 68719476735 (inpA 3583) 13 [1090785345,4363141380,2181570690,34905131040] := prove_rootFreeS cFT_9 (bc s173 (bc s177 ball_nil)) oFT_9
abbrev LFT_11 : List (ℕ × ℕ) := [(65446874940,11)]
abbrev IFT_11 : List W := mkInpwA 68719476735 5213736605 LFT_11 (inpA 4063)
abbrev fFT_11 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_11 : List St := (IFT_11.sublists.filter (fun l => reqIn 68719476735 [8726282760,1090785345,4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 l)).map (fun l => ⟨0, Nat.sub 0x22 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_11 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 13 LFT_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_11 : rFT_11.all (fFT_11 13) = true := by decide +kernel
lemma FT_11 : RootFree 68719476735 (inpA 4063) 13 [8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeS cFT_11 (bc s182 ball_nil) oFT_11
abbrev LFT_13 : List (ℕ × ℕ) := [(64440241980,10)]
abbrev IFT_13 : List W := mkInpwA 68719476735 5213736605 LFT_13 (inpA 4087)
abbrev fFT_13 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_13 : List St := (IFT_13.sublists.filter (fun l => reqIn 68719476735 [67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 13 l)).map (fun l => ⟨0, Nat.sub 0x23 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_13 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x23 13 LFT_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_13 : rFT_13.all (fFT_13 13) = true := by decide +kernel
lemma FT_13 : RootFree 68719476735 (inpA 4087) 13 [67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeS cFT_13 (bc s190 ball_nil) oFT_13
abbrev LFT_15 : List (ℕ × ℕ) := [(68719218687,13)]
abbrev IFT_15 : List W := mkInpwA 68719476735 5213736605 LFT_15 (inpA 4079)
abbrev fFT_15 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_15 : List St := (IFT_15.sublists.filter (fun l => reqIn 68719476735 [16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 13 l)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_15 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 13 LFT_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_15 : rFT_15.all (fFT_15 13) = true := by decide +kernel
lemma FT_15 : RootFree 68719476735 (inpA 4079) 13 [16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeS cFT_15 (bc s294 ball_nil) oFT_15
abbrev LFT_17 : List (ℕ × ℕ) := [(1073741823,13)]
abbrev IFT_17 : List W := mkInpwA 68719476735 5213736605 LFT_17 (inpA 3071)
abbrev fFT_17 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rFT_17 : List St := (IFT_17.sublists.filter (fun l => reqIn 68719476735 [1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 13 l)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_17 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 13 LFT_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_17 : rFT_17.all (fFT_17 13) = true := by decide +kernel
lemma FT_17 : RootFree 68719476735 (inpA 3071) 13 [1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeS cFT_17 (bc s368 ball_nil) oFT_17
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
    
abbrev LFT_18 : List (ℕ × ℕ) := [(65514495869,11),(66588503998,11),(59070447095,11),(67612438462,11),(51266718703,11),(33806219231,11),(64340868859,11),(64356093691,11),(33814218719,11),(59992968695,11),(42530404839,10),(65514246013,10),(784001966,10),(664697319,10),(66588250046,10),(67628433470,10),(33814345664,10)]
abbrev fFT_18 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_18 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x238e38e38e38a28a28a28a28a2 13 LFT_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cFT_18_0 : checkNodeS 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
abbrev IFT_18_m4088 : List W := mkInpwA 68719476735 5213736605 [] (inpA 4088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4088 : (let inpw := IFT_18_m4088; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4088 : RootFree 68719476735 (inpA 4088) 13 [17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4088
abbrev IFT_18_m4092 : List W := mkInpwA 68719476735 5213736605 [] (inpA 4092)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4092 : (let inpw := IFT_18_m4092; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4092_r10 : RootFree 68719476735 (inpA 4092) 13 [258048,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4092
lemma FT_18_s4092 : RootFree 68719476735 (inpA 4092) 13 [17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4088 FT_18_s4092_r10
abbrev IFT_18_m4090 : List W := mkInpwA 68719476735 5213736605 [] (inpA 4090)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4090 : (let inpw := IFT_18_m4090; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4090 : RootFree 68719476735 (inpA 4090) 13 [4032,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4090
abbrev IFT_18_m4094 : List W := mkInpwA 68719476735 5213736605 LFT_18 (inpA 4094)
lemma s462_a4094 : SubRefuteFrom 33814345664 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s462
lemma s461_a4094 : SubRefuteFrom 67628433470 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s461
lemma s457_a4094 : SubRefuteFrom 66588250046 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s457
lemma s456_a4094 : SubRefuteFrom 664697319 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s456
lemma s455_a4094 : SubRefuteFrom 784001966 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s455
lemma s454_a4094 : SubRefuteFrom 65514246013 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s454
lemma s453_a4094 : SubRefuteFrom 42530404839 (inpA 4094) 9 :=
  subRefuteFrom_mono (by decide +kernel) s453
lemma s450_a4094 : SubRefuteFrom 59992968695 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s450
lemma s449_a4094 : SubRefuteFrom 33814218719 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s443_a4094 : SubRefuteFrom 64356093691 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s443
lemma s435_a4094 : SubRefuteFrom 64340868859 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s435
lemma s418_a4094 : SubRefuteFrom 33806219231 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s418
lemma s409_a4094 : SubRefuteFrom 51266718703 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s409
lemma s405_a4094 : SubRefuteFrom 67612438462 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s405
lemma s404_a4094 : SubRefuteFrom 59070447095 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s404
lemma s396_a4094 : SubRefuteFrom 66588503998 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s396
lemma s387_a4094 : SubRefuteFrom 65514495869 (inpA 4094) 10 :=
  subRefuteFrom_mono (by decide +kernel) s387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4094 : (let inpw := IFT_18_m4094; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x238e38e38e38a28a28a28a28a2 13 inpw then !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 13 0 (Nat.sub 0x238e38e38e38a28a28a28a28a2 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4094_r11 : RootFree 68719476735 (inpA 4094) 13 [258048,4032,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactReq cFT_18 (bc s387_a4094 (bc s396_a4094 (bc s404_a4094 (bc s405_a4094 (bc s409_a4094 (bc s418_a4094 (bc s435_a4094 (bc s443_a4094 (bc s449_a4094 (bc s450_a4094 (bc s453_a4094 (bc s454_a4094 (bc s455_a4094 (bc s456_a4094 (bc s457_a4094 (bc s461_a4094 (bc s462_a4094 ball_nil))))))))))))))))) (by decide +kernel) oFT_18_m4094
lemma FT_18_s4094_r10 : RootFree 68719476735 (inpA 4094) 13 [4032,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4090 FT_18_s4094_r11
lemma FT_18_s4094 : RootFree 68719476735 (inpA 4094) 13 [17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 4032 (by decide +kernel) FT_18_s4092 FT_18_s4094_r10
abbrev IFT_18_m4089 : List W := mkInpwA 68719476735 5213736605 [] (inpA 4089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4089 : (let inpw := IFT_18_m4089; if okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 inpw then !noptF 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 13 0 (Nat.sub 0 (sumC inpw)) inpw else true) = true := by decide +kernel
lemma FT_18_s4089 : RootFree 68719476735 (inpA 4089) 13 [63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactReq cFT_18_0 ball_nil (by decide +kernel) oFT_18_m4089
abbrev IFT_18_m4093 : List W := mkInpwA 68719476735 5213736605 LFT_18 (inpA 4093)
lemma s462_a4093 : SubRefuteFrom 33814345664 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s462
lemma s461_a4093 : SubRefuteFrom 67628433470 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s461
lemma s457_a4093 : SubRefuteFrom 66588250046 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s457
lemma s456_a4093 : SubRefuteFrom 664697319 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s456
lemma s455_a4093 : SubRefuteFrom 784001966 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s455
lemma s454_a4093 : SubRefuteFrom 65514246013 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s454
lemma s453_a4093 : SubRefuteFrom 42530404839 (inpA 4093) 9 :=
  subRefuteFrom_mono (by decide +kernel) s453
lemma s450_a4093 : SubRefuteFrom 59992968695 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s450
lemma s449_a4093 : SubRefuteFrom 33814218719 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s443_a4093 : SubRefuteFrom 64356093691 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s443
lemma s435_a4093 : SubRefuteFrom 64340868859 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s435
lemma s418_a4093 : SubRefuteFrom 33806219231 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s418
lemma s409_a4093 : SubRefuteFrom 51266718703 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s409
lemma s405_a4093 : SubRefuteFrom 67612438462 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s405
lemma s404_a4093 : SubRefuteFrom 59070447095 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s404
lemma s396_a4093 : SubRefuteFrom 66588503998 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s396
lemma s387_a4093 : SubRefuteFrom 65514495869 (inpA 4093) 10 :=
  subRefuteFrom_mono (by decide +kernel) s387
abbrev KFT_18_m4093 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 12 ⟨0, Nat.sub 0x238e38e38e38a28a28a28a28a2 (sumC IFT_18_m4093), IFT_18_m4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4093_0 : (KFT_18_m4093.take 10).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4093_1 : (KFT_18_m4093.drop 10).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4093 : KFT_18_m4093.all (fFT_18 12) = true :=
  all_first KFT_18_m4093 (fFT_18 12) 10 jFT_18_m4093_0 jFT_18_m4093_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4093 : !isGoalW 5213736605 IFT_18_m4093 = true := by decide +kernel
lemma FT_18_s4093_r11 : RootFree 68719476735 (inpA 4093) 13 [258048,63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s387_a4093 (bc s396_a4093 (bc s404_a4093 (bc s405_a4093 (bc s409_a4093 (bc s418_a4093 (bc s435_a4093 (bc s443_a4093 (bc s449_a4093 (bc s450_a4093 (bc s453_a4093 (bc s454_a4093 (bc s455_a4093 (bc s456_a4093 (bc s457_a4093 (bc s461_a4093 (bc s462_a4093 ball_nil))))))))))))))))) (by decide +kernel) gFT_18_m4093 oFT_18_m4093
lemma FT_18_s4093 : RootFree 68719476735 (inpA 4093) 13 [63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4089 FT_18_s4093_r11
abbrev IFT_18_m4091 : List W := mkInpwA 68719476735 5213736605 LFT_18 (inpA 4091)
lemma s462_a4091 : SubRefuteFrom 33814345664 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s462
lemma s461_a4091 : SubRefuteFrom 67628433470 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s461
lemma s457_a4091 : SubRefuteFrom 66588250046 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s457
lemma s456_a4091 : SubRefuteFrom 664697319 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s456
lemma s455_a4091 : SubRefuteFrom 784001966 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s455
lemma s454_a4091 : SubRefuteFrom 65514246013 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s454
lemma s453_a4091 : SubRefuteFrom 42530404839 (inpA 4091) 9 :=
  subRefuteFrom_mono (by decide +kernel) s453
lemma s450_a4091 : SubRefuteFrom 59992968695 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s450
lemma s449_a4091 : SubRefuteFrom 33814218719 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s449
lemma s443_a4091 : SubRefuteFrom 64356093691 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s443
lemma s435_a4091 : SubRefuteFrom 64340868859 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s435
lemma s418_a4091 : SubRefuteFrom 33806219231 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s418
lemma s409_a4091 : SubRefuteFrom 51266718703 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s409
lemma s405_a4091 : SubRefuteFrom 67612438462 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s405
lemma s404_a4091 : SubRefuteFrom 59070447095 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s404
lemma s396_a4091 : SubRefuteFrom 66588503998 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s396
lemma s387_a4091 : SubRefuteFrom 65514495869 (inpA 4091) 10 :=
  subRefuteFrom_mono (by decide +kernel) s387
abbrev KFT_18_m4091 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 12 ⟨0, Nat.sub 0x238e38e38e38a28a28a28a28a2 (sumC IFT_18_m4091), IFT_18_m4091⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_0 : (KFT_18_m4091.take 2).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_1 : ((KFT_18_m4091.drop 2).take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_2 : ((KFT_18_m4091.drop 6).take 3).all (fFT_18 12) = true := by decide +kernel
abbrev Hx5 : List St := ((KFT_18_m4091.drop 9).take 1)
abbrev Cx5 : List St := (Hx5.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx5 : Cx5.all (fFT_18 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx5 : Hx5.all (fun s => !isGoalW 5213736605 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex5 : Hx5.all (fFT_18 12) = true :=
  expand_refute 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9 Hx5 gx5 hx5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_4 : ((KFT_18_m4091.drop 10).take 5).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_5 : ((KFT_18_m4091.drop 15).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_6 : ((KFT_18_m4091.drop 16).take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_7 : ((KFT_18_m4091.drop 19).take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_8 : ((KFT_18_m4091.drop 23).take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_9 : ((KFT_18_m4091.drop 27).take 1).all (fFT_18 12) = true := by decide +kernel
abbrev Hx6 : List St := ((KFT_18_m4091.drop 28).take 1)
abbrev Cx6 : List St := (Hx6.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx6 : Cx6.all (fFT_18 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx6 : Hx6.all (fun s => !isGoalW 5213736605 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex6 : Hx6.all (fFT_18 12) = true :=
  expand_refute 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9 Hx6 gx6 hx6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_11 : ((KFT_18_m4091.drop 29).take 4).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_12 : ((KFT_18_m4091.drop 33).take 3).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4091_13 : (KFT_18_m4091.drop 36).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4091 : KFT_18_m4091.all (fFT_18 12) = true :=
  all_first KFT_18_m4091 (fFT_18 12) 2 jFT_18_m4091_0 (all_next KFT_18_m4091 (fFT_18 12) 2 4 jFT_18_m4091_1 (all_next KFT_18_m4091 (fFT_18 12) 6 3 jFT_18_m4091_2 (all_next KFT_18_m4091 (fFT_18 12) 9 1 ex5 (all_next KFT_18_m4091 (fFT_18 12) 10 5 jFT_18_m4091_4 (all_next KFT_18_m4091 (fFT_18 12) 15 1 jFT_18_m4091_5 (all_next KFT_18_m4091 (fFT_18 12) 16 3 jFT_18_m4091_6 (all_next KFT_18_m4091 (fFT_18 12) 19 4 jFT_18_m4091_7 (all_next KFT_18_m4091 (fFT_18 12) 23 4 jFT_18_m4091_8 (all_next KFT_18_m4091 (fFT_18 12) 27 1 jFT_18_m4091_9 (all_next KFT_18_m4091 (fFT_18 12) 28 1 ex6 (all_next KFT_18_m4091 (fFT_18 12) 29 4 jFT_18_m4091_11 (all_next KFT_18_m4091 (fFT_18 12) 33 3 jFT_18_m4091_12 jFT_18_m4091_13))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4091 : !isGoalW 5213736605 IFT_18_m4091 = true := by decide +kernel
lemma FT_18_s4091 : RootFree 68719476735 (inpA 4091) 13 [4032,63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s387_a4091 (bc s396_a4091 (bc s404_a4091 (bc s405_a4091 (bc s409_a4091 (bc s418_a4091 (bc s435_a4091 (bc s443_a4091 (bc s449_a4091 (bc s450_a4091 (bc s453_a4091 (bc s454_a4091 (bc s455_a4091 (bc s456_a4091 (bc s457_a4091 (bc s461_a4091 (bc s462_a4091 ball_nil))))))))))))))))) (by decide +kernel) gFT_18_m4091 oFT_18_m4091
abbrev IFT_18_m4095 : List W := mkInpwA 68719476735 5213736605 LFT_18 INP_ALL
abbrev KFT_18_m4095 : List St := kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 12 ⟨0, Nat.sub 0x238e38e38e38a28a28a28a28a2 (sumC IFT_18_m4095), IFT_18_m4095⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_0 : (KFT_18_m4095.take 11).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_1 : ((KFT_18_m4095.drop 11).take 4).all (fFT_18 12) = true := by decide +kernel
abbrev Hx7 : List St := ((KFT_18_m4095.drop 15).take 1)
abbrev Cx7 : List St := (Hx7.flatMap (kidsL 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx7 : Cx7.all (fFT_18 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx7 : Hx7.all (fun s => !isGoalW 5213736605 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex7 : Hx7.all (fFT_18 12) = true :=
  expand_refute 68719476735 5213736605 63505740130 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9 Hx7 gx7 hx7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_3 : ((KFT_18_m4095.drop 16).take 9).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_4 : ((KFT_18_m4095.drop 25).take 1).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jFT_18_m4095_5 : (KFT_18_m4095.drop 26).all (fFT_18 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oFT_18_m4095 : KFT_18_m4095.all (fFT_18 12) = true :=
  all_first KFT_18_m4095 (fFT_18 12) 11 jFT_18_m4095_0 (all_next KFT_18_m4095 (fFT_18 12) 11 4 jFT_18_m4095_1 (all_next KFT_18_m4095 (fFT_18 12) 15 1 ex7 (all_next KFT_18_m4095 (fFT_18 12) 16 9 jFT_18_m4095_3 (all_next KFT_18_m4095 (fFT_18 12) 25 1 jFT_18_m4095_4 jFT_18_m4095_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gFT_18_m4095 : !isGoalW 5213736605 IFT_18_m4095 = true := by decide +kernel
lemma FT_18_s4095_r12 : RootFree 68719476735 INP_ALL 13 [258048,4032,63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] := prove_rootFreeExactStep1Req (k := 10) cFT_18 (bc s387 (bc s396 (bc s404 (bc s405 (bc s409 (bc s418 (bc s435 (bc s443 (bc s449 (bc s450 (bc s453 (bc s454 (bc s455 (bc s456 (bc s457 (bc s461 (bc s462 ball_nil))))))))))))))))) (by decide +kernel) gFT_18_m4095 oFT_18_m4095
lemma FT_18_s4095_r11 : RootFree 68719476735 INP_ALL 13 [4032,63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 258048 (by decide +kernel) FT_18_s4091 FT_18_s4095_r12
lemma FT_18_s4095_r10 : RootFree 68719476735 INP_ALL 13 [63,17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 4032 (by decide +kernel) FT_18_s4093 FT_18_s4095_r11
lemma FT_18 : RootFree 68719476735 INP_ALL 13 [17452565520,1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 63 (by decide +kernel) FT_18_s4094 FT_18_s4095_r10
lemma tT_16 : RootFree 68719476735 INP_ALL 13 [1056964608,16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 17452565520 (by decide +kernel) FT_17 FT_18
lemma tT_14 : RootFree 68719476735 INP_ALL 13 [16515072,67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 1056964608 (by decide +kernel) FT_15 tT_16
lemma tT_12 : RootFree 68719476735 INP_ALL 13 [67645734912,8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 16515072 (by decide +kernel) FT_13 tT_14
lemma tT_10 : RootFree 68719476735 INP_ALL 13 [8726282760,1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 67645734912 (by decide +kernel) FT_11 tT_12
lemma tT_8 : RootFree 68719476735 INP_ALL 13 [1090785345,4363141380,2181570690,34905131040] :=
  rootFree_split 8726282760 (by decide +kernel) FT_9 tT_10
lemma tT_6 : RootFree 68719476735 INP_ALL 13 [4363141380,2181570690,34905131040] :=
  rootFree_split 1090785345 (by decide +kernel) FT_7 tT_8
lemma tT_4 : RootFree 68719476735 INP_ALL 13 [2181570690,34905131040] :=
  rootFree_split 4363141380 (by decide +kernel) FT_5 tT_6
lemma tT_2 : RootFree 68719476735 INP_ALL 13 [34905131040] :=
  rootFree_split 2181570690 (by decide +kernel) FT_3 tT_4
lemma tT_0 : RootFree 68719476735 INP_ALL 13 [] :=
  rootFree_split 34905131040 (by decide +kernel) FT_1 tT_2
lemma main_refute : SubRefute CELL_FULL 13 := subRefute_of_all (subRefuteFrom_of_rootFree tT_0)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (5213736605 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124771__k14_aux


namespace PEqualNP.Outside.V_meta_124771__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.and, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
lemma single : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide
end PEqualNP.Outside.V_meta_124771__k14.Wit

open PEqualNP.Outside.V_meta_124771__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124771__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5213736605 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5213736605 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, single, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124771__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
