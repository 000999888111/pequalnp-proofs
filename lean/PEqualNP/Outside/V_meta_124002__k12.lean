import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

/- The live-trace completeness argument and packed evaluator below adapt foudress’s
proof for L-meta-124003 in open-goat/pequalnp-proofs (Apache-2.0, PR 136001).
The target, witness, restricted-input arguments, and certificates here are for L-meta-124002. -/

namespace PEqualNP.Outside.V_meta_124002__k12_aux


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

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 23776751

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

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
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (23776751 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


def inputWord (tt lo hi a b : Nat) : W :=
  let split := lo ^^^ hi
  ⟨tt, lo, hi, lo &&& split, split, a, b, a ||| b⟩

structure Job where
  mask : Nat
  target : Nat
  pairMask : Nat
  guard : Nat
  initial : Nat
  budget : Nat
  minors : List (Nat × Nat)
  inputs : List W

def Job.basic (j : Job) : Bool :=
  checkNode j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.initial j.budget j.minors j.inputs

def Job.roots (j : Job) : List St :=
  (j.inputs.sublists.filter (okRoot j.pairMask j.guard j.initial j.budget)).map
    (fun l => ⟨0, Nat.sub j.initial (sumC l), l⟩)

def Job.closed (j : Job) (s : St) : Bool :=
  !noptF j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.budget s.ls s.pz s.ws

theorem checkedJob (j : Job) (ready : j.basic = true)
    (lower : ∀ p ∈ j.minors, SubRefute p.1 (p.2 - 1))
    (closed : j.roots.all j.closed = true) : SubRefute j.mask j.budget :=
  prove_submat ready lower closed

def exchangeWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ (2^i ||| 2^j)

def exchangeIndex (i j k : Nat) : Nat := if k = i then j else if k = j then i else k

theorem exchangeBit (i j w k : Nat) :
    (exchangeWord i j w).testBit k = w.testBit (exchangeIndex i j k) := by
  by_cases e : i = j
  · subst j
    by_cases h : k = i <;> simp [exchangeWord, exchangeIndex, h]
  · by_cases a : k = i
    · subst k
      cases h : w.testBit i <;> cases q : w.testBit j <;>
        simp [exchangeWord, exchangeIndex, e, Ne.symm e, h, q, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    · by_cases b : k = j
      · subst k
        cases h : w.testBit i <;> cases q : w.testBit j <;>
          simp [exchangeWord, exchangeIndex, e, Ne.symm e, h, q, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
      · by_cases t : w.testBit i = w.testBit j <;>
          simp [exchangeWord, exchangeIndex, a, b, Ne.symm a, Ne.symm b, t, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]

theorem exchangeTwice (i j w : Nat) : exchangeWord i j (exchangeWord i j w) = w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [exchangeBit, exchangeBit]
  by_cases a : k = i
  · subst k
    by_cases b : i = j <;> simp [exchangeIndex, b, eq_comm]
  · by_cases b : k = j
    · subst k
      simp [exchangeIndex, a]
    · simp [exchangeIndex, a, b]

structure WordAction where
  run : Nat → Nat
  inj : Function.Injective run
  zero : run 0 = 0
  band : ∀ a b, run (a &&& b) = run a &&& run b
  bor : ∀ a b, run (a ||| b) = run a ||| run b
  bxor : ∀ a b, run (a ^^^ b) = run a ^^^ run b

def exchangeAction (i j : Nat) : WordAction where
  run := exchangeWord i j
  inj := fun {a b} h => by simpa only [exchangeTwice] using congrArg (exchangeWord i j) h
  zero := by simp [exchangeWord]
  band := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_and]
  bor := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_or]
  bxor := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_xor]

def seqAction (qs : List (Nat × Nat)) : WordAction :=
  match qs with
  | [] => ⟨id, fun {_ _} h => h, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | (i,j)::xs =>
    let a := exchangeAction i j
    let b := seqAction xs
    ⟨fun w => b.run (a.run w), b.inj.comp a.inj, by rw [a.zero,b.zero],
      fun u v => by rw [a.band,b.band], fun u v => by rw [a.bor,b.bor],
      fun u v => by rw [a.bxor,b.bxor]⟩

theorem actionBuild (f : WordAction) (M t : Nat) {k : Nat} {av : Finset Nat}
    (h : build (bopM M) (uopM M) t k av) :
    build (bopM (f.run M)) (uopM (f.run M)) (f.run t) k (av.image f.run) := by
  induction k generalizing av with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, fun e => hab (f.inj e), f.run z, ?_, ?_⟩)
      · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        obtain ⟨op, hz0, hzM⟩ := hz
        refine ⟨?_, fun e => hz0 (f.inj (e.trans f.zero.symm)), fun e => hzM (f.inj e)⟩
        rcases op with e | e
        · exact Or.inl ((congrArg f.run e).trans (f.band a b))
        · exact Or.inr ((congrArg f.run e).trans (f.bor a b))
      · simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ ha, f.run z, ?_, ?_⟩)
      · simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
        obtain ⟨op,hz0,hzM⟩ := hz
        exact ⟨(congrArg f.run op).trans (f.bxor M a), fun e => hz0 (f.inj (e.trans f.zero.symm)), fun e => hzM (f.inj e)⟩
      · simpa only [Finset.image_insert] using ih tail

theorem equivalentSub {M R k : Nat} (moves : List (Nat × Nat)) (old : SubRefute R k)
    (hm : (seqAction moves).run M = R)
    (ht : (seqAction moves).run (TARGET_FULL &&& M) = TARGET_FULL &&& R)
    (hs : (avM M).image (seqAction moves).run = avM R) : SubRefute M k := by
  intro h
  apply old
  simpa only [hm,ht,hs] using actionBuild (seqAction moves) M (TARGET_FULL &&& M) h

namespace Restricted
section
variable (bank : List Nat)
def avM (M : ℕ) : Finset ℕ := (bank.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM bank M)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  bank.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (bank.map (fun x => Nat.land x M)).contains w.tt)

def covered (M : Nat) (bans : List (List Nat)) (ws : List W) : Bool :=
  bans.any (fun b => ws.all (fun w => decide (w.tt ∈ avM b M)))

theorem prove_with (bans : List (List Nat)) {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode bank M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute bank p.1 (p.2 - 1))
    (hBan : ∀ b ∈ bans, SubRefute b M K)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => covered M bans s.ws || !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute bank M K := by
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM bank p.1) := by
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
  have hinv_l : LaneInv (avM bank) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM bank (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  by_cases lifted : covered M bans l = true
  · obtain ⟨b, hb, hl⟩ := List.any_eq_true.mp lifted
    have subset : (l.map W.tt).toFinset ⊆ avM b M := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact of_decide_eq_true (List.all_eq_true.mp hl w hw)
    have built := build_mono (build_subset (liveTrace_to_build htr') subset) hzs_le
    rw [ht_eq] at built
    exact (hBan b hb) built
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change covered M bans l || !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  have un : covered M bans l = false := Bool.eq_false_iff.mpr lifted
  simp only [un, Bool.false_or] at h2
  rw [h1] at h2; exact Bool.noConfusion h2


def closeWith (j : Job) (bans : List (List Nat)) (s : St) : Bool :=
  covered j.mask bans s.ws || j.closed s

theorem jobWith (j : Job) (bans : List (List Nat))
    (ready : checkNode bank j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.initial j.budget j.minors j.inputs = true)
    (lower : ∀ p ∈ j.minors, SubRefute bank p.1 (p.2 - 1))
    (known : ∀ b ∈ bans, SubRefute b j.mask j.budget)
    (closed : j.roots.all (closeWith j bans) = true) : SubRefute bank j.mask j.budget :=
  prove_with bank bans ready lower known closed

theorem smaller {M k n : Nat} (h : SubRefute bank M n) (le : k ≤ n) : SubRefute bank M k :=
  fun e => h (build_mono e le)

theorem equivalent (oldBank : List Nat) {M R k : Nat} (moves : List (Nat × Nat)) (old : SubRefute oldBank R k)
    (hm : (seqAction moves).run M = R)
    (ht : (seqAction moves).run (TARGET_FULL &&& M) = TARGET_FULL &&& R)
    (hs : (avM bank M).image (seqAction moves).run = avM oldBank R) : SubRefute bank M k := by
  intro h
  apply old
  simpa only [hm,ht,hs] using actionBuild (seqAction moves) M (TARGET_FULL &&& M) h

end
end Restricted

def implicitBank : List Nat := [31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

theorem removeDuplicateRows (low0 : SubRefute 0x1ffffe0 10) (low1 : SubRefute 0x1fffc1f 10)
    (hidden : Restricted.SubRefute implicitBank 0x1fffc1f 11) : SubRefute CELL_FULL 11 := by
  intro hb
  obtain ⟨zs, size, S, subset, live⟩ := exists_min_por hb
  have trace := livePor_to_trace live
  have unused (P w : Nat) (sub : P &&& CELL_FULL = P)
      (t0 : (TARGET_FULL &&& CELL_FULL) &&& P ≠ 0) (t1 : (TARGET_FULL &&& CELL_FULL) &&& P ≠ P)
      (te : (TARGET_FULL &&& CELL_FULL) &&& P = TARGET_FULL &&& P)
      (known : SubRefute P 10) (flat : isFlatOn P w = true)
      (covered : ∀ x ∈ avM CELL_FULL, inAvailM P (avM P) (x &&& P)) : w ∉ S := by
    intro hw
    obtain ⟨m, hm, got⟩ := liveTrace_proj_submat sub t0 t1 zs S (avM P) trace (fun x hx => covered x (subset hx))
    have pos := Finset.card_pos.mpr (show (S.filter (fun x => isFlatOn P x = true)).Nonempty from ⟨w, Finset.mem_filter.mpr ⟨hw,flat⟩⟩)
    rw [te] at got
    exact known (build_mono got (by omega))
  have skip0 : 31 ∉ S := unused 0x1ffffe0 31 (by decide) (by decide) (by decide) (by decide)
    low0 (by decide) (by unfold inAvailM; decide +kernel)
  have skip1 : 992 ∉ S := unused 0x1fffc1f 992 (by decide) (by decide) (by decide) (by decide)
    low1 (by decide) (by unfold inAvailM; decide +kernel)
  have cover : ∀ x ∈ avM CELL_FULL, x ≠ 31 → x ≠ 992 →
      inAvailM 0x1fffc1f (Restricted.avM implicitBank 0x1fffc1f) (x &&& 0x1fffc1f) := by unfold inAvailM; decide +kernel
  obtain ⟨m, hm, got⟩ := liveTrace_proj_submat (M':=0x1fffc1f) (by decide)
    (by decide) (by decide) zs S (Restricted.avM implicitBank 0x1fffc1f) trace (fun x hx =>
      cover x (subset hx) (fun e => skip0 (e ▸ hx)) (fun e => skip1 (e ▸ hx)))
  exact hidden (build_mono got (by omega))


def moveList (word : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (word % 32, (word / 32) % 32) :: moveList (word / 1024) n


theorem transportWord {b c : List Nat} {M R k : Nat} (old : Restricted.SubRefute c R k) (word n : Nat)
    (checked : let f := (seqAction (moveList word n)).run
               decide (f M = R) && decide (f (TARGET_FULL &&& M) = TARGET_FULL &&& R) &&
                 decide ((Restricted.avM b M).image f = Restricted.avM c R) = true) :
    Restricted.SubRefute b M k := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  exact Restricted.equivalent b c (moveList word n) old checked.1.1 checked.1.2 checked.2

def stock509 : List Nat := [31,31744,1015808,32505856,1082401,2164802,4329604,8659208]
def stock765 : List Nat := [31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
def stock893 : List Nat := [31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
def stock957 : List Nat := [31,31744,1015808,32505856,1082401,4329604,8659208,17318416]
def stock989 : List Nat := [31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
def stock1005 : List Nat := [31,31744,1015808,1082401,2164802,4329604,8659208,17318416]
def stock1013 : List Nat := [31,31744,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1017 : List Nat := [31,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1020 : List Nat := [31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1023 : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def u0 : Job := ⟨0xf781e, 0xa480e, 0x7ffffffff, 0x0, 0x0, 8, [], [inputWord 0x7800 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0xf0000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x10802 0xf801f 0x210842108 0x0 0x0, inputWord 0x21004 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x42008 0x7c00 0x5294a5294 0x0 0x0, inputWord 0x84010 0x7c1f00000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z0 : Restricted.SubRefute stock1020 0xf781e 8 := Restricted.jobWith stock1020 u0 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u1 : Job := ⟨0xffc1f, 0xacc0f, 0x3ffffffffffff, 0x20, 0x20, 9, [(0xf781e, 9)], [inputWord 0x7c00 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0xf8000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x8401 0xf801f0001f 0x0 0x1 0x0, inputWord 0x10802 0x3e0003e0 0x1084210842108 0x0 0x0, inputWord 0x21004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x42008 0xf8000 0x294a5294a5294 0x0 0x0, inputWord 0x84010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1 : Restricted.SubRefute stock1020 0xffc1f 9 := Restricted.jobWith stock1020 u1 [] (by decide +kernel) (ball_cons z0 ball_nil) ball_nil (by decide +kernel)

theorem z2 : Restricted.SubRefute stock1020 0x1f07c1f 9 := transportWord z1 0x83f13bcad1ac28f5a820 8 (by decide +kernel)

theorem z3 : Restricted.SubRefute stock1020 0x1ff801f 9 := transportWord z1 0x8be1174db2545905bf0ebb6ccaae8a10020 14 (by decide +kernel)

def u4 : Job := ⟨0xbdc17, 0xacc07, 0x7ffffff, 0x0, 0x0, 6, [], [inputWord 0x5c00 0x3fe00 0x2492492 0x0 0x0, inputWord 0xb8000 0x7fc0000 0x4924924 0x0 0x0, inputWord 0x8401 0x1c0e07 0x0 0x0 0x0, inputWord 0x10802 0x7038 0x4924924 0x0 0x0, inputWord 0x21004 0xe001c0 0x2492492 0x0 0x0, inputWord 0x84010 0x7038000 0x1249249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z4 : Restricted.SubRefute stock1020 0xbdc17 6 := Restricted.jobWith stock1020 u4 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u5 : Job := ⟨0x139cc13, 0x128cc03, 0x7ffffff, 0x0, 0x0, 6, [], [inputWord 0x4c00 0x7fc0 0x0 0x0 0x0, inputWord 0x98000 0x1f8000 0x2492492 0x0 0x0, inputWord 0x1300000 0x7e00000 0x4924924 0x0 0x0, inputWord 0x108401 0x381c7 0x4924924 0x0 0x0, inputWord 0x210802 0xe00e38 0x2492492 0x0 0x0, inputWord 0x1084010 0x71c7000 0x1249249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z5 : Restricted.SubRefute stock1020 0x139cc13 6 := Restricted.jobWith stock1020 u5 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z6 : Restricted.SubRefute stock1020 0x15ad415 6 := transportWord z5 0x2d58ae6e82d8b7a841 7 (by decide +kernel)

theorem z7 : Restricted.SubRefute stock1020 0x16b5816 6 := transportWord z5 0x52ecac3aaba2a2b9ba0a7ad8a00440 12 (by decide +kernel)

theorem z8 : Restricted.SubRefute stock1020 0x1705c17 6 := transportWord z4 0x20fc4ed1ac28f5a820 7 (by decide +kernel)

theorem z9 : Restricted.SubRefute stock1020 0x17b8017 6 := transportWord z4 0x8be1174d516416fc3accaae8a10020 12 (by decide +kernel)

def u10 : Job := ⟨0x118c411, 0x108c401, 0xfff, 0x0, 0x0, 5, [], [inputWord 0x4400 0x3c 0x0 0x0 0x0, inputWord 0x88000 0x3c0 0x0 0x0 0x0, inputWord 0x1100000 0xc00 0xaaa 0x0 0x0, inputWord 0x108401 0xcf 0xaaa 0x0 0x0, inputWord 0x1084010 0xf30 0x555 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z10 : Restricted.SubRefute stock1020 0x118c411 5 := Restricted.jobWith stock1020 u10 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z11 : Restricted.SubRefute stock1020 0x1294812 5 := transportWord z10 0xabf13a3e0f5a820 6 (by decide +kernel)

theorem z12 : Restricted.SubRefute stock1020 0x14a5014 5 := transportWord z10 0xb3dd353e2fc3a8a62840 8 (by decide +kernel)

def u13 : Job := ⟨0x9cc13, 0x8cc03, 0x3fff, 0x0, 0x0, 5, [], [inputWord 0x4c00 0x3f0 0x0 0x0 0x0, inputWord 0x98000 0x3c00 0x2aaa 0x0 0x0, inputWord 0x8401 0xc33 0x0 0x0 0x0, inputWord 0x10802 0xcc 0x2aaa 0x0 0x0, inputWord 0x84010 0x3300 0x1555 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z13 : Restricted.SubRefute stock1020 0x9cc13 5 := Restricted.jobWith stock1020 u13 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z14 : Restricted.SubRefute stock1020 0xad415 5 := transportWord z13 0x8ae6e82d8b7a841 6 (by decide +kernel)

def u15 : Job := ⟨0xb5816, 0xa4806, 0x3ffff, 0x0, 0x0, 5, [], [inputWord 0x5800 0xfc0 0x12492 0x0 0x0, inputWord 0xb0000 0x3f000 0x24924 0x0 0x0, inputWord 0x10802 0x1c7 0x24924 0x0 0x0, inputWord 0x21004 0x7038 0x12492 0x0 0x0, inputWord 0x84010 0x38e00 0x9249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z15 : Restricted.SubRefute stock1020 0xb5816 5 := Restricted.jobWith stock1020 u15 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u16 : Job := ⟨0x739c00, 0x628c00, 0x3ffff, 0x0, 0x0, 5, [], [inputWord 0x1c00 0x3f 0x9249 0x0 0x0, inputWord 0x38000 0xfc0 0x12492 0x0 0x0, inputWord 0x700000 0x3f000 0x24924 0x0 0x0, inputWord 0x108400 0x1c7 0x24924 0x0 0x0, inputWord 0x210800 0x7038 0x12492 0x0 0x0, inputWord 0x421000 0x38e00 0x9249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z16 : Restricted.SubRefute stock1020 0x739c00 5 := Restricted.jobWith stock1020 u16 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z17 : Restricted.SubRefute stock1020 0x1304c13 5 := transportWord z13 0x83f13ac28f5a820 6 (by decide +kernel)

theorem z18 : Restricted.SubRefute stock1020 0x1398013 5 := transportWord z15 0x23374f11642aea31eb10020 9 (by decide +kernel)

theorem z19 : Restricted.SubRefute stock1020 0x1505415 5 := transportWord z15 0x313b46905a820 5 (by decide +kernel)

theorem z20 : Restricted.SubRefute stock1020 0x15a8015 5 := transportWord z13 0x7ce0f74f105becea2e2a10020 10 (by decide +kernel)

theorem z21 : Restricted.SubRefute stock1020 0x1605816 5 := transportWord z13 0x52f0eb2aab9ba0a7ad8a00440 10 (by decide +kernel)

theorem z22 : Restricted.SubRefute stock1020 0x16b0016 5 := transportWord z13 0x14e7ab0fb3aab8a840 7 (by decide +kernel)

def u23 : Job := ⟨0x5415, 0x4405, 0xff, 0x0, 0x0, 4, [], [inputWord 0x5400 0xf0 0xaa 0x0 0x0, inputWord 0x401 0x33 0x0 0x0 0x0, inputWord 0x1004 0xc 0xaa 0x0 0x0, inputWord 0x4010 0xc0 0x55 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z23 : Restricted.SubRefute stock1020 0x5415 4 := Restricted.jobWith stock1020 u23 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z24 : Restricted.SubRefute stock1020 0x5816 4 := transportWord z23 0x5a820 2 (by decide +kernel)

def u25 : Job := ⟨0x94812, 0x84802, 0xff, 0x0, 0x0, 4, [], [inputWord 0x4800 0x3c 0x0 0x0 0x0, inputWord 0x90000 0xc0 0xaa 0x0 0x0, inputWord 0x10802 0xf 0xaa 0x0 0x0, inputWord 0x84010 0xf0 0x55 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z25 : Restricted.SubRefute stock1020 0x94812 4 := Restricted.jobWith stock1020 u25 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z26 : Restricted.SubRefute stock1020 0x98013 4 := transportWord z23 0x9ba0c7a841 4 (by decide +kernel)

theorem z27 : Restricted.SubRefute stock1020 0xa5014 4 := transportWord z25 0x22b9ba0b62c41 5 (by decide +kernel)

theorem z28 : Restricted.SubRefute stock1020 0xb0016 4 := transportWord z23 0x62a6e8b20a10020 6 (by decide +kernel)

theorem z29 : Restricted.SubRefute stock1020 0x1104411 4 := transportWord z25 0xc4e905a820 4 (by decide +kernel)

theorem z30 : Restricted.SubRefute stock1020 0x1188011 4 := transportWord z25 0x84dd3c428e7ac20 6 (by decide +kernel)

theorem z31 : Restricted.SubRefute stock1020 0x1290012 4 := transportWord z25 0xc3aab 2 (by decide +kernel)

theorem z32 : Restricted.SubRefute stock1020 0x1300013 4 := transportWord z23 0x62b0eab28a00440 6 (by decide +kernel)

theorem z33 : Restricted.SubRefute stock1020 0x1405014 4 := transportWord z25 0xc3acb9ba0b62c41 6 (by decide +kernel)

theorem z34 : Restricted.SubRefute stock1020 0x1500015 4 := transportWord z23 0x18ac3acca2840 5 (by decide +kernel)

def u35 : Job := ⟨0x5014, 0x4004, 0xf, 0x0, 0x0, 3, [], [inputWord 0x5000 0xc 0xa 0x0 0x0, inputWord 0x1004 0x3 0xa 0x0 0x0, inputWord 0x4010 0xc 0x5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z35 : Restricted.SubRefute stock1020 0x5014 3 := Restricted.jobWith stock1020 u35 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z36 : Restricted.SubRefute stock1020 0x90012 3 := transportWord z35 0x26e83041 3 (by decide +kernel)

theorem z37 : Restricted.SubRefute stock1020 0x1100011 3 := transportWord z35 0x30ea3040 3 (by decide +kernel)

def u38 : Job := ⟨0x31806, 0x20806, 0xff, 0x0, 0x0, 3, [], [inputWord 0x1800 0x30 0x55 0x0 0x0, inputWord 0x30000 0xc0 0xaa 0x0 0x0, inputWord 0x10802 0x33 0xaa 0x0 0x0, inputWord 0x21004 0xcc 0x55 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z38 : Restricted.SubRefute stock1020 0x31806 3 := Restricted.jobWith stock1020 u38 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u39 : Job := ⟨0x39c00, 0x28c00, 0xff, 0x0, 0x0, 3, [], [inputWord 0x1c00 0xf 0x55 0x0 0x0, inputWord 0x38000 0xf0 0xaa 0x0 0x0, inputWord 0x8400 0x33 0x0 0x0 0x0, inputWord 0x10800 0xc 0xaa 0x0 0x0, inputWord 0x21000 0xc0 0x55 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z39 : Restricted.SubRefute stock1020 0x39c00 3 := Restricted.jobWith stock1020 u39 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z40 : Restricted.SubRefute stock1020 0xb5800 3 := transportWord z39 0x9bdca 2 (by decide +kernel)

theorem z41 : Restricted.SubRefute stock1020 0x318003 3 := transportWord z38 0xac590a31eb10020 6 (by decide +kernel)

theorem z42 : Restricted.SubRefute stock1020 0x318c00 3 := transportWord z39 0x2b1a31eb 3 (by decide +kernel)

theorem z43 : Restricted.SubRefute stock1020 0x501405 3 := transportWord z38 0xb46905a820 4 (by decide +kernel)

theorem z44 : Restricted.SubRefute stock1020 0x529400 3 := transportWord z39 0x1917c6cc53e0ca296a 7 (by decide +kernel)

theorem z45 : Restricted.SubRefute stock1020 0x631800 3 := transportWord z39 0x2cf832aa 3 (by decide +kernel)

theorem z46 : Restricted.SubRefute stock1020 0x701c00 3 := transportWord z39 0x20fb46b0a3d6a 5 (by decide +kernel)

theorem z47 : Restricted.SubRefute stock1020 0x738000 3 := transportWord z39 0x8be11545905beccaae8a 8 (by decide +kernel)

theorem z48 : Restricted.SubRefute stock1020 0x1398000 3 := transportWord z39 0x8be0fc45905beaca2e6a 8 (by decide +kernel)

theorem z49 : Restricted.SubRefute stock1020 0x1505400 3 := transportWord z39 0x22f83f11b428f7296a 7 (by decide +kernel)

def u50 : Job := ⟨0x31800, 0x20800, 0xf, 0x0, 0x0, 2, [], [inputWord 0x1800 0x3 0x5 0x0 0x0, inputWord 0x30000 0xc 0xa 0x0 0x0, inputWord 0x10800 0x3 0xa 0x0 0x0, inputWord 0x21000 0xc 0x5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z50 : Restricted.SubRefute stock1020 0x31800 2 := Restricted.jobWith stock1020 u50 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z51 : Restricted.SubRefute stock1020 0x318000 2 := transportWord z50 0xac590a31eb 4 (by decide +kernel)

theorem z52 : Restricted.SubRefute stock1020 0x501400 2 := transportWord z50 0x2d1a416a 3 (by decide +kernel)

def u53 : Job := ⟨0x1405, 0x405, 0x7, 0x0, 0x0, 1, [], [inputWord 0x1400 0x4 0x7 0x0 0x0, inputWord 0x401 0x5 0x0 0x0 0x0, inputWord 0x1004 0x2 0x7 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z53 : Restricted.SubRefute stock1020 0x1405 1 := Restricted.jobWith stock1020 u53 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z54 : Restricted.SubRefute stock1020 0x1806 1 := transportWord z53 0x5a820 2 (by decide +kernel)

theorem z55 : Restricted.SubRefute stock1020 0x18003 1 := transportWord z53 0x20c7a841 3 (by decide +kernel)

theorem z56 : Restricted.SubRefute stock1020 0x30006 1 := transportWord z53 0x18a8b20a10020 5 (by decide +kernel)

theorem z57 : Restricted.SubRefute stock1020 0x300003 1 := transportWord z53 0x18aab28a00440 5 (by decide +kernel)

theorem z58 : Restricted.SubRefute stock1020 0x500005 1 := transportWord z53 0x62acca2840 4 (by decide +kernel)

def u59 : Job := ⟨0x4c13, 0x4c03, 0x1f, 0x0, 0x0, 1, [], [inputWord 0x4c00 0x1c 0x0 0x0 0x0, inputWord 0x401 0x5 0x0 0x0 0x0, inputWord 0x802 0xa 0x0 0x0 0x0, inputWord 0x4010 0x10 0x1f 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z59 : Restricted.SubRefute stock1020 0x4c13 1 := Restricted.jobWith stock1020 u59 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u60 : Job := ⟨0x8c411, 0x8c401, 0x1f, 0x0, 0x0, 1, [], [inputWord 0x4400 0x6 0x0 0x0 0x0, inputWord 0x88000 0x18 0x0 0x0 0x0, inputWord 0x8401 0xb 0x0 0x0 0x0, inputWord 0x84010 0x14 0x1f 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z60 : Restricted.SubRefute stock1020 0x8c411 1 := Restricted.jobWith stock1020 u60 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u61 : Job := ⟨0x9cc00, 0x8cc00, 0x1f, 0x0, 0x0, 1, [], [inputWord 0x4c00 0x7 0x0 0x0 0x0, inputWord 0x98000 0x18 0x1f 0x0 0x0, inputWord 0x8400 0x9 0x0 0x0 0x0, inputWord 0x10800 0x2 0x1f 0x0 0x0, inputWord 0x84000 0x14 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z61 : Restricted.SubRefute stock1020 0x9cc00 1 := Restricted.jobWith stock1020 u61 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z62 : Restricted.SubRefute stock1020 0xa8015 1 := transportWord z59 0x9ba2b7a841 4 (by decide +kernel)

theorem z63 : Restricted.SubRefute stock1020 0xad400 1 := transportWord z61 0x22b9ba0b62dea 5 (by decide +kernel)

theorem z64 : Restricted.SubRefute stock1020 0x118c400 1 := transportWord z61 0x82f109b94ea2dea 6 (by decide +kernel)

theorem z65 : Restricted.SubRefute stock1020 0x1204812 1 := transportWord z60 0xc4eaf5a820 4 (by decide +kernel)

theorem z66 : Restricted.SubRefute stock1020 0x1294800 1 := transportWord z61 0x9b973c2d4e7aeaa 6 (by decide +kernel)

theorem z67 : Restricted.SubRefute stock1020 0x1304c00 1 := transportWord z61 0x20fc4eb0a3d6a 5 (by decide +kernel)

theorem z68 : Restricted.SubRefute stock1020 0x14a0014 1 := transportWord z60 0x7cdd3c3ece8a840 6 (by decide +kernel)

theorem z69 : Restricted.SubRefute stock1020 0x14a5000 1 := transportWord z61 0x26e54deec2acf5ba0a8ad8a 9 (by decide +kernel)

theorem z70 : Restricted.SubRefute stock1020 0x15a8000 1 := transportWord z61 0x7ce0f74f105becea2e2a 8 (by decide +kernel)

theorem z71 : Restricted.SubRefute stock1020 0x1600016 1 := transportWord z59 0x30eb2eaa00440 5 (by decide +kernel)

theorem z72 : Restricted.SubRefute stock1020 0x1605800 1 := transportWord z61 0x52f0eb2aab9ba0a7ad8a 8 (by decide +kernel)

theorem z73 : Restricted.SubRefute stock1020 0x16b0000 1 := transportWord z61 0x539eac3eceaae2a 6 (by decide +kernel)

def u74 : Job := ⟨0x17bdc17, 0x16acc07, 0xffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0x9e79e79e79e79e79e79e79e79e79e79e69a69659659659659659659659649249249249249249238e38e38e38e38e38e38a28a28a2, 9, [(0xbdc17, 7), (0x139cc13, 7), (0x15ad415, 7), (0x16b5816, 7), (0x1705c17, 7), (0x17b8017, 7), (0x118c411, 6), (0x1294812, 6), (0x14a5014, 6), (0x9cc13, 6), (0xad415, 6), (0xb5816, 6), (0x739c00, 6), (0x1304c13, 6), (0x1398013, 6), (0x1505415, 6), (0x15a8015, 6), (0x1605816, 6), (0x16b0016, 6), (0x5415, 5), (0x5816, 5), (0x94812, 5), (0x98013, 5), (0xa5014, 5), (0xb0016, 5), (0x1104411, 5), (0x1188011, 5), (0x1290012, 5), (0x1300013, 5), (0x1405014, 5), (0x1500015, 5), (0x5014, 4), (0x90012, 4), (0x1100011, 4), (0x31806, 4), (0x39c00, 4), (0xb5800, 4), (0x318003, 4), (0x318c00, 4), (0x501405, 4), (0x529400, 4), (0x631800, 4), (0x701c00, 4), (0x738000, 4), (0x1398000, 4), (0x1505400, 4), (0x31800, 3), (0x318000, 3), (0x501400, 3), (0x1405, 2), (0x1806, 2), (0x18003, 2), (0x30006, 2), (0x300003, 2), (0x500005, 2), (0x4c13, 2), (0x8c411, 2), (0x9cc00, 2), (0xa8015, 2), (0xad400, 2), (0x118c400, 2), (0x1204812, 2), (0x1294800, 2), (0x1304c00, 2), (0x14a0014, 2), (0x14a5000, 2), (0x15a8000, 2), (0x1600016, 2), (0x1605800, 2), (0x16b0000, 2)], [inputWord 0x5c00 0xfff000 0x222222222222 0x40041001000000001000001041040000040001040000000040000041001001041001001000001001001000000000000040000000 0x0, inputWord 0xb8000 0xfff000000 0x444444444444 0x1040000040040000000041040001041000040001000040000000040041041000040000001040040040040000000000001000000 0x0, inputWord 0x1700000 0xfff000000000 0x888888888888 0x41041040001041040001000000000000001041001040000000001041041040000000000041040000000000001 0x0, inputWord 0x108401 0xf00f00f 0x888888888888 0x41040041001040000000000001001000001000000040000001001001040040040001040041001040000000040001040000040000 0x0, inputWord 0x210802 0xf0000f00f0 0x444444444444 0x1041000001041001001000000041000040000001040000000040041040001040040000040001040000001001001000001000 0x0, inputWord 0x421004 0xf00f0000f00 0x222222222222 0x41041000041040040040000040001000000001040000041000001041040001040000000001040000040041000000040 0x0, inputWord 0x1084010 0xf00f00f00000 0x111111111111 0x1041041041041000041041041040041000000000000000000000000000000001000000000000000000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z74 : Restricted.SubRefute stock1020 0x17bdc17 9 := Restricted.jobWith stock1020 u74 [] (by decide +kernel) (ball_cons z4 (ball_cons z5 (ball_cons z6 (ball_cons z7 (ball_cons z8 (ball_cons z9 (ball_cons z10 (ball_cons z11 (ball_cons z12 (ball_cons z13 (ball_cons z14 (ball_cons z15 (ball_cons z16 (ball_cons z17 (ball_cons z18 (ball_cons z19 (ball_cons z20 (ball_cons z21 (ball_cons z22 (ball_cons z23 (ball_cons z24 (ball_cons z25 (ball_cons z26 (ball_cons z27 (ball_cons z28 (ball_cons z29 (ball_cons z30 (ball_cons z31 (ball_cons z32 (ball_cons z33 (ball_cons z34 (ball_cons z35 (ball_cons z36 (ball_cons z37 (ball_cons z38 (ball_cons z39 (ball_cons z40 (ball_cons z41 (ball_cons z42 (ball_cons z43 (ball_cons z44 (ball_cons z45 (ball_cons z46 (ball_cons z47 (ball_cons z48 (ball_cons z49 (ball_cons z50 (ball_cons z51 (ball_cons z52 (ball_cons z53 (ball_cons z54 (ball_cons z55 (ball_cons z56 (ball_cons z57 (ball_cons z58 (ball_cons z59 (ball_cons z60 (ball_cons z61 (ball_cons z62 (ball_cons z63 (ball_cons z64 (ball_cons z65 (ball_cons z66 (ball_cons z67 (ball_cons z68 (ball_cons z69 (ball_cons z70 (ball_cons z71 (ball_cons z72 (ball_cons z73 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (by decide +kernel)

theorem z75 : Restricted.SubRefute stock1020 0x1bd801b 8 := transportWord z0 0x94e3274db2c4590bbaada31eb10020 12 (by decide +kernel)

def u76 : Job := ⟨0x1bdec1b, 0x128cc0b, 0xfffffffffffffff, 0x20, 0x20, 9, [(0x1bd801b, 9)], [inputWord 0x6c00 0xffffc0000 0x82082082082082 0x1 0x0, inputWord 0xd8000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0x1b00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f000fc003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f00003f000fc0 0x104104104104104 0x0 0x0, inputWord 0x842008 0x3f000 0xaaaaaaaaaaaaaaa 0x0 0x0, inputWord 0x1084010 0xfc0fc0fc0000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z76 : Restricted.SubRefute stock1020 0x1bdec1b 9 := Restricted.jobWith stock1020 u76 [] (by decide +kernel) (ball_cons z75 ball_nil) ball_nil (by decide +kernel)

theorem z77 : Restricted.SubRefute stock1020 0x1def41d 9 := transportWord z76 0xb562b9ba4d82d8b7a841 8 (by decide +kernel)

theorem z78 : Restricted.SubRefute stock1020 0x1ef781e 9 := transportWord z76 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14 (by decide +kernel)

theorem z79 : Restricted.SubRefute stock1020 0x1d0741d 8 := transportWord z0 0xc4ef2b46905a820 6 (by decide +kernel)

def u80 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x3c00 0xfff000000 0xc30c30c30c30c3 0x0 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f03f00003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x0 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x0 0x0, inputWord 0x842008 0xfc0000 0xaaaaaaaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z80 : Restricted.SubRefute stock1020 0xf7bc0f 8 := Restricted.jobWith stock1020 u80 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u81 : Job := ⟨0xdec1b, 0x8cc0b, 0xffffffff, 0x0, 0x0, 7, [], [inputWord 0x6c00 0xfff000 0x22222222 0x0 0x0, inputWord 0xd8000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf00f00f 0x0 0x0 0x0, inputWord 0x10802 0xf00f0 0x44444444 0x0 0x0, inputWord 0x42008 0xf00 0xaaaaaaaa 0x0 0x0, inputWord 0x84010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z81 : Restricted.SubRefute stock1020 0xdec1b 7 := Restricted.jobWith stock1020 u81 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z82 : Restricted.SubRefute stock1020 0xef41d 7 := transportWord z81 0x22b9ba4d82d8b7a841 7 (by decide +kernel)

def u83 : Job := ⟨0x19ce419, 0x108c409, 0x7ffffffff, 0x0, 0x0, 7, [], [inputWord 0x6400 0xffc00 0x84210842 0x0 0x0, inputWord 0xc8000 0x3ff00000 0x108421084 0x0 0x0, inputWord 0x1900000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x108401 0x1f07c1f 0x210842108 0x0 0x0, inputWord 0x842008 0x3e0 0x5ad6b5ad6 0x0 0x0, inputWord 0x1084010 0x7fe0f8000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z83 : Restricted.SubRefute stock1020 0x19ce419 7 := Restricted.jobWith stock1020 u83 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z84 : Restricted.SubRefute stock1020 0x1ad681a 7 := transportWord z83 0x2afc4ef2a3e0f5a820 7 (by decide +kernel)

theorem z85 : Restricted.SubRefute stock1020 0x1b06c1b 7 := transportWord z81 0x20fc4ef2ac28f5a820 7 (by decide +kernel)

theorem z86 : Restricted.SubRefute stock1020 0x1ce701c 7 := transportWord z83 0xb3dd36c94f8bf0ebb68a62840 10 (by decide +kernel)

theorem z87 : Restricted.SubRefute stock1020 0x1de801d 7 := transportWord z81 0x2537ca0f74db2c416fbbacda2e2a10020 13 (by decide +kernel)

theorem z88 : Restricted.SubRefute stock1020 0x1e0781e 7 := transportWord z81 0x52f0ebb6caaae6e9360a7ad8a00440 12 (by decide +kernel)

theorem z89 : Restricted.SubRefute stock1020 0x1ef001e 7 := transportWord z81 0x1ae535eac3eeeb36ab8a840 9 (by decide +kernel)

def u90 : Job := ⟨0xd681a, 0x8480a, 0xfffff, 0x0, 0x0, 6, [], [inputWord 0x6800 0xff00 0x22222 0x0 0x0, inputWord 0xd0000 0xf0000 0xccccc 0x0 0x0, inputWord 0x10802 0xf0f 0x44444 0x0 0x0, inputWord 0x42008 0xf0 0xaaaaa 0x0 0x0, inputWord 0x84010 0xff000 0x11111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z90 : Restricted.SubRefute stock1020 0xd681a 6 := Restricted.jobWith stock1020 u90 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z91 : Restricted.SubRefute stock1020 0xe701c 6 := transportWord z90 0x8ae6e9360b62c41 6 (by decide +kernel)

theorem z92 : Restricted.SubRefute stock1020 0x1906419 6 := transportWord z90 0x313bca905a820 5 (by decide +kernel)

theorem z93 : Restricted.SubRefute stock1020 0x19c8019 6 := transportWord z90 0x253849d36cb10bba8d7ac20 9 (by decide +kernel)

theorem z94 : Restricted.SubRefute stock1020 0x1ad001a 6 := transportWord z90 0x30ebb6ab 3 (by decide +kernel)

theorem z95 : Restricted.SubRefute stock1020 0x1c0701c 6 := transportWord z90 0xc3aedb2e6e9360b62c41 8 (by decide +kernel)

def u96 : Job := ⟨0xb5ac0b, 0x208c0b, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x2c00 0x1ff8000 0x42108421 0x0 0x0, inputWord 0x58000 0x3e000000 0x18c6318c6 0x0 0x0, inputWord 0xb00000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x108401 0x3e0f801f 0x210842108 0x0 0x0, inputWord 0x210802 0x7c1f003e0 0x84210842 0x0 0x0, inputWord 0x842008 0x7c00 0x56b5ad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z96 : Restricted.SubRefute stock1020 0xb5ac0b 6 := Restricted.jobWith stock1020 u96 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z97 : Restricted.SubRefute stock1020 0xd6b40d 6 := transportWord z96 0x2d58ae4d82d8b7a841 7 (by decide +kernel)

theorem z98 : Restricted.SubRefute stock1020 0xe7380e 6 := transportWord z96 0x52ecabb6aba2a2b9360a7ad8a00440 12 (by decide +kernel)

def u99 : Job := ⟨0xf7bc00, 0x628c00, 0xfffffffff, 0x0, 0x0, 6, [], [inputWord 0x3c00 0xfff 0xc30c30c3 0x0 0x0, inputWord 0x78000 0xfff000 0x30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000 0xc30c30c30 0x0 0x0, inputWord 0x108400 0x3f03f 0x410410410 0x0 0x0, inputWord 0x210800 0x3f000fc0 0x104104104 0x0 0x0, inputWord 0x421000 0xfc0fc0000 0x41041041 0x0 0x0, inputWord 0x842000 0x0 0xaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z99 : Restricted.SubRefute stock1020 0xf7bc00 6 := Restricted.jobWith stock1020 u99 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u100 : Job := ⟨0x18c6018, 0x1084008, 0xffff, 0x0, 0x0, 5, [], [inputWord 0x6000 0xf0 0x2222 0x0 0x0, inputWord 0xc0000 0xf00 0x4444 0x0 0x0, inputWord 0x1800000 0xf000 0x8888 0x0 0x0, inputWord 0x842008 0xf 0xeeee 0x0 0x0, inputWord 0x1084010 0xfff0 0x1111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z100 : Restricted.SubRefute stock1020 0x18c6018 5 := Restricted.jobWith stock1020 u100 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u101 : Job := ⟨0xce419, 0x8c409, 0x3ffff, 0x0, 0x0, 5, [], [inputWord 0x6400 0xfc0 0x12492 0x0 0x0, inputWord 0xc8000 0x3f000 0x24924 0x0 0x0, inputWord 0x8401 0x71c7 0x0 0x0 0x0, inputWord 0x42008 0x38 0x36db6 0x0 0x0, inputWord 0x84010 0x38e00 0x9249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z101 : Restricted.SubRefute stock1020 0xce419 5 := Restricted.jobWith stock1020 u101 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z102 : Restricted.SubRefute stock1020 0x1a0681a 5 := transportWord z101 0x313bcaaf5a820 5 (by decide +kernel)

theorem z103 : Restricted.SubRefute stock1020 0x1ce001c 5 := transportWord z101 0x2537c9d36cb0fbbacd8a840 9 (by decide +kernel)

def u104 : Job := ⟨0x7c1f, 0x4c0f, 0x1fffff, 0x0, 0x0, 5, [], [inputWord 0x7c00 0x1ff000 0x1b6db6 0x0 0x0, inputWord 0x401 0x7007 0x0 0x0 0x0, inputWord 0x802 0x38038 0x0 0x0 0x0, inputWord 0x1004 0x1c0 0x92492 0x0 0x0, inputWord 0x2008 0xe00 0x124924 0x0 0x0, inputWord 0x4010 0x1c0000 0x49249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z104 : Restricted.SubRefute stock1020 0x7c1f 5 := Restricted.jobWith stock1020 u104 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z105 : Restricted.SubRefute stock1020 0xf801f 5 := transportWord z104 0x18b9ba4d8b20b7a841 7 (by decide +kernel)

theorem z106 : Restricted.SubRefute stock1020 0x1f0001f 5 := transportWord z104 0x14b62b0ebb6ccaae8a00440 9 (by decide +kernel)

def u107 : Job := ⟨0x7bc0f, 0x28c0f, 0xffffffff, 0x0, 0x0, 5, [], [inputWord 0x3c00 0xff0000 0x33333333 0x0 0x0, inputWord 0x78000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf0f000f 0x0 0x0 0x0, inputWord 0x10802 0xf000f0 0x44444444 0x0 0x0, inputWord 0x21004 0xf0000f00 0x11111111 0x0 0x0, inputWord 0x42008 0xf000 0xaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z107 : Restricted.SubRefute stock1020 0x7bc0f 5 := Restricted.jobWith stock1020 u107 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z108 : Restricted.SubRefute stock1020 0xf03c0f 5 := transportWord z107 0x20fbcad1ac28f5a820 7 (by decide +kernel)

theorem z109 : Restricted.SubRefute stock1020 0xf7800f 5 := transportWord z107 0x8be116c9516416fbb6ccaae8a10020 12 (by decide +kernel)

theorem z110 : Restricted.SubRefute stock1020 0x6419 4 := transportWord z23 0x6b062 2 (by decide +kernel)

theorem z111 : Restricted.SubRefute stock1020 0x681a 4 := transportWord z23 0x6b16a18820 4 (by decide +kernel)

def u112 : Job := ⟨0xc6018, 0x84008, 0x1ff, 0x0, 0x0, 4, [], [inputWord 0x6000 0x38 0x92 0x0 0x0, inputWord 0xc0000 0x1c0 0x124 0x0 0x0, inputWord 0x42008 0x7 0x1b6 0x0 0x0, inputWord 0x84010 0x1f8 0x49 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z112 : Restricted.SubRefute stock1020 0xc6018 4 := Restricted.jobWith stock1020 u112 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z113 : Restricted.SubRefute stock1020 0xc8019 4 := transportWord z23 0x9ba4c7a862 4 (by decide +kernel)

theorem z114 : Restricted.SubRefute stock1020 0xe001c 4 := transportWord z23 0x26e9322a00860 5 (by decide +kernel)

theorem z115 : Restricted.SubRefute stock1020 0x1806018 4 := transportWord z112 0xc4ef2 2 (by decide +kernel)

theorem z116 : Restricted.SubRefute stock1020 0x18c0018 4 := transportWord z112 0x74db2c3aed 4 (by decide +kernel)

theorem z117 : Restricted.SubRefute stock1020 0x1a0001a 4 := transportWord z23 0x30ebb2aa18820 5 (by decide +kernel)

theorem z118 : Restricted.SubRefute stock1020 0x1c0001c 4 := transportWord z23 0x30ebb2ca00860 5 (by decide +kernel)

def u119 : Job := ⟨0x7380e, 0x2080e, 0xfffff, 0x0, 0x0, 4, [], [inputWord 0x3800 0xf000 0x33333 0x0 0x0, inputWord 0x70000 0xf0000 0xccccc 0x0 0x0, inputWord 0x10802 0xf00f 0x44444 0x0 0x0, inputWord 0x21004 0xf00f0 0x11111 0x0 0x0, inputWord 0x42008 0xf00 0xaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z119 : Restricted.SubRefute stock1020 0x7380e 4 := Restricted.jobWith stock1020 u119 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z120 : Restricted.SubRefute stock1020 0xb5800b 4 := transportWord z119 0x2326caf1642ada31eb10020 9 (by decide +kernel)

def u121 : Job := ⟨0xb5ac00, 0x208c00, 0xfffff, 0x0, 0x0, 4, [], [inputWord 0x2c00 0x3ff 0x8421 0x0 0x0, inputWord 0x58000 0x7c00 0x318c6 0x0 0x0, inputWord 0xb00000 0xf8000 0xc6318 0x0 0x0, inputWord 0x108400 0x7c1f 0x42108 0x0 0x0, inputWord 0x210800 0xf83e0 0x10842 0x0 0x0, inputWord 0x842000 0x0 0xad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z121 : Restricted.SubRefute stock1020 0xb5ac00 4 := Restricted.jobWith stock1020 u121 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z122 : Restricted.SubRefute stock1020 0xd0340d 4 := transportWord z119 0x2f2b46905a820 5 (by decide +kernel)

theorem z123 : Restricted.SubRefute stock1020 0xd6b400 4 := transportWord z121 0xb562b9360b62dea 6 (by decide +kernel)

theorem z124 : Restricted.SubRefute stock1020 0xe73800 4 := transportWord z121 0x52ecabb6aba2a2b9360a7ad8a 10 (by decide +kernel)

def u125 : Job := ⟨0xffc00, 0xacc00, 0xffffff, 0x0, 0x0, 4, [], [inputWord 0x7c00 0xfff 0x333333 0x0 0x0, inputWord 0xf8000 0xfff000 0xcccccc 0x0 0x0, inputWord 0x8400 0xf00f 0x0 0x0 0x0, inputWord 0x10800 0xf0 0x444444 0x0 0x0, inputWord 0x21000 0xf0000 0x111111 0x0 0x0, inputWord 0x42000 0x0 0xaaaaaa 0x0 0x0, inputWord 0x84000 0xf00f00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z125 : Restricted.SubRefute stock1020 0xffc00 4 := Restricted.jobWith stock1020 u125 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z126 : Restricted.SubRefute stock1020 0x1f07c00 4 := transportWord z125 0x20fc4ef2b46b0a3d6a 7 (by decide +kernel)

theorem z127 : Restricted.SubRefute stock1020 0x1ff8000 4 := transportWord z125 0x8be1174db2545905bf0ebb6ccaae8a 12 (by decide +kernel)

theorem z128 : Restricted.SubRefute stock1020 0x6018 3 := transportWord z35 0x6b062 2 (by decide +kernel)

theorem z129 : Restricted.SubRefute stock1020 0xc0018 3 := transportWord z35 0x26e93062 3 (by decide +kernel)

theorem z130 : Restricted.SubRefute stock1020 0x1800018 3 := transportWord z35 0x30ebb062 3 (by decide +kernel)

def u131 : Job := ⟨0x94a409, 0x8409, 0xffff, 0x0, 0x0, 3, [], [inputWord 0x2400 0xf00 0x1111 0x0 0x0, inputWord 0x48000 0xf000 0x2222 0x0 0x0, inputWord 0x900000 0x0 0xcccc 0x0 0x0, inputWord 0x108401 0xff0f 0x4444 0x0 0x0, inputWord 0x842008 0xf0 0xbbbb 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z131 : Restricted.SubRefute stock1020 0x94a409 3 := Restricted.jobWith stock1020 u131 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z132 : Restricted.SubRefute stock1020 0xa5280a 3 := transportWord z131 0xabef2a3e0f5a820 6 (by decide +kernel)

theorem z133 : Restricted.SubRefute stock1020 0xc6300c 3 := transportWord z131 0xb3db253e2fbb68a62840 8 (by decide +kernel)

def u134 : Job := ⟨0x5ac0b, 0x8c0b, 0x3ffff, 0x0, 0x0, 3, [], [inputWord 0x2c00 0x7e00 0x9249 0x0 0x0, inputWord 0x58000 0x38000 0x36db6 0x0 0x0, inputWord 0x8401 0x38e07 0x0 0x0 0x0, inputWord 0x10802 0x7038 0x12492 0x0 0x0, inputWord 0x42008 0x1c0 0x2db6d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z134 : Restricted.SubRefute stock1020 0x5ac0b 3 := Restricted.jobWith stock1020 u134 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z135 : Restricted.SubRefute stock1020 0x6b40d 3 := transportWord z134 0x8ae4d82d8b7a841 6 (by decide +kernel)

theorem z136 : Restricted.SubRefute stock1020 0xb02c0b 3 := transportWord z134 0x83ef2ac28f5a820 6 (by decide +kernel)

theorem z137 : Restricted.SubRefute stock1020 0xd6800d 3 := transportWord z134 0x7ca0f6caf05becda2e2a10020 10 (by decide +kernel)

theorem z138 : Restricted.SubRefute stock1020 0xe0380e 3 := transportWord z134 0x52eedb2aab9360a7ad8a00440 10 (by decide +kernel)

theorem z139 : Restricted.SubRefute stock1020 0xe7000e 3 := transportWord z134 0x14d7aaefb36ab8a840 7 (by decide +kernel)

def u140 : Job := ⟨0x4a409, 0x8409, 0xff, 0x0, 0x0, 2, [], [inputWord 0x2400 0x30 0x55 0x0 0x0, inputWord 0x48000 0xc0 0xaa 0x0 0x0, inputWord 0x8401 0xf3 0x0 0x0 0x0, inputWord 0x42008 0xc 0xff 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z140 : Restricted.SubRefute stock1020 0x4a409 2 := Restricted.jobWith stock1020 u140 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u141 : Job := ⟨0x5280a, 0x80a, 0x1ff, 0x0, 0x0, 2, [], [inputWord 0x2800 0x1c0 0x49 0x0 0x0, inputWord 0x50000 0x0 0x1b6 0x0 0x0, inputWord 0x10802 0x1c7 0x92 0x0 0x0, inputWord 0x42008 0x38 0x16d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z141 : Restricted.SubRefute stock1020 0x5280a 2 := Restricted.jobWith stock1020 u141 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z142 : Restricted.SubRefute stock1020 0x6300c 2 := transportWord z141 0x22b9360b62c41 5 (by decide +kernel)

theorem z143 : Restricted.SubRefute stock1020 0x902409 2 := transportWord z141 0xbca905a820 4 (by decide +kernel)

theorem z144 : Restricted.SubRefute stock1020 0x948009 2 := transportWord z141 0x849b2bc28d7ac20 6 (by decide +kernel)

theorem z145 : Restricted.SubRefute stock1020 0xa0280a 2 := transportWord z140 0xbcaaf5a820 4 (by decide +kernel)

theorem z146 : Restricted.SubRefute stock1020 0xa5000a 2 := transportWord z141 0xbb6ab 2 (by decide +kernel)

theorem z147 : Restricted.SubRefute stock1020 0xc0300c 2 := transportWord z141 0xbb6cb9360b62c41 6 (by decide +kernel)

theorem z148 : Restricted.SubRefute stock1020 0xc6000c 2 := transportWord z140 0x7c9b2bbecd8a840 6 (by decide +kernel)

def u149 : Job := ⟨0x3c0f, 0xc0f, 0xfff, 0x0, 0x0, 2, [], [inputWord 0x3c00 0xf00 0xfff 0x0 0x0, inputWord 0x401 0x303 0x0 0x0 0x0, inputWord 0x802 0xc0c 0x0 0x0 0x0, inputWord 0x1004 0x30 0x555 0x0 0x0, inputWord 0x2008 0xc0 0xaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z149 : Restricted.SubRefute stock1020 0x3c0f 2 := Restricted.jobWith stock1020 u149 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z150 : Restricted.SubRefute stock1020 0x7800f 2 := transportWord z149 0x62e4d8b20b7a841 6 (by decide +kernel)

def u151 : Job := ⟨0xdec00, 0x8cc00, 0x7fff, 0x0, 0x0, 2, [], [inputWord 0x6c00 0x1ff 0x1249 0x0 0x0, inputWord 0xd8000 0x7e00 0x6db6 0x0 0x0, inputWord 0x8400 0xe07 0x0 0x0 0x0, inputWord 0x10800 0x38 0x2492 0x0 0x0, inputWord 0x42000 0x0 0x5b6d 0x0 0x0, inputWord 0x84000 0x71c0 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z151 : Restricted.SubRefute stock1020 0xdec00 2 := Restricted.jobWith stock1020 u151 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z152 : Restricted.SubRefute stock1020 0xef400 2 := transportWord z151 0x8ae6e9360b62dea 6 (by decide +kernel)

theorem z153 : Restricted.SubRefute stock1020 0xf0000f 2 := transportWord z149 0x52d8abb6ccaae8a00440 8 (by decide +kernel)

theorem z154 : Restricted.SubRefute stock1020 0x1b06c00 2 := transportWord z151 0x83f13bcab0a3d6a 6 (by decide +kernel)

theorem z155 : Restricted.SubRefute stock1020 0x1de8000 2 := transportWord z151 0x2537ca0f74db2c416fbbacda2e2a 11 (by decide +kernel)

theorem z156 : Restricted.SubRefute stock1020 0x1e07800 2 := transportWord z151 0x52f0ebb6caaae6e9360a7ad8a 10 (by decide +kernel)

theorem z157 : Restricted.SubRefute stock1020 0x1ef0000 2 := transportWord z151 0x6b94d7ab0fbbacdaae2a 8 (by decide +kernel)

def u158 : Job := ⟨0x19ce400, 0x108c400, 0xfffff, 0x0, 0x0, 2, [], [inputWord 0x6400 0xff 0x11111 0x0 0x0, inputWord 0xc8000 0xff00 0x22222 0x0 0x0, inputWord 0x1900000 0xf0000 0xccccc 0x0 0x0, inputWord 0x108400 0xf0f 0x44444 0x0 0x0, inputWord 0x842000 0x0 0xbbbbb 0x0 0x0, inputWord 0x1084000 0xff0f0 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z158 : Restricted.SubRefute stock1020 0x19ce400 2 := Restricted.jobWith stock1020 u158 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z159 : Restricted.SubRefute stock1020 0x1ad6800 2 := transportWord z158 0xabf13bca8f83d6a 6 (by decide +kernel)

theorem z160 : Restricted.SubRefute stock1020 0x1ce7000 2 := transportWord z158 0x2cf74db253e2fc3aeda298a 9 (by decide +kernel)

theorem z161 : Restricted.SubRefute stock1020 0x2409 1 := transportWord z53 0x6b062 2 (by decide +kernel)

theorem z162 : Restricted.SubRefute stock1020 0x280a 1 := transportWord z53 0x6b16a18820 4 (by decide +kernel)

theorem z163 : Restricted.SubRefute stock1020 0x48009 1 := transportWord z53 0x24c7a862 3 (by decide +kernel)

theorem z164 : Restricted.SubRefute stock1020 0x6000c 1 := transportWord z53 0x9322a00860 4 (by decide +kernel)

theorem z165 : Restricted.SubRefute stock1020 0xa0000a 1 := transportWord z53 0xbb2aa18820 4 (by decide +kernel)

theorem z166 : Restricted.SubRefute stock1020 0xc0000c 1 := transportWord z53 0xbb2ca00860 4 (by decide +kernel)

def u167 : Job := ⟨0x5ac00, 0x8c00, 0x1ff, 0x0, 0x0, 1, [], [inputWord 0x2c00 0x3f 0x49 0x0 0x0, inputWord 0x58000 0x1c0 0x1b6 0x0 0x0, inputWord 0x8400 0x1c7 0x0 0x0 0x0, inputWord 0x10800 0x38 0x92 0x0 0x0, inputWord 0x42000 0x0 0x16d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z167 : Restricted.SubRefute stock1020 0x5ac00 1 := Restricted.jobWith stock1020 u167 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z168 : Restricted.SubRefute stock1020 0x6b400 1 := transportWord z167 0x22b9360b62dea 5 (by decide +kernel)

theorem z169 : Restricted.SubRefute stock1020 0xd6800 1 := transportWord z167 0x9bdca 2 (by decide +kernel)

def u170 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa69a69a69a69a69a69a69a69a69a69a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659659659659249249249249249249249248e38e38e38e38e28a28a1861861861, 11, [(0xffc1f, 10), (0x1f07c1f, 10), (0x1ff801f, 10), (0x17bdc17, 10), (0x1bdec1b, 10), (0x1def41d, 10), (0x1ef781e, 10), (0xf781e, 9), (0x1bd801b, 9), (0x1d0741d, 9), (0xf7bc0f, 9), (0xdec1b, 8), (0xef41d, 8), (0x19ce419, 8), (0x1ad681a, 8), (0x1b06c1b, 8), (0x1ce701c, 8), (0x1de801d, 8), (0x1e0781e, 8), (0x1ef001e, 8), (0xd681a, 7), (0xe701c, 7), (0x1906419, 7), (0x19c8019, 7), (0x1ad001a, 7), (0x1c0701c, 7), (0xbdc17, 7), (0xb5ac0b, 7), (0xd6b40d, 7), (0xe7380e, 7), (0xf7bc00, 7), (0x139cc13, 7), (0x15ad415, 7), (0x16b5816, 7), (0x1705c17, 7), (0x17b8017, 7), (0x118c411, 6), (0x1294812, 6), (0x14a5014, 6), (0x18c6018, 6), (0x9cc13, 6), (0xad415, 6), (0xb5816, 6), (0xce419, 6), (0x739c00, 6), (0x1304c13, 6), (0x1398013, 6), (0x1505415, 6), (0x15a8015, 6), (0x1605816, 6), (0x16b0016, 6), (0x1a0681a, 6), (0x1ce001c, 6), (0x7c1f, 6), (0xf801f, 6), (0x1f0001f, 6), (0x7bc0f, 6), (0xf03c0f, 6), (0xf7800f, 6), (0x5415, 5), (0x5816, 5), (0x6419, 5), (0x681a, 5), (0x94812, 5), (0x98013, 5), (0xa5014, 5), (0xb0016, 5), (0xc6018, 5), (0xc8019, 5), (0xe001c, 5), (0x1104411, 5), (0x1188011, 5), (0x1290012, 5), (0x1300013, 5), (0x1405014, 5), (0x1500015, 5), (0x1806018, 5), (0x18c0018, 5), (0x1a0001a, 5), (0x1c0001c, 5), (0x7380e, 5), (0xb5800b, 5), (0xb5ac00, 5), (0xd0340d, 5), (0xd6b400, 5), (0xe73800, 5), (0xffc00, 5), (0x1f07c00, 5), (0x1ff8000, 5), (0x5014, 4), (0x6018, 4), (0x90012, 4), (0xc0018, 4), (0x1100011, 4), (0x1800018, 4), (0x31806, 4), (0x39c00, 4), (0xb5800, 4), (0x318003, 4), (0x318c00, 4), (0x501405, 4), (0x529400, 4), (0x631800, 4), (0x701c00, 4), (0x738000, 4), (0x1398000, 4), (0x1505400, 4), (0x94a409, 4), (0xa5280a, 4), (0xc6300c, 4), (0x5ac0b, 4), (0x6b40d, 4), (0xb02c0b, 4), (0xd6800d, 4), (0xe0380e, 4), (0xe7000e, 4), (0x31800, 3), (0x318000, 3), (0x501400, 3), (0x4a409, 3), (0x5280a, 3), (0x6300c, 3), (0x902409, 3), (0x948009, 3), (0xa0280a, 3), (0xa5000a, 3), (0xc0300c, 3), (0xc6000c, 3), (0x3c0f, 3), (0x7800f, 3), (0xdec00, 3), (0xef400, 3), (0xf0000f, 3), (0x1b06c00, 3), (0x1de8000, 3), (0x1e07800, 3), (0x1ef0000, 3), (0x19ce400, 3), (0x1ad6800, 3), (0x1ce7000, 3), (0x1405, 2), (0x1806, 2), (0x2409, 2), (0x280a, 2), (0x18003, 2), (0x30006, 2), (0x48009, 2), (0x6000c, 2), (0x300003, 2), (0x500005, 2), (0xa0000a, 2), (0xc0000c, 2), (0x4c13, 2), (0x5ac00, 2), (0x6b400, 2), (0x8c411, 2), (0x9cc00, 2), (0xa8015, 2), (0xad400, 2), (0xd6800, 2)], [inputWord 0x7c00 0x1fffff0000000 0x60c183060c183060c18306 0x40000000041041041041000000000001001001000040040040040000000040040040000000000041000000001000001041040001000000000040041040040041040041001001000000001000041001001001001000000000000000040000000000000001040000040040000000000001000000001000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1041041000000041041000000040041000001001001001000001000001001000000001000040001000000001040001040040000040000041001041040001000000000001041040040040040040040040040000000000000001000000000000040001000001000040000000040000000000040 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x41041041041000000041041041041000000000000041041000000000041040001000000041000000000000000000041040001041040001000000001000000000000000041041041041041040001001040000000000000041041000000000000000000001000000041000000000001040000040000000001 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x40000000000041000040040040040041001040000000000041041000041000001041000000041000000001000000040041001041040000040000001041041001001000040041040041001000000000001041040000000001000041040000040000040000041000041041001001000000000041000000000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x1040041000040040041000001001040040001000040000041000041040041000000040040040041000000041000000001041001040000001040000040041041000041041040040000040040000000001000001040000040040041001000001000001000040041040000041000041000040000040000000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x40001040041001001001001041000001040000040001000000041041001040040000001001001040040000000041000001041041000000000001040001041000041041001040001041040000000000000040000001040040001040041000000040000040001041001000000041040040001000001000000 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x1041040001000041000041000041000000000000000000000000000000001041000000000000001041041041041041040040040040000000000000000000041041041000001041040001040000000000001041041041001041001041041041040000001000000000000000000000000000000000040000 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x1040041041041041041041000000000001000041041041041041041041041041041041040001041041041001040000000000000041041041000000000000000000000000000000001041000000000000000001000000000000000000001041040000000000000000000000001000000000000000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_0 : (u170.roots.take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_1 : ((u170.roots.drop 1).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_2 : ((u170.roots.drop 2).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_3 : ((u170.roots.drop 3).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_4 : ((u170.roots.drop 4).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_5 : (u170.roots.drop 5).all (Restricted.closeWith u170 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z170 : Restricted.SubRefute stock1020 0x1fffc1f 11 := Restricted.jobWith stock1020 u170 [] (by decide +kernel) (ball_cons z1 (ball_cons z2 (ball_cons z3 (ball_cons z74 (ball_cons z76 (ball_cons z77 (ball_cons z78 (ball_cons z0 (ball_cons z75 (ball_cons z79 (ball_cons z80 (ball_cons z81 (ball_cons z82 (ball_cons z83 (ball_cons z84 (ball_cons z85 (ball_cons z86 (ball_cons z87 (ball_cons z88 (ball_cons z89 (ball_cons z90 (ball_cons z91 (ball_cons z92 (ball_cons z93 (ball_cons z94 (ball_cons z95 (ball_cons z4 (ball_cons z96 (ball_cons z97 (ball_cons z98 (ball_cons z99 (ball_cons z5 (ball_cons z6 (ball_cons z7 (ball_cons z8 (ball_cons z9 (ball_cons z10 (ball_cons z11 (ball_cons z12 (ball_cons z100 (ball_cons z13 (ball_cons z14 (ball_cons z15 (ball_cons z101 (ball_cons z16 (ball_cons z17 (ball_cons z18 (ball_cons z19 (ball_cons z20 (ball_cons z21 (ball_cons z22 (ball_cons z102 (ball_cons z103 (ball_cons z104 (ball_cons z105 (ball_cons z106 (ball_cons z107 (ball_cons z108 (ball_cons z109 (ball_cons z23 (ball_cons z24 (ball_cons z110 (ball_cons z111 (ball_cons z25 (ball_cons z26 (ball_cons z27 (ball_cons z28 (ball_cons z112 (ball_cons z113 (ball_cons z114 (ball_cons z29 (ball_cons z30 (ball_cons z31 (ball_cons z32 (ball_cons z33 (ball_cons z34 (ball_cons z115 (ball_cons z116 (ball_cons z117 (ball_cons z118 (ball_cons z119 (ball_cons z120 (ball_cons z121 (ball_cons z122 (ball_cons z123 (ball_cons z124 (ball_cons z125 (ball_cons z126 (ball_cons z127 (ball_cons z35 (ball_cons z128 (ball_cons z36 (ball_cons z129 (ball_cons z37 (ball_cons z130 (ball_cons z38 (ball_cons z39 (ball_cons z40 (ball_cons z41 (ball_cons z42 (ball_cons z43 (ball_cons z44 (ball_cons z45 (ball_cons z46 (ball_cons z47 (ball_cons z48 (ball_cons z49 (ball_cons z131 (ball_cons z132 (ball_cons z133 (ball_cons z134 (ball_cons z135 (ball_cons z136 (ball_cons z137 (ball_cons z138 (ball_cons z139 (ball_cons z50 (ball_cons z51 (ball_cons z52 (ball_cons z140 (ball_cons z141 (ball_cons z142 (ball_cons z143 (ball_cons z144 (ball_cons z145 (ball_cons z146 (ball_cons z147 (ball_cons z148 (ball_cons z149 (ball_cons z150 (ball_cons z151 (ball_cons z152 (ball_cons z153 (ball_cons z154 (ball_cons z155 (ball_cons z156 (ball_cons z157 (ball_cons z158 (ball_cons z159 (ball_cons z160 (ball_cons z53 (ball_cons z54 (ball_cons z161 (ball_cons z162 (ball_cons z55 (ball_cons z56 (ball_cons z163 (ball_cons z164 (ball_cons z57 (ball_cons z58 (ball_cons z165 (ball_cons z166 (ball_cons z59 (ball_cons z167 (ball_cons z168 (ball_cons z60 (ball_cons z61 (ball_cons z62 (ball_cons z63 (ball_cons z169 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (all_first u170.roots (Restricted.closeWith u170 []) 1 x170_0 (all_next u170.roots (Restricted.closeWith u170 []) 1 1 x170_1 (all_next u170.roots (Restricted.closeWith u170 []) 2 1 x170_2 (all_next u170.roots (Restricted.closeWith u170 []) 3 1 x170_3 (all_next u170.roots (Restricted.closeWith u170 []) 4 1 x170_4 x170_5)))))

theorem z171 : Restricted.SubRefute stock1020 0x1fffc1f 10 := Restricted.smaller stock1020 z170 (by decide)

theorem z172 : Restricted.SubRefute stock1017 0x17bdc17 9 := transportWord z74 0xc5a71611c258540 6 (by decide +kernel)

def u173 : Job := ⟨0x1bdec1b, 0x128cc0b, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1b 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0xd8000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0x1b00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f000fc003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f00003f000fc0 0x104104104104104 0x0 0x0, inputWord 0x842008 0x3f000 0xaaaaaaaaaaaaaaa 0x0 0x0, inputWord 0x1084010 0xfc0fc0fc0000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z173 : Restricted.SubRefute stock1017 0x1bdec1b 8 := Restricted.jobWith stock1017 u173 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u174 : Job := ⟨0x1def41d, 0x14ac40d, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1d 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0xe8000 0xffffc0000000 0x208208208208208 0x0 0x0, inputWord 0x1d00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0xfc0fc003f 0x410410410410410 0x0 0x0, inputWord 0x421004 0x3f03f000000fc0 0x82082082082082 0x0 0x0, inputWord 0x842008 0x3f000 0xb2cb2cb2cb2cb2c 0x0 0x0, inputWord 0x1084010 0xfc0fc003f000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z174 : Restricted.SubRefute stock1017 0x1def41d 8 := Restricted.jobWith stock1017 u174 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z175 : Restricted.SubRefute stock1017 0x1ef781e 8 := transportWord z174 0xabf13bcad1a3e0f5a820 8 (by decide +kernel)

def u176 : Job := ⟨0xffc1f, 0xacc0f, 0x3ffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0xf8000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x8401 0xf801f0001f 0x0 0x0 0x0, inputWord 0x10802 0x3e0003e0 0x1084210842108 0x0 0x0, inputWord 0x21004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x42008 0xf8000 0x294a5294a5294 0x0 0x0, inputWord 0x84010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z176 : Restricted.SubRefute stock1017 0xffc1f 7 := Restricted.jobWith stock1017 u176 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z177 : Restricted.SubRefute stock1017 0x1f07c1f 7 := transportWord z176 0x83f13bcad1ac28f5a820 8 (by decide +kernel)

def u178 : Job := ⟨0x1ff801f, 0x16a800f, 0x3ffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0xf8000 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0x1f00000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x108001 0x1f0001f 0x1084210842108 0x0 0x0, inputWord 0x210002 0xf8000003e0 0x421084210842 0x0 0x0, inputWord 0x420004 0x1f003e007c00 0x0 0x0 0x0, inputWord 0x840008 0xf8000 0x294a5294a5294 0x0 0x0, inputWord 0x1080010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z178 : Restricted.SubRefute stock1017 0x1ff801f 7 := Restricted.jobWith stock1017 u178 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u179 : Job := ⟨0x1fffc00, 0x16acc00, 0x3fffffffffffff, 0x0, 0x0, 7, [], [inputWord 0xf8000 0xffffc0000 0xc30c30c30c30c 0x0 0x0, inputWord 0x1f00000 0x3ffff000000000 0x30c30c30c30c30 0x0 0x0, inputWord 0x108400 0xfc003f 0x10410410410410 0x0 0x0, inputWord 0x210800 0x3f000000fc0 0x4104104104104 0x0 0x0, inputWord 0x421000 0xfc003f000000 0x1041041041041 0x0 0x0, inputWord 0x842000 0x0 0x2aaaaaaaaaaaaa 0x0 0x0, inputWord 0x1084000 0x3f000fc003f000 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z179 : Restricted.SubRefute stock1017 0x1fffc00 7 := Restricted.jobWith stock1017 u179 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u180 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x0, 0x0, 7, [], [inputWord 0xf 0xffffff 0x0 0x0 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f03f00003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x0 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x0 0x0, inputWord 0x842008 0xfc0000 0xaaaaaaaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z180 : Restricted.SubRefute stock1017 0xf7bc0f 7 := Restricted.jobWith stock1017 u180 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z181 : Restricted.SubRefute stock1017 0xbdc17 6 := transportWord z4 0x271611c258540 5 (by decide +kernel)

def u182 : Job := ⟨0xdec1b, 0x8cc0b, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0xfff 0x11111111 0x0 0x0, inputWord 0xd8000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf00f00f 0x0 0x0 0x0, inputWord 0x10802 0xf00f0 0x44444444 0x0 0x0, inputWord 0x42008 0xf00 0xaaaaaaaa 0x0 0x0, inputWord 0x84010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z182 : Restricted.SubRefute stock1017 0xdec1b 6 := Restricted.jobWith stock1017 u182 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u183 : Job := ⟨0xef41d, 0xac40d, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1d 0xfff 0x11111111 0x0 0x0, inputWord 0xe8000 0xfff00000 0x88888888 0x0 0x0, inputWord 0x8401 0xf0f00f 0x0 0x0 0x0, inputWord 0x21004 0xf0000f0 0x22222222 0x0 0x0, inputWord 0x42008 0xf00 0xcccccccc 0x0 0x0, inputWord 0x84010 0xf00f0000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z183 : Restricted.SubRefute stock1017 0xef41d 6 := Restricted.jobWith stock1017 u183 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u184 : Job := ⟨0xf781e, 0xa480e, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x1e 0x7fff 0x42108421 0x0 0x0, inputWord 0xf0000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x10802 0xf801f 0x210842108 0x0 0x0, inputWord 0x21004 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x42008 0x7c00 0x5294a5294 0x0 0x0, inputWord 0x84010 0x7c1f00000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z184 : Restricted.SubRefute stock1017 0xf781e 6 := Restricted.jobWith stock1017 u184 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z185 : Restricted.SubRefute stock1017 0x739c07 6 := transportWord z5 0x3169c48c111c258540 7 (by decide +kernel)

def u186 : Job := ⟨0xf7bc00, 0x628c00, 0xfffffffff, 0x0, 0x0, 6, [], [inputWord 0x78000 0xfff000 0x30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000 0xc30c30c30 0x0 0x0, inputWord 0x108400 0x3f03f 0x410410410 0x0 0x0, inputWord 0x210800 0x3f000fc0 0x104104104 0x0 0x0, inputWord 0x421000 0xfc0fc0000 0x41041041 0x0 0x0, inputWord 0x842000 0x0 0xaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z186 : Restricted.SubRefute stock1017 0xf7bc00 6 := Restricted.jobWith stock1017 u186 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z187 : Restricted.SubRefute stock1017 0x15ad415 6 := transportWord z5 0xc56d572e2b0b88b62c0a81261105e0 12 (by decide +kernel)

theorem z188 : Restricted.SubRefute stock1017 0x16b5816 6 := transportWord z5 0x1cb52ecaaaf0ea2a2e0b88a02d8a8126078440 15 (by decide +kernel)

theorem z189 : Restricted.SubRefute stock1017 0x1705c17 6 := transportWord z4 0x9c60fc4ed1ac28f611c250560 10 (by decide +kernel)

theorem z190 : Restricted.SubRefute stock1017 0x17bdc00 6 := transportWord z4 0x26f8ce1154dd16416f0388c12c2ac12c2a8680 15 (by decide +kernel)

theorem z191 : Restricted.SubRefute stock1017 0x1b06c1b 6 := transportWord z182 0x20fc4ef2ac28f5a820 7 (by decide +kernel)

def u192 : Job := ⟨0x1bd801b, 0x128800b, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0x7fff 0x42108421 0x0 0x0, inputWord 0xd8000 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0x1b00000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x108001 0xf801f 0x210842108 0x0 0x0, inputWord 0x210002 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x840008 0x7c00 0x5294a5294 0x0 0x0, inputWord 0x1080010 0x7c1f00000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z192 : Restricted.SubRefute stock1017 0x1bd801b 6 := Restricted.jobWith stock1017 u192 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u193 : Job := ⟨0x1ce701c, 0x14a400c, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x1c 0x3ff 0x42108421 0x0 0x0, inputWord 0xe0000 0x1ff8000 0x210842108 0x0 0x0, inputWord 0x1c00000 0x7fe000000 0x421084210 0x0 0x0, inputWord 0x421004 0x3e0f801f 0x84210842 0x0 0x0, inputWord 0x842008 0x3e0 0x739ce739c 0x0 0x0, inputWord 0x1084010 0x7c1f07c00 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z193 : Restricted.SubRefute stock1017 0x1ce701c 6 := Restricted.jobWith stock1017 u193 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z194 : Restricted.SubRefute stock1017 0x1d0741d 6 := transportWord z184 0xc4ef2b46905a820 6 (by decide +kernel)

def u195 : Job := ⟨0x1de801d, 0x14a800d, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1d 0xfff 0x11111111 0x0 0x0, inputWord 0xe8000 0xfff000 0x22222222 0x0 0x0, inputWord 0x1d00000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x108001 0xf00f 0x44444444 0x0 0x0, inputWord 0x420004 0xf0f00f0 0x0 0x0 0x0, inputWord 0x840008 0xf00 0xaaaaaaaa 0x0 0x0, inputWord 0x1080010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z195 : Restricted.SubRefute stock1017 0x1de801d 6 := Restricted.jobWith stock1017 u195 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z196 : Restricted.SubRefute stock1017 0x1e0781e 6 := transportWord z183 0xc4ef2b46af5a820 6 (by decide +kernel)

theorem z197 : Restricted.SubRefute stock1017 0x1ef001e 6 := transportWord z195 0x2afc4ef2b468f83c20 7 (by decide +kernel)

theorem z198 : Restricted.SubRefute stock1017 0x529405 5 := transportWord z10 0xc5a712304470940 6 (by decide +kernel)

theorem z199 : Restricted.SubRefute stock1017 0x631806 5 := transportWord z10 0x9daaf8cf11a3e0f23160111c250020 12 (by decide +kernel)

theorem z200 : Restricted.SubRefute stock1017 0x14a5014 5 := transportWord z10 0xb4d5373e2f0388a62a84c0040 10 (by decide +kernel)

theorem z201 : Restricted.SubRefute stock1017 0x39c07 5 := transportWord z13 0x9c48c111c258540 6 (by decide +kernel)

theorem z202 : Restricted.SubRefute stock1017 0xad415 5 := transportWord z13 0x72e2b0b88b62c0a81261105e0 10 (by decide +kernel)

theorem z203 : Restricted.SubRefute stock1017 0xb5816 5 := transportWord z15 0x9c58470961 4 (by decide +kernel)

def u204 : Job := ⟨0xd681a, 0x8480a, 0xfffff, 0x0, 0x0, 5, [], [inputWord 0x1a 0xff 0x11111 0x0 0x0, inputWord 0xd0000 0xf0000 0xccccc 0x0 0x0, inputWord 0x10802 0xf0f 0x44444 0x0 0x0, inputWord 0x42008 0xf0 0xaaaaa 0x0 0x0, inputWord 0x84010 0xff000 0x11111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z204 : Restricted.SubRefute stock1017 0xd681a 5 := Restricted.jobWith stock1017 u204 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u205 : Job := ⟨0xe701c, 0xa400c, 0xfffff, 0x0, 0x0, 5, [], [inputWord 0x1c 0xff 0x11111 0x0 0x0, inputWord 0xe0000 0xff000 0x88888 0x0 0x0, inputWord 0x21004 0xf00f 0x22222 0x0 0x0, inputWord 0x42008 0xf0 0xccccc 0x0 0x0, inputWord 0x84010 0xf0f00 0x11111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z205 : Restricted.SubRefute stock1017 0xe701c 5 := Restricted.jobWith stock1017 u205 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z206 : Restricted.SubRefute stock1017 0x701c07 5 := transportWord z13 0x20fb4eb0a3c8c111c250560 9 (by decide +kernel)

theorem z207 : Restricted.SubRefute stock1017 0x739c00 5 := transportWord z15 0x2d374590ab88c12e8478941 9 (by decide +kernel)

theorem z208 : Restricted.SubRefute stock1017 0x1398013 5 := transportWord z16 0x3169c58458540 5 (by decide +kernel)

theorem z209 : Restricted.SubRefute stock1017 0x1505415 5 := transportWord z15 0x271c4ed1a402a611c200560 9 (by decide +kernel)

theorem z210 : Restricted.SubRefute stock1017 0x15ad400 5 := transportWord z13 0x26f84d5372b105bc0e202cb0aa8488580 13 (by decide +kernel)

theorem z211 : Restricted.SubRefute stock1017 0x1605816 5 := transportWord z13 0x53b0bb2aae0b88a02d8a8126078440 12 (by decide +kernel)

theorem z212 : Restricted.SubRefute stock1017 0x16b5800 5 := transportWord z13 0x7296e7ae6bc3c0e2002bb2aa488580 12 (by decide +kernel)

theorem z213 : Restricted.SubRefute stock1017 0x1906419 5 := transportWord z204 0x313bca905a820 5 (by decide +kernel)

def u214 : Job := ⟨0x19c8019, 0x1088009, 0xfffff, 0x0, 0x0, 5, [], [inputWord 0x19 0xff 0x11111 0x0 0x0, inputWord 0xc8000 0xff00 0x22222 0x0 0x0, inputWord 0x1900000 0xf0000 0xccccc 0x0 0x0, inputWord 0x108001 0xf0f 0x44444 0x0 0x0, inputWord 0x840008 0xf0 0xaaaaa 0x0 0x0, inputWord 0x1080010 0xff000 0x11111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z214 : Restricted.SubRefute stock1017 0x19c8019 5 := Restricted.jobWith stock1017 u214 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z215 : Restricted.SubRefute stock1017 0x1ad001a 5 := transportWord z214 0xabf13bca8f83c20 6 (by decide +kernel)

theorem z216 : Restricted.SubRefute stock1017 0x1c0701c 5 := transportWord z205 0x313bcad1 3 (by decide +kernel)

def u217 : Job := ⟨0x7c1f, 0x4c0f, 0x1fffff, 0x0, 0x0, 5, [], [inputWord 0x1f 0xfff 0x49249 0x0 0x0, inputWord 0x401 0x7007 0x0 0x0 0x0, inputWord 0x802 0x38038 0x0 0x0 0x0, inputWord 0x1004 0x1c0 0x92492 0x0 0x0, inputWord 0x2008 0xe00 0x124924 0x0 0x0, inputWord 0x4010 0x1c0000 0x49249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z217 : Restricted.SubRefute stock1017 0x7c1f 5 := Restricted.jobWith stock1017 u217 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u218 : Job := ⟨0xffc00, 0xacc00, 0xffffff, 0x0, 0x0, 5, [], [inputWord 0xf8000 0xfff000 0xcccccc 0x0 0x0, inputWord 0x8400 0xf00f 0x0 0x0 0x0, inputWord 0x10800 0xf0 0x444444 0x0 0x0, inputWord 0x21000 0xf0000 0x111111 0x0 0x0, inputWord 0x42000 0x0 0xaaaaaa 0x0 0x0, inputWord 0x84000 0xf00f00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z218 : Restricted.SubRefute stock1017 0xffc00 5 := Restricted.jobWith stock1017 u218 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z219 : Restricted.SubRefute stock1017 0x1f07c00 5 := transportWord z218 0x20fc4ef2b46b0a3d6a 7 (by decide +kernel)

def u220 : Job := ⟨0xb5ac0b, 0x208c0b, 0x7ffffffff, 0x0, 0x0, 5, [], [inputWord 0xb 0x7fff 0x0 0x0 0x0, inputWord 0x58000 0x3e000000 0x18c6318c6 0x0 0x0, inputWord 0xb00000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x108401 0x3e0f801f 0x210842108 0x0 0x0, inputWord 0x210802 0x7c1f003e0 0x84210842 0x0 0x0, inputWord 0x842008 0x7c00 0x56b5ad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z220 : Restricted.SubRefute stock1017 0xb5ac0b 5 := Restricted.jobWith stock1017 u220 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z221 : Restricted.SubRefute stock1017 0x5415 4 := transportWord z23 0x18470940 3 (by decide +kernel)

theorem z222 : Restricted.SubRefute stock1017 0x5816 4 := transportWord z23 0x160611c250020 5 (by decide +kernel)

theorem z223 : Restricted.SubRefute stock1017 0x6419 4 := transportWord z23 0x1a4611c218940 5 (by decide +kernel)

theorem z224 : Restricted.SubRefute stock1017 0x681a 4 := transportWord z23 0x1a4581847086250020 7 (by decide +kernel)

theorem z225 : Restricted.SubRefute stock1017 0x31806 4 := transportWord z25 0x2712304470961 5 (by decide +kernel)

theorem z226 : Restricted.SubRefute stock1017 0x39c00 4 := transportWord z23 0x22e2304a02a0478960 7 (by decide +kernel)

theorem z227 : Restricted.SubRefute stock1017 0xa5014 4 := transportWord z25 0x72e2b0b88b62e0498441 8 (by decide +kernel)

theorem z228 : Restricted.SubRefute stock1017 0xb5800 4 := transportWord z23 0x6380e230409aa2480960 8 (by decide +kernel)

theorem z229 : Restricted.SubRefute stock1017 0x501405 4 := transportWord z25 0xb4e902302a111c200560 8 (by decide +kernel)

theorem z230 : Restricted.SubRefute stock1017 0x529400 4 := transportWord z25 0xb4e908b9eb61141 6 (by decide +kernel)

theorem z231 : Restricted.SubRefute stock1017 0x631800 4 := transportWord z25 0x5bacb9aeae22c2b89181 8 (by decide +kernel)

theorem z232 : Restricted.SubRefute stock1017 0x701c00 4 := transportWord z23 0x18ab388c12aa4a0960 7 (by decide +kernel)

theorem z233 : Restricted.SubRefute stock1017 0x1405014 4 := transportWord z25 0x1cbc3acb0b88b62e0498441 9 (by decide +kernel)

theorem z234 : Restricted.SubRefute stock1017 0x1505400 4 := transportWord z23 0x7298e0388c12b04b0a80 8 (by decide +kernel)

def u235 : Job := ⟨0xd801b, 0x8800b, 0x7fff, 0x0, 0x0, 4, [], [inputWord 0x1b 0x1ff 0x1249 0x0 0x0, inputWord 0xd8000 0x7e00 0x6db6 0x0 0x0, inputWord 0x8001 0xe07 0x0 0x0 0x0, inputWord 0x10002 0x38 0x2492 0x0 0x0, inputWord 0x40008 0x1c0 0x4924 0x0 0x0, inputWord 0x80010 0x7000 0x1249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z235 : Restricted.SubRefute stock1017 0xd801b 4 := Restricted.jobWith stock1017 u235 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z236 : Restricted.SubRefute stock1017 0xf001e 4 := transportWord z235 0x8bc40 2 (by decide +kernel)

theorem z237 : Restricted.SubRefute stock1017 0x1b0001b 4 := transportWord z235 0x83f13bcab0a3c20 6 (by decide +kernel)

theorem z238 : Restricted.SubRefute stock1017 0x1d0001d 4 := transportWord z235 0x20fc4ef2b428f10020 7 (by decide +kernel)

def u239 : Job := ⟨0xb5ac00, 0x208c00, 0xfffff, 0x0, 0x0, 4, [], [inputWord 0x58000 0x7c00 0x318c6 0x0 0x0, inputWord 0xb00000 0xf8000 0xc6318 0x0 0x0, inputWord 0x108400 0x7c1f 0x42108 0x0 0x0, inputWord 0x210800 0xf83e0 0x10842 0x0 0x0, inputWord 0x842000 0x0 0xad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z239 : Restricted.SubRefute stock1017 0xb5ac00 4 := Restricted.jobWith stock1017 u239 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u240 : Job := ⟨0x1ce001c, 0x14a000c, 0x3ffff, 0x0, 0x0, 4, [], [inputWord 0x1c 0x3f 0x9249 0x0 0x0, inputWord 0xe0000 0xfc0 0x12492 0x0 0x0, inputWord 0x1c00000 0x3f000 0x24924 0x0 0x0, inputWord 0x420004 0x71c7 0x0 0x0 0x0, inputWord 0x840008 0x38 0x36db6 0x0 0x0, inputWord 0x1080010 0x38e00 0x9249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z240 : Restricted.SubRefute stock1017 0x1ce001c 4 := Restricted.jobWith stock1017 u240 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z241 : Restricted.SubRefute stock1017 0x1ff8000 4 := transportWord z125 0x8be1174db2545905bf0ebb6ccaae8a 12 (by decide +kernel)

def u242 : Job := ⟨0xf7800f, 0x62800f, 0xffffffff, 0x0, 0x0, 4, [], [inputWord 0xf 0xffff 0x0 0x0 0x0, inputWord 0x78000 0xff0000 0x33333333 0x0 0x0, inputWord 0xf00000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x108001 0xf000f 0x44444444 0x0 0x0, inputWord 0x210002 0xf0000f0 0x11111111 0x0 0x0, inputWord 0x420004 0xf0f00f00 0x0 0x0 0x0, inputWord 0x840008 0xf000 0xaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z242 : Restricted.SubRefute stock1017 0xf7800f 4 := Restricted.jobWith stock1017 u242 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z243 : Restricted.SubRefute stock1017 0x5014 3 := transportWord z35 0x611c2 2 (by decide +kernel)

theorem z244 : Restricted.SubRefute stock1017 0x6018 3 := transportWord z35 0x6918470862 4 (by decide +kernel)

theorem z245 : Restricted.SubRefute stock1017 0x31800 3 := transportWord z35 0x8b88c81162 4 (by decide +kernel)

theorem z246 : Restricted.SubRefute stock1017 0x501400 3 := transportWord z35 0xb388ca1142 4 (by decide +kernel)

theorem z247 : Restricted.SubRefute stock1017 0x94812 3 := transportWord z38 0x2717098220961 5 (by decide +kernel)

theorem z248 : Restricted.SubRefute stock1017 0x98013 3 := transportWord z39 0x9c58458540 4 (by decide +kernel)

theorem z249 : Restricted.SubRefute stock1017 0xb0016 3 := transportWord z39 0x7c66f0898450961 6 (by decide +kernel)

theorem z250 : Restricted.SubRefute stock1017 0xc8019 3 := transportWord z39 0x2719418458d40 5 (by decide +kernel)

def u251 : Job := ⟨0xd001a, 0x8000a, 0x1ff, 0x0, 0x0, 3, [], [inputWord 0x1a 0x3f 0x49 0x0 0x0, inputWord 0xd0000 0x1c0 0x1b6 0x0 0x0, inputWord 0x10002 0x7 0x92 0x0 0x0, inputWord 0x40008 0x38 0x124 0x0 0x0, inputWord 0x80010 0x1c0 0x49 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z251 : Restricted.SubRefute stock1017 0xd001a 3 := Restricted.jobWith stock1017 u251 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z252 : Restricted.SubRefute stock1017 0xe001c 3 := transportWord z39 0x2117c67093d8458d42 7 (by decide +kernel)

theorem z253 : Restricted.SubRefute stock1017 0x318003 3 := transportWord z39 0x2b1a302b78540 5 (by decide +kernel)

theorem z254 : Restricted.SubRefute stock1017 0x318c00 3 := transportWord z38 0xac590a304b78941 6 (by decide +kernel)

theorem z255 : Restricted.SubRefute stock1017 0x738000 3 := transportWord z39 0x8be11545905beccaae8a 8 (by decide +kernel)

theorem z256 : Restricted.SubRefute stock1017 0x1104411 3 := transportWord z38 0xc46907082a6088200560 8 (by decide +kernel)

theorem z257 : Restricted.SubRefute stock1017 0x1188011 3 := transportWord z39 0x1ecc468f53e6c2280a81160 9 (by decide +kernel)

theorem z258 : Restricted.SubRefute stock1017 0x1290012 3 := transportWord z39 0x53e2ac458aabe6c2282a81161 10 (by decide +kernel)

theorem z259 : Restricted.SubRefute stock1017 0x1300013 3 := transportWord z39 0x83f11ac28f0058450560 8 (by decide +kernel)

theorem z260 : Restricted.SubRefute stock1017 0x1398000 3 := transportWord z39 0x8be0fc45905beaca2e6a 8 (by decide +kernel)

theorem z261 : Restricted.SubRefute stock1017 0x1500015 3 := transportWord z39 0x83f11b428f0098450960 8 (by decide +kernel)

theorem z262 : Restricted.SubRefute stock1017 0x18c0018 3 := transportWord z251 0x90c2384b1098ee1 6 (by decide +kernel)

theorem z263 : Restricted.SubRefute stock1017 0x1900019 3 := transportWord z251 0xc4ef2a4020 4 (by decide +kernel)

theorem z264 : Restricted.SubRefute stock1017 0x1a0001a 3 := transportWord z39 0xc46f0abd8458d41 6 (by decide +kernel)

theorem z265 : Restricted.SubRefute stock1017 0x1c0001c 3 := transportWord z39 0xc46f0b3d8458d42 6 (by decide +kernel)

def u266 : Job := ⟨0x5ac0b, 0x8c0b, 0x3ffff, 0x0, 0x0, 3, [], [inputWord 0xb 0x1ff 0x0 0x0 0x0, inputWord 0x58000 0x38000 0x36db6 0x0 0x0, inputWord 0x8401 0x38e07 0x0 0x0 0x0, inputWord 0x10802 0x7038 0x12492 0x0 0x0, inputWord 0x42008 0x1c0 0x2db6d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z266 : Restricted.SubRefute stock1017 0x5ac0b 3 := Restricted.jobWith stock1017 u266 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z267 : Restricted.SubRefute stock1017 0xb02c0b 3 := transportWord z266 0x83ef2ac28f5a820 6 (by decide +kernel)

theorem z268 : Restricted.SubRefute stock1017 0x90012 2 := transportWord z50 0x27161161 3 (by decide +kernel)

theorem z269 : Restricted.SubRefute stock1017 0xc0018 2 := transportWord z50 0x9c65061163 4 (by decide +kernel)

theorem z270 : Restricted.SubRefute stock1017 0x318000 2 := transportWord z50 0xac590a31eb 4 (by decide +kernel)

theorem z271 : Restricted.SubRefute stock1017 0x1100011 2 := transportWord z50 0xc469061160 4 (by decide +kernel)

theorem z272 : Restricted.SubRefute stock1017 0x1800018 2 := transportWord z50 0xc46f061163 4 (by decide +kernel)

def u273 : Job := ⟨0x5280a, 0x80a, 0x1ff, 0x0, 0x0, 2, [], [inputWord 0xa 0x3f 0x0 0x0 0x0, inputWord 0x50000 0x0 0x1b6 0x0 0x0, inputWord 0x10802 0x1c7 0x92 0x0 0x0, inputWord 0x42008 0x38 0x16d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z273 : Restricted.SubRefute stock1017 0x5280a 2 := Restricted.jobWith stock1017 u273 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u274 : Job := ⟨0x5ac00, 0x8c00, 0x1ff, 0x0, 0x0, 2, [], [inputWord 0x58000 0x1c0 0x1b6 0x0 0x0, inputWord 0x8400 0x1c7 0x0 0x0 0x0, inputWord 0x10800 0x38 0x92 0x0 0x0, inputWord 0x42000 0x0 0x16d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z274 : Restricted.SubRefute stock1017 0x5ac00 2 := Restricted.jobWith stock1017 u274 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z275 : Restricted.SubRefute stock1017 0xd6800 2 := transportWord z274 0x9bdca 2 (by decide +kernel)

theorem z276 : Restricted.SubRefute stock1017 0x902409 2 := transportWord z273 0xbca905a820 4 (by decide +kernel)

theorem z277 : Restricted.SubRefute stock1017 0xb02c00 2 := transportWord z274 0x20fbcab0a3d6a 5 (by decide +kernel)

theorem z278 : Restricted.SubRefute stock1017 0x1906400 2 := transportWord z274 0x24f83f12bc28f7296a 7 (by decide +kernel)

def u279 : Job := ⟨0xef400, 0xac400, 0x7fff, 0x0, 0x0, 2, [], [inputWord 0xe8000 0x7fc0 0x4924 0x0 0x0, inputWord 0x8400 0x1c7 0x0 0x0 0x0, inputWord 0x21000 0xe00 0x1249 0x0 0x0, inputWord 0x42000 0x0 0x6db6 0x0 0x0, inputWord 0x84000 0x7038 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z279 : Restricted.SubRefute stock1017 0xef400 2 := Restricted.jobWith stock1017 u279 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u280 : Job := ⟨0xc6300c, 0x42000c, 0xffff, 0x0, 0x0, 2, [], [inputWord 0xc 0xff 0x0 0x0 0x0, inputWord 0x60000 0xf00 0x4444 0x0 0x0, inputWord 0xc00000 0xf000 0x8888 0x0 0x0, inputWord 0x421004 0xff0f 0x1111 0x0 0x0, inputWord 0x842008 0xf0 0xeeee 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z280 : Restricted.SubRefute stock1017 0xc6300c 2 := Restricted.jobWith stock1017 u280 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z281 : Restricted.SubRefute stock1017 0x1de8000 2 := transportWord z151 0x2537ca0f74db2c416fbbacda2e2a 11 (by decide +kernel)

theorem z282 : Restricted.SubRefute stock1017 0x1e07800 2 := transportWord z279 0x313bcad1abd6a 5 (by decide +kernel)

theorem z283 : Restricted.SubRefute stock1017 0x1ef0000 2 := transportWord z151 0x6b94d7ab0fbbacdaae2a 8 (by decide +kernel)

def u284 : Job := ⟨0x6b40d, 0x2840d, 0x3ffff, 0x0, 0x0, 2, [], [inputWord 0xd 0x1ff 0x0 0x0 0x0, inputWord 0x68000 0x3f000 0x24924 0x0 0x0, inputWord 0x8401 0x7e07 0x0 0x0 0x0, inputWord 0x21004 0x38038 0x9249 0x0 0x0, inputWord 0x42008 0x1c0 0x36db6 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z284 : Restricted.SubRefute stock1017 0x6b40d 2 := Restricted.jobWith stock1017 u284 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u285 : Job := ⟨0xd6800d, 0x42800d, 0x3ffff, 0x0, 0x0, 2, [], [inputWord 0xd 0x1ff 0x0 0x0 0x0, inputWord 0x68000 0x7e00 0x9249 0x0 0x0, inputWord 0xd00000 0x38000 0x36db6 0x0 0x0, inputWord 0x108001 0xe07 0x12492 0x0 0x0, inputWord 0x420004 0x3f038 0x0 0x0 0x0, inputWord 0x840008 0x1c0 0x2db6d 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z285 : Restricted.SubRefute stock1017 0xd6800d 2 := Restricted.jobWith stock1017 u285 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z286 : Restricted.SubRefute stock1017 0xe0380e 2 := transportWord z284 0x2f2b46af5a820 5 (by decide +kernel)

theorem z287 : Restricted.SubRefute stock1017 0xe7000e 2 := transportWord z285 0xabef2b468f83c20 6 (by decide +kernel)

def u288 : Job := ⟨0x1ce7000, 0x14a4000, 0xfffff, 0x0, 0x0, 2, [], [inputWord 0xe0000 0xff0 0x44444 0x0 0x0, inputWord 0x1c00000 0xff000 0x88888 0x0 0x0, inputWord 0x421000 0xf0f0 0x11111 0x0 0x0, inputWord 0x842000 0x0 0xeeeee 0x0 0x0, inputWord 0x1084000 0xf0f0f 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z288 : Restricted.SubRefute stock1017 0x1ce7000 2 := Restricted.jobWith stock1017 u288 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z289 : Restricted.SubRefute stock1017 0x4411 1 := transportWord z53 0x7098220940 4 (by decide +kernel)

theorem z290 : Restricted.SubRefute stock1017 0x4812 1 := transportWord z53 0x709606088250020 6 (by decide +kernel)

theorem z291 : Restricted.SubRefute stock1017 0x18c00 1 := transportWord z53 0x20c1280a78960 5 (by decide +kernel)

def u292 : Job := ⟨0x52800, 0x800, 0x7, 0x0, 0x0, 1, [], [inputWord 0x50000 0x0 0x6 0x0 0x0, inputWord 0x10800 0x7 0x2 0x0 0x0, inputWord 0x42000 0x0 0x5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z292 : Restricted.SubRefute stock1017 0x52800 1 := Restricted.jobWith stock1017 u292 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z293 : Restricted.SubRefute stock1017 0x94800 1 := transportWord z53 0x62a6c1020a70960 6 (by decide +kernel)

theorem z294 : Restricted.SubRefute stock1017 0x300c00 1 := transportWord z53 0x18aab04aa0960 5 (by decide +kernel)

theorem z295 : Restricted.SubRefute stock1017 0x902400 1 := transportWord z292 0x2f2a416a 3 (by decide +kernel)

theorem z296 : Restricted.SubRefute stock1017 0x1104400 1 := transportWord z53 0x18ac304aa09c0 5 (by decide +kernel)

theorem z297 : Restricted.SubRefute stock1017 0x1c07 1 := transportWord z59 0x8c111c258540 5 (by decide +kernel)

theorem z298 : Restricted.SubRefute stock1017 0x2c0b 1 := transportWord z59 0x8d191c358540 5 (by decide +kernel)

theorem z299 : Restricted.SubRefute stock1017 0x29405 1 := transportWord z60 0x2712304470940 5 (by decide +kernel)

theorem z300 : Restricted.SubRefute stock1017 0x38007 1 := transportWord z61 0x9c5c258540 4 (by decide +kernel)

def u301 : Job := ⟨0x6300c, 0x2000c, 0x1ff, 0x0, 0x0, 1, [], [inputWord 0xc 0x3f 0x0 0x0 0x0, inputWord 0x60000 0x1c0 0x124 0x0 0x0, inputWord 0x21004 0x1c7 0x49 0x0 0x0, inputWord 0x42008 0x38 0x1b6 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z301 : Restricted.SubRefute stock1017 0x6300c 1 := Restricted.jobWith stock1017 u301 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z302 : Restricted.SubRefute stock1017 0x6800d 1 := transportWord z61 0x2129c23010d6370940 7 (by decide +kernel)

def u303 : Job := ⟨0x6b400, 0x28400, 0x1ff, 0x0, 0x0, 1, [], [inputWord 0x68000 0x1f8 0x124 0x0 0x0, inputWord 0x8400 0x3f 0x0 0x0 0x0, inputWord 0x21000 0x1c0 0x49 0x0 0x0, inputWord 0x42000 0x0 0x1b6 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z303 : Restricted.SubRefute stock1017 0x6b400 1 := Restricted.jobWith stock1017 u303 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z304 : Restricted.SubRefute stock1017 0xa8015 1 := transportWord z61 0x22e2384b02a04989e0 7 (by decide +kernel)

theorem z305 : Restricted.SubRefute stock1017 0xad400 1 := transportWord z59 0x5382e22a6b02a2478580 8 (by decide +kernel)

theorem z306 : Restricted.SubRefute stock1017 0xe7000 1 := transportWord z303 0x9bdca 2 (by decide +kernel)

theorem z307 : Restricted.SubRefute stock1017 0x528005 1 := transportWord z61 0xb2e909ae2e12c02509e0 8 (by decide +kernel)

theorem z308 : Restricted.SubRefute stock1017 0x601806 1 := transportWord z60 0xb4eaf23160111c250020 8 (by decide +kernel)

theorem z309 : Restricted.SubRefute stock1017 0x630006 1 := transportWord z61 0x26eb4d6eaae2e12c22509e1 9 (by decide +kernel)

theorem z310 : Restricted.SubRefute stock1017 0x700007 1 := transportWord z61 0x83ed3ac28f005c250560 8 (by decide +kernel)

theorem z311 : Restricted.SubRefute stock1017 0x948009 1 := transportWord z167 0x84af0a346b78d40 6 (by decide +kernel)

theorem z312 : Restricted.SubRefute stock1017 0xa5000a 1 := transportWord z167 0x1706c2ebab46b78d41 7 (by decide +kernel)

theorem z313 : Restricted.SubRefute stock1017 0xc0300c 1 := transportWord z301 0xbcad1 2 (by decide +kernel)

def u314 : Job := ⟨0xc63000, 0x420000, 0xff, 0x0, 0x0, 1, [], [inputWord 0x60000 0xf 0x44 0x0 0x0, inputWord 0xc00000 0xf0 0x88 0x0 0x0, inputWord 0x421000 0xff 0x11 0x0 0x0, inputWord 0x842000 0x0 0xee 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z314 : Restricted.SubRefute stock1017 0xc63000 1 := Restricted.jobWith stock1017 u314 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z315 : Restricted.SubRefute stock1017 0xd68000 1 := transportWord z167 0x7ca0f6caf05becda2e2a 8 (by decide +kernel)

theorem z316 : Restricted.SubRefute stock1017 0xe0000e 1 := transportWord z61 0x9c2f3b42af10d6370941 8 (by decide +kernel)

theorem z317 : Restricted.SubRefute stock1017 0xe03800 1 := transportWord z303 0xbcad1abd6a 4 (by decide +kernel)

theorem z318 : Restricted.SubRefute stock1017 0xe70000 1 := transportWord z167 0x535eabbecdaae2a 6 (by decide +kernel)

theorem z319 : Restricted.SubRefute stock1017 0x14a0014 1 := transportWord z61 0x74df353b0ab3e2e2284a81162 10 (by decide +kernel)

theorem z320 : Restricted.SubRefute stock1017 0x14a5000 1 := transportWord z60 0x153c3c0e202ca89180 7 (by decide +kernel)

theorem z321 : Restricted.SubRefute stock1017 0x15a8000 1 := transportWord z61 0x7ce0f74f105becea2e2a 8 (by decide +kernel)

theorem z322 : Restricted.SubRefute stock1017 0x1600016 1 := transportWord z61 0x30bb3aaa2384b0aa04989e1 9 (by decide +kernel)

theorem z323 : Restricted.SubRefute stock1017 0x1605800 1 := transportWord z59 0x1cb5382e22c0bc2ac4a8580 9 (by decide +kernel)

theorem z324 : Restricted.SubRefute stock1017 0x16b0000 1 := transportWord z61 0x539eac3eceaae2a 6 (by decide +kernel)

theorem z325 : Restricted.SubRefute stock1017 0x19c8000 1 := transportWord z167 0x20f6cb105beeda2e6a 7 (by decide +kernel)

theorem z326 : Restricted.SubRefute stock1017 0x1ad0000 1 := transportWord z167 0x1eac3eedaae6a 5 (by decide +kernel)

theorem z327 : Restricted.SubRefute stock1017 0x1c07000 1 := transportWord z303 0x93e2fc4af1b3dca 6 (by decide +kernel)

def u328 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a279e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659659659649249249249249249249249249249249248e38e38e38e38e38e38e38e38e28a28a2861860, 10, [(0x17bdc17, 10), (0x1bdec1b, 9), (0x1def41d, 9), (0x1ef781e, 9), (0xffc1f, 8), (0x1f07c1f, 8), (0x1ff801f, 8), (0x1fffc00, 8), (0xf7bc0f, 8), (0xbdc17, 7), (0xdec1b, 7), (0xef41d, 7), (0xf781e, 7), (0x739c07, 7), (0xf7bc00, 7), (0x15ad415, 7), (0x16b5816, 7), (0x1705c17, 7), (0x17bdc00, 7), (0x1b06c1b, 7), (0x1bd801b, 7), (0x1ce701c, 7), (0x1d0741d, 7), (0x1de801d, 7), (0x1e0781e, 7), (0x1ef001e, 7), (0x529405, 6), (0x631806, 6), (0x14a5014, 6), (0x39c07, 6), (0xad415, 6), (0xb5816, 6), (0xd681a, 6), (0xe701c, 6), (0x701c07, 6), (0x739c00, 6), (0x1398013, 6), (0x1505415, 6), (0x15ad400, 6), (0x1605816, 6), (0x16b5800, 6), (0x1906419, 6), (0x19c8019, 6), (0x1ad001a, 6), (0x1c0701c, 6), (0x7c1f, 6), (0xffc00, 6), (0x1f07c00, 6), (0xb5ac0b, 6), (0x5415, 5), (0x5816, 5), (0x6419, 5), (0x681a, 5), (0x31806, 5), (0x39c00, 5), (0xa5014, 5), (0xb5800, 5), (0x501405, 5), (0x529400, 5), (0x631800, 5), (0x701c00, 5), (0x1405014, 5), (0x1505400, 5), (0xd801b, 5), (0xf001e, 5), (0x1b0001b, 5), (0x1d0001d, 5), (0xb5ac00, 5), (0x1ce001c, 5), (0x1ff8000, 5), (0xf7800f, 5), (0x5014, 4), (0x6018, 4), (0x31800, 4), (0x501400, 4), (0x94812, 4), (0x98013, 4), (0xb0016, 4), (0xc8019, 4), (0xd001a, 4), (0xe001c, 4), (0x318003, 4), (0x318c00, 4), (0x738000, 4), (0x1104411, 4), (0x1188011, 4), (0x1290012, 4), (0x1300013, 4), (0x1398000, 4), (0x1500015, 4), (0x18c0018, 4), (0x1900019, 4), (0x1a0001a, 4), (0x1c0001c, 4), (0x5ac0b, 4), (0xb02c0b, 4), (0x90012, 3), (0xc0018, 3), (0x318000, 3), (0x1100011, 3), (0x1800018, 3), (0x5280a, 3), (0x5ac00, 3), (0xd6800, 3), (0x902409, 3), (0xb02c00, 3), (0x1906400, 3), (0xef400, 3), (0xc6300c, 3), (0x1de8000, 3), (0x1e07800, 3), (0x1ef0000, 3), (0x6b40d, 3), (0xd6800d, 3), (0xe0380e, 3), (0xe7000e, 3), (0x1ce7000, 3), (0x4411, 2), (0x4812, 2), (0x18c00, 2), (0x52800, 2), (0x94800, 2), (0x300c00, 2), (0x902400, 2), (0x1104400, 2), (0x1c07, 2), (0x2c0b, 2), (0x29405, 2), (0x38007, 2), (0x6300c, 2), (0x6800d, 2), (0x6b400, 2), (0xa8015, 2), (0xad400, 2), (0xe7000, 2), (0x528005, 2), (0x601806, 2), (0x630006, 2), (0x700007, 2), (0x948009, 2), (0xa5000a, 2), (0xc0300c, 2), (0xc63000, 2), (0xd68000, 2), (0xe0000e, 2), (0xe03800, 2), (0xe70000, 2), (0x14a0014, 2), (0x14a5000, 2), (0x15a8000, 2), (0x1600016, 2), (0x1605800, 2), (0x16b0000, 2), (0x19c8000, 2), (0x1ad0000, 2), (0x1c07000, 2)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x41041040041001040041000000000001040040000000001041041040001000000041040041040041000001000000000000001000000041000000000001040000040040000001001041001001000000000041000000001001000040000000000000000000000001000001000000000040000000000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40000041000000041000040001001000000000000001041041000001040001000001000001041000001040000040041040040040001000000000000001001040000001040001041000040000001041040040041000040040040001000000000000001001000040040000000000000000040000000 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041040000041041040000001000000040000041040000041001000000000000000000001041041040041040000000001040000000001041041041040001040000000000000000041041040000000000000000000000001041040000001000000 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x41001041001041041001041000041001000000040000000000041001001041000041001000000040041000041000041001000001000000001040040040041040001000001000040040001040041001000000001040001040000000041040001040041000040000001000001000000000000040000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x40040000041040000041040040000041041041040040001040000000041000041000041041001000001040040000040041040000041000001001000001001040001001000001040001040040000040040000001001040001040000040001001001000041040000000040000040000000000001000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x1040000000000000000001040000000000000000001001041041041040000000000000001041041041041041041001041001041041001040041001040001000000040040040000000000000001040001000000041040000001000001000000000000000001040000000000001000000000000040 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x1041041040000000000001041040041000001040041001040041040000000000000000000000000041001000000000041041041041040000041041040040000000000001041041041041040001040000000000001041041041000041041041000000000001041040040000040000000000001 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x1041041041041041040000041041041040041001040000041041000001000041001040001000041000000000000000041040000000001040001000040000000001041040001040000001000000000000000000041000000040041000000000000000001040000001000000000000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z328 : Restricted.SubRefute stock1017 0x1fffc1f 10 := Restricted.jobWith stock1017 u328 [] (by decide +kernel) (ball_cons z172 (ball_cons z173 (ball_cons z174 (ball_cons z175 (ball_cons z176 (ball_cons z177 (ball_cons z178 (ball_cons z179 (ball_cons z180 (ball_cons z181 (ball_cons z182 (ball_cons z183 (ball_cons z184 (ball_cons z185 (ball_cons z186 (ball_cons z187 (ball_cons z188 (ball_cons z189 (ball_cons z190 (ball_cons z191 (ball_cons z192 (ball_cons z193 (ball_cons z194 (ball_cons z195 (ball_cons z196 (ball_cons z197 (ball_cons z198 (ball_cons z199 (ball_cons z200 (ball_cons z201 (ball_cons z202 (ball_cons z203 (ball_cons z204 (ball_cons z205 (ball_cons z206 (ball_cons z207 (ball_cons z208 (ball_cons z209 (ball_cons z210 (ball_cons z211 (ball_cons z212 (ball_cons z213 (ball_cons z214 (ball_cons z215 (ball_cons z216 (ball_cons z217 (ball_cons z218 (ball_cons z219 (ball_cons z220 (ball_cons z221 (ball_cons z222 (ball_cons z223 (ball_cons z224 (ball_cons z225 (ball_cons z226 (ball_cons z227 (ball_cons z228 (ball_cons z229 (ball_cons z230 (ball_cons z231 (ball_cons z232 (ball_cons z233 (ball_cons z234 (ball_cons z235 (ball_cons z236 (ball_cons z237 (ball_cons z238 (ball_cons z239 (ball_cons z240 (ball_cons z241 (ball_cons z242 (ball_cons z243 (ball_cons z244 (ball_cons z245 (ball_cons z246 (ball_cons z247 (ball_cons z248 (ball_cons z249 (ball_cons z250 (ball_cons z251 (ball_cons z252 (ball_cons z253 (ball_cons z254 (ball_cons z255 (ball_cons z256 (ball_cons z257 (ball_cons z258 (ball_cons z259 (ball_cons z260 (ball_cons z261 (ball_cons z262 (ball_cons z263 (ball_cons z264 (ball_cons z265 (ball_cons z266 (ball_cons z267 (ball_cons z268 (ball_cons z269 (ball_cons z270 (ball_cons z271 (ball_cons z272 (ball_cons z273 (ball_cons z274 (ball_cons z275 (ball_cons z276 (ball_cons z277 (ball_cons z278 (ball_cons z279 (ball_cons z280 (ball_cons z281 (ball_cons z282 (ball_cons z283 (ball_cons z284 (ball_cons z285 (ball_cons z286 (ball_cons z287 (ball_cons z288 (ball_cons z289 (ball_cons z290 (ball_cons z291 (ball_cons z292 (ball_cons z293 (ball_cons z294 (ball_cons z295 (ball_cons z296 (ball_cons z297 (ball_cons z298 (ball_cons z299 (ball_cons z300 (ball_cons z301 (ball_cons z302 (ball_cons z303 (ball_cons z304 (ball_cons z305 (ball_cons z306 (ball_cons z307 (ball_cons z308 (ball_cons z309 (ball_cons z310 (ball_cons z311 (ball_cons z312 (ball_cons z313 (ball_cons z314 (ball_cons z315 (ball_cons z316 (ball_cons z317 (ball_cons z318 (ball_cons z319 (ball_cons z320 (ball_cons z321 (ball_cons z322 (ball_cons z323 (ball_cons z324 (ball_cons z325 (ball_cons z326 (ball_cons z327 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (by decide +kernel)

theorem z329 : Restricted.SubRefute stock1013 0x1fffc1f 10 := transportWord z328 0x2d59ba4d8322b7a841 7 (by decide +kernel)

theorem z330 : Restricted.SubRefute stock1005 0x1fffc1f 10 := transportWord z328 0xc3aedaaa8cb2e6e9360c7ae2a00440 12 (by decide +kernel)

theorem z331 : Restricted.SubRefute stock989 0x17bdc17 9 := transportWord z74 0xb4eae8328478941 6 (by decide +kernel)

def u332 : Job := ⟨0x1bdec1b, 0x128cc0b, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1b 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0x6c00 0xffffc0000 0x82082082082082 0x0 0x0, inputWord 0xd8000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0x1b00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x210802 0x3f00003f000fc0 0x104104104104104 0x0 0x0, inputWord 0x842008 0x3f000 0xaaaaaaaaaaaaaaa 0x0 0x0, inputWord 0x1084010 0xfc0fc0fc0000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z332 : Restricted.SubRefute stock989 0x1bdec1b 8 := Restricted.jobWith stock989 u332 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z333 : Restricted.SubRefute stock989 0x1def41d 8 := transportWord z332 0xb562b9ba4d82d8b7a841 8 (by decide +kernel)

def u334 : Job := ⟨0x1ef781e, 0x16a480e, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1e 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0x7800 0x3ffc0000 0x186186186186186 0x0 0x0, inputWord 0xf0000 0x3ffc0000000 0x618618618618618 0x0 0x0, inputWord 0x1e00000 0xffffc0000000000 0x820820820820820 0x0 0x0, inputWord 0x210802 0xfc0000fc003f 0x208208208208208 0x0 0x0, inputWord 0x421004 0x3f000fc0000fc0 0x82082082082082 0x0 0x0, inputWord 0x842008 0x3f000 0xd34d34d34d34d34 0x0 0x0, inputWord 0x1084010 0xfc003f03f000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z334 : Restricted.SubRefute stock989 0x1ef781e 8 := Restricted.jobWith stock989 u334 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u335 : Job := ⟨0xffc1f, 0xacc0f, 0x3ffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0x7c00 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0xf8000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x10802 0x3e0003e0 0x1084210842108 0x0 0x0, inputWord 0x21004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x42008 0xf8000 0x294a5294a5294 0x0 0x0, inputWord 0x84010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z335 : Restricted.SubRefute stock989 0xffc1f 7 := Restricted.jobWith stock989 u335 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u336 : Job := ⟨0x1f07c1f, 0x1604c0f, 0x3ffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0x7c00 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0x1f00000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x200802 0xf83e0003e0 0x0 0x0 0x0, inputWord 0x401004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x802008 0xf8000 0x294a5294a5294 0x0 0x0, inputWord 0x1004010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z336 : Restricted.SubRefute stock989 0x1f07c1f 7 := Restricted.jobWith stock989 u336 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z337 : Restricted.SubRefute stock989 0x1ff801f 7 := transportWord z336 0xb558b9ba4d8b20b7a841 8 (by decide +kernel)

def u338 : Job := ⟨0x1fffc00, 0x16acc00, 0x3fffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x7c00 0x3ffff 0x30c30c30c30c3 0x0 0x0, inputWord 0xf8000 0xffffc0000 0xc30c30c30c30c 0x0 0x0, inputWord 0x1f00000 0x3ffff000000000 0x30c30c30c30c30 0x0 0x0, inputWord 0x210800 0x3f000000fc0 0x4104104104104 0x0 0x0, inputWord 0x421000 0xfc003f000000 0x1041041041041 0x0 0x0, inputWord 0x842000 0x0 0x2aaaaaaaaaaaaa 0x0 0x0, inputWord 0x1084000 0x3f000fc003f000 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z338 : Restricted.SubRefute stock989 0x1fffc00 7 := Restricted.jobWith stock989 u338 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u339 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x0, 0x0, 7, [], [inputWord 0xf 0xffffff 0x0 0x0 0x0, inputWord 0x3c00 0xfff000000 0xc30c30c30c30c3 0x0 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x0 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x0 0x0, inputWord 0x842008 0xfc0000 0xaaaaaaaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z339 : Restricted.SubRefute stock989 0xf7bc0f 7 := Restricted.jobWith stock989 u339 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u340 : Job := ⟨0x1f07c00, 0x1604c00, 0xffffff, 0x0, 0x0, 6, [], [inputWord 0x7c00 0xfff 0x333333 0x0 0x0, inputWord 0x1f00000 0xfff000 0xcccccc 0x0 0x0, inputWord 0x200800 0xf0f0 0x0 0x0 0x0, inputWord 0x401000 0xf0000 0x111111 0x0 0x0, inputWord 0x802000 0x0 0xaaaaaa 0x0 0x0, inputWord 0x1004000 0xf00f00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z340 : Restricted.SubRefute stock989 0x1f07c00 6 := Restricted.jobWith stock989 u340 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z341 : Restricted.SubRefute stock989 0x1ff8000 6 := transportWord z340 0x2d562e6e9362c82dea 7 (by decide +kernel)

def u342 : Job := ⟨0xdec1b, 0x8cc0b, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0xfff 0x11111111 0x0 0x0, inputWord 0x6c00 0xfff000 0x22222222 0x0 0x0, inputWord 0xd8000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x10802 0xf00f0 0x44444444 0x0 0x0, inputWord 0x42008 0xf00 0xaaaaaaaa 0x0 0x0, inputWord 0x84010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z342 : Restricted.SubRefute stock989 0xdec1b 6 := Restricted.jobWith stock989 u342 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z343 : Restricted.SubRefute stock989 0xef41d 6 := transportWord z342 0x22b9ba4d82d8b7a841 7 (by decide +kernel)

theorem z344 : Restricted.SubRefute stock989 0xf781e 6 := transportWord z192 0x745b1c3aedac68c9ba4d831eb00440 12 (by decide +kernel)

theorem z345 : Restricted.SubRefute stock989 0x739c07 6 := transportWord z4 0xb4eae8328478941 6 (by decide +kernel)

def u346 : Job := ⟨0xb5ac0b, 0x208c0b, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0xb 0x7fff 0x0 0x0 0x0, inputWord 0x2c00 0x1ff8000 0x42108421 0x0 0x0, inputWord 0x58000 0x3e000000 0x18c6318c6 0x0 0x0, inputWord 0xb00000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x210802 0x7c1f003e0 0x84210842 0x0 0x0, inputWord 0x842008 0x7c00 0x56b5ad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z346 : Restricted.SubRefute stock989 0xb5ac0b 6 := Restricted.jobWith stock989 u346 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z347 : Restricted.SubRefute stock989 0xd6b40d 6 := transportWord z346 0x2d58ae4d82d8b7a841 7 (by decide +kernel)

def u348 : Job := ⟨0xf03c0f, 0x600c0f, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0xf 0xffff 0x0 0x0 0x0, inputWord 0x3c00 0xff0000 0x33333333 0x0 0x0, inputWord 0xf00000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x200802 0xff000f0 0x0 0x0 0x0, inputWord 0x401004 0xf0000f00 0x11111111 0x0 0x0, inputWord 0x802008 0xf000 0xaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z348 : Restricted.SubRefute stock989 0xf03c0f 6 := Restricted.jobWith stock989 u348 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z349 : Restricted.SubRefute stock989 0xf7800f 6 := transportWord z348 0x2d562e4d8b20b7a841 7 (by decide +kernel)

def u350 : Job := ⟨0xf7bc00, 0x628c00, 0xfffffffff, 0x0, 0x0, 6, [], [inputWord 0x3c00 0xfff 0xc30c30c3 0x0 0x0, inputWord 0x78000 0xfff000 0x30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000 0xc30c30c30 0x0 0x0, inputWord 0x210800 0x3f000fc0 0x104104104 0x0 0x0, inputWord 0x421000 0xfc0fc0000 0x41041041 0x0 0x0, inputWord 0x842000 0x0 0xaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z350 : Restricted.SubRefute stock989 0xf7bc00 6 := Restricted.jobWith stock989 u350 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z351 : Restricted.SubRefute stock989 0x139cc13 6 := transportWord z4 0x23a33c4584139eeab00a8128258020 12 (by decide +kernel)

theorem z352 : Restricted.SubRefute stock989 0x15ad415 6 := transportWord z4 0x24df353b0403e2eb284a81162a0020 12 (by decide +kernel)

theorem z353 : Restricted.SubRefute stock989 0x1705c17 6 := transportWord z5 0xb4eae8328478941 6 (by decide +kernel)

theorem z354 : Restricted.SubRefute stock989 0x17b8017 6 := transportWord z5 0xacece8ae84509e1 6 (by decide +kernel)

theorem z355 : Restricted.SubRefute stock989 0x17bdc00 6 := transportWord z5 0xc388e5ceab0ad4ea29eb02ac488580 12 (by decide +kernel)

def u356 : Job := ⟨0x19ce419, 0x108c409, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x19 0x3ff 0x42108421 0x0 0x0, inputWord 0x6400 0xffc00 0x84210842 0x0 0x0, inputWord 0xc8000 0x3ff00000 0x108421084 0x0 0x0, inputWord 0x1900000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x842008 0x3e0 0x5ad6b5ad6 0x0 0x0, inputWord 0x1084010 0x7fe0f8000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z356 : Restricted.SubRefute stock989 0x19ce419 6 := Restricted.jobWith stock989 u356 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u357 : Job := ⟨0x1b06c1b, 0x1204c0b, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0xfff 0x11111111 0x0 0x0, inputWord 0x6c00 0xfff000 0x22222222 0x0 0x0, inputWord 0x1b00000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x200802 0xf0f00f0 0x0 0x0 0x0, inputWord 0x802008 0xf00 0xaaaaaaaa 0x0 0x0, inputWord 0x1004010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z357 : Restricted.SubRefute stock989 0x1b06c1b 6 := Restricted.jobWith stock989 u357 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u358 : Job := ⟨0x1bd801b, 0x128800b, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0x7fff 0x42108421 0x0 0x0, inputWord 0xd8000 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0x1b00000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x210002 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x840008 0x7c00 0x5294a5294 0x0 0x0, inputWord 0x1080010 0x7c1f00000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z358 : Restricted.SubRefute stock989 0x1bd801b 6 := Restricted.jobWith stock989 u358 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u359 : Job := ⟨0x1bdec00, 0x128cc00, 0x7ffffffff, 0x0, 0x0, 6, [], [inputWord 0x6c00 0x7fff 0x42108421 0x0 0x0, inputWord 0xd8000 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0x1b00000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x210800 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x842000 0x0 0x56b5ad6b5 0x0 0x0, inputWord 0x1084000 0x7c1f07c00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z359 : Restricted.SubRefute stock989 0x1bdec00 6 := Restricted.jobWith stock989 u359 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z360 : Restricted.SubRefute stock989 0x1d0741d 6 := transportWord z358 0xb566e9360c7a841 6 (by decide +kernel)

theorem z361 : Restricted.SubRefute stock989 0x1de801d 6 := transportWord z357 0xb566e9362b7a841 6 (by decide +kernel)

theorem z362 : Restricted.SubRefute stock989 0x1def400 6 := transportWord z359 0x2d58ae6e9360b62dea 7 (by decide +kernel)

theorem z363 : Restricted.SubRefute stock989 0x1e0781e 6 := transportWord z195 0x2b174db26456fc3aeda32cb10020 11 (by decide +kernel)

theorem z364 : Restricted.SubRefute stock989 0x1ef001e 6 := transportWord z195 0x2afc4ef2b468f83c20 7 (by decide +kernel)

def u365 : Job := ⟨0xf03c00, 0x600c00, 0xffff, 0x0, 0x0, 5, [], [inputWord 0x3c00 0xff 0x3333 0x0 0x0, inputWord 0xf00000 0xff00 0xcccc 0x0 0x0, inputWord 0x200800 0xff0 0x0 0x0 0x0, inputWord 0x401000 0xf000 0x1111 0x0 0x0, inputWord 0x802000 0x0 0xaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z365 : Restricted.SubRefute stock989 0xf03c00 5 := Restricted.jobWith stock989 u365 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z366 : Restricted.SubRefute stock989 0xf78000 5 := transportWord z365 0xb558b9362c82dea 6 (by decide +kernel)

theorem z367 : Restricted.SubRefute stock989 0x1700017 5 := transportWord z10 0xb4eae13a8478941 6 (by decide +kernel)

theorem z368 : Restricted.SubRefute stock989 0x1705c00 5 := transportWord z10 0xc4ed3ab9eea100a61160 8 (by decide +kernel)

theorem z369 : Restricted.SubRefute stock989 0x17b8000 5 := transportWord z10 0xc4c937cd44a3c0fb3aaa89200 10 (by decide +kernel)

theorem z370 : Restricted.SubRefute stock989 0x1bd8000 5 := transportWord z365 0xc56d56ad8b9b64c82dea 8 (by decide +kernel)

theorem z371 : Restricted.SubRefute stock989 0x1d07400 5 := transportWord z365 0xc55cb 2 (by decide +kernel)

theorem z372 : Restricted.SubRefute stock989 0xb5816 5 := transportWord z16 0x2d3aba848ba047898458941 9 (by decide +kernel)

theorem z373 : Restricted.SubRefute stock989 0xd681a 5 := transportWord z214 0x1d06c30ebb6909ba4d7ac20 9 (by decide +kernel)

theorem z374 : Restricted.SubRefute stock989 0xe701c 5 := transportWord z214 0x745b17c58fc3aeda3040 8 (by decide +kernel)

theorem z375 : Restricted.SubRefute stock989 0x701c07 5 := transportWord z13 0xb4eaea118e8304478941 8 (by decide +kernel)

theorem z376 : Restricted.SubRefute stock989 0x738007 5 := transportWord z13 0x26eb4d64aba8b89044509e1 9 (by decide +kernel)

theorem z377 : Restricted.SubRefute stock989 0x739c00 5 := transportWord z15 0xb4eae8328478941 6 (by decide +kernel)

def u378 : Job := ⟨0xb5800b, 0x20800b, 0xfffff, 0x0, 0x0, 5, [], [inputWord 0xb 0xfff 0x0 0x0 0x0, inputWord 0x58000 0xf000 0x33333 0x0 0x0, inputWord 0xb00000 0xf0000 0xccccc 0x0 0x0, inputWord 0x210002 0xf00f0 0x11111 0x0 0x0, inputWord 0x840008 0xf00 0xaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z378 : Restricted.SubRefute stock989 0xb5800b 5 := Restricted.jobWith stock989 u378 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u379 : Job := ⟨0xb5ac00, 0x208c00, 0xfffff, 0x0, 0x0, 5, [], [inputWord 0x2c00 0x3ff 0x8421 0x0 0x0, inputWord 0x58000 0x7c00 0x318c6 0x0 0x0, inputWord 0xb00000 0xf8000 0xc6318 0x0 0x0, inputWord 0x210800 0xf83e0 0x10842 0x0 0x0, inputWord 0x842000 0x0 0xad6b5 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z379 : Restricted.SubRefute stock989 0xb5ac00 5 := Restricted.jobWith stock989 u379 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z380 : Restricted.SubRefute stock989 0xd0340d 5 := transportWord z378 0x2d59360c7a841 5 (by decide +kernel)

theorem z381 : Restricted.SubRefute stock989 0xd6b400 5 := transportWord z379 0xb562b9360b62dea 6 (by decide +kernel)

theorem z382 : Restricted.SubRefute stock989 0x1304c13 5 := transportWord z13 0x8ec4ea4a39ee02a0458020 9 (by decide +kernel)

theorem z383 : Restricted.SubRefute stock989 0x1398013 5 := transportWord z15 0x8cf11612aea31e28100258020 10 (by decide +kernel)

theorem z384 : Restricted.SubRefute stock989 0x139cc00 5 := transportWord z13 0x8e5cc2b539eb02b04a8680 9 (by decide +kernel)

theorem z385 : Restricted.SubRefute stock989 0x1505415 5 := transportWord z15 0xc4ecea122e12a0458820 8 (by decide +kernel)

theorem z386 : Restricted.SubRefute stock989 0x15a8015 5 := transportWord z13 0x937cf0403ecea022a8116010020 11 (by decide +kernel)

theorem z387 : Restricted.SubRefute stock989 0x15ad400 5 := transportWord z13 0x9b9537ab0f03d6e802cb0aa8488580 12 (by decide +kernel)

theorem z388 : Restricted.SubRefute stock989 0x1906419 5 := transportWord z204 0xc0ef2a360d5aa63005c0 8 (by decide +kernel)

theorem z389 : Restricted.SubRefute stock989 0x19c8019 5 := transportWord z204 0x90c2384b10b868d7ae63005c0 10 (by decide +kernel)

theorem z390 : Restricted.SubRefute stock989 0x1ad001a 5 := transportWord z214 0xabf13bca8f83c20 6 (by decide +kernel)

theorem z391 : Restricted.SubRefute stock989 0x1c0701c 5 := transportWord z214 0xb3dd36c98fc3aeda3040 8 (by decide +kernel)

def u392 : Job := ⟨0x7bc0f, 0x28c0f, 0xffffffff, 0x0, 0x0, 5, [], [inputWord 0xf 0xffff 0x0 0x0 0x0, inputWord 0x3c00 0xff0000 0x33333333 0x0 0x0, inputWord 0x78000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x10802 0xf000f0 0x44444444 0x0 0x0, inputWord 0x21004 0xf0000f00 0x11111111 0x0 0x0, inputWord 0x42008 0xf000 0xaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z392 : Restricted.SubRefute stock989 0x7bc0f 5 := Restricted.jobWith stock989 u392 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u393 : Job := ⟨0xe7380e, 0x62080e, 0x7ffffffff, 0x0, 0x0, 5, [], [inputWord 0xe 0x7fff 0x0 0x0 0x0, inputWord 0x3800 0xf8000 0xc6318c63 0x0 0x0, inputWord 0x70000 0x1f00000 0x318c6318c 0x0 0x0, inputWord 0xe00000 0x7fe000000 0x421084210 0x0 0x0, inputWord 0x210802 0x3e0f801f 0x108421084 0x0 0x0, inputWord 0x421004 0x7c1f003e0 0x42108421 0x0 0x0, inputWord 0x842008 0x7c00 0x6b5ad6b5a 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z393 : Restricted.SubRefute stock989 0xe7380e 5 := Restricted.jobWith stock989 u393 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z394 : Restricted.SubRefute stock989 0x318003 4 := transportWord z23 0x61044aba8c809e408941 8 (by decide +kernel)

theorem z395 : Restricted.SubRefute stock989 0x318c00 4 := transportWord z23 0x184aba8c02a0478960 7 (by decide +kernel)

theorem z396 : Restricted.SubRefute stock989 0x501405 4 := transportWord z23 0x2cea1142 3 (by decide +kernel)

theorem z397 : Restricted.SubRefute stock989 0x529400 4 := transportWord z23 0x2ce12a84889e0 5 (by decide +kernel)

theorem z398 : Restricted.SubRefute stock989 0x701c00 4 := transportWord z25 0x8eb4ea4a3a0461141 7 (by decide +kernel)

theorem z399 : Restricted.SubRefute stock989 0x738000 4 := transportWord z25 0x26eb4d64aba8b891e1 7 (by decide +kernel)

def u400 : Job := ⟨0xb58000, 0x208000, 0xff, 0x0, 0x0, 4, [], [inputWord 0x58000 0xf 0x33 0x0 0x0, inputWord 0xb00000 0xf0 0xcc 0x0 0x0, inputWord 0x210000 0xf0 0x11 0x0 0x0, inputWord 0x840000 0x0 0xaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z400 : Restricted.SubRefute stock989 0xb58000 4 := Restricted.jobWith stock989 u400 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z401 : Restricted.SubRefute stock989 0xd03400 4 := transportWord z400 0xb564d831ea 4 (by decide +kernel)

theorem z402 : Restricted.SubRefute stock989 0x1104411 4 := transportWord z23 0x8e53b0402984a0040 7 (by decide +kernel)

theorem z403 : Restricted.SubRefute stock989 0x1188011 4 := transportWord z23 0xc3a849a98478040 6 (by decide +kernel)

theorem z404 : Restricted.SubRefute stock989 0x1300013 4 := transportWord z25 0x8ec4ea4a3a0458020 7 (by decide +kernel)

theorem z405 : Restricted.SubRefute stock989 0x1398000 4 := transportWord z25 0x173c3aaba11e1 5 (by decide +kernel)

theorem z406 : Restricted.SubRefute stock989 0x1500015 4 := transportWord z25 0x8ec4ec4a3a0458820 7 (by decide +kernel)

theorem z407 : Restricted.SubRefute stock989 0x1505400 4 := transportWord z25 0x26e23b13b116e8128b61141 9 (by decide +kernel)

def u408 : Job := ⟨0x741d, 0x440d, 0x7fff, 0x0, 0x0, 4, [], [inputWord 0x1d 0x1ff 0x1249 0x0 0x0, inputWord 0x7400 0x7e00 0x6db6 0x0 0x0, inputWord 0x1004 0x38 0x2492 0x0 0x0, inputWord 0x2008 0x1c0 0x4924 0x0 0x0, inputWord 0x4010 0x7000 0x1249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z408 : Restricted.SubRefute stock989 0x741d 4 := Restricted.jobWith stock989 u408 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z409 : Restricted.SubRefute stock989 0x781e 4 := transportWord z235 0x9ba4d831eb00440 6 (by decide +kernel)

def u410 : Job := ⟨0x7bc00, 0x28c00, 0xffff, 0x0, 0x0, 4, [], [inputWord 0x3c00 0xff 0x3333 0x0 0x0, inputWord 0x78000 0xff00 0xcccc 0x0 0x0, inputWord 0x10800 0xf0 0x4444 0x0 0x0, inputWord 0x21000 0xf000 0x1111 0x0 0x0, inputWord 0x42000 0x0 0xaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z410 : Restricted.SubRefute stock989 0x7bc00 4 := Restricted.jobWith stock989 u410 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z411 : Restricted.SubRefute stock989 0xd801b 4 := transportWord z408 0x26e9360c7a841 5 (by decide +kernel)

theorem z412 : Restricted.SubRefute stock989 0xf001e 4 := transportWord z235 0x8bc40 2 (by decide +kernel)

def u413 : Job := ⟨0xce419, 0x8c409, 0x3ffff, 0x0, 0x0, 4, [], [inputWord 0x19 0x3f 0x9249 0x0 0x0, inputWord 0x6400 0xfc0 0x12492 0x0 0x0, inputWord 0xc8000 0x3f000 0x24924 0x0 0x0, inputWord 0x42008 0x38 0x36db6 0x0 0x0, inputWord 0x84010 0x38e00 0x9249 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z413 : Restricted.SubRefute stock989 0xce419 4 := Restricted.jobWith stock989 u413 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z414 : Restricted.SubRefute stock989 0xe73800 4 := transportWord z121 0x52ecabb6aba2a2b9360a7ad8a 10 (by decide +kernel)

theorem z415 : Restricted.SubRefute stock989 0x1a0681a 4 := transportWord z240 0x2d59ba4d8ac41 5 (by decide +kernel)

theorem z416 : Restricted.SubRefute stock989 0x1ce001c 4 := transportWord z240 0x0 0 (by decide +kernel)

theorem z417 : Restricted.SubRefute stock989 0x318000 3 := transportWord z35 0x184aba8c811e2 5 (by decide +kernel)

theorem z418 : Restricted.SubRefute stock989 0x501400 3 := transportWord z35 0x2cea1142 3 (by decide +kernel)

theorem z419 : Restricted.SubRefute stock989 0x1100011 3 := transportWord z35 0xc3a8461040 4 (by decide +kernel)

theorem z420 : Restricted.SubRefute stock989 0x5415 3 := transportWord z38 0x8b88a12a0458820 6 (by decide +kernel)

theorem z421 : Restricted.SubRefute stock989 0x5816 3 := transportWord z39 0x8ba047898458941 6 (by decide +kernel)

theorem z422 : Restricted.SubRefute stock989 0x6419 3 := transportWord z38 0x22e6354c2284a8116218820 9 (by decide +kernel)

theorem z423 : Restricted.SubRefute stock989 0x681a 3 := transportWord z39 0x22e8346478d8458d41 7 (by decide +kernel)

theorem z424 : Restricted.SubRefute stock989 0x701c 3 := transportWord z251 0x9ba4d83041 4 (by decide +kernel)

theorem z425 : Restricted.SubRefute stock989 0x31806 3 := transportWord z39 0x20c78941 3 (by decide +kernel)

theorem z426 : Restricted.SubRefute stock989 0x39c00 3 := transportWord z38 0x20c78941 3 (by decide +kernel)

theorem z427 : Restricted.SubRefute stock989 0x94812 3 := transportWord z39 0x9c5ee2302a81161 6 (by decide +kernel)

theorem z428 : Restricted.SubRefute stock989 0x98013 3 := transportWord z38 0x9c44c7b0828100258020 8 (by decide +kernel)

theorem z429 : Restricted.SubRefute stock989 0xa5014 3 := transportWord z39 0x53e6a73e2e2284a81162 8 (by decide +kernel)

theorem z430 : Restricted.SubRefute stock989 0xb0016 3 := transportWord z39 0x7c66f0898450961 6 (by decide +kernel)

theorem z431 : Restricted.SubRefute stock989 0xb5800 3 := transportWord z39 0x9bdca 2 (by decide +kernel)

theorem z432 : Restricted.SubRefute stock989 0xc6018 3 := transportWord z251 0xba0198da1 4 (by decide +kernel)

theorem z433 : Restricted.SubRefute stock989 0xc8019 3 := transportWord z38 0x2719304c7b0828116218820 9 (by decide +kernel)

theorem z434 : Restricted.SubRefute stock989 0xd001a 3 := transportWord z251 0x0 0 (by decide +kernel)

theorem z435 : Restricted.SubRefute stock989 0xe001c 3 := transportWord z39 0x2117c67093d8458d42 7 (by decide +kernel)

theorem z436 : Restricted.SubRefute stock989 0x631800 3 := transportWord z39 0x2cf832aa 3 (by decide +kernel)

theorem z437 : Restricted.SubRefute stock989 0x1290012 3 := transportWord z39 0x53e2ac458aabe6c2282a81161 10 (by decide +kernel)

theorem z438 : Restricted.SubRefute stock989 0x1405014 3 := transportWord z39 0xc3eca73e2e2284a81162 8 (by decide +kernel)

theorem z439 : Restricted.SubRefute stock989 0x1806018 3 := transportWord z251 0xc0ef20ba0198da1 6 (by decide +kernel)

theorem z440 : Restricted.SubRefute stock989 0x18c0018 3 := transportWord z251 0x90c2384b1098ee1 6 (by decide +kernel)

theorem z441 : Restricted.SubRefute stock989 0x1a0001a 3 := transportWord z39 0xc46f0abd8458d41 6 (by decide +kernel)

theorem z442 : Restricted.SubRefute stock989 0x1c0001c 3 := transportWord z39 0xc46f0b3d8458d42 6 (by decide +kernel)

def u443 : Job := ⟨0x1b06c00, 0x1204c00, 0x7fff, 0x0, 0x0, 3, [], [inputWord 0x6c00 0x1ff 0x1249 0x0 0x0, inputWord 0x1b00000 0x7e00 0x6db6 0x0 0x0, inputWord 0x200800 0xe38 0x0 0x0 0x0, inputWord 0x802000 0x0 0x5b6d 0x0 0x0, inputWord 0x1004000 0x71c0 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z443 : Restricted.SubRefute stock989 0x1b06c00 3 := Restricted.jobWith stock989 u443 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z444 : Restricted.SubRefute stock989 0x1de8000 3 := transportWord z443 0x2d59ba4d8adea 5 (by decide +kernel)

theorem z445 : Restricted.SubRefute stock989 0x5ac0b 3 := transportWord z134 0x20d78d41 3 (by decide +kernel)

theorem z446 : Restricted.SubRefute stock989 0x6b40d 3 := transportWord z134 0x1708c24b6ad8b185e350441 9 (by decide +kernel)

theorem z447 : Restricted.SubRefute stock989 0xb02c0b 3 := transportWord z266 0x1a3bcaada0e0d585e300540 9 (by decide +kernel)

theorem z448 : Restricted.SubRefute stock989 0xd6800d 3 := transportWord z266 0x1a384af058ecda2e2178c0110540 11 (by decide +kernel)

theorem z449 : Restricted.SubRefute stock989 0x5014 2 := transportWord z50 0x8ba0461162 4 (by decide +kernel)

theorem z450 : Restricted.SubRefute stock989 0x6018 2 := transportWord z50 0x8ba0d61163 4 (by decide +kernel)

theorem z451 : Restricted.SubRefute stock989 0x31800 2 := transportWord z50 0x0 0 (by decide +kernel)

theorem z452 : Restricted.SubRefute stock989 0x90012 2 := transportWord z50 0x27161161 3 (by decide +kernel)

theorem z453 : Restricted.SubRefute stock989 0xc0018 2 := transportWord z50 0x9c65061163 4 (by decide +kernel)

theorem z454 : Restricted.SubRefute stock989 0x1800018 2 := transportWord z50 0xc46f061163 4 (by decide +kernel)

theorem z455 : Restricted.SubRefute stock989 0x340d 2 := transportWord z140 0x24c6b06278d42 5 (by decide +kernel)

theorem z456 : Restricted.SubRefute stock989 0x5800b 2 := transportWord z140 0x20d78d41 3 (by decide +kernel)

theorem z457 : Restricted.SubRefute stock989 0x5ac00 2 := transportWord z141 0x20d78d41 3 (by decide +kernel)

theorem z458 : Restricted.SubRefute stock989 0x6b400 2 := transportWord z141 0x1708c02b905a17ac6160d41 9 (by decide +kernel)

theorem z459 : Restricted.SubRefute stock989 0x902409 2 := transportWord z274 0xbca8d8356078d40 6 (by decide +kernel)

theorem z460 : Restricted.SubRefute stock989 0x948009 2 := transportWord z274 0x84af0a346b78d40 6 (by decide +kernel)

theorem z461 : Restricted.SubRefute stock989 0xb02c00 2 := transportWord z273 0x1a3bcaad83561a0d41 7 (by decide +kernel)

theorem z462 : Restricted.SubRefute stock989 0xd68000 2 := transportWord z273 0x1a384823bc161b368b88de1 9 (by decide +kernel)

theorem z463 : Restricted.SubRefute stock989 0x1906400 2 := transportWord z273 0x90da3c4aed08e0da056170d41 10 (by decide +kernel)

theorem z464 : Restricted.SubRefute stock989 0x19c8000 2 := transportWord z273 0x90da308e12c4161bb68b98de1 10 (by decide +kernel)

def u465 : Job := ⟨0xa5280a, 0x20080a, 0xffff, 0x0, 0x0, 2, [], [inputWord 0xa 0xff 0x0 0x0 0x0, inputWord 0x2800 0xf00 0x1111 0x0 0x0, inputWord 0x50000 0x0 0x6666 0x0 0x0, inputWord 0xa00000 0xf000 0x8888 0x0 0x0, inputWord 0x210802 0xff0f 0x2222 0x0 0x0, inputWord 0x842008 0xf0 0xdddd 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z465 : Restricted.SubRefute stock989 0xa5280a 2 := Restricted.jobWith stock989 u465 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z466 : Restricted.SubRefute stock989 0xc6300c 2 := transportWord z465 0xb562b9360b62c41 6 (by decide +kernel)

theorem z467 : Restricted.SubRefute stock989 0x1e07800 2 := transportWord z151 0x52f0ebb6caaae6e9360a7ad8a 10 (by decide +kernel)

theorem z468 : Restricted.SubRefute stock989 0x1ef0000 2 := transportWord z151 0x6b94d7ab0fbbacdaae2a 8 (by decide +kernel)

theorem z469 : Restricted.SubRefute stock989 0xe0380e 2 := transportWord z285 0x2b16c9915beeda32cb10020 9 (by decide +kernel)

theorem z470 : Restricted.SubRefute stock989 0xe7000e 2 := transportWord z285 0xabef2b468f83c20 6 (by decide +kernel)

theorem z471 : Restricted.SubRefute stock989 0x1ad6800 2 := transportWord z158 0xabf13bca8f83d6a 6 (by decide +kernel)

theorem z472 : Restricted.SubRefute stock989 0x1ce7000 2 := transportWord z158 0x2cf74db253e2fc3aeda298a 9 (by decide +kernel)

theorem z473 : Restricted.SubRefute stock989 0x1405 1 := transportWord z53 0x142 1 (by decide +kernel)

theorem z474 : Restricted.SubRefute stock989 0x2409 1 := transportWord z53 0x1ac50862 3 (by decide +kernel)

theorem z475 : Restricted.SubRefute stock989 0x4411 1 := transportWord z53 0x1ca0298020040 5 (by decide +kernel)

theorem z476 : Restricted.SubRefute stock989 0x18003 1 := transportWord z53 0x831e208941 4 (by decide +kernel)

theorem z477 : Restricted.SubRefute stock989 0x18c00 1 := transportWord z53 0x8300a78960 4 (by decide +kernel)

theorem z478 : Restricted.SubRefute stock989 0x29400 1 := transportWord z53 0x4a889e0 3 (by decide +kernel)

theorem z479 : Restricted.SubRefute stock989 0x48009 1 := transportWord z53 0x931e250862 4 (by decide +kernel)

theorem z480 : Restricted.SubRefute stock989 0x88011 1 := transportWord z53 0x2a607a98020040 6 (by decide +kernel)

theorem z481 : Restricted.SubRefute stock989 0x902400 1 := transportWord z292 0xbca8d8356a 4 (by decide +kernel)

theorem z482 : Restricted.SubRefute stock989 0x948000 1 := transportWord z292 0x84af0a35eb 4 (by decide +kernel)

theorem z483 : Restricted.SubRefute stock989 0x5280a 1 := transportWord z167 0x20d78d41 3 (by decide +kernel)

theorem z484 : Restricted.SubRefute stock989 0x6300c 1 := transportWord z167 0x5c23062e4c6b06b78d42 8 (by decide +kernel)

theorem z485 : Restricted.SubRefute stock989 0xd6800 1 := transportWord z167 0x9bdca 2 (by decide +kernel)

theorem z486 : Restricted.SubRefute stock989 0xe7000 1 := transportWord z167 0x26a8adeb9360a72d8a 7 (by decide +kernel)

theorem z487 : Restricted.SubRefute stock989 0x300c03 1 := transportWord z59 0x2aea1141 3 (by decide +kernel)

theorem z488 : Restricted.SubRefute stock989 0x528005 1 := transportWord z59 0x59024b3a8b885e450441 8 (by decide +kernel)

theorem z489 : Restricted.SubRefute stock989 0x601806 1 := transportWord z61 0x2d3ab98e13a0c78941 7 (by decide +kernel)

theorem z490 : Restricted.SubRefute stock989 0x630006 1 := transportWord z61 0x26eb4d6eaae2e12c22509e1 9 (by decide +kernel)

def u491 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69659659659659659659659659659659659649249249249249249249249249249249249249249248e38e38e38e38e38e38e38e38e38e38e38e38e28a28a2861860, 10, [(0x17bdc17, 10), (0x1bdec1b, 9), (0x1def41d, 9), (0x1ef781e, 9), (0xffc1f, 8), (0x1f07c1f, 8), (0x1ff801f, 8), (0x1fffc00, 8), (0xf7bc0f, 8), (0x1f07c00, 7), (0x1ff8000, 7), (0xdec1b, 7), (0xef41d, 7), (0xf781e, 7), (0x739c07, 7), (0xb5ac0b, 7), (0xd6b40d, 7), (0xf03c0f, 7), (0xf7800f, 7), (0xf7bc00, 7), (0x139cc13, 7), (0x15ad415, 7), (0x1705c17, 7), (0x17b8017, 7), (0x17bdc00, 7), (0x19ce419, 7), (0x1b06c1b, 7), (0x1bd801b, 7), (0x1bdec00, 7), (0x1d0741d, 7), (0x1de801d, 7), (0x1def400, 7), (0x1e0781e, 7), (0x1ef001e, 7), (0xf03c00, 6), (0xf78000, 6), (0x1700017, 6), (0x1705c00, 6), (0x17b8000, 6), (0x1bd8000, 6), (0x1d07400, 6), (0xb5816, 6), (0xd681a, 6), (0xe701c, 6), (0x701c07, 6), (0x738007, 6), (0x739c00, 6), (0xb5800b, 6), (0xb5ac00, 6), (0xd0340d, 6), (0xd6b400, 6), (0x1304c13, 6), (0x1398013, 6), (0x139cc00, 6), (0x1505415, 6), (0x15a8015, 6), (0x15ad400, 6), (0x1906419, 6), (0x19c8019, 6), (0x1ad001a, 6), (0x1c0701c, 6), (0x7bc0f, 6), (0xe7380e, 6), (0x318003, 5), (0x318c00, 5), (0x501405, 5), (0x529400, 5), (0x701c00, 5), (0x738000, 5), (0xb58000, 5), (0xd03400, 5), (0x1104411, 5), (0x1188011, 5), (0x1300013, 5), (0x1398000, 5), (0x1500015, 5), (0x1505400, 5), (0x741d, 5), (0x781e, 5), (0x7bc00, 5), (0xd801b, 5), (0xf001e, 5), (0xce419, 5), (0xe73800, 5), (0x1a0681a, 5), (0x1ce001c, 5), (0x318000, 4), (0x501400, 4), (0x1100011, 4), (0x5415, 4), (0x5816, 4), (0x6419, 4), (0x681a, 4), (0x701c, 4), (0x31806, 4), (0x39c00, 4), (0x94812, 4), (0x98013, 4), (0xa5014, 4), (0xb0016, 4), (0xb5800, 4), (0xc6018, 4), (0xc8019, 4), (0xd001a, 4), (0xe001c, 4), (0x631800, 4), (0x1290012, 4), (0x1405014, 4), (0x1806018, 4), (0x18c0018, 4), (0x1a0001a, 4), (0x1c0001c, 4), (0x1b06c00, 4), (0x1de8000, 4), (0x5ac0b, 4), (0x6b40d, 4), (0xb02c0b, 4), (0xd6800d, 4), (0x5014, 3), (0x6018, 3), (0x31800, 3), (0x90012, 3), (0xc0018, 3), (0x1800018, 3), (0x340d, 3), (0x5800b, 3), (0x5ac00, 3), (0x6b400, 3), (0x902409, 3), (0x948009, 3), (0xb02c00, 3), (0xd68000, 3), (0x1906400, 3), (0x19c8000, 3), (0xa5280a, 3), (0xc6300c, 3), (0x1e07800, 3), (0x1ef0000, 3), (0xe0380e, 3), (0xe7000e, 3), (0x1ad6800, 3), (0x1ce7000, 3), (0x1405, 2), (0x2409, 2), (0x4411, 2), (0x18003, 2), (0x18c00, 2), (0x29400, 2), (0x48009, 2), (0x88011, 2), (0x902400, 2), (0x948000, 2), (0x5280a, 2), (0x6300c, 2), (0xd6800, 2), (0xe7000, 2), (0x300c03, 2), (0x528005, 2), (0x601806, 2), (0x630006, 2)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x41000041000041000000041000041000041041000041000000001000000000041000000000040000001000000040000000000041000040000040001001000001041041001000000000001000040001001001000000001041040041000040001000001000000040000000000001040040000000000 0x0, inputWord 0x7c00 0x1fffff0000000 0x60c183060c183060c18306 0x40040000000040041000040000000040040000040040040000040041040000040000040041040001001041000040040000000000001001040000041000000041041000041000000040000041000040001000000040040000000041001040040001000040000040000001000000000001000001000000000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1001000000001000000001041000001001000001001001000001040000041001000001041001040000000000000000000041041041040001000000001041040040041000040040000001000040001000040040000001000001000041001001000040001000001000000040000000000040000040000000 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x41041000041041041041000000000000000000000041041001041041000041000000000000001041041041041041041041040000000001041041040000000000000000000000040000000000000000000000000041040000000000000000000000000000000000000000041040000000001000000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x40040040041041040001041040000000040041040041040001041000041040040040040041040001001040001000000040040041040040001000000041040001041000001040000001001041041000001040000000040001000000000000041040000040000040000001000001000000000000001000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x1001001041041001041040001000000001041001041001040041040040001001001001041001000041040000041000001040001001001001001000000001041040040000001040000041040000041040001040000001000040000000000000001041040000001000000040000040000000000000040 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x41041000000000040041041001000000000000000000000000000000041001000000000000000041040000001041041041000001041041000000000000001041041040001041041040000000001041041040000001041000040001041000000000000000001041041000000001000000000000000000001 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041000041041001041040041000041000041000041041041041000001000041041000000000000040000000000000041000000000041000040000040000000000001041041041041040000000000000001041041041000000000000041000000000000000000000041041041000000001000000000000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z491 : Restricted.SubRefute stock989 0x1fffc1f 10 := Restricted.jobWith stock989 u491 [] (by decide +kernel) (ball_cons z331 (ball_cons z332 (ball_cons z333 (ball_cons z334 (ball_cons z335 (ball_cons z336 (ball_cons z337 (ball_cons z338 (ball_cons z339 (ball_cons z340 (ball_cons z341 (ball_cons z342 (ball_cons z343 (ball_cons z344 (ball_cons z345 (ball_cons z346 (ball_cons z347 (ball_cons z348 (ball_cons z349 (ball_cons z350 (ball_cons z351 (ball_cons z352 (ball_cons z353 (ball_cons z354 (ball_cons z355 (ball_cons z356 (ball_cons z357 (ball_cons z358 (ball_cons z359 (ball_cons z360 (ball_cons z361 (ball_cons z362 (ball_cons z363 (ball_cons z364 (ball_cons z365 (ball_cons z366 (ball_cons z367 (ball_cons z368 (ball_cons z369 (ball_cons z370 (ball_cons z371 (ball_cons z372 (ball_cons z373 (ball_cons z374 (ball_cons z375 (ball_cons z376 (ball_cons z377 (ball_cons z378 (ball_cons z379 (ball_cons z380 (ball_cons z381 (ball_cons z382 (ball_cons z383 (ball_cons z384 (ball_cons z385 (ball_cons z386 (ball_cons z387 (ball_cons z388 (ball_cons z389 (ball_cons z390 (ball_cons z391 (ball_cons z392 (ball_cons z393 (ball_cons z394 (ball_cons z395 (ball_cons z396 (ball_cons z397 (ball_cons z398 (ball_cons z399 (ball_cons z400 (ball_cons z401 (ball_cons z402 (ball_cons z403 (ball_cons z404 (ball_cons z405 (ball_cons z406 (ball_cons z407 (ball_cons z408 (ball_cons z409 (ball_cons z410 (ball_cons z411 (ball_cons z412 (ball_cons z413 (ball_cons z414 (ball_cons z415 (ball_cons z416 (ball_cons z417 (ball_cons z418 (ball_cons z419 (ball_cons z420 (ball_cons z421 (ball_cons z422 (ball_cons z423 (ball_cons z424 (ball_cons z425 (ball_cons z426 (ball_cons z427 (ball_cons z428 (ball_cons z429 (ball_cons z430 (ball_cons z431 (ball_cons z432 (ball_cons z433 (ball_cons z434 (ball_cons z435 (ball_cons z436 (ball_cons z437 (ball_cons z438 (ball_cons z439 (ball_cons z440 (ball_cons z441 (ball_cons z442 (ball_cons z443 (ball_cons z444 (ball_cons z445 (ball_cons z446 (ball_cons z447 (ball_cons z448 (ball_cons z449 (ball_cons z450 (ball_cons z451 (ball_cons z452 (ball_cons z453 (ball_cons z454 (ball_cons z455 (ball_cons z456 (ball_cons z457 (ball_cons z458 (ball_cons z459 (ball_cons z460 (ball_cons z461 (ball_cons z462 (ball_cons z463 (ball_cons z464 (ball_cons z465 (ball_cons z466 (ball_cons z467 (ball_cons z468 (ball_cons z469 (ball_cons z470 (ball_cons z471 (ball_cons z472 (ball_cons z473 (ball_cons z474 (ball_cons z475 (ball_cons z476 (ball_cons z477 (ball_cons z478 (ball_cons z479 (ball_cons z480 (ball_cons z481 (ball_cons z482 (ball_cons z483 (ball_cons z484 (ball_cons z485 (ball_cons z486 (ball_cons z487 (ball_cons z488 (ball_cons z489 (ball_cons z490 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (by decide +kernel)

theorem z492 : Restricted.SubRefute stock957 0x1fffc1f 10 := transportWord z491 0x313bcad1a42af5a820 7 (by decide +kernel)

theorem z493 : Restricted.SubRefute stock893 0x1fffc1f 10 := transportWord z491 0x74db2545905bf0ebb68cb2eaa10020 12 (by decide +kernel)

def u494 : Job := ⟨0xffc1f, 0xacc0f, 0x3ffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0x7c00 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0xf8000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x8401 0xf801f0001f 0x0 0x0 0x0, inputWord 0x10802 0x3e0003e0 0x1084210842108 0x0 0x0, inputWord 0x21004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x84010 0x3e007c0000000 0x210842108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z494 : Restricted.SubRefute stock765 0xffc1f 8 := Restricted.jobWith stock765 u494 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z495 : Restricted.SubRefute stock765 0x1f07c1f 8 := transportWord z494 0x83f13bcad1ac28f5a820 8 (by decide +kernel)

theorem z496 : Restricted.SubRefute stock765 0x1ff801f 8 := transportWord z494 0x8be1174db2545905bf0ebb6ccaae8a10020 14 (by decide +kernel)

def u497 : Job := ⟨0x1bdec1b, 0x128cc0b, 0xfffffffffffffff, 0x0, 0x0, 8, [], [inputWord 0x1b 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0x6c00 0xffffc0000 0x82082082082082 0x0 0x0, inputWord 0xd8000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0x1b00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f000fc003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f00003f000fc0 0x104104104104104 0x0 0x0, inputWord 0x1084010 0xfc0fc0fc0000000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z497 : Restricted.SubRefute stock765 0x1bdec1b 8 := Restricted.jobWith stock765 u497 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z498 : Restricted.SubRefute stock765 0x1def41d 8 := transportWord z497 0xb562b9ba4d82d8b7a841 8 (by decide +kernel)

theorem z499 : Restricted.SubRefute stock765 0x1ef781e 8 := transportWord z497 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14 (by decide +kernel)

def u500 : Job := ⟨0xf781e, 0xa480e, 0x7ffffffff, 0x0, 0x0, 7, [], [inputWord 0x1e 0x7fff 0x42108421 0x0 0x0, inputWord 0x7800 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0xf0000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x10802 0xf801f 0x210842108 0x0 0x0, inputWord 0x21004 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x84010 0x7c1f00000 0x42108421 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z500 : Restricted.SubRefute stock765 0xf781e 7 := Restricted.jobWith stock765 u500 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z501 : Restricted.SubRefute stock765 0x1bd801b 7 := transportWord z500 0x94e3274db2c4590bbaada31eb10020 12 (by decide +kernel)

theorem z502 : Restricted.SubRefute stock765 0x1d0741d 7 := transportWord z500 0xc4ef2b46905a820 6 (by decide +kernel)

def u503 : Job := ⟨0x1fffc00, 0x16acc00, 0x3fffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x7c00 0x3ffff 0x30c30c30c30c3 0x0 0x0, inputWord 0xf8000 0xffffc0000 0xc30c30c30c30c 0x0 0x0, inputWord 0x1f00000 0x3ffff000000000 0x30c30c30c30c30 0x0 0x0, inputWord 0x108400 0xfc003f 0x10410410410410 0x0 0x0, inputWord 0x210800 0x3f000000fc0 0x4104104104104 0x0 0x0, inputWord 0x421000 0xfc003f000000 0x1041041041041 0x0 0x0, inputWord 0x1084000 0x3f000fc003f000 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z503 : Restricted.SubRefute stock765 0x1fffc00 7 := Restricted.jobWith stock765 u503 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u504 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x0, 0x0, 7, [], [inputWord 0xf 0xffffff 0x0 0x0 0x0, inputWord 0x3c00 0xfff000000 0xc30c30c30c30c3 0x0 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f03f00003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x0 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z504 : Restricted.SubRefute stock765 0xf7bc0f 7 := Restricted.jobWith stock765 u504 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u505 : Job := ⟨0x17bdc17, 0x16acc07, 0xffffffffffff, 0x0, 0x0, 7, [], [inputWord 0x17 0xfff 0x111111111111 0x0 0x0, inputWord 0x5c00 0xfff000 0x222222222222 0x0 0x0, inputWord 0xb8000 0xfff000000 0x444444444444 0x0 0x0, inputWord 0x1700000 0xfff000000000 0x888888888888 0x0 0x0, inputWord 0x108401 0xf00f00f 0x888888888888 0x0 0x0, inputWord 0x210802 0xf0000f00f0 0x444444444444 0x0 0x0, inputWord 0x421004 0xf00f0000f00 0x222222222222 0x0 0x0, inputWord 0x1084010 0xf00f00f00000 0x111111111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z505 : Restricted.SubRefute stock765 0x17bdc17 7 := Restricted.jobWith stock765 u505 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u506 : Job := ⟨0xdec1b, 0x8cc0b, 0xffffffff, 0x0, 0x0, 6, [], [inputWord 0x1b 0xfff 0x11111111 0x0 0x0, inputWord 0x6c00 0xfff000 0x22222222 0x0 0x0, inputWord 0xd8000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf00f00f 0x0 0x0 0x0, inputWord 0x10802 0xf00f0 0x44444444 0x0 0x0, inputWord 0x84010 0xf0f00000 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z506 : Restricted.SubRefute stock765 0xdec1b 6 := Restricted.jobWith stock765 u506 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z507 : Restricted.SubRefute stock765 0xef41d 6 := transportWord z506 0x22b9ba4d82d8b7a841 7 (by decide +kernel)

def u508 : Job := ⟨0xf7bc00, 0x628c00, 0xfffffffff, 0x0, 0x0, 6, [], [inputWord 0x3c00 0xfff 0xc30c30c3 0x0 0x0, inputWord 0x78000 0xfff000 0x30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000 0xc30c30c30 0x0 0x0, inputWord 0x108400 0x3f03f 0x410410410 0x0 0x0, inputWord 0x210800 0x3f000fc0 0x104104104 0x0 0x0, inputWord 0x421000 0xfc0fc0000 0x41041041 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z508 : Restricted.SubRefute stock765 0xf7bc00 6 := Restricted.jobWith stock765 u508 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z509 : Restricted.SubRefute stock765 0x1b06c1b 6 := transportWord z506 0x20fc4ef2ac28f5a820 7 (by decide +kernel)

theorem z510 : Restricted.SubRefute stock765 0x1de801d 6 := transportWord z506 0x2537ca0f74db2c416fbbacda2e2a10020 13 (by decide +kernel)

theorem z511 : Restricted.SubRefute stock765 0x1e0781e 6 := transportWord z506 0x52f0ebb6caaae6e9360a7ad8a00440 12 (by decide +kernel)

theorem z512 : Restricted.SubRefute stock765 0x1ef001e 6 := transportWord z506 0x1ae535eac3eeeb36ab8a840 9 (by decide +kernel)

theorem z513 : Restricted.SubRefute stock765 0x6c1b 5 := transportWord z10 0x5b46bc0c8d9adc3a100378540 10 (by decide +kernel)

theorem z514 : Restricted.SubRefute stock765 0xe801d 5 := transportWord z10 0x8cb1124a711b843a100378940 10 (by decide +kernel)

theorem z515 : Restricted.SubRefute stock765 0x1e0001e 5 := transportWord z10 0xb92d3ab86e10e8400de250020 10 (by decide +kernel)

theorem z516 : Restricted.SubRefute stock765 0xb5816 5 := transportWord z16 0x2d3aba848ba047898458941 9 (by decide +kernel)

theorem z517 : Restricted.SubRefute stock765 0xd681a 5 := transportWord z205 0x20d940436356c8adc308a61 9 (by decide +kernel)

theorem z518 : Restricted.SubRefute stock765 0xe701c 5 := transportWord z205 0x24c70e62 3 (by decide +kernel)

theorem z519 : Restricted.SubRefute stock765 0x739c00 5 := transportWord z16 0x0 0 (by decide +kernel)

theorem z520 : Restricted.SubRefute stock765 0x1398013 5 := transportWord z16 0x3169c58458540 5 (by decide +kernel)

theorem z521 : Restricted.SubRefute stock765 0x1505415 5 := transportWord z16 0x2b6c562e810027818458940 9 (by decide +kernel)

theorem z522 : Restricted.SubRefute stock765 0x1906419 5 := transportWord z205 0x24dc0ef2a34436354c8a9c300a60 11 (by decide +kernel)

theorem z523 : Restricted.SubRefute stock765 0x19c8019 5 := transportWord z205 0x1a393592c322cb8e8d7b1c300a60 11 (by decide +kernel)

theorem z524 : Restricted.SubRefute stock765 0x1ad001a 5 := transportWord z205 0x60a2c189acc464cb8ead831c308a61 12 (by decide +kernel)

theorem z525 : Restricted.SubRefute stock765 0x1c0701c 5 := transportWord z205 0xc0aecb464c70e62 6 (by decide +kernel)

def u526 : Job := ⟨0xb5ac0b, 0x208c0b, 0x7ffffffff, 0x0, 0x0, 5, [], [inputWord 0xb 0x7fff 0x0 0x0 0x0, inputWord 0x2c00 0x1ff8000 0x42108421 0x0 0x0, inputWord 0x58000 0x3e000000 0x18c6318c6 0x0 0x0, inputWord 0xb00000 0x7c0000000 0x6318c6318 0x0 0x0, inputWord 0x108401 0x3e0f801f 0x210842108 0x0 0x0, inputWord 0x210802 0x7c1f003e0 0x84210842 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z526 : Restricted.SubRefute stock765 0xb5ac0b 5 := Restricted.jobWith stock765 u526 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z527 : Restricted.SubRefute stock765 0xd6b40d 5 := transportWord z526 0x2d58ae4d82d8b7a841 7 (by decide +kernel)

theorem z528 : Restricted.SubRefute stock765 0xe7380e 5 := transportWord z526 0x52ecabb6aba2a2b9360a7ad8a00440 12 (by decide +kernel)

def u529 : Job := ⟨0x1bdec00, 0x128cc00, 0x7ffffffff, 0x0, 0x0, 5, [], [inputWord 0x6c00 0x7fff 0x42108421 0x0 0x0, inputWord 0xd8000 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0x1b00000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x108400 0xf801f 0x210842108 0x0 0x0, inputWord 0x210800 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x1084000 0x7c1f07c00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z529 : Restricted.SubRefute stock765 0x1bdec00 5 := Restricted.jobWith stock765 u529 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z530 : Restricted.SubRefute stock765 0x1def400 5 := transportWord z529 0x2d58ae6e9360b62dea 7 (by decide +kernel)

theorem z531 : Restricted.SubRefute stock765 0x1ef7800 5 := transportWord z529 0x52ecac3aedaae8a8ae6e9360a7ad8a 12 (by decide +kernel)

theorem z532 : Restricted.SubRefute stock765 0x6419 4 := transportWord z25 0x5366a235ca8102300560 8 (by decide +kernel)

theorem z533 : Restricted.SubRefute stock765 0x681a 4 := transportWord z25 0x6d98c8d70e0408d61 7 (by decide +kernel)

theorem z534 : Restricted.SubRefute stock765 0xc8019 4 := transportWord z25 0x911ee8102300560 6 (by decide +kernel)

theorem z535 : Restricted.SubRefute stock765 0xe001c 4 := transportWord z25 0x9122e8102358441 6 (by decide +kernel)

theorem z536 : Restricted.SubRefute stock765 0x1a0001a 4 := transportWord z25 0xc4ee4aba0408d61 6 (by decide +kernel)

theorem z537 : Restricted.SubRefute stock765 0x1c0001c 4 := transportWord z25 0x313b92ce8102358441 7 (by decide +kernel)

def u538 : Job := ⟨0xb5ac00, 0x208c00, 0xfffff, 0x0, 0x0, 4, [], [inputWord 0x2c00 0x3ff 0x8421 0x0 0x0, inputWord 0x58000 0x7c00 0x318c6 0x0 0x0, inputWord 0xb00000 0xf8000 0xc6318 0x0 0x0, inputWord 0x108400 0x7c1f 0x42108 0x0 0x0, inputWord 0x210800 0xf83e0 0x10842 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z538 : Restricted.SubRefute stock765 0xb5ac00 4 := Restricted.jobWith stock765 u538 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z539 : Restricted.SubRefute stock765 0xd6b400 4 := transportWord z538 0xb562b9360b62dea 6 (by decide +kernel)

theorem z540 : Restricted.SubRefute stock765 0xe73800 4 := transportWord z538 0x52ecabb6aba2a2b9360a7ad8a 10 (by decide +kernel)

def u541 : Job := ⟨0xffc00, 0xacc00, 0xffffff, 0x0, 0x0, 4, [], [inputWord 0x7c00 0xfff 0x333333 0x0 0x0, inputWord 0xf8000 0xfff000 0xcccccc 0x0 0x0, inputWord 0x8400 0xf00f 0x0 0x0 0x0, inputWord 0x10800 0xf0 0x444444 0x0 0x0, inputWord 0x21000 0xf0000 0x111111 0x0 0x0, inputWord 0x84000 0xf00f00 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z541 : Restricted.SubRefute stock765 0xffc00 4 := Restricted.jobWith stock765 u541 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z542 : Restricted.SubRefute stock765 0x1f07c00 4 := transportWord z541 0x20fc4ef2b46b0a3d6a 7 (by decide +kernel)

theorem z543 : Restricted.SubRefute stock765 0x1ff8000 4 := transportWord z541 0x8be1174db2545905bf0ebb6ccaae8a 12 (by decide +kernel)

def u544 : Job := ⟨0x7bc0f, 0x28c0f, 0xffffffff, 0x0, 0x0, 4, [], [inputWord 0xf 0xffff 0x0 0x0 0x0, inputWord 0x3c00 0xff0000 0x33333333 0x0 0x0, inputWord 0x78000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf0f000f 0x0 0x0 0x0, inputWord 0x10802 0xf000f0 0x44444444 0x0 0x0, inputWord 0x21004 0xf0000f00 0x11111111 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z544 : Restricted.SubRefute stock765 0x7bc0f 4 := Restricted.jobWith stock765 u544 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z545 : Restricted.SubRefute stock765 0xf03c0f 4 := transportWord z544 0x20fbcad1ac28f5a820 7 (by decide +kernel)

theorem z546 : Restricted.SubRefute stock765 0xf7800f 4 := transportWord z544 0x8be116c9516416fbb6ccaae8a10020 12 (by decide +kernel)

theorem z547 : Restricted.SubRefute stock765 0x6018 3 := transportWord z35 0x1a461062 3 (by decide +kernel)

theorem z548 : Restricted.SubRefute stock765 0xc0018 3 := transportWord z35 0x9ba4461062 4 (by decide +kernel)

theorem z549 : Restricted.SubRefute stock765 0x1800018 3 := transportWord z35 0xc3ae461062 4 (by decide +kernel)

theorem z550 : Restricted.SubRefute stock765 0x5415 3 := transportWord z39 0x22e810027818458940 7 (by decide +kernel)

theorem z551 : Restricted.SubRefute stock765 0x5816 3 := transportWord z39 0x8ba047898458941 6 (by decide +kernel)

theorem z552 : Restricted.SubRefute stock765 0x31806 3 := transportWord z39 0x20c78941 3 (by decide +kernel)

theorem z553 : Restricted.SubRefute stock765 0x39c00 3 := transportWord z39 0x0 0 (by decide +kernel)

theorem z554 : Restricted.SubRefute stock765 0x94812 3 := transportWord z39 0x9c5ee2302a81161 6 (by decide +kernel)

theorem z555 : Restricted.SubRefute stock765 0x98013 3 := transportWord z39 0x9c58458540 4 (by decide +kernel)

theorem z556 : Restricted.SubRefute stock765 0xa5014 3 := transportWord z39 0x53e6a73e2e2284a81162 8 (by decide +kernel)

theorem z557 : Restricted.SubRefute stock765 0xb0016 3 := transportWord z39 0x7c66f0898450961 6 (by decide +kernel)

theorem z558 : Restricted.SubRefute stock765 0xb5800 3 := transportWord z39 0x9bdca 2 (by decide +kernel)

theorem z559 : Restricted.SubRefute stock765 0x318003 3 := transportWord z39 0x2b1a302b78540 5 (by decide +kernel)

theorem z560 : Restricted.SubRefute stock765 0x318c00 3 := transportWord z39 0x2b1a31eb 3 (by decide +kernel)

theorem z561 : Restricted.SubRefute stock765 0x501405 3 := transportWord z39 0xb468c8316078940 6 (by decide +kernel)

theorem z562 : Restricted.SubRefute stock765 0x529400 3 := transportWord z39 0x1917c6cc53e0ca296a 7 (by decide +kernel)

theorem z563 : Restricted.SubRefute stock765 0x631800 3 := transportWord z39 0x2cf832aa 3 (by decide +kernel)

theorem z564 : Restricted.SubRefute stock765 0x701c00 3 := transportWord z39 0x20fb46b0a3d6a 5 (by decide +kernel)

theorem z565 : Restricted.SubRefute stock765 0x738000 3 := transportWord z39 0x8be11545905beccaae8a 8 (by decide +kernel)

theorem z566 : Restricted.SubRefute stock765 0x1104411 3 := transportWord z39 0xc468c7b88c81160 6 (by decide +kernel)

theorem z567 : Restricted.SubRefute stock765 0x1188011 3 := transportWord z39 0x1ecc468f53e6c2280a81160 9 (by decide +kernel)

theorem z568 : Restricted.SubRefute stock765 0x1290012 3 := transportWord z39 0x53e2ac458aabe6c2282a81161 10 (by decide +kernel)

theorem z569 : Restricted.SubRefute stock765 0x1300013 3 := transportWord z39 0x83f11ac28f0058450560 8 (by decide +kernel)

theorem z570 : Restricted.SubRefute stock765 0x1398000 3 := transportWord z39 0x8be0fc45905beaca2e6a 8 (by decide +kernel)

theorem z571 : Restricted.SubRefute stock765 0x1405014 3 := transportWord z39 0xc3eca73e2e2284a81162 8 (by decide +kernel)

theorem z572 : Restricted.SubRefute stock765 0x1500015 3 := transportWord z39 0x83f11b428f0098450960 8 (by decide +kernel)

theorem z573 : Restricted.SubRefute stock765 0x1505400 3 := transportWord z39 0x22f83f11b428f7296a 7 (by decide +kernel)

theorem z574 : Restricted.SubRefute stock765 0x5014 2 := transportWord z50 0x8ba0461162 4 (by decide +kernel)

theorem z575 : Restricted.SubRefute stock765 0x31800 2 := transportWord z50 0x0 0 (by decide +kernel)

theorem z576 : Restricted.SubRefute stock765 0x90012 2 := transportWord z50 0x27161161 3 (by decide +kernel)

theorem z577 : Restricted.SubRefute stock765 0x318000 2 := transportWord z50 0xac590a31eb 4 (by decide +kernel)

theorem z578 : Restricted.SubRefute stock765 0x501400 2 := transportWord z50 0x2d1a416a 3 (by decide +kernel)

theorem z579 : Restricted.SubRefute stock765 0x1100011 2 := transportWord z50 0xc469061160 4 (by decide +kernel)

def u580 : Job := ⟨0xdec00, 0x8cc00, 0x7fff, 0x0, 0x0, 2, [], [inputWord 0x6c00 0x1ff 0x1249 0x0 0x0, inputWord 0xd8000 0x7e00 0x6db6 0x0 0x0, inputWord 0x8400 0xe07 0x0 0x0 0x0, inputWord 0x10800 0x38 0x2492 0x0 0x0, inputWord 0x84000 0x71c0 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z580 : Restricted.SubRefute stock765 0xdec00 2 := Restricted.jobWith stock765 u580 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z581 : Restricted.SubRefute stock765 0xef400 2 := transportWord z580 0x8ae6e9360b62dea 6 (by decide +kernel)

def u582 : Job := ⟨0x94a409, 0x8409, 0xffff, 0x0, 0x0, 2, [], [inputWord 0x9 0xff 0x0 0x0 0x0, inputWord 0x2400 0xf00 0x1111 0x0 0x0, inputWord 0x48000 0xf000 0x2222 0x0 0x0, inputWord 0x900000 0x0 0xcccc 0x0 0x0, inputWord 0x108401 0xff0f 0x4444 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z582 : Restricted.SubRefute stock765 0x94a409 2 := Restricted.jobWith stock765 u582 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z583 : Restricted.SubRefute stock765 0xa5280a 2 := transportWord z582 0xabef2a3e0f5a820 6 (by decide +kernel)

theorem z584 : Restricted.SubRefute stock765 0xc6300c 2 := transportWord z582 0xb3db253e2fbb68a62840 8 (by decide +kernel)

theorem z585 : Restricted.SubRefute stock765 0x1b06c00 2 := transportWord z580 0x83f13bcab0a3d6a 6 (by decide +kernel)

theorem z586 : Restricted.SubRefute stock765 0x1de8000 2 := transportWord z580 0x2537ca0f74db2c416fbbacda2e2a 11 (by decide +kernel)

theorem z587 : Restricted.SubRefute stock765 0x1e07800 2 := transportWord z580 0x52f0ebb6caaae6e9360a7ad8a 10 (by decide +kernel)

theorem z588 : Restricted.SubRefute stock765 0x1ef0000 2 := transportWord z580 0x6b94d7ab0fbbacdaae2a 8 (by decide +kernel)

theorem z589 : Restricted.SubRefute stock765 0x5ac0b 2 := transportWord z284 0x20d9418d5b22b10d43089e1 9 (by decide +kernel)

theorem z590 : Restricted.SubRefute stock765 0x6b40d 2 := transportWord z284 0x24c50de2 3 (by decide +kernel)

theorem z591 : Restricted.SubRefute stock765 0xb02c0b 2 := transportWord z284 0x936f2a8e8d6356c12e2350c22005e0 12 (by decide +kernel)

theorem z592 : Restricted.SubRefute stock765 0xd6800d 2 := transportWord z284 0x24364a22bb6cca0d43009e0 9 (by decide +kernel)

theorem z593 : Restricted.SubRefute stock765 0xe0380e 2 := transportWord z284 0xbb2d1a8a4c58d4378820 8 (by decide +kernel)

theorem z594 : Restricted.SubRefute stock765 0xe7000e 2 := transportWord z284 0x4c8b1b11c643b8acdab20350c0278020 13 (by decide +kernel)

def u595 : Job := ⟨0x19ce400, 0x108c400, 0xfffff, 0x0, 0x0, 2, [], [inputWord 0x6400 0xff 0x11111 0x0 0x0, inputWord 0xc8000 0xff00 0x22222 0x0 0x0, inputWord 0x1900000 0xf0000 0xccccc 0x0 0x0, inputWord 0x108400 0xf0f 0x44444 0x0 0x0, inputWord 0x1084000 0xff0f0 0x0 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z595 : Restricted.SubRefute stock765 0x19ce400 2 := Restricted.jobWith stock765 u595 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z596 : Restricted.SubRefute stock765 0x1ad6800 2 := transportWord z595 0xabf13bca8f83d6a 6 (by decide +kernel)

theorem z597 : Restricted.SubRefute stock765 0x1ce7000 2 := transportWord z595 0x2cf74db253e2fc3aeda298a 9 (by decide +kernel)

theorem z598 : Restricted.SubRefute stock765 0x1c07 1 := transportWord z61 0x13001832627816270540 8 (by decide +kernel)

theorem z599 : Restricted.SubRefute stock765 0x2c0b 1 := transportWord z60 0x5b48d9adc30900378540 8 (by decide +kernel)

theorem z600 : Restricted.SubRefute stock765 0x4c13 1 := transportWord z61 0x2472e04985e0 5 (by decide +kernel)

theorem z601 : Restricted.SubRefute stock765 0x18c03 1 := transportWord z61 0x1619adc078540 5 (by decide +kernel)

theorem z602 : Restricted.SubRefute stock765 0x29405 1 := transportWord z61 0x9c44e8316078940 6 (by decide +kernel)

theorem z603 : Restricted.SubRefute stock765 0x38007 1 := transportWord z61 0x9c5c258540 4 (by decide +kernel)

theorem z604 : Restricted.SubRefute stock765 0x5280a 1 := transportWord z303 0x20d9416d6346c8ac2350de1 9 (by decide +kernel)

theorem z605 : Restricted.SubRefute stock765 0x5ac00 1 := transportWord z301 0x836501b58d7b22358d42 8 (by decide +kernel)

theorem z606 : Restricted.SubRefute stock765 0x6300c 1 := transportWord z303 0x9304350de2 4 (by decide +kernel)

theorem z607 : Restricted.SubRefute stock765 0x6800d 1 := transportWord z60 0x24a647122e1100378940 8 (by decide +kernel)

theorem z608 : Restricted.SubRefute stock765 0x6b400 1 := transportWord z301 0x9306278d42 4 (by decide +kernel)

theorem z609 : Restricted.SubRefute stock765 0x8c411 1 := transportWord z61 0x1ee81160 3 (by decide +kernel)

theorem z610 : Restricted.SubRefute stock765 0x9cc00 1 := transportWord z61 0x0 0 (by decide +kernel)

theorem z611 : Restricted.SubRefute stock765 0xa8015 1 := transportWord z61 0x22e2384b02a04989e0 7 (by decide +kernel)

theorem z612 : Restricted.SubRefute stock765 0xad400 1 := transportWord z61 0x22b9ba0b62dea 5 (by decide +kernel)

theorem z613 : Restricted.SubRefute stock765 0xd6800 1 := transportWord z301 0x98e4d10d8d8322270d62 8 (by decide +kernel)

theorem z614 : Restricted.SubRefute stock765 0xe7000 1 := transportWord z301 0x18a4c98dc2 4 (by decide +kernel)

theorem z615 : Restricted.SubRefute stock765 0x300c03 1 := transportWord z61 0xaae900ac0b72e61505e0 8 (by decide +kernel)

theorem z616 : Restricted.SubRefute stock765 0x528005 1 := transportWord z61 0xb2e909ae2e12c02509e0 8 (by decide +kernel)

theorem z617 : Restricted.SubRefute stock765 0x601806 1 := transportWord z61 0x2d3ab98e13a0c78941 7 (by decide +kernel)

theorem z618 : Restricted.SubRefute stock765 0x630006 1 := transportWord z61 0x26eb4d6eaae2e12c22509e1 9 (by decide +kernel)

theorem z619 : Restricted.SubRefute stock765 0x700007 1 := transportWord z61 0x83ed3ac28f005c250560 8 (by decide +kernel)

theorem z620 : Restricted.SubRefute stock765 0x902409 1 := transportWord z303 0x24dbca8d1b58d0322350de0 9 (by decide +kernel)

theorem z621 : Restricted.SubRefute stock765 0x948009 1 := transportWord z303 0x24d64aec8b28d1b00350de0 9 (by decide +kernel)

def u622 : Job := ⟨0x94a400, 0x8400, 0xff, 0x0, 0x0, 1, [], [inputWord 0x2400 0xf 0x11 0x0 0x0, inputWord 0x48000 0xf0 0x22 0x0 0x0, inputWord 0x900000 0x0 0xcc 0x0 0x0, inputWord 0x108400 0xff 0x44 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z622 : Restricted.SubRefute stock765 0x94a400 1 := Restricted.jobWith stock765 u622 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z623 : Restricted.SubRefute stock765 0xa5000a 1 := transportWord z303 0x22cbc64dab20d1b02350de1 9 (by decide +kernel)

theorem z624 : Restricted.SubRefute stock765 0xa52800 1 := transportWord z622 0x2afbca8f83d6a 5 (by decide +kernel)

theorem z625 : Restricted.SubRefute stock765 0xb02c00 1 := transportWord z301 0x24dbcaa36368c10e2258d42 9 (by decide +kernel)

theorem z626 : Restricted.SubRefute stock765 0xc0300c 1 := transportWord z303 0xbb2d19304350de2 6 (by decide +kernel)

theorem z627 : Restricted.SubRefute stock765 0xc63000 1 := transportWord z622 0x2cf6c94f8beeda298a 7 (by decide +kernel)

theorem z628 : Restricted.SubRefute stock765 0xd68000 1 := transportWord z301 0x24364a22bb6cca0de2 7 (by decide +kernel)

theorem z629 : Restricted.SubRefute stock765 0xe0000e 1 := transportWord z60 0x264bcec4ab84400de250020 9 (by decide +kernel)

theorem z630 : Restricted.SubRefute stock765 0xe03800 1 := transportWord z301 0xbb2d193062a8d62 6 (by decide +kernel)

theorem z631 : Restricted.SubRefute stock765 0xe70000 1 := transportWord z301 0x131a21c642bb6cca8e02 8 (by decide +kernel)

theorem z632 : Restricted.SubRefute stock765 0x118c400 1 := transportWord z61 0x82f109b94ea2dea 6 (by decide +kernel)

theorem z633 : Restricted.SubRefute stock765 0x1204812 1 := transportWord z61 0x313ab88e7b82a81161 7 (by decide +kernel)

theorem z634 : Restricted.SubRefute stock765 0x1294800 1 := transportWord z61 0x9b973c2d4e7aeaa 6 (by decide +kernel)

theorem z635 : Restricted.SubRefute stock765 0x1304c00 1 := transportWord z61 0x20fc4eb0a3d6a 5 (by decide +kernel)

theorem z636 : Restricted.SubRefute stock765 0x14a0014 1 := transportWord z61 0x74df353b0ab3e2e2284a81162 10 (by decide +kernel)

theorem z637 : Restricted.SubRefute stock765 0x14a5000 1 := transportWord z61 0x26e54deec2acf5ba0a8ad8a 9 (by decide +kernel)

theorem z638 : Restricted.SubRefute stock765 0x15a8000 1 := transportWord z61 0x7ce0f74f105becea2e2a 8 (by decide +kernel)

theorem z639 : Restricted.SubRefute stock765 0x1600016 1 := transportWord z61 0x30bb3aaa2384b0aa04989e1 9 (by decide +kernel)

theorem z640 : Restricted.SubRefute stock765 0x1605800 1 := transportWord z61 0x52f0eb2aab9ba0a7ad8a 8 (by decide +kernel)

theorem z641 : Restricted.SubRefute stock765 0x16b0000 1 := transportWord z61 0x539eac3eceaae2a 6 (by decide +kernel)

theorem z642 : Restricted.SubRefute stock765 0x1906400 1 := transportWord z301 0x68e4dc4ae310d8da322270d42 10 (by decide +kernel)

theorem z643 : Restricted.SubRefute stock765 0x19c8000 1 := transportWord z301 0x10d92c0a22bb68c98de2 8 (by decide +kernel)

theorem z644 : Restricted.SubRefute stock765 0x1ad0000 1 := transportWord z301 0x1828b1a2c4642bb6ac98e02 9 (by decide +kernel)

theorem z645 : Restricted.SubRefute stock765 0x1c07000 1 := transportWord z301 0x60a22c32f118a4cb0dc2 8 (by decide +kernel)

def u646 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659249249249249249249249249249238e38e38e38a28a28a2861861861, 10, [(0xffc1f, 9), (0x1f07c1f, 9), (0x1ff801f, 9), (0x1bdec1b, 9), (0x1def41d, 9), (0x1ef781e, 9), (0xf781e, 8), (0x1bd801b, 8), (0x1d0741d, 8), (0x1fffc00, 8), (0xf7bc0f, 8), (0x17bdc17, 8), (0xdec1b, 7), (0xef41d, 7), (0xf7bc00, 7), (0x1b06c1b, 7), (0x1de801d, 7), (0x1e0781e, 7), (0x1ef001e, 7), (0x6c1b, 6), (0xe801d, 6), (0x1e0001e, 6), (0xb5816, 6), (0xd681a, 6), (0xe701c, 6), (0x739c00, 6), (0x1398013, 6), (0x1505415, 6), (0x1906419, 6), (0x19c8019, 6), (0x1ad001a, 6), (0x1c0701c, 6), (0xb5ac0b, 6), (0xd6b40d, 6), (0xe7380e, 6), (0x1bdec00, 6), (0x1def400, 6), (0x1ef7800, 6), (0x6419, 5), (0x681a, 5), (0xc8019, 5), (0xe001c, 5), (0x1a0001a, 5), (0x1c0001c, 5), (0xb5ac00, 5), (0xd6b400, 5), (0xe73800, 5), (0xffc00, 5), (0x1f07c00, 5), (0x1ff8000, 5), (0x7bc0f, 5), (0xf03c0f, 5), (0xf7800f, 5), (0x6018, 4), (0xc0018, 4), (0x1800018, 4), (0x5415, 4), (0x5816, 4), (0x31806, 4), (0x39c00, 4), (0x94812, 4), (0x98013, 4), (0xa5014, 4), (0xb0016, 4), (0xb5800, 4), (0x318003, 4), (0x318c00, 4), (0x501405, 4), (0x529400, 4), (0x631800, 4), (0x701c00, 4), (0x738000, 4), (0x1104411, 4), (0x1188011, 4), (0x1290012, 4), (0x1300013, 4), (0x1398000, 4), (0x1405014, 4), (0x1500015, 4), (0x1505400, 4), (0x5014, 3), (0x31800, 3), (0x90012, 3), (0x318000, 3), (0x501400, 3), (0x1100011, 3), (0xdec00, 3), (0xef400, 3), (0x94a409, 3), (0xa5280a, 3), (0xc6300c, 3), (0x1b06c00, 3), (0x1de8000, 3), (0x1e07800, 3), (0x1ef0000, 3), (0x5ac0b, 3), (0x6b40d, 3), (0xb02c0b, 3), (0xd6800d, 3), (0xe0380e, 3), (0xe7000e, 3), (0x19ce400, 3), (0x1ad6800, 3), (0x1ce7000, 3), (0x1c07, 2), (0x2c0b, 2), (0x4c13, 2), (0x18c03, 2), (0x29405, 2), (0x38007, 2), (0x5280a, 2), (0x5ac00, 2), (0x6300c, 2), (0x6800d, 2), (0x6b400, 2), (0x8c411, 2), (0x9cc00, 2), (0xa8015, 2), (0xad400, 2), (0xd6800, 2), (0xe7000, 2), (0x300c03, 2), (0x528005, 2), (0x601806, 2), (0x630006, 2), (0x700007, 2), (0x902409, 2), (0x948009, 2), (0x94a400, 2), (0xa5000a, 2), (0xa52800, 2), (0xb02c00, 2), (0xc0300c, 2), (0xc63000, 2), (0xd68000, 2), (0xe0000e, 2), (0xe03800, 2), (0xe70000, 2), (0x118c400, 2), (0x1204812, 2), (0x1294800, 2), (0x1304c00, 2), (0x14a0014, 2), (0x14a5000, 2), (0x15a8000, 2), (0x1600016, 2), (0x1605800, 2), (0x16b0000, 2), (0x1906400, 2), (0x19c8000, 2), (0x1ad0000, 2), (0x1c07000, 2)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x41041041001040041001041001040041001000000000001041001001000040000000000041040000000001041040000041001040040040001000000041041001001000000040000000000000041041041000000000041040000000000000040000000000000001000000040000000000000 0x0, inputWord 0x7c00 0x1fffff0000000 0x60c183060c183060c18306 0x1040040041001000000040041000000040040041001000000040000040000040000000000001001000001001000000000040041000001001041040040000000040040040000000041001000040000000041041000000000000001040001000000041001001000000000000040000001000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40001001040000040040001040001040000001040040040000000000000000000001041000000040040000040040000000041000001041040040001001000040000000000000041040040040001000000041000041000000000040001040000000040040040040000000001000000000040 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041041041000000000001040000000000041000001041000000000000000000000001041041041041001040001000040000000041041000000000000000000001041001040000000041000000001000000001 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x41000041040041001040041040041001040000001040001040000000001001000000000041001040000001040001040000000001041000040001000000040000001041001001040041040000000001000041040040040001000041000000001041040001040000000000000001040000000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x40041000001041000001000001041000001041000001001001040041041000001000000040040001001000001001001040041000001041040000041000001040000001000000001041040000000000040040041001001000040040041040001000001000001000040000001000001000000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x1041000000000041041000000000041041041000000040040001040000041000041040001040000040040000040041001040041000000001041041000000001040000041000000041040000000000001001001041000040001001041001000040000040000040001000000040000040000 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041041041041041041041040000000001041041041040041000001041041040000001041000001040040000000000000041041041040000000041000000001041000001041000000000000001041000000000040000000000000001000001000000000000000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_0 : (u646.roots.take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_1 : ((u646.roots.drop 1).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_2 : ((u646.roots.drop 2).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_3 : ((u646.roots.drop 3).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_4 : (u646.roots.drop 4).all (Restricted.closeWith u646 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z646 : Restricted.SubRefute stock765 0x1fffc1f 10 := Restricted.jobWith stock765 u646 [] (by decide +kernel) (ball_cons z494 (ball_cons z495 (ball_cons z496 (ball_cons z497 (ball_cons z498 (ball_cons z499 (ball_cons z500 (ball_cons z501 (ball_cons z502 (ball_cons z503 (ball_cons z504 (ball_cons z505 (ball_cons z506 (ball_cons z507 (ball_cons z508 (ball_cons z509 (ball_cons z510 (ball_cons z511 (ball_cons z512 (ball_cons z513 (ball_cons z514 (ball_cons z515 (ball_cons z516 (ball_cons z517 (ball_cons z518 (ball_cons z519 (ball_cons z520 (ball_cons z521 (ball_cons z522 (ball_cons z523 (ball_cons z524 (ball_cons z525 (ball_cons z526 (ball_cons z527 (ball_cons z528 (ball_cons z529 (ball_cons z530 (ball_cons z531 (ball_cons z532 (ball_cons z533 (ball_cons z534 (ball_cons z535 (ball_cons z536 (ball_cons z537 (ball_cons z538 (ball_cons z539 (ball_cons z540 (ball_cons z541 (ball_cons z542 (ball_cons z543 (ball_cons z544 (ball_cons z545 (ball_cons z546 (ball_cons z547 (ball_cons z548 (ball_cons z549 (ball_cons z550 (ball_cons z551 (ball_cons z552 (ball_cons z553 (ball_cons z554 (ball_cons z555 (ball_cons z556 (ball_cons z557 (ball_cons z558 (ball_cons z559 (ball_cons z560 (ball_cons z561 (ball_cons z562 (ball_cons z563 (ball_cons z564 (ball_cons z565 (ball_cons z566 (ball_cons z567 (ball_cons z568 (ball_cons z569 (ball_cons z570 (ball_cons z571 (ball_cons z572 (ball_cons z573 (ball_cons z574 (ball_cons z575 (ball_cons z576 (ball_cons z577 (ball_cons z578 (ball_cons z579 (ball_cons z580 (ball_cons z581 (ball_cons z582 (ball_cons z583 (ball_cons z584 (ball_cons z585 (ball_cons z586 (ball_cons z587 (ball_cons z588 (ball_cons z589 (ball_cons z590 (ball_cons z591 (ball_cons z592 (ball_cons z593 (ball_cons z594 (ball_cons z595 (ball_cons z596 (ball_cons z597 (ball_cons z598 (ball_cons z599 (ball_cons z600 (ball_cons z601 (ball_cons z602 (ball_cons z603 (ball_cons z604 (ball_cons z605 (ball_cons z606 (ball_cons z607 (ball_cons z608 (ball_cons z609 (ball_cons z610 (ball_cons z611 (ball_cons z612 (ball_cons z613 (ball_cons z614 (ball_cons z615 (ball_cons z616 (ball_cons z617 (ball_cons z618 (ball_cons z619 (ball_cons z620 (ball_cons z621 (ball_cons z622 (ball_cons z623 (ball_cons z624 (ball_cons z625 (ball_cons z626 (ball_cons z627 (ball_cons z628 (ball_cons z629 (ball_cons z630 (ball_cons z631 (ball_cons z632 (ball_cons z633 (ball_cons z634 (ball_cons z635 (ball_cons z636 (ball_cons z637 (ball_cons z638 (ball_cons z639 (ball_cons z640 (ball_cons z641 (ball_cons z642 (ball_cons z643 (ball_cons z644 (ball_cons z645 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (all_first u646.roots (Restricted.closeWith u646 []) 1 x646_0 (all_next u646.roots (Restricted.closeWith u646 []) 1 1 x646_1 (all_next u646.roots (Restricted.closeWith u646 []) 2 1 x646_2 (all_next u646.roots (Restricted.closeWith u646 []) 3 1 x646_3 x646_4))))

def u647 : Job := ⟨0xf781e, 0xa480e, 0x7ffffffff, 0x0, 0x0, 8, [], [inputWord 0x1e 0x7fff 0x42108421 0x0 0x0, inputWord 0x7800 0x1ff8000 0x18c6318c6 0x0 0x0, inputWord 0xf0000 0x7fe000000 0x6318c6318 0x0 0x0, inputWord 0x10802 0xf801f 0x210842108 0x0 0x0, inputWord 0x21004 0x3e0003e0 0x84210842 0x0 0x0, inputWord 0x42008 0x7c00 0x5294a5294 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z647 : Restricted.SubRefute stock509 0xf781e 8 := Restricted.jobWith stock509 u647 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

def u648 : Job := ⟨0xffc1f, 0xacc0f, 0x3ffffffffffff, 0x20, 0x20, 9, [(0xf781e, 9)], [inputWord 0x1f 0xfffff 0x210842108421 0x0 0x0, inputWord 0x7c00 0x7fff00000 0xc6318c6318c6 0x0 0x0, inputWord 0xf8000 0x3fff800000000 0x318c6318c6318 0x0 0x0, inputWord 0x8401 0xf801f0001f 0x0 0x1 0x0, inputWord 0x10802 0x3e0003e0 0x1084210842108 0x0 0x0, inputWord 0x21004 0x1f0000007c00 0x421084210842 0x0 0x0, inputWord 0x42008 0xf8000 0x294a5294a5294 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z648 : Restricted.SubRefute stock509 0xffc1f 9 := Restricted.jobWith stock509 u648 [] (by decide +kernel) (ball_cons z647 ball_nil) ball_nil (by decide +kernel)

theorem z649 : Restricted.SubRefute stock509 0x1f07c1f 9 := transportWord z648 0x83f13bcad1ac28f5a820 8 (by decide +kernel)

theorem z650 : Restricted.SubRefute stock509 0x1ff801f 9 := transportWord z648 0x8be1174db2545905bf0ebb6ccaae8a10020 14 (by decide +kernel)

theorem z651 : Restricted.SubRefute stock509 0x17bdc17 9 := transportWord z74 0xac68c7af02985c0 6 (by decide +kernel)

theorem z652 : Restricted.SubRefute stock509 0x1bd801b 8 := transportWord z647 0x94e3274db2c4590bbaada31eb10020 12 (by decide +kernel)

def u653 : Job := ⟨0x1bdec1b, 0x128cc0b, 0xfffffffffffffff, 0x20, 0x20, 9, [(0x1bd801b, 9)], [inputWord 0x1b 0x3ffff 0x41041041041041 0x0 0x0, inputWord 0x6c00 0xffffc0000 0x82082082082082 0x1 0x0, inputWord 0xd8000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0x1b00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f000fc003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f00003f000fc0 0x104104104104104 0x0 0x0, inputWord 0x842008 0x3f000 0xaaaaaaaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z653 : Restricted.SubRefute stock509 0x1bdec1b 9 := Restricted.jobWith stock509 u653 [] (by decide +kernel) (ball_cons z652 ball_nil) ball_nil (by decide +kernel)

theorem z654 : Restricted.SubRefute stock509 0x1def41d 9 := transportWord z653 0xb562b9ba4d82d8b7a841 8 (by decide +kernel)

theorem z655 : Restricted.SubRefute stock509 0x1ef781e 9 := transportWord z653 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14 (by decide +kernel)

theorem z656 : Restricted.SubRefute stock509 0x1d0741d 8 := transportWord z647 0xc4ef2b46905a820 6 (by decide +kernel)

def u657 : Job := ⟨0xdec1b, 0x8cc0b, 0xffffffff, 0x0, 0x0, 7, [], [inputWord 0x1b 0xfff 0x11111111 0x0 0x0, inputWord 0x6c00 0xfff000 0x22222222 0x0 0x0, inputWord 0xd8000 0xff000000 0xcccccccc 0x0 0x0, inputWord 0x8401 0xf00f00f 0x0 0x0 0x0, inputWord 0x10802 0xf00f0 0x44444444 0x0 0x0, inputWord 0x42008 0xf00 0xaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z657 : Restricted.SubRefute stock509 0xdec1b 7 := Restricted.jobWith stock509 u657 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z658 : Restricted.SubRefute stock509 0xef41d 7 := transportWord z657 0x22b9ba4d82d8b7a841 7 (by decide +kernel)

theorem z659 : Restricted.SubRefute stock509 0x1b06c1b 7 := transportWord z657 0x20fc4ef2ac28f5a820 7 (by decide +kernel)

theorem z660 : Restricted.SubRefute stock509 0x1de801d 7 := transportWord z657 0x2537ca0f74db2c416fbbacda2e2a10020 13 (by decide +kernel)

theorem z661 : Restricted.SubRefute stock509 0x1e0781e 7 := transportWord z657 0x52f0ebb6caaae6e9360a7ad8a00440 12 (by decide +kernel)

theorem z662 : Restricted.SubRefute stock509 0x1ef001e 7 := transportWord z657 0x1ae535eac3eeeb36ab8a840 9 (by decide +kernel)

def u663 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x0, 0x0, 7, [], [inputWord 0xf 0xffffff 0x0 0x0 0x0, inputWord 0x3c00 0xfff000000 0xc30c30c30c30c3 0x0 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x0 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x0 0x0, inputWord 0x108401 0x3f03f00003f 0x410410410410410 0x0 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x0 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x0 0x0, inputWord 0x842008 0xfc0000 0xaaaaaaaaaaaaaaa 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z663 : Restricted.SubRefute stock509 0xf7bc0f 7 := Restricted.jobWith stock509 u663 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z664 : Restricted.SubRefute stock509 0xd681a 6 := transportWord z90 0x20d98dc1 3 (by decide +kernel)

theorem z665 : Restricted.SubRefute stock509 0xe701c 6 := transportWord z90 0x1708c06192dab62e6370441 9 (by decide +kernel)

theorem z666 : Restricted.SubRefute stock509 0x1906419 6 := transportWord z90 0xc0ef2a360d5aa63005c0 8 (by decide +kernel)

theorem z667 : Restricted.SubRefute stock509 0x19c8019 6 := transportWord z90 0x90c2384b10b868d7ae63005c0 10 (by decide +kernel)

theorem z668 : Restricted.SubRefute stock509 0x1ad001a 6 := transportWord z90 0x6c301bb6ab98dc1 6 (by decide +kernel)

theorem z669 : Restricted.SubRefute stock509 0x1c0701c 6 := transportWord z90 0x170c06ebb406192dab62e6370441 11 (by decide +kernel)

def u670 : Job := ⟨0x7c1f, 0x4c0f, 0x1fffff, 0x0, 0x0, 6, [], [inputWord 0x1f 0xfff 0x49249 0x0 0x0, inputWord 0x7c00 0x1ff000 0x1b6db6 0x0 0x0, inputWord 0x401 0x7007 0x0 0x0 0x0, inputWord 0x802 0x38038 0x0 0x0 0x0, inputWord 0x1004 0x1c0 0x92492 0x0 0x0, inputWord 0x2008 0xe00 0x124924 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z670 : Restricted.SubRefute stock509 0x7c1f 6 := Restricted.jobWith stock509 u670 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z671 : Restricted.SubRefute stock509 0xf801f 6 := transportWord z670 0x18b9ba4d8b20b7a841 7 (by decide +kernel)

theorem z672 : Restricted.SubRefute stock509 0x1f0001f 6 := transportWord z670 0x14b62b0ebb6ccaae8a00440 9 (by decide +kernel)

theorem z673 : Restricted.SubRefute stock509 0xbdc17 6 := transportWord z5 0x6444cac68c7af02985c0 8 (by decide +kernel)

theorem z674 : Restricted.SubRefute stock509 0xf7bc00 6 := transportWord z99 0x0 0 (by decide +kernel)

theorem z675 : Restricted.SubRefute stock509 0x139cc13 6 := transportWord z4 0x88982c46ac7ae82985c0 8 (by decide +kernel)

theorem z676 : Restricted.SubRefute stock509 0x15ad415 6 := transportWord z4 0x608027c70c53c20832ca5aa62a05c0 12 (by decide +kernel)

theorem z677 : Restricted.SubRefute stock509 0x16b5816 6 := transportWord z4 0x78140c3e0cb2a62706a0 8 (by decide +kernel)

theorem z678 : Restricted.SubRefute stock509 0x1705c17 6 := transportWord z5 0xa8575b059012c01a314b7ab0270660 12 (by decide +kernel)

theorem z679 : Restricted.SubRefute stock509 0x17b8017 6 := transportWord z5 0x52e90b2a2b129c2c0660 8 (by decide +kernel)

theorem z680 : Restricted.SubRefute stock509 0x5c17 5 := transportWord z10 0x5b04b0ae8c7af02985c0 8 (by decide +kernel)

theorem z681 : Restricted.SubRefute stock509 0x6c1b 5 := transportWord z10 0x5b46b0ae8d7af03985c0 8 (by decide +kernel)

def u682 : Job := ⟨0x741d, 0x440d, 0x7fff, 0x0, 0x0, 5, [], [inputWord 0x1d 0x1ff 0x1249 0x0 0x0, inputWord 0x7400 0x7e00 0x6db6 0x0 0x0, inputWord 0x401 0xe07 0x0 0x0 0x0, inputWord 0x1004 0x38 0x2492 0x0 0x0, inputWord 0x2008 0x1c0 0x4924 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z682 : Restricted.SubRefute stock509 0x741d 5 := Restricted.jobWith stock509 u682 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z683 : Restricted.SubRefute stock509 0x781e 5 := transportWord z682 0x5a820 2 (by decide +kernel)

theorem z684 : Restricted.SubRefute stock509 0xb8017 5 := transportWord z10 0x7c69053c400aa62c05c0 8 (by decide +kernel)

theorem z685 : Restricted.SubRefute stock509 0xd801b 5 := transportWord z682 0x26e9360c7a841 5 (by decide +kernel)

theorem z686 : Restricted.SubRefute stock509 0xe801d 5 := transportWord z10 0x8c811a49f153c6012b03989c0 10 (by decide +kernel)

theorem z687 : Restricted.SubRefute stock509 0xf001e 5 := transportWord z682 0x18a9ba4d8b20a10020 7 (by decide +kernel)

theorem z688 : Restricted.SubRefute stock509 0x1700017 5 := transportWord z10 0x53ecaabc4a0aa6270700 8 (by decide +kernel)

theorem z689 : Restricted.SubRefute stock509 0x1b0001b 5 := transportWord z682 0x18ac3aedab28a00440 7 (by decide +kernel)

theorem z690 : Restricted.SubRefute stock509 0x1d0001d 5 := transportWord z682 0x62b0ebb6cca2840 6 (by decide +kernel)

theorem z691 : Restricted.SubRefute stock509 0x1e0001e 5 := transportWord z10 0x53ef4b2aaf1804ac0e6270020 10 (by decide +kernel)

theorem z692 : Restricted.SubRefute stock509 0x9cc13 5 := transportWord z13 0x1eb985c0 3 (by decide +kernel)

theorem z693 : Restricted.SubRefute stock509 0xad415 5 := transportWord z13 0x22f53c208298a5aa61105c0 9 (by decide +kernel)

theorem z694 : Restricted.SubRefute stock509 0xb5816 5 := transportWord z15 0x20c989c1 3 (by decide +kernel)

theorem z695 : Restricted.SubRefute stock509 0x739c00 5 := transportWord z16 0x0 0 (by decide +kernel)

theorem z696 : Restricted.SubRefute stock509 0x1304c13 5 := transportWord z13 0x20bc06b0a2c0152dea70660 9 (by decide +kernel)

theorem z697 : Restricted.SubRefute stock509 0x1398013 5 := transportWord z15 0x88b11a8a8c7ac02985c0 8 (by decide +kernel)

theorem z698 : Restricted.SubRefute stock509 0x1505415 5 := transportWord z15 0xc0ad1a320c5aa62005c0 8 (by decide +kernel)

theorem z699 : Restricted.SubRefute stock509 0x15a8015 5 := transportWord z13 0x16182f10b068b8a9c110660 9 (by decide +kernel)

theorem z700 : Restricted.SubRefute stock509 0x1605816 5 := transportWord z13 0x14fc02caabe0a62a6070440 9 (by decide +kernel)

theorem z701 : Restricted.SubRefute stock509 0x16b0016 5 := transportWord z13 0x501ea5ab0fb02ab8a9c098440 10 (by decide +kernel)

theorem z702 : Restricted.SubRefute stock509 0xb5ac0b 5 := transportWord z393 0x8d2146c9f16416fbb54cb2eaa10020 12 (by decide +kernel)

theorem z703 : Restricted.SubRefute stock509 0xd6b40d 5 := transportWord z393 0x214bcad17c2af5a820 7 (by decide +kernel)

theorem z704 : Restricted.SubRefute stock509 0xe7380e 5 := transportWord z393 0x0 0 (by decide +kernel)

theorem z705 : Restricted.SubRefute stock509 0x5415 4 := transportWord z25 0x14c8304a5aa62005c0 7 (by decide +kernel)

theorem z706 : Restricted.SubRefute stock509 0x5816 4 := transportWord z25 0x1320c989c1 4 (by decide +kernel)

theorem z707 : Restricted.SubRefute stock509 0x6419 4 := transportWord z25 0x14d8346a5aa63005c0 7 (by decide +kernel)

theorem z708 : Restricted.SubRefute stock509 0x681a 4 := transportWord z25 0x1b60d98dc1 4 (by decide +kernel)

theorem z709 : Restricted.SubRefute stock509 0x701c 4 := transportWord z112 0x13062931ac98dc2 6 (by decide +kernel)

theorem z710 : Restricted.SubRefute stock509 0x94812 4 := transportWord z23 0x1829b1428296270020 7 (by decide +kernel)

theorem z711 : Restricted.SubRefute stock509 0x98013 4 := transportWord z25 0x7ac0b985c0 4 (by decide +kernel)

theorem z712 : Restricted.SubRefute stock509 0xa5014 4 := transportWord z23 0x5026a70a20 4 (by decide +kernel)

theorem z713 : Restricted.SubRefute stock509 0xb0016 4 := transportWord z25 0x8ac4b70a61 4 (by decide +kernel)

theorem z714 : Restricted.SubRefute stock509 0xc8019 4 := transportWord z25 0x250585e11ae63005c0 7 (by decide +kernel)

theorem z715 : Restricted.SubRefute stock509 0xd001a 4 := transportWord z112 0x8342d98dc1 4 (by decide +kernel)

theorem z716 : Restricted.SubRefute stock509 0xe001c 4 := transportWord z25 0x161942211ae6370441 7 (by decide +kernel)

theorem z717 : Restricted.SubRefute stock509 0x1104411 4 := transportWord z23 0x60b0ca09c0 4 (by decide +kernel)

theorem z718 : Restricted.SubRefute stock509 0x1188011 4 := transportWord z23 0x250b00a326a789c0 7 (by decide +kernel)

theorem z719 : Restricted.SubRefute stock509 0x1290012 4 := transportWord z23 0x12982c02ac9aa0270020 8 (by decide +kernel)

theorem z720 : Restricted.SubRefute stock509 0x1300013 4 := transportWord z25 0x58601c2eb0a040b70660 8 (by decide +kernel)

theorem z721 : Restricted.SubRefute stock509 0x1405014 4 := transportWord z23 0x5030a70ac0 4 (by decide +kernel)

theorem z722 : Restricted.SubRefute stock509 0x1500015 4 := transportWord z25 0x82f01b428b12dc200660 8 (by decide +kernel)

theorem z723 : Restricted.SubRefute stock509 0x1900019 4 := transportWord z112 0xc0ef2a340d98dc0 6 (by decide +kernel)

theorem z724 : Restricted.SubRefute stock509 0x1a0001a 4 := transportWord z25 0x161c2ef0a846b98dc1 7 (by decide +kernel)

theorem z725 : Restricted.SubRefute stock509 0x1c0001c 4 := transportWord z25 0x5870bbc2c11ae6370441 8 (by decide +kernel)

theorem z726 : Restricted.SubRefute stock509 0xf7800 4 := transportWord z410 0x9bdca 2 (by decide +kernel)

theorem z727 : Restricted.SubRefute stock509 0x1bd8000 4 := transportWord z410 0x8be0f6cb116416fbb6aca2e6a 10 (by decide +kernel)

theorem z728 : Restricted.SubRefute stock509 0x1d07400 4 := transportWord z410 0x24f8be0fc4af1b428f7296a 9 (by decide +kernel)

theorem z729 : Restricted.SubRefute stock509 0xb5ac00 4 := transportWord z121 0x0 0 (by decide +kernel)

theorem z730 : Restricted.SubRefute stock509 0xd6b400 4 := transportWord z121 0xb562b9360b62dea 6 (by decide +kernel)

theorem z731 : Restricted.SubRefute stock509 0xe73800 4 := transportWord z121 0x52ecabb6aba2a2b9360a7ad8a 10 (by decide +kernel)

theorem z732 : Restricted.SubRefute stock509 0x7bc0f 4 := transportWord z242 0x5b14cbb6aaa32cb9360c7ae2a00440 12 (by decide +kernel)

theorem z733 : Restricted.SubRefute stock509 0xf03c0f 4 := transportWord z242 0x2d55b24d8322b7a841 7 (by decide +kernel)

theorem z734 : Restricted.SubRefute stock509 0xf7800f 4 := transportWord z242 0x0 0 (by decide +kernel)

theorem z735 : Restricted.SubRefute stock509 0x5014 3 := transportWord z35 0x1c2 1 (by decide +kernel)

theorem z736 : Restricted.SubRefute stock509 0x6018 3 := transportWord z35 0x1ac70862 3 (by decide +kernel)

theorem z737 : Restricted.SubRefute stock509 0x90012 3 := transportWord z35 0x98a0c089c1 4 (by decide +kernel)

theorem z738 : Restricted.SubRefute stock509 0xc0018 3 := transportWord z35 0x98a4c70862 4 (by decide +kernel)

theorem z739 : Restricted.SubRefute stock509 0x1100011 3 := transportWord z35 0xc0a8c009c0 4 (by decide +kernel)

theorem z740 : Restricted.SubRefute stock509 0x1800018 3 := transportWord z35 0xc0aec70862 4 (by decide +kernel)

theorem z741 : Restricted.SubRefute stock509 0x31806 3 := transportWord z39 0x20c78941 3 (by decide +kernel)

theorem z742 : Restricted.SubRefute stock509 0x39c00 3 := transportWord z39 0x0 0 (by decide +kernel)

theorem z743 : Restricted.SubRefute stock509 0xb5800 3 := transportWord z38 0x20c989c1 3 (by decide +kernel)

theorem z744 : Restricted.SubRefute stock509 0x318003 3 := transportWord z39 0x2b1a302b78540 5 (by decide +kernel)

theorem z745 : Restricted.SubRefute stock509 0x318c00 3 := transportWord z39 0x2b1a31eb 3 (by decide +kernel)

theorem z746 : Restricted.SubRefute stock509 0x501405 3 := transportWord z39 0xb468c8316078940 6 (by decide +kernel)

theorem z747 : Restricted.SubRefute stock509 0x529400 3 := transportWord z39 0x1917c6cc53e0ca296a 7 (by decide +kernel)

theorem z748 : Restricted.SubRefute stock509 0x631800 3 := transportWord z39 0x2cf832aa 3 (by decide +kernel)

theorem z749 : Restricted.SubRefute stock509 0x701c00 3 := transportWord z39 0x20fb46b0a3d6a 5 (by decide +kernel)

theorem z750 : Restricted.SubRefute stock509 0x738000 3 := transportWord z39 0x8be11545905beccaae8a 8 (by decide +kernel)

theorem z751 : Restricted.SubRefute stock509 0x1398000 3 := transportWord z38 0x22260822c4561ab28b989e1 9 (by decide +kernel)

theorem z752 : Restricted.SubRefute stock509 0x1505400 3 := transportWord z38 0x88982c46cc08a0ca056170941 10 (by decide +kernel)

theorem z753 : Restricted.SubRefute stock509 0x31800 2 := transportWord z50 0x0 0 (by decide +kernel)

theorem z754 : Restricted.SubRefute stock509 0x318000 2 := transportWord z50 0xac590a31eb 4 (by decide +kernel)

theorem z755 : Restricted.SubRefute stock509 0x501400 2 := transportWord z50 0x2d1a416a 3 (by decide +kernel)

theorem z756 : Restricted.SubRefute stock509 0xd6800 2 := transportWord z141 0x20d98dc1 3 (by decide +kernel)

theorem z757 : Restricted.SubRefute stock509 0xe7000 2 := transportWord z141 0x2019c2416862b70d81 7 (by decide +kernel)

theorem z758 : Restricted.SubRefute stock509 0x1906400 2 := transportWord z141 0x90da3c4aed08e0da056170d41 10 (by decide +kernel)

theorem z759 : Restricted.SubRefute stock509 0x19c8000 2 := transportWord z141 0x90da308e12c4161bb68b98de1 10 (by decide +kernel)

theorem z760 : Restricted.SubRefute stock509 0x1ad0000 2 := transportWord z141 0x80561185b0c36eba8e61 8 (by decide +kernel)

theorem z761 : Restricted.SubRefute stock509 0x1c07000 2 := transportWord z141 0x301bc241686cb70d81 7 (by decide +kernel)

theorem z762 : Restricted.SubRefute stock509 0x94a409 2 := transportWord z465 0x852f27c2af5a820 6 (by decide +kernel)

theorem z763 : Restricted.SubRefute stock509 0xa5280a 2 := transportWord z465 0x0 0 (by decide +kernel)

theorem z764 : Restricted.SubRefute stock509 0xc6300c 2 := transportWord z465 0xb562b9360b62c41 6 (by decide +kernel)

theorem z765 : Restricted.SubRefute stock509 0x5ac0b 2 := transportWord z285 0x6c170bb690b2e4d7ae2a00440 10 (by decide +kernel)

theorem z766 : Restricted.SubRefute stock509 0x6b40d 2 := transportWord z285 0x5322fbb68cb2840 6 (by decide +kernel)

theorem z767 : Restricted.SubRefute stock509 0xb02c0b 2 := transportWord z285 0x2d59362b7a841 5 (by decide +kernel)

theorem z768 : Restricted.SubRefute stock509 0xd6800d 2 := transportWord z285 0x0 0 (by decide +kernel)

theorem z769 : Restricted.SubRefute stock509 0xe0380e 2 := transportWord z285 0x2b16c9915beeda32cb10020 9 (by decide +kernel)

theorem z770 : Restricted.SubRefute stock509 0xe7000e 2 := transportWord z285 0xabef2b468f83c20 6 (by decide +kernel)

theorem z771 : Restricted.SubRefute stock509 0x94800 1 := transportWord z53 0x18200a6c5020a70960 7 (by decide +kernel)

theorem z772 : Restricted.SubRefute stock509 0xa5000 1 := transportWord z53 0x1401026a889c0 5 (by decide +kernel)

theorem z773 : Restricted.SubRefute stock509 0x1104400 1 := transportWord z53 0x60b0ca09c0 4 (by decide +kernel)

theorem z774 : Restricted.SubRefute stock509 0x1188000 1 := transportWord z53 0x18200940c328a989e0 7 (by decide +kernel)

theorem z775 : Restricted.SubRefute stock509 0x1290000 1 := transportWord z53 0x180c32aa98a00 5 (by decide +kernel)

theorem z776 : Restricted.SubRefute stock509 0x1405000 1 := transportWord z53 0x1401030ab09c0 5 (by decide +kernel)

theorem z777 : Restricted.SubRefute stock509 0x1c07 1 := transportWord z61 0x13001832627816270540 8 (by decide +kernel)

theorem z778 : Restricted.SubRefute stock509 0x2c0b 1 := transportWord z61 0x1b401836637816370540 8 (by decide +kernel)

theorem z779 : Restricted.SubRefute stock509 0x4c13 1 := transportWord z60 0xadeb985c0 4 (by decide +kernel)

theorem z780 : Restricted.SubRefute stock509 0x18c03 1 := transportWord z61 0x1619adc078540 5 (by decide +kernel)

theorem z781 : Restricted.SubRefute stock509 0x29405 1 := transportWord z61 0x9c44e8316078940 6 (by decide +kernel)

theorem z782 : Restricted.SubRefute stock509 0x38007 1 := transportWord z61 0x9c5c258540 4 (by decide +kernel)

theorem z783 : Restricted.SubRefute stock509 0x5280a 1 := transportWord z167 0x20d78d41 3 (by decide +kernel)

theorem z784 : Restricted.SubRefute stock509 0x5ac00 1 := transportWord z167 0x0 0 (by decide +kernel)

theorem z785 : Restricted.SubRefute stock509 0x6300c 1 := transportWord z167 0x5c23062e4c6b06b78d42 8 (by decide +kernel)

theorem z786 : Restricted.SubRefute stock509 0x6800d 1 := transportWord z61 0x2129c23010d6370940 7 (by decide +kernel)

theorem z787 : Restricted.SubRefute stock509 0x6b400 1 := transportWord z167 0x22b9360b62dea 5 (by decide +kernel)

theorem z788 : Restricted.SubRefute stock509 0x8c411 1 := transportWord z59 0x5866b785c0 4 (by decide +kernel)

theorem z789 : Restricted.SubRefute stock509 0xa8015 1 := transportWord z60 0x7814f8804a989c0 6 (by decide +kernel)

theorem z790 : Restricted.SubRefute stock509 0x300c03 1 := transportWord z61 0xaae900ac0b72e61505e0 8 (by decide +kernel)

theorem z791 : Restricted.SubRefute stock509 0x528005 1 := transportWord z61 0xb2e909ae2e12c02509e0 8 (by decide +kernel)

theorem z792 : Restricted.SubRefute stock509 0x601806 1 := transportWord z61 0x2d3ab98e13a0c78941 7 (by decide +kernel)

theorem z793 : Restricted.SubRefute stock509 0x630006 1 := transportWord z61 0x26eb4d6eaae2e12c22509e1 9 (by decide +kernel)

theorem z794 : Restricted.SubRefute stock509 0x700007 1 := transportWord z61 0x83ed3ac28f005c250560 8 (by decide +kernel)

theorem z795 : Restricted.SubRefute stock509 0x902409 1 := transportWord z167 0xbca8d8356078d40 6 (by decide +kernel)

theorem z796 : Restricted.SubRefute stock509 0x948009 1 := transportWord z167 0x84af0a346b78d40 6 (by decide +kernel)

def u797 : Job := ⟨0x94a400, 0x8400, 0xff, 0x0, 0x0, 1, [], [inputWord 0x2400 0xf 0x11 0x0 0x0, inputWord 0x48000 0xf0 0x22 0x0 0x0, inputWord 0x900000 0x0 0xcc 0x0 0x0, inputWord 0x108400 0xff 0x44 0x0 0x0, inputWord 0x842000 0x0 0xbb 0x0 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z797 : Restricted.SubRefute stock509 0x94a400 1 := Restricted.jobWith stock509 u797 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)

theorem z798 : Restricted.SubRefute stock509 0xa5000a 1 := transportWord z167 0x1706c2ebab46b78d41 7 (by decide +kernel)

theorem z799 : Restricted.SubRefute stock509 0xa52800 1 := transportWord z797 0x2afbca8f83d6a 5 (by decide +kernel)

theorem z800 : Restricted.SubRefute stock509 0xb02c00 1 := transportWord z167 0x20fbcab0a3d6a 5 (by decide +kernel)

theorem z801 : Restricted.SubRefute stock509 0xc0300c 1 := transportWord z167 0x170baed062e4c6b06b78d42 9 (by decide +kernel)

theorem z802 : Restricted.SubRefute stock509 0xc63000 1 := transportWord z797 0x2cf6c94f8beeda298a 7 (by decide +kernel)

theorem z803 : Restricted.SubRefute stock509 0xd68000 1 := transportWord z167 0x7ca0f6caf05becda2e2a 8 (by decide +kernel)

theorem z804 : Restricted.SubRefute stock509 0xe0000e 1 := transportWord z61 0x9c2f3b42af10d6370941 8 (by decide +kernel)

theorem z805 : Restricted.SubRefute stock509 0xe03800 1 := transportWord z167 0x52eedb2aab9360a7ad8a 8 (by decide +kernel)

theorem z806 : Restricted.SubRefute stock509 0xe70000 1 := transportWord z167 0x535eabbecdaae2a 6 (by decide +kernel)

def u807 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69659659659659659659659659659659659659659659659249249249249249249249249249249249249238e38e38e38e38e38e38e38e28a28a28a2861860820820820, 10, [(0xffc1f, 10), (0x1f07c1f, 10), (0x1ff801f, 10), (0x17bdc17, 10), (0x1bdec1b, 10), (0x1def41d, 10), (0x1ef781e, 10), (0xf781e, 9), (0x1bd801b, 9), (0x1d0741d, 9), (0xdec1b, 8), (0xef41d, 8), (0x1b06c1b, 8), (0x1de801d, 8), (0x1e0781e, 8), (0x1ef001e, 8), (0xf7bc0f, 8), (0xd681a, 7), (0xe701c, 7), (0x1906419, 7), (0x19c8019, 7), (0x1ad001a, 7), (0x1c0701c, 7), (0x7c1f, 7), (0xf801f, 7), (0x1f0001f, 7), (0xbdc17, 7), (0xf7bc00, 7), (0x139cc13, 7), (0x15ad415, 7), (0x16b5816, 7), (0x1705c17, 7), (0x17b8017, 7), (0x5c17, 6), (0x6c1b, 6), (0x741d, 6), (0x781e, 6), (0xb8017, 6), (0xd801b, 6), (0xe801d, 6), (0xf001e, 6), (0x1700017, 6), (0x1b0001b, 6), (0x1d0001d, 6), (0x1e0001e, 6), (0x9cc13, 6), (0xad415, 6), (0xb5816, 6), (0x739c00, 6), (0x1304c13, 6), (0x1398013, 6), (0x1505415, 6), (0x15a8015, 6), (0x1605816, 6), (0x16b0016, 6), (0xb5ac0b, 6), (0xd6b40d, 6), (0xe7380e, 6), (0x5415, 5), (0x5816, 5), (0x6419, 5), (0x681a, 5), (0x701c, 5), (0x94812, 5), (0x98013, 5), (0xa5014, 5), (0xb0016, 5), (0xc8019, 5), (0xd001a, 5), (0xe001c, 5), (0x1104411, 5), (0x1188011, 5), (0x1290012, 5), (0x1300013, 5), (0x1405014, 5), (0x1500015, 5), (0x1900019, 5), (0x1a0001a, 5), (0x1c0001c, 5), (0xf7800, 5), (0x1bd8000, 5), (0x1d07400, 5), (0xb5ac00, 5), (0xd6b400, 5), (0xe73800, 5), (0x7bc0f, 5), (0xf03c0f, 5), (0xf7800f, 5), (0x5014, 4), (0x6018, 4), (0x90012, 4), (0xc0018, 4), (0x1100011, 4), (0x1800018, 4), (0x31806, 4), (0x39c00, 4), (0xb5800, 4), (0x318003, 4), (0x318c00, 4), (0x501405, 4), (0x529400, 4), (0x631800, 4), (0x701c00, 4), (0x738000, 4), (0x1398000, 4), (0x1505400, 4), (0x31800, 3), (0x318000, 3), (0x501400, 3), (0xd6800, 3), (0xe7000, 3), (0x1906400, 3), (0x19c8000, 3), (0x1ad0000, 3), (0x1c07000, 3), (0x94a409, 3), (0xa5280a, 3), (0xc6300c, 3), (0x5ac0b, 3), (0x6b40d, 3), (0xb02c0b, 3), (0xd6800d, 3), (0xe0380e, 3), (0xe7000e, 3), (0x94800, 2), (0xa5000, 2), (0x1104400, 2), (0x1188000, 2), (0x1290000, 2), (0x1405000, 2), (0x1c07, 2), (0x2c0b, 2), (0x4c13, 2), (0x18c03, 2), (0x29405, 2), (0x38007, 2), (0x5280a, 2), (0x5ac00, 2), (0x6300c, 2), (0x6800d, 2), (0x6b400, 2), (0x8c411, 2), (0xa8015, 2), (0x300c03, 2), (0x528005, 2), (0x601806, 2), (0x630006, 2), (0x700007, 2), (0x902409, 2), (0x948009, 2), (0x94a400, 2), (0xa5000a, 2), (0xa52800, 2), (0xb02c00, 2), (0xc0300c, 2), (0xc63000, 2), (0xd68000, 2), (0xe0000e, 2), (0xe03800, 2), (0xe70000, 2)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x41001040041001000000000000001000040000000000041041041000000000000001041041041041041041041001001040000000000000001041041040000000000000000000000000000000000000000000001000000000000000000000000000000040000000000000000000000000000000000000000 0x0, inputWord 0x7c00 0x1fffff0000000 0x60c183060c183060c18306 0x40041000000040040041001001000040000040000000001040000040040000000000041000000040001040000000040000041041000040000000001001041040041040041041001000000000000001001001000000001041041041040000001000000000041000041000000040040000001000000001000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1040001040000001040040040000000000000001041040001000001001000000001000040001000040001000040000000041000041001000000040001041041040001000000000001041041000000040040040000001041040000001041040040000000040041000040000001001000040000000000040 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041000000041000000041000000000001040001000000000000001041000041041000040000000040000000000000041041041041041041000000000000000041040000001041041041040000000001001040000001040000000041000040000000001 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x41040041001040000001040000000001001000000000041000041041000000041001040001040001000000040000001001040041041000001000000041040001001000041001040041040040040001040000000040001000001000001000000001000000000001040001040041000000000041000000000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x1041000001041000001001041041000001000000040041040000040040040041001041001000040000001040000000041040041000000040040001001041000041040040040001001001001000001040000001000040000040000040000000040000000001001041000000040040040000040000000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x41041041000000040040000041000041040001041001000001001001040041040040040001000000001040000041041040000000001001000041000041041001040001040041000000040000001040000040001000001000001000000001000000000041040040000001001001000001000000 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x41041041040000000041041001041041041000000000000000000000001041041041041041041041001001001000000000000000000041041041000001041040000041000001041041041041040000040000040000041041041001000000000000000000000000000000000040000 0x0]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z807 : Restricted.SubRefute stock509 0x1fffc1f 10 := Restricted.jobWith stock509 u807 [] (by decide +kernel) (ball_cons z648 (ball_cons z649 (ball_cons z650 (ball_cons z651 (ball_cons z653 (ball_cons z654 (ball_cons z655 (ball_cons z647 (ball_cons z652 (ball_cons z656 (ball_cons z657 (ball_cons z658 (ball_cons z659 (ball_cons z660 (ball_cons z661 (ball_cons z662 (ball_cons z663 (ball_cons z664 (ball_cons z665 (ball_cons z666 (ball_cons z667 (ball_cons z668 (ball_cons z669 (ball_cons z670 (ball_cons z671 (ball_cons z672 (ball_cons z673 (ball_cons z674 (ball_cons z675 (ball_cons z676 (ball_cons z677 (ball_cons z678 (ball_cons z679 (ball_cons z680 (ball_cons z681 (ball_cons z682 (ball_cons z683 (ball_cons z684 (ball_cons z685 (ball_cons z686 (ball_cons z687 (ball_cons z688 (ball_cons z689 (ball_cons z690 (ball_cons z691 (ball_cons z692 (ball_cons z693 (ball_cons z694 (ball_cons z695 (ball_cons z696 (ball_cons z697 (ball_cons z698 (ball_cons z699 (ball_cons z700 (ball_cons z701 (ball_cons z702 (ball_cons z703 (ball_cons z704 (ball_cons z705 (ball_cons z706 (ball_cons z707 (ball_cons z708 (ball_cons z709 (ball_cons z710 (ball_cons z711 (ball_cons z712 (ball_cons z713 (ball_cons z714 (ball_cons z715 (ball_cons z716 (ball_cons z717 (ball_cons z718 (ball_cons z719 (ball_cons z720 (ball_cons z721 (ball_cons z722 (ball_cons z723 (ball_cons z724 (ball_cons z725 (ball_cons z726 (ball_cons z727 (ball_cons z728 (ball_cons z729 (ball_cons z730 (ball_cons z731 (ball_cons z732 (ball_cons z733 (ball_cons z734 (ball_cons z735 (ball_cons z736 (ball_cons z737 (ball_cons z738 (ball_cons z739 (ball_cons z740 (ball_cons z741 (ball_cons z742 (ball_cons z743 (ball_cons z744 (ball_cons z745 (ball_cons z746 (ball_cons z747 (ball_cons z748 (ball_cons z749 (ball_cons z750 (ball_cons z751 (ball_cons z752 (ball_cons z753 (ball_cons z754 (ball_cons z755 (ball_cons z756 (ball_cons z757 (ball_cons z758 (ball_cons z759 (ball_cons z760 (ball_cons z761 (ball_cons z762 (ball_cons z763 (ball_cons z764 (ball_cons z765 (ball_cons z766 (ball_cons z767 (ball_cons z768 (ball_cons z769 (ball_cons z770 (ball_cons z771 (ball_cons z772 (ball_cons z773 (ball_cons z774 (ball_cons z775 (ball_cons z776 (ball_cons z777 (ball_cons z778 (ball_cons z779 (ball_cons z780 (ball_cons z781 (ball_cons z782 (ball_cons z783 (ball_cons z784 (ball_cons z785 (ball_cons z786 (ball_cons z787 (ball_cons z788 (ball_cons z789 (ball_cons z790 (ball_cons z791 (ball_cons z792 (ball_cons z793 (ball_cons z794 (ball_cons z795 (ball_cons z796 (ball_cons z797 (ball_cons z798 (ball_cons z799 (ball_cons z800 (ball_cons z801 (ball_cons z802 (ball_cons z803 (ball_cons z804 (ball_cons z805 (ball_cons z806 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ball_nil (by decide +kernel)

theorem z808 : Restricted.SubRefute stock1023 0x1bdec1b 8 := transportWord z334 0x8d21474db27c5905bf0ebb54cb2eaa10020 14 (by decide +kernel)

theorem z809 : Restricted.SubRefute stock1023 0x1def41d 8 := transportWord z334 0x85313bcad17c2af5a820 8 (by decide +kernel)

theorem z810 : Restricted.SubRefute stock1023 0x1ef781e 8 := transportWord z334 0x0 0 (by decide +kernel)

theorem z811 : Restricted.SubRefute stock1023 0xffc1f 7 := transportWord z178 0x5b14cc3aedaaa8cb2e6e9360c7ae2a00440 14 (by decide +kernel)

theorem z812 : Restricted.SubRefute stock1023 0x1f07c1f 7 := transportWord z178 0xb556c9ba4d8322b7a841 8 (by decide +kernel)

theorem z813 : Restricted.SubRefute stock1023 0x1ff801f 7 := transportWord z178 0x0 0 (by decide +kernel)

theorem z814 : Restricted.SubRefute stock1023 0xf7bc0f 7 := transportWord z663 0x0 0 (by decide +kernel)

theorem z815 : Restricted.SubRefute stock1023 0x17bdc17 7 := transportWord z505 0x0 0 (by decide +kernel)

theorem z816 : Restricted.SubRefute stock1023 0xdec1b 6 := transportWord z195 0x1d06c170c3aeda42cb9ba4d7ae2a00440 13 (by decide +kernel)

theorem z817 : Restricted.SubRefute stock1023 0xef41d 6 := transportWord z195 0x14c8bf0ebb68cb2840 7 (by decide +kernel)

theorem z818 : Restricted.SubRefute stock1023 0xf781e 6 := transportWord z192 0x745b1c3aedac68c9ba4d831eb00440 12 (by decide +kernel)

theorem z819 : Restricted.SubRefute stock1023 0xf7bc00 6 := transportWord z99 0x0 0 (by decide +kernel)

theorem z820 : Restricted.SubRefute stock1023 0x1b06c1b 6 := transportWord z195 0xb566e9362b7a841 6 (by decide +kernel)

theorem z821 : Restricted.SubRefute stock1023 0x1bd801b 6 := transportWord z192 0x0 0 (by decide +kernel)

theorem z822 : Restricted.SubRefute stock1023 0x1d0741d 6 := transportWord z192 0xb566e9360c7a841 6 (by decide +kernel)

theorem z823 : Restricted.SubRefute stock1023 0x1de801d 6 := transportWord z195 0x0 0 (by decide +kernel)

theorem z824 : Restricted.SubRefute stock1023 0x1e0781e 6 := transportWord z195 0x2b174db26456fc3aeda32cb10020 11 (by decide +kernel)

theorem z825 : Restricted.SubRefute stock1023 0x1ef001e 6 := transportWord z195 0x2afc4ef2b468f83c20 7 (by decide +kernel)

theorem z826 : Restricted.SubRefute stock1023 0xb5816 5 := transportWord z16 0x2d3aba848ba047898458941 9 (by decide +kernel)

theorem z827 : Restricted.SubRefute stock1023 0xd681a 5 := transportWord z214 0x1d06c30ebb6909ba4d7ac20 9 (by decide +kernel)

theorem z828 : Restricted.SubRefute stock1023 0xe701c 5 := transportWord z214 0x745b17c58fc3aeda3040 8 (by decide +kernel)

theorem z829 : Restricted.SubRefute stock1023 0x739c00 5 := transportWord z16 0x0 0 (by decide +kernel)

theorem z830 : Restricted.SubRefute stock1023 0x1398013 5 := transportWord z16 0x3169c58458540 5 (by decide +kernel)

theorem z831 : Restricted.SubRefute stock1023 0x1505415 5 := transportWord z16 0x2b6c562e810027818458940 9 (by decide +kernel)

theorem z832 : Restricted.SubRefute stock1023 0x1906419 5 := transportWord z214 0x26e935ea 3 (by decide +kernel)

theorem z833 : Restricted.SubRefute stock1023 0x19c8019 5 := transportWord z214 0x0 0 (by decide +kernel)

theorem z834 : Restricted.SubRefute stock1023 0x1ad001a 5 := transportWord z214 0xabf13bca8f83c20 6 (by decide +kernel)

theorem z835 : Restricted.SubRefute stock1023 0x1c0701c 5 := transportWord z214 0xb3dd36c98fc3aeda3040 8 (by decide +kernel)

theorem z836 : Restricted.SubRefute stock1023 0xb5ac0b 5 := transportWord z393 0x8d2146c9f16416fbb54cb2eaa10020 12 (by decide +kernel)

theorem z837 : Restricted.SubRefute stock1023 0xd6b40d 5 := transportWord z393 0x214bcad17c2af5a820 7 (by decide +kernel)

theorem z838 : Restricted.SubRefute stock1023 0xe7380e 5 := transportWord z393 0x0 0 (by decide +kernel)

theorem z839 : Restricted.SubRefute stock1023 0x741d 4 := transportWord z235 0x26e9360c7a841 5 (by decide +kernel)

theorem z840 : Restricted.SubRefute stock1023 0x781e 4 := transportWord z235 0x9ba4d831eb00440 6 (by decide +kernel)

theorem z841 : Restricted.SubRefute stock1023 0xd801b 4 := transportWord z235 0x0 0 (by decide +kernel)

theorem z842 : Restricted.SubRefute stock1023 0xf001e 4 := transportWord z235 0x8bc40 2 (by decide +kernel)

theorem z843 : Restricted.SubRefute stock1023 0x1b0001b 4 := transportWord z235 0x83f13bcab0a3c20 6 (by decide +kernel)

theorem z844 : Restricted.SubRefute stock1023 0x1d0001d 4 := transportWord z235 0x20fc4ef2b428f10020 7 (by decide +kernel)

theorem z845 : Restricted.SubRefute stock1023 0xce419 4 := transportWord z240 0x1cf6bf0ebb6cf9ba4d8a840 9 (by decide +kernel)

theorem z846 : Restricted.SubRefute stock1023 0xb5ac00 4 := transportWord z121 0x0 0 (by decide +kernel)

theorem z847 : Restricted.SubRefute stock1023 0xd6b400 4 := transportWord z121 0xb562b9360b62dea 6 (by decide +kernel)

theorem z848 : Restricted.SubRefute stock1023 0xe73800 4 := transportWord z121 0x52ecabb6aba2a2b9360a7ad8a 10 (by decide +kernel)

theorem z849 : Restricted.SubRefute stock1023 0x1a0681a 4 := transportWord z240 0x2d59ba4d8ac41 5 (by decide +kernel)

theorem z850 : Restricted.SubRefute stock1023 0x1ce001c 4 := transportWord z240 0x0 0 (by decide +kernel)

theorem z851 : Restricted.SubRefute stock1023 0xffc00 4 := transportWord z125 0x0 0 (by decide +kernel)

theorem z852 : Restricted.SubRefute stock1023 0x1f07c00 4 := transportWord z125 0x20fc4ef2b46b0a3d6a 7 (by decide +kernel)

theorem z853 : Restricted.SubRefute stock1023 0x1ff8000 4 := transportWord z125 0x8be1174db2545905bf0ebb6ccaae8a 12 (by decide +kernel)

theorem z854 : Restricted.SubRefute stock1023 0x7bc0f 4 := transportWord z242 0x5b14cbb6aaa32cb9360c7ae2a00440 12 (by decide +kernel)

theorem z855 : Restricted.SubRefute stock1023 0xf03c0f 4 := transportWord z242 0x2d55b24d8322b7a841 7 (by decide +kernel)

theorem z856 : Restricted.SubRefute stock1023 0xf7800f 4 := transportWord z242 0x0 0 (by decide +kernel)

theorem z857 : Restricted.SubRefute stock1023 0x5415 3 := transportWord z39 0x22e810027818458940 7 (by decide +kernel)

theorem z858 : Restricted.SubRefute stock1023 0x5816 3 := transportWord z39 0x8ba047898458941 6 (by decide +kernel)

theorem z859 : Restricted.SubRefute stock1023 0x6419 3 := transportWord z39 0x8ba0d190037818458d40 8 (by decide +kernel)

theorem z860 : Restricted.SubRefute stock1023 0x681a 3 := transportWord z39 0x22e8346478d8458d41 7 (by decide +kernel)

theorem z861 : Restricted.SubRefute stock1023 0x701c 3 := transportWord z251 0x9ba4d83041 4 (by decide +kernel)

theorem z862 : Restricted.SubRefute stock1023 0x31806 3 := transportWord z39 0x20c78941 3 (by decide +kernel)

theorem z863 : Restricted.SubRefute stock1023 0x39c00 3 := transportWord z39 0x0 0 (by decide +kernel)

theorem z864 : Restricted.SubRefute stock1023 0x94812 3 := transportWord z39 0x9c5ee2302a81161 6 (by decide +kernel)

theorem z865 : Restricted.SubRefute stock1023 0x98013 3 := transportWord z39 0x9c58458540 4 (by decide +kernel)

theorem z866 : Restricted.SubRefute stock1023 0xa5014 3 := transportWord z39 0x53e6a73e2e2284a81162 8 (by decide +kernel)

theorem z867 : Restricted.SubRefute stock1023 0xb0016 3 := transportWord z39 0x7c66f0898450961 6 (by decide +kernel)

theorem z868 : Restricted.SubRefute stock1023 0xb5800 3 := transportWord z39 0x9bdca 2 (by decide +kernel)

theorem z869 : Restricted.SubRefute stock1023 0xc6018 3 := transportWord z251 0xba0198da1 4 (by decide +kernel)

theorem z870 : Restricted.SubRefute stock1023 0xc8019 3 := transportWord z39 0x2719418458d40 5 (by decide +kernel)

theorem z871 : Restricted.SubRefute stock1023 0xd001a 3 := transportWord z251 0x0 0 (by decide +kernel)

theorem z872 : Restricted.SubRefute stock1023 0xe001c 3 := transportWord z39 0x2117c67093d8458d42 7 (by decide +kernel)

theorem z873 : Restricted.SubRefute stock1023 0x318003 3 := transportWord z39 0x2b1a302b78540 5 (by decide +kernel)

theorem z874 : Restricted.SubRefute stock1023 0x318c00 3 := transportWord z39 0x2b1a31eb 3 (by decide +kernel)

theorem z875 : Restricted.SubRefute stock1023 0x501405 3 := transportWord z39 0xb468c8316078940 6 (by decide +kernel)

theorem z876 : Restricted.SubRefute stock1023 0x529400 3 := transportWord z39 0x1917c6cc53e0ca296a 7 (by decide +kernel)

theorem z877 : Restricted.SubRefute stock1023 0x631800 3 := transportWord z39 0x2cf832aa 3 (by decide +kernel)

theorem z878 : Restricted.SubRefute stock1023 0x701c00 3 := transportWord z39 0x20fb46b0a3d6a 5 (by decide +kernel)

theorem z879 : Restricted.SubRefute stock1023 0x738000 3 := transportWord z39 0x8be11545905beccaae8a 8 (by decide +kernel)

theorem z880 : Restricted.SubRefute stock1023 0x1104411 3 := transportWord z39 0xc468c7b88c81160 6 (by decide +kernel)

theorem z881 : Restricted.SubRefute stock1023 0x1188011 3 := transportWord z39 0x1ecc468f53e6c2280a81160 9 (by decide +kernel)

theorem z882 : Restricted.SubRefute stock1023 0x1290012 3 := transportWord z39 0x53e2ac458aabe6c2282a81161 10 (by decide +kernel)

theorem z883 : Restricted.SubRefute stock1023 0x1300013 3 := transportWord z39 0x83f11ac28f0058450560 8 (by decide +kernel)

theorem z884 : Restricted.SubRefute stock1023 0x1398000 3 := transportWord z39 0x8be0fc45905beaca2e6a 8 (by decide +kernel)

theorem z885 : Restricted.SubRefute stock1023 0x1405014 3 := transportWord z39 0xc3eca73e2e2284a81162 8 (by decide +kernel)

theorem z886 : Restricted.SubRefute stock1023 0x1500015 3 := transportWord z39 0x83f11b428f0098450960 8 (by decide +kernel)

theorem z887 : Restricted.SubRefute stock1023 0x1505400 3 := transportWord z39 0x22f83f11b428f7296a 7 (by decide +kernel)

theorem z888 : Restricted.SubRefute stock1023 0x1806018 3 := transportWord z251 0xc0ef20ba0198da1 6 (by decide +kernel)

theorem z889 : Restricted.SubRefute stock1023 0x18c0018 3 := transportWord z251 0x90c2384b1098ee1 6 (by decide +kernel)

theorem z890 : Restricted.SubRefute stock1023 0x1900019 3 := transportWord z251 0xc4ef2a4020 4 (by decide +kernel)

theorem z891 : Restricted.SubRefute stock1023 0x1a0001a 3 := transportWord z39 0xc46f0abd8458d41 6 (by decide +kernel)

theorem z892 : Restricted.SubRefute stock1023 0x1c0001c 3 := transportWord z39 0xc46f0b3d8458d42 6 (by decide +kernel)

theorem z893 : Restricted.SubRefute stock1023 0x5014 2 := transportWord z50 0x8ba0461162 4 (by decide +kernel)

theorem z894 : Restricted.SubRefute stock1023 0x6018 2 := transportWord z50 0x8ba0d61163 4 (by decide +kernel)

theorem z895 : Restricted.SubRefute stock1023 0x31800 2 := transportWord z50 0x0 0 (by decide +kernel)

theorem z896 : Restricted.SubRefute stock1023 0x90012 2 := transportWord z50 0x27161161 3 (by decide +kernel)

theorem z897 : Restricted.SubRefute stock1023 0xc0018 2 := transportWord z50 0x9c65061163 4 (by decide +kernel)

theorem z898 : Restricted.SubRefute stock1023 0x318000 2 := transportWord z50 0xac590a31eb 4 (by decide +kernel)

theorem z899 : Restricted.SubRefute stock1023 0x501400 2 := transportWord z50 0x2d1a416a 3 (by decide +kernel)

theorem z900 : Restricted.SubRefute stock1023 0x1100011 2 := transportWord z50 0xc469061160 4 (by decide +kernel)

theorem z901 : Restricted.SubRefute stock1023 0x1800018 2 := transportWord z50 0xc46f061163 4 (by decide +kernel)

theorem z902 : Restricted.SubRefute stock1023 0xdec00 2 := transportWord z151 0x0 0 (by decide +kernel)

theorem z903 : Restricted.SubRefute stock1023 0xef400 2 := transportWord z151 0x8ae6e9360b62dea 6 (by decide +kernel)

theorem z904 : Restricted.SubRefute stock1023 0x94a409 2 := transportWord z465 0x852f27c2af5a820 6 (by decide +kernel)

theorem z905 : Restricted.SubRefute stock1023 0xa5280a 2 := transportWord z465 0x0 0 (by decide +kernel)

theorem z906 : Restricted.SubRefute stock1023 0xc6300c 2 := transportWord z465 0xb562b9360b62c41 6 (by decide +kernel)

theorem z907 : Restricted.SubRefute stock1023 0x1b06c00 2 := transportWord z151 0x83f13bcab0a3d6a 6 (by decide +kernel)

theorem z908 : Restricted.SubRefute stock1023 0x1de8000 2 := transportWord z151 0x2537ca0f74db2c416fbbacda2e2a 11 (by decide +kernel)

theorem z909 : Restricted.SubRefute stock1023 0x1e07800 2 := transportWord z151 0x52f0ebb6caaae6e9360a7ad8a 10 (by decide +kernel)

theorem z910 : Restricted.SubRefute stock1023 0x1ef0000 2 := transportWord z151 0x6b94d7ab0fbbacdaae2a 8 (by decide +kernel)

theorem z911 : Restricted.SubRefute stock1023 0x5ac0b 2 := transportWord z285 0x6c170bb690b2e4d7ae2a00440 10 (by decide +kernel)

theorem z912 : Restricted.SubRefute stock1023 0x6b40d 2 := transportWord z285 0x5322fbb68cb2840 6 (by decide +kernel)

theorem z913 : Restricted.SubRefute stock1023 0xb02c0b 2 := transportWord z285 0x2d59362b7a841 5 (by decide +kernel)

theorem z914 : Restricted.SubRefute stock1023 0xd6800d 2 := transportWord z285 0x0 0 (by decide +kernel)

theorem z915 : Restricted.SubRefute stock1023 0xe0380e 2 := transportWord z285 0x2b16c9915beeda32cb10020 9 (by decide +kernel)

theorem z916 : Restricted.SubRefute stock1023 0xe7000e 2 := transportWord z285 0xabef2b468f83c20 6 (by decide +kernel)

theorem z917 : Restricted.SubRefute stock1023 0x19ce400 2 := transportWord z158 0x0 0 (by decide +kernel)

theorem z918 : Restricted.SubRefute stock1023 0x1ad6800 2 := transportWord z158 0xabf13bca8f83d6a 6 (by decide +kernel)

theorem z919 : Restricted.SubRefute stock1023 0x1ce7000 2 := transportWord z158 0x2cf74db253e2fc3aeda298a 9 (by decide +kernel)

theorem z920 : Restricted.SubRefute stock1023 0x1c07 1 := transportWord z61 0x13001832627816270540 8 (by decide +kernel)

theorem z921 : Restricted.SubRefute stock1023 0x2c0b 1 := transportWord z61 0x1b401836637816370540 8 (by decide +kernel)

theorem z922 : Restricted.SubRefute stock1023 0x4c13 1 := transportWord z61 0x2472e04985e0 5 (by decide +kernel)

theorem z923 : Restricted.SubRefute stock1023 0x18c03 1 := transportWord z61 0x1619adc078540 5 (by decide +kernel)

theorem z924 : Restricted.SubRefute stock1023 0x29405 1 := transportWord z61 0x9c44e8316078940 6 (by decide +kernel)

theorem z925 : Restricted.SubRefute stock1023 0x38007 1 := transportWord z61 0x9c5c258540 4 (by decide +kernel)

theorem z926 : Restricted.SubRefute stock1023 0x5280a 1 := transportWord z167 0x20d78d41 3 (by decide +kernel)

theorem z927 : Restricted.SubRefute stock1023 0x5ac00 1 := transportWord z167 0x0 0 (by decide +kernel)

theorem z928 : Restricted.SubRefute stock1023 0x6300c 1 := transportWord z167 0x5c23062e4c6b06b78d42 8 (by decide +kernel)

theorem z929 : Restricted.SubRefute stock1023 0x6800d 1 := transportWord z61 0x2129c23010d6370940 7 (by decide +kernel)

theorem z930 : Restricted.SubRefute stock1023 0x6b400 1 := transportWord z167 0x22b9360b62dea 5 (by decide +kernel)

theorem z931 : Restricted.SubRefute stock1023 0x8c411 1 := transportWord z61 0x1ee81160 3 (by decide +kernel)

theorem z932 : Restricted.SubRefute stock1023 0x9cc00 1 := transportWord z61 0x0 0 (by decide +kernel)

theorem z933 : Restricted.SubRefute stock1023 0xa8015 1 := transportWord z61 0x22e2384b02a04989e0 7 (by decide +kernel)

theorem z934 : Restricted.SubRefute stock1023 0xad400 1 := transportWord z61 0x22b9ba0b62dea 5 (by decide +kernel)

theorem z935 : Restricted.SubRefute stock1023 0xd6800 1 := transportWord z167 0x9bdca 2 (by decide +kernel)

theorem z936 : Restricted.SubRefute stock1023 0xe7000 1 := transportWord z167 0x26a8adeb9360a72d8a 7 (by decide +kernel)

theorem z937 : Restricted.SubRefute stock1023 0x300c03 1 := transportWord z61 0xaae900ac0b72e61505e0 8 (by decide +kernel)

theorem z938 : Restricted.SubRefute stock1023 0x528005 1 := transportWord z61 0xb2e909ae2e12c02509e0 8 (by decide +kernel)

theorem z939 : Restricted.SubRefute stock1023 0x601806 1 := transportWord z61 0x2d3ab98e13a0c78941 7 (by decide +kernel)

theorem z940 : Restricted.SubRefute stock1023 0x630006 1 := transportWord z61 0x26eb4d6eaae2e12c22509e1 9 (by decide +kernel)

theorem z941 : Restricted.SubRefute stock1023 0x700007 1 := transportWord z61 0x83ed3ac28f005c250560 8 (by decide +kernel)

theorem z942 : Restricted.SubRefute stock1023 0x902409 1 := transportWord z167 0xbca8d8356078d40 6 (by decide +kernel)

theorem z943 : Restricted.SubRefute stock1023 0x948009 1 := transportWord z167 0x84af0a346b78d40 6 (by decide +kernel)

theorem z944 : Restricted.SubRefute stock1023 0x94a400 1 := transportWord z797 0x0 0 (by decide +kernel)

theorem z945 : Restricted.SubRefute stock1023 0xa5000a 1 := transportWord z167 0x1706c2ebab46b78d41 7 (by decide +kernel)

theorem z946 : Restricted.SubRefute stock1023 0xa52800 1 := transportWord z797 0x2afbca8f83d6a 5 (by decide +kernel)

theorem z947 : Restricted.SubRefute stock1023 0xb02c00 1 := transportWord z167 0x20fbcab0a3d6a 5 (by decide +kernel)

theorem z948 : Restricted.SubRefute stock1023 0xc0300c 1 := transportWord z167 0x170baed062e4c6b06b78d42 9 (by decide +kernel)

theorem z949 : Restricted.SubRefute stock1023 0xc63000 1 := transportWord z797 0x2cf6c94f8beeda298a 7 (by decide +kernel)

theorem z950 : Restricted.SubRefute stock1023 0xd68000 1 := transportWord z167 0x7ca0f6caf05becda2e2a 8 (by decide +kernel)

theorem z951 : Restricted.SubRefute stock1023 0xe0000e 1 := transportWord z61 0x9c2f3b42af10d6370941 8 (by decide +kernel)

theorem z952 : Restricted.SubRefute stock1023 0xe03800 1 := transportWord z167 0x52eedb2aab9360a7ad8a 8 (by decide +kernel)

theorem z953 : Restricted.SubRefute stock1023 0xe70000 1 := transportWord z167 0x535eabbecdaae2a 6 (by decide +kernel)

theorem z954 : Restricted.SubRefute stock1023 0x118c400 1 := transportWord z61 0x82f109b94ea2dea 6 (by decide +kernel)

theorem z955 : Restricted.SubRefute stock1023 0x1204812 1 := transportWord z61 0x313ab88e7b82a81161 7 (by decide +kernel)

theorem z956 : Restricted.SubRefute stock1023 0x1294800 1 := transportWord z61 0x9b973c2d4e7aeaa 6 (by decide +kernel)

theorem z957 : Restricted.SubRefute stock1023 0x1304c00 1 := transportWord z61 0x20fc4eb0a3d6a 5 (by decide +kernel)

theorem z958 : Restricted.SubRefute stock1023 0x14a0014 1 := transportWord z61 0x74df353b0ab3e2e2284a81162 10 (by decide +kernel)

theorem z959 : Restricted.SubRefute stock1023 0x14a5000 1 := transportWord z61 0x26e54deec2acf5ba0a8ad8a 9 (by decide +kernel)

theorem z960 : Restricted.SubRefute stock1023 0x15a8000 1 := transportWord z61 0x7ce0f74f105becea2e2a 8 (by decide +kernel)

theorem z961 : Restricted.SubRefute stock1023 0x1600016 1 := transportWord z61 0x30bb3aaa2384b0aa04989e1 9 (by decide +kernel)

theorem z962 : Restricted.SubRefute stock1023 0x1605800 1 := transportWord z61 0x52f0eb2aab9ba0a7ad8a 8 (by decide +kernel)

theorem z963 : Restricted.SubRefute stock1023 0x16b0000 1 := transportWord z61 0x539eac3eceaae2a 6 (by decide +kernel)

theorem z964 : Restricted.SubRefute stock1023 0x1906400 1 := transportWord z167 0x24f83f12bc28f7296a 7 (by decide +kernel)

theorem z965 : Restricted.SubRefute stock1023 0x19c8000 1 := transportWord z167 0x20f6cb105beeda2e6a 7 (by decide +kernel)

theorem z966 : Restricted.SubRefute stock1023 0x1ad0000 1 := transportWord z167 0x1eac3eedaae6a 5 (by decide +kernel)

theorem z967 : Restricted.SubRefute stock1023 0x1c07000 1 := transportWord z167 0x1aac36eab2deb9360a72d8a 9 (by decide +kernel)

def u968 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820, 0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659649249249249249249248e38e38e38e38e38a28a28a1861, 10, [(0x1bdec1b, 9), (0x1def41d, 9), (0x1ef781e, 9), (0xffc1f, 8), (0x1f07c1f, 8), (0x1ff801f, 8), (0xf7bc0f, 8), (0x17bdc17, 8), (0xdec1b, 7), (0xef41d, 7), (0xf781e, 7), (0xf7bc00, 7), (0x1b06c1b, 7), (0x1bd801b, 7), (0x1d0741d, 7), (0x1de801d, 7), (0x1e0781e, 7), (0x1ef001e, 7), (0xb5816, 6), (0xd681a, 6), (0xe701c, 6), (0x739c00, 6), (0x1398013, 6), (0x1505415, 6), (0x1906419, 6), (0x19c8019, 6), (0x1ad001a, 6), (0x1c0701c, 6), (0xb5ac0b, 6), (0xd6b40d, 6), (0xe7380e, 6), (0x741d, 5), (0x781e, 5), (0xd801b, 5), (0xf001e, 5), (0x1b0001b, 5), (0x1d0001d, 5), (0xce419, 5), (0xb5ac00, 5), (0xd6b400, 5), (0xe73800, 5), (0x1a0681a, 5), (0x1ce001c, 5), (0xffc00, 5), (0x1f07c00, 5), (0x1ff8000, 5), (0x7bc0f, 5), (0xf03c0f, 5), (0xf7800f, 5), (0x5415, 4), (0x5816, 4), (0x6419, 4), (0x681a, 4), (0x701c, 4), (0x31806, 4), (0x39c00, 4), (0x94812, 4), (0x98013, 4), (0xa5014, 4), (0xb0016, 4), (0xb5800, 4), (0xc6018, 4), (0xc8019, 4), (0xd001a, 4), (0xe001c, 4), (0x318003, 4), (0x318c00, 4), (0x501405, 4), (0x529400, 4), (0x631800, 4), (0x701c00, 4), (0x738000, 4), (0x1104411, 4), (0x1188011, 4), (0x1290012, 4), (0x1300013, 4), (0x1398000, 4), (0x1405014, 4), (0x1500015, 4), (0x1505400, 4), (0x1806018, 4), (0x18c0018, 4), (0x1900019, 4), (0x1a0001a, 4), (0x1c0001c, 4), (0x5014, 3), (0x6018, 3), (0x31800, 3), (0x90012, 3), (0xc0018, 3), (0x318000, 3), (0x501400, 3), (0x1100011, 3), (0x1800018, 3), (0xdec00, 3), (0xef400, 3), (0x94a409, 3), (0xa5280a, 3), (0xc6300c, 3), (0x1b06c00, 3), (0x1de8000, 3), (0x1e07800, 3), (0x1ef0000, 3), (0x5ac0b, 3), (0x6b40d, 3), (0xb02c0b, 3), (0xd6800d, 3), (0xe0380e, 3), (0xe7000e, 3), (0x19ce400, 3), (0x1ad6800, 3), (0x1ce7000, 3), (0x1c07, 2), (0x2c0b, 2), (0x4c13, 2), (0x18c03, 2), (0x29405, 2), (0x38007, 2), (0x5280a, 2), (0x5ac00, 2), (0x6300c, 2), (0x6800d, 2), (0x6b400, 2), (0x8c411, 2), (0x9cc00, 2), (0xa8015, 2), (0xad400, 2), (0xd6800, 2), (0xe7000, 2), (0x300c03, 2), (0x528005, 2), (0x601806, 2), (0x630006, 2), (0x700007, 2), (0x902409, 2), (0x948009, 2), (0x94a400, 2), (0xa5000a, 2), (0xa52800, 2), (0xb02c00, 2), (0xc0300c, 2), (0xc63000, 2), (0xd68000, 2), (0xe0000e, 2), (0xe03800, 2), (0xe70000, 2), (0x118c400, 2), (0x1204812, 2), (0x1294800, 2), (0x1304c00, 2), (0x14a0014, 2), (0x14a5000, 2), (0x15a8000, 2), (0x1600016, 2), (0x1605800, 2), (0x16b0000, 2), (0x1906400, 2), (0x19c8000, 2), (0x1ad0000, 2), (0x1c07000, 2)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x41041041001040041001041001040041001000000000001041001001000040000000000041040000000001041040000041000041000040000000000040001000000041041001000000001000000040000000000000041040001041000000000000000000000000040000000000000040000000000000000 0x0, inputWord 0x7c00 0x1fffff0000000 0x60c183060c183060c18306 0x1040040041001000000040041000000040040041001000000040000040000040000000000001001000001001000000000041001041000001041040001001041040040000000041041000040040000000000001000040001000000001041040000000001040001000000040040040000000000040000000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40001001040000040040001040001040000001040040040000000000000000000001041000000040040000040040000000041040000001041041001041040040001001000040000000000000000000041041040040001000040000001040001040000040001040000000001001001000000000001000000 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041041041000000000001040000000000041000000041041040000000000000000000000000000001041041041041041041041040001000040000000040001041040000000000000001041000000000001041000000040000 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x41000041040041001040041040041001040000001040001040000000001001000000000041001040000001040001040000040000041041041040041000040001000000040000001040041041001001041001000000000001041000000001001001000041000000001041041000000001000000000001000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x40041000001041000001000001041000001041000001001001040041041000001000000040040001001000001001001040041040040001041001041041040000041000001040001001040001000000040040040000000001000040041000000040040040041040001000000041000000040000000000040 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x1041000000000041041000000000041041041000000040040001040000041000041040001040000040040000040041001041001041001000041041000001041041000000001040041040000041000001040000000000000040001040040040000001001041001000040000000041000001000000000001 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x41041041041041000000000000000000041041040001041040000000041041001000000000000000000000000000001041001040040000000041041041041041041041040000001041041041000001040000000000000000000000000000000000000041040001000000000000000040000000000 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041041041041041041041040000000001041041041040041000001041041040000001041000000041000040000000000000000000000041041041040000000000000041000000001041000000001041000000000001041000000000040000000000000040000001000000000 0x0]⟩

def bs968 : List (List Nat) := [stock1020, stock1017, stock1013, stock1005, stock989, stock957, stock893, stock765, stock509]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z968 : Restricted.SubRefute stock1023 0x1fffc1f 10 := Restricted.jobWith stock1023 u968 bs968 (by decide +kernel) (ball_cons z808 (ball_cons z809 (ball_cons z810 (ball_cons z811 (ball_cons z812 (ball_cons z813 (ball_cons z814 (ball_cons z815 (ball_cons z816 (ball_cons z817 (ball_cons z818 (ball_cons z819 (ball_cons z820 (ball_cons z821 (ball_cons z822 (ball_cons z823 (ball_cons z824 (ball_cons z825 (ball_cons z826 (ball_cons z827 (ball_cons z828 (ball_cons z829 (ball_cons z830 (ball_cons z831 (ball_cons z832 (ball_cons z833 (ball_cons z834 (ball_cons z835 (ball_cons z836 (ball_cons z837 (ball_cons z838 (ball_cons z839 (ball_cons z840 (ball_cons z841 (ball_cons z842 (ball_cons z843 (ball_cons z844 (ball_cons z845 (ball_cons z846 (ball_cons z847 (ball_cons z848 (ball_cons z849 (ball_cons z850 (ball_cons z851 (ball_cons z852 (ball_cons z853 (ball_cons z854 (ball_cons z855 (ball_cons z856 (ball_cons z857 (ball_cons z858 (ball_cons z859 (ball_cons z860 (ball_cons z861 (ball_cons z862 (ball_cons z863 (ball_cons z864 (ball_cons z865 (ball_cons z866 (ball_cons z867 (ball_cons z868 (ball_cons z869 (ball_cons z870 (ball_cons z871 (ball_cons z872 (ball_cons z873 (ball_cons z874 (ball_cons z875 (ball_cons z876 (ball_cons z877 (ball_cons z878 (ball_cons z879 (ball_cons z880 (ball_cons z881 (ball_cons z882 (ball_cons z883 (ball_cons z884 (ball_cons z885 (ball_cons z886 (ball_cons z887 (ball_cons z888 (ball_cons z889 (ball_cons z890 (ball_cons z891 (ball_cons z892 (ball_cons z893 (ball_cons z894 (ball_cons z895 (ball_cons z896 (ball_cons z897 (ball_cons z898 (ball_cons z899 (ball_cons z900 (ball_cons z901 (ball_cons z902 (ball_cons z903 (ball_cons z904 (ball_cons z905 (ball_cons z906 (ball_cons z907 (ball_cons z908 (ball_cons z909 (ball_cons z910 (ball_cons z911 (ball_cons z912 (ball_cons z913 (ball_cons z914 (ball_cons z915 (ball_cons z916 (ball_cons z917 (ball_cons z918 (ball_cons z919 (ball_cons z920 (ball_cons z921 (ball_cons z922 (ball_cons z923 (ball_cons z924 (ball_cons z925 (ball_cons z926 (ball_cons z927 (ball_cons z928 (ball_cons z929 (ball_cons z930 (ball_cons z931 (ball_cons z932 (ball_cons z933 (ball_cons z934 (ball_cons z935 (ball_cons z936 (ball_cons z937 (ball_cons z938 (ball_cons z939 (ball_cons z940 (ball_cons z941 (ball_cons z942 (ball_cons z943 (ball_cons z944 (ball_cons z945 (ball_cons z946 (ball_cons z947 (ball_cons z948 (ball_cons z949 (ball_cons z950 (ball_cons z951 (ball_cons z952 (ball_cons z953 (ball_cons z954 (ball_cons z955 (ball_cons z956 (ball_cons z957 (ball_cons z958 (ball_cons z959 (ball_cons z960 (ball_cons z961 (ball_cons z962 (ball_cons z963 (ball_cons z964 (ball_cons z965 (ball_cons z966 (ball_cons z967 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ball_cons z171 (ball_cons z328 (ball_cons z329 (ball_cons z330 (ball_cons z491 (ball_cons z492 (ball_cons z493 (ball_cons z646 (ball_cons z807 ball_nil))))))))) (by decide +kernel)

theorem z969 : Restricted.SubRefute stock1023 0x1ffffe0 10 := transportWord z968 0x12440ce2304a0 5 (by decide +kernel)

theorem main_refute : SubRefute CELL_FULL 11 := removeDuplicateRows z969 z968 z170
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (23776751 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124002__k12_aux

namespace PEqualNP.Outside.V_meta_124002__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit where
  gates := [⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.not, [20]⟩]
  output := 21

theorem witnessLegal : FanInTwo witness := by
  intro z hz
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsBack : NestedCover.ReadsBack 10 witness := by
  intro k hk a ha
  change k < 12 at hk
  interval_cases k <;> simp [witness, NestedCover.gateAt] at ha ⊢ <;> omega

theorem witnessSize : witness.size = 12 := by rfl

set_option maxRecDepth 8000 in
theorem computes : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776751 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.V_meta_124002__k12

open PEqualNP.Outside.V_meta_124002__k12

theorem PEqualNP.Outside.V_meta_124002__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776751 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776751 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, witnessLegal, readsBack, witnessSize.le, computes⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124002__k12_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
