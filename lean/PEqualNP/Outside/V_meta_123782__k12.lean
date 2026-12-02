import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123782__k12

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
def TARGET_FULL : ℕ := 12952805

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 16) &&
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
    exact ⟨hc.1.2, by have := hc.2; omega⟩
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
    have hsmall := (hL_chk _ hmem).2
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hsmall := (hL_chk _ hmem).2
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
lemma hGOAL_eq : enc (allCells.map (fun p => (12952805 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def iw0 : List W := [
  ⟨0xe, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0x3e0, 0x4a529, 0x2c0, 0x4a6c9, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0x7c1f, 0x84210, 0x3c0f, 0x83e0f, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xf8000, 0x318c6, 0xc8000, 0xc98c6, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 14798 8388 6410 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : checkNode 14798 8388 6410 0xfffff 0x0 0x0 5 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
lemma lower0 : SubRefute 14798 5 := prove_submat metadata0 ball_nil closed0

def iw1 : List W := [
  ⟨0xe, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0xf0f0, 0x11111, 0xe0e0, 0x1e1e1, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0xf0f, 0x88888, 0x707, 0x88787, 0x0, 0x0, 0x0⟩,
  ⟨0x40108, 0xf0000, 0x66666, 0x90000, 0x96666, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 459214 327876 131338 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : checkNode 459214 327876 131338 0xfffff 0x0 0x0 5 [] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
lemma lower1 : SubRefute 459214 5 := prove_submat metadata1 ball_nil closed1

def iw2 : List W := [
  ⟨0xe, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x10802, 0x7c00, 0x294a5, 0x6800, 0x2e8a5, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0x1f, 0xc6318, 0x7, 0xc6307, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩]
abbrev search2 (s : St) : Bool := !noptF 473102 335876 137226 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states2 : List St := (iw2.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata2 : checkNode 473102 335876 137226 0xfffff 0x0 0x0 5 [] iw2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed2 : states2.all search2 = true := by decide +kernel
lemma lower2 : SubRefute 473102 5 := prove_submat metadata2 ball_nil closed2

def iw3 : List W := [
  ⟨0x1c0, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xf00, 0x66666, 0x900, 0x66966, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0xf00f, 0x22222, 0xd00d, 0x2d22d, 0x0, 0x0, 0x0⟩,
  ⟨0x21080, 0xf0, 0xccccc, 0x30, 0xccc3c, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xf0f00, 0x11111, 0xe0e00, 0xe1e11, 0x0, 0x0, 0x0⟩]
abbrev search3 (s : St) : Bool := !noptF 473536 336064 137472 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states3 : List St := (iw3.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata3 : checkNode 473536 336064 137472 0xfffff 0x0 0x0 5 [] iw3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed3 : states3.all search3 = true := by decide +kernel
lemma lower3 : SubRefute 473536 5 := prove_submat metadata3 ball_nil closed3

def iw4 : List W := [
  ⟨0xe, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1c0, 0x3ffc0, 0x104104104, 0x3bec0, 0x10413bec4, 0x1000, 0x0, 0x1000⟩,
  ⟨0x3800, 0xfc0000, 0x618618618, 0x9c0000, 0x6189d8618, 0x40, 0x0, 0x40⟩,
  ⟨0x70000, 0xfff000000, 0x820820820, 0x7df000000, 0x7df820820, 0x1, 0x0, 0x1⟩,
  ⟨0x10842, 0x3f000fc0, 0x249249249, 0x36000d80, 0x276249d89, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3f03f, 0xc30c30c30, 0xf00f, 0xc30c0fc0f, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xfc0fc0000, 0x186186186, 0xe40e40000, 0xe46e46186, 0x0, 0x0, 0x0⟩]
abbrev search4 (s : St) : Bool := !noptF 473550 336068 137482 0xfffffffff 0x820820 7 s.ls s.pz s.ws
abbrev states4 : List St := (iw4.sublists.filter (okRoot 0xfffffffff 0x820820 0x861861 7)).map (fun l => ⟨0, Nat.sub 0x861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata4 : checkNode 473550 336068 137482 0xfffffffff 0x820820 0x861861 7 [(14798,6), (459214,6), (473102,6), (473536,6)] iw4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part4_0 : ((states4.drop 0).take 15).all search4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part4_15 : (states4.drop 15).all search4 = true := by decide +kernel
lemma closed4 : states4.all search4 = true := by
  apply all_first states4 search4 15 part4_0
  exact part4_15
lemma lower4 : SubRefute 473550 7 := prove_submat metadata4 (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 ball_nil)))) closed4

def iw5 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x3e007c1f, 0x0, 0x3e007c1f, 0x3e007c1f, 0x1, 0x0, 0x1⟩,
  ⟨0x842, 0xf8000, 0x25294a529, 0xb0000, 0x2529b2529, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0x1f003e0, 0x421084210, 0xf001e0, 0x420f841f0, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0x7c0000000, 0x18c6318c6, 0x640000000, 0x64c6318c6, 0x0, 0x0, 0x0⟩]
abbrev search5 (s : St) : Bool := !noptF 15855 9445 6410 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states5 : List St := (iw5.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata5 : checkNode 15855 9445 6410 0x7ffffffff 0x20 0x20 6 [(14798,6)] iw5 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed5 : states5.all search5 = true := by decide +kernel
lemma lower5 : SubRefute 15855 6 := prove_submat metadata5 (ball_cons lower0 ball_nil) closed5

def iw6 : List W := [
  ⟨0xf, 0xff, 0x33333333, 0xcc, 0x333333cc, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0xfff00, 0x44444444, 0xbbb00, 0x444bbb44, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0xf00f0f, 0x0, 0xf00f0f, 0xf00f0f, 0x1, 0x0, 0x1⟩,
  ⟨0x10042, 0xf00f000, 0x11111111, 0xe00e000, 0x1e11e111, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0xf00f0, 0x88888888, 0x70070, 0x88878878, 0x0, 0x0, 0x0⟩,
  ⟨0x40108, 0xf0000000, 0x66666666, 0x90000000, 0x96666666, 0x0, 0x0, 0x0⟩]
abbrev search6 (s : St) : Bool := !noptF 492015 360677 131338 0xffffffff 0x20 6 s.ls s.pz s.ws
abbrev states6 : List St := (iw6.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata6 : checkNode 492015 360677 131338 0xffffffff 0x20 0x20 6 [(459214,6)] iw6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed6 : states6.all search6 = true := by decide +kernel
lemma lower6 : SubRefute 492015 6 := prove_submat metadata6 (ball_cons lower1 ball_nil) closed6

def iw7 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xffc00, 0x318c6318c, 0x9cc00, 0x318c9cd8c, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7fff00000, 0x421084210, 0x3def00000, 0x3def84210, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0x1f07c1f, 0x0, 0x1f07c1f, 0x1f07c1f, 0x1, 0x0, 0x1⟩,
  ⟨0x10802, 0x3e000000, 0x14a5294a5, 0x34000000, 0x1745294a5, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0x3e0, 0x6318c6318, 0xe0, 0x6318c60f8, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0x7c00f8000, 0x84210842, 0x7400e8000, 0x7442e8842, 0x0, 0x0, 0x0⟩]
abbrev search7 (s : St) : Bool := !noptF 506895 369669 137226 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states7 : List St := (iw7.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata7 : checkNode 506895 369669 137226 0x7ffffffff 0x20 0x20 6 [(473102,6)] iw7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed7 : states7.all search7 = true := by decide +kernel
lemma lower7 : SubRefute 506895 6 := prove_submat metadata7 (ball_cons lower2 ball_nil) closed7

def iw8 : List W := [
  ⟨0x1e0, 0xfff, 0x11111111, 0xeee, 0x11111eee, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xff000, 0x66666666, 0x99000, 0x66699666, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0xf0f00f, 0x0, 0xf0f00f, 0xf0f00f, 0x1, 0x0, 0x1⟩,
  ⟨0x10840, 0xf0000f0, 0x22222222, 0xd0000d0, 0x2d2222d2, 0x0, 0x0, 0x0⟩,
  ⟨0x21080, 0xf00, 0xcccccccc, 0x300, 0xccccc3cc, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xf00f0000, 0x11111111, 0xe00e0000, 0xe11e1111, 0x0, 0x0, 0x0⟩]
abbrev search8 (s : St) : Bool := !noptF 507360 369888 137472 0xffffffff 0x20 6 s.ls s.pz s.ws
abbrev states8 : List St := (iw8.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata8 : checkNode 507360 369888 137472 0xffffffff 0x20 0x20 6 [(473536,6)] iw8 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed8 : states8.all search8 = true := by decide +kernel
lemma lower8 : SubRefute 507360 6 := prove_submat metadata8 (ball_cons lower3 ball_nil) closed8

def iw9 : List W := [
  ⟨0xf, 0xfff, 0xc30c30c30c30c3, 0xf3c, 0xc30c30c30c3f3c, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x1e0, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 0x40000, 0x0, 0x40000⟩,
  ⟨0x3c00, 0x3ffc0000000, 0x618618618618618, 0x279c0000000, 0x6186279d8618618, 0x1000, 0x0, 0x1000⟩,
  ⟨0x78000, 0xffffc0000000000, 0x820820820820820, 0x7df7c0000000000, 0x7df7e0820820820, 0x40, 0x0, 0x40⟩,
  ⟨0x8421, 0xfc0fc003f03f, 0x0, 0xfc0fc003f03f, 0xfc0fc003f03f, 0x1, 0x0, 0x1⟩,
  ⟨0x10842, 0x3f000000fc0000, 0x249249249249249, 0x36000000d80000, 0x276249249d89249, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3f000fc0, 0xc30c30c30c30c30, 0xf0003c0, 0xc30c30c0fc303f0, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xfc003f000000000, 0x186186186186186, 0xe40039000000000, 0xe461b9186186186, 0x0, 0x0, 0x0⟩]
abbrev search9 (s : St) : Bool := !noptF 507375 369893 137482 0xfffffffffffffff 0x20820820 8 s.ls s.pz s.ws
abbrev states9 : List St := (iw9.sublists.filter (okRoot 0xfffffffffffffff 0x20820820 0x21861860 8)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata9 : checkNode 507375 369893 137482 0xfffffffffffffff 0x20820820 0x21861860 8 [(473550,8), (15855,7), (492015,7), (506895,7), (507360,7)] iw9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part9_0 : ((states9.drop 0).take 3).all search9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part9_3 : (states9.drop 3).all search9 = true := by decide +kernel
lemma closed9 : states9.all search9 = true := by
  apply all_first states9 search9 3 part9_0
  exact part9_3
lemma lower9 : SubRefute 507375 8 := prove_submat metadata9 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 (ball_cons lower7 (ball_cons lower8 ball_nil))))) closed9

def iw10 : List W := [
  ⟨0xb, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x160, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100021, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x200042, 0x7c00, 0x8c631, 0x3800, 0x8ba31, 0x0, 0x0, 0x0⟩,
  ⟨0x800108, 0xf8000, 0x318c6, 0xc8000, 0xc98c6, 0x0, 0x0, 0x0⟩]
abbrev search10 (s : St) : Bool := !noptF 11534699 8388705 3145994 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states10 : List St := (iw10.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata10 : checkNode 11534699 8388705 3145994 0xfffff 0x0 0x0 5 [] iw10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed10 : states10.all search10 = true := by decide +kernel
lemma lower10 : SubRefute 11534699 5 := prove_submat metadata10 ball_nil closed10

def iw11 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x100021, 0x7c1f, 0x210842108, 0x5c17, 0x210845d17, 0x0, 0x0, 0x0⟩,
  ⟨0x200042, 0xf8000, 0x46318c631, 0x70000, 0x463174631, 0x0, 0x0, 0x0⟩,
  ⟨0x400084, 0x3ff003e0, 0x0, 0x3ff003e0, 0x3ff003e0, 0x1, 0x0, 0x1⟩,
  ⟨0x800108, 0x7c0000000, 0x18c6318c6, 0x640000000, 0x64c6318c6, 0x0, 0x0, 0x0⟩]
abbrev search11 (s : St) : Bool := !noptF 15729135 12583141 3145994 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states11 : List St := (iw11.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata11 : checkNode 15729135 12583141 3145994 0x7ffffffff 0x20 0x20 6 [(11534699,6)] iw11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed11 : states11.all search11 = true := by decide +kernel
lemma lower11 : SubRefute 15729135 6 := prove_submat metadata11 (ball_cons lower10 ball_nil) closed11

def iw12 : List W := [
  ⟨0xd, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search12 (s : St) : Bool := !noptF 13644813 12592133 1052680 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states12 : List St := (iw12.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata12 : checkNode 13644813 12592133 1052680 0x3ffff 0x0 0x0 5 [] iw12 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed12 : states12.all search12 = true := by decide +kernel
lemma lower12 : SubRefute 13644813 5 := prove_submat metadata12 ball_nil closed12

def iw13 : List W := [
  ⟨0xf, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x200802, 0x0, 0x965965965, 0x0, 0x965965965, 0x1, 0x0, 0x1⟩,
  ⟨0x401004, 0x3f000fc0, 0x208208208, 0x37000dc0, 0x237208dc8, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0xfc0fc0000, 0x82082082, 0xf40f40000, 0xf42f42082, 0x0, 0x0, 0x0⟩]
abbrev search13 (s : St) : Bool := !noptF 15744015 12592133 3151882 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states13 : List St := (iw13.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata13 : checkNode 15744015 12592133 3151882 0xfffffffff 0x20 0x20 6 [(13644813,6)] iw13 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed13 : states13.all search13 = true := by decide +kernel
lemma lower13 : SubRefute 15744015 6 := prove_submat metadata13 (ball_cons lower12 ball_nil) closed13

def iw14 : List W := [
  ⟨0x160, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xff000, 0x11111, 0xee000, 0xee111, 0x0, 0x0, 0x0⟩]
abbrev search14 (s : St) : Bool := !noptF 11545952 8397920 3148032 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states14 : List St := (iw14.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata14 : checkNode 11545952 8397920 3148032 0xfffff 0x0 0x0 5 [] iw14 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed14 : states14.all search14 = true := by decide +kernel
lemma lower14 : SubRefute 11545952 5 := prove_submat metadata14 ball_nil closed14

def iw15 : List W := [
  ⟨0x1a0, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search15 (s : St) : Bool := !noptF 13645216 12592288 1052928 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states15 : List St := (iw15.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata15 : checkNode 13645216 12592288 1052928 0x3ffff 0x0 0x0 5 [] iw15 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed15 : states15.all search15 = true := by decide +kernel
lemma lower15 : SubRefute 13645216 5 := prove_submat metadata15 ball_nil closed15

def iw16 : List W := [
  ⟨0x1e0, 0x7fff, 0x42108421, 0x7bde, 0x4210fbde, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0x1ff8000, 0x18c6318c6, 0x19c8000, 0x18d9c98c6, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0x3e0, 0x4a5294a52, 0x1a0, 0x4a52949b2, 0x40, 0x0, 0x40⟩,
  ⟨0x401080, 0x3e007c00, 0x108421084, 0x36006c00, 0x136426c84, 0x1, 0x0, 0x1⟩,
  ⟨0x802100, 0x7c1f00000, 0x42108421, 0x781e00000, 0x783e08421, 0x0, 0x0, 0x0⟩]
abbrev search16 (s : St) : Bool := !noptF 15744480 12592352 3152128 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states16 : List St := (iw16.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata16 : checkNode 15744480 12592352 3152128 0x7ffffffff 0x820 0x820 6 [(11545952,6), (13645216,6)] iw16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed16 : states16.all search16 = true := by decide +kernel
lemma lower16 : SubRefute 15744480 6 := prove_submat metadata16 (ball_cons lower14 (ball_cons lower15 ball_nil)) closed16

def iw17 : List W := [
  ⟨0xb, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x40, 0x0, 0x40⟩,
  ⟨0x160, 0x3ffc0, 0x104104104, 0x3bec0, 0x10413bec4, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0x3ffc0000, 0x208208208, 0x37dc0000, 0x237dc8208, 0x1, 0x0, 0x1⟩,
  ⟨0xb00000, 0xfc0000000, 0xc30c30c30, 0x3c0000000, 0x3f0c30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0xfc0fff, 0x410410410, 0xbc0bef, 0x410bd0bef, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0x3f000, 0xa69a69a69, 0x16000, 0xa69a56a69, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xfff000000, 0x186186186, 0xe79000000, 0xe79186186, 0x0, 0x0, 0x0⟩]
abbrev search17 (s : St) : Bool := !noptF 11545963 8397921 3148042 0xfffffffff 0x820 6 s.ls s.pz s.ws
abbrev states17 : List St := (iw17.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata17 : checkNode 11545963 8397921 3148042 0xfffffffff 0x820 0x820 6 [(11534699,6), (11545952,6)] iw17 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed17 : states17.all search17 = true := by decide +kernel
lemma lower17 : SubRefute 11545963 6 := prove_submat metadata17 (ball_cons lower10 (ball_cons lower14 ball_nil)) closed17

def iw18 : List W := [
  ⟨0x1c0, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xf00, 0x66666, 0x900, 0x66966, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xf, 0xaaaaa, 0x5, 0xaaaa5, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0xf0f0, 0x44444, 0xb0b0, 0x4b4b4, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xf0f00, 0x11111, 0xe0e00, 0xe1e11, 0x0, 0x0, 0x0⟩]
abbrev search18 (s : St) : Bool := !noptF 14694848 12591296 2103552 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states18 : List St := (iw18.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata18 : checkNode 14694848 12591296 2103552 0xfffff 0x0 0x0 5 [] iw18 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed18 : states18.all search18 = true := by decide +kernel
lemma lower18 : SubRefute 14694848 5 := prove_submat metadata18 ball_nil closed18

def iw19 : List W := [
  ⟨0xe, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x40, 0x0, 0x40⟩,
  ⟨0x1c0, 0x3ffc0, 0x104104104, 0x3bec0, 0x10413bec4, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xfc0000, 0x618618618, 0x9c0000, 0x6189d8618, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0xfff000000, 0x820820820, 0x7df000000, 0x7df820820, 0x1, 0x0, 0x1⟩,
  ⟨0x200842, 0xfc0, 0xa69a69a69, 0x580, 0xa69a695a9, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0x3f03f03f, 0x410410410, 0x2f02f02f, 0x42f42f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xfc0fc0000, 0x186186186, 0xe40e40000, 0xe46e46186, 0x0, 0x0, 0x0⟩]
abbrev search19 (s : St) : Bool := !noptF 14694862 12591300 2103562 0xfffffffff 0x820 6 s.ls s.pz s.ws
abbrev states19 : List St := (iw19.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata19 : checkNode 14694862 12591300 2103562 0xfffffffff 0x820 0x820 6 [(14798,6), (14694848,6)] iw19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed19 : states19.all search19 = true := by decide +kernel
lemma lower19 : SubRefute 14694862 6 := prove_submat metadata19 (ball_cons lower0 (ball_cons lower18 ball_nil)) closed19

def iw20 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1e0, 0x7ffffc000, 0x408102040810204, 0x7bf7ec000, 0x4081027bf7ec204, 0x1000, 0x0, 0x1000⟩,
  ⟨0x3c00, 0x1fff800000000, 0x183060c183060c18, 0x19f3800000000, 0x18319f3983060c18, 0x40000000040, 0x0, 0x40000000040⟩,
  ⟨0xf00000, 0x7ffe000000000000, 0x60c183060c183060, 0x1f3e000000000000, 0x1f3f83060c183060, 0x1000000001, 0x0, 0x1000000001⟩,
  ⟨0x100421, 0x3f8001fc07f, 0x2040810204081020, 0x2f80017c05f, 0x204082fa0417d05f, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x200842, 0xfe00000, 0x4993264c993264c9, 0x6c00000, 0x4993264c96d264c9, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0xfe0007f0003f80, 0x1020408102040810, 0xde0006f0003780, 0x10de4086f2043790, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x802108, 0x7f01fc0000000000, 0x60c183060c18306, 0x7901e40000000000, 0x790de43060c18306, 0x0, 0x0, 0x0⟩]
abbrev search20 (s : St) : Bool := !noptF 15744495 12592357 3152138 0x7fffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states20 : List St := (iw20.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8a2861861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata20 : checkNode 15744495 12592357 3152138 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8 [(15855,7), (15729135,7), (15744015,7), (15744480,7), (11545963,7), (14694862,7), (14798,6), (11534699,6)] iw20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_0 : ((states20.drop 0).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_3 : ((states20.drop 3).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_6 : ((states20.drop 6).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_9 : ((states20.drop 9).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_12 : ((states20.drop 12).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_15 : ((states20.drop 15).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_18 : ((states20.drop 18).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_21 : ((states20.drop 21).take 3).all search20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part20_24 : (states20.drop 24).all search20 = true := by decide +kernel
lemma closed20 : states20.all search20 = true := by
  apply all_first states20 search20 3 part20_0
  apply all_next states20 search20 3 3 part20_3
  apply all_next states20 search20 6 3 part20_6
  apply all_next states20 search20 9 3 part20_9
  apply all_next states20 search20 12 3 part20_12
  apply all_next states20 search20 15 3 part20_15
  apply all_next states20 search20 18 3 part20_18
  apply all_next states20 search20 21 3 part20_21
  exact part20_24
lemma lower20 : SubRefute 15744495 8 := prove_submat metadata20 (ball_cons lower5 (ball_cons lower11 (ball_cons lower13 (ball_cons lower16 (ball_cons lower17 (ball_cons lower19 (ball_cons lower0 (ball_cons lower10 ball_nil)))))))) closed20

def iw21 : List W := [
  ⟨0x7, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0xf000, 0x99999, 0x6000, 0x96999, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0xf00f0, 0x22222, 0xd00d0, 0xd22d2, 0x0, 0x0, 0x0⟩]
abbrev search21 (s : St) : Bool := !noptF 7569415 4292613 3276802 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states21 : List St := (iw21.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata21 : checkNode 7569415 4292613 3276802 0xfffff 0x0 0x0 5 [] iw21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed21 : states21.all search21 = true := by decide +kernel
lemma lower21 : SubRefute 7569415 5 := prove_submat metadata21 ball_nil closed21

def iw22 : List W := [
  ⟨0xd, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search22 (s : St) : Bool := !noptF 14057485 12877829 1179656 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states22 : List St := (iw22.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata22 : checkNode 14057485 12877829 1179656 0x3ffff 0x0 0x0 5 [] iw22 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed22 : states22.all search22 = true := by decide +kernel
lemma lower22 : SubRefute 14057485 5 := prove_submat metadata22 ball_nil closed22

def iw23 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x7c1f, 0x210842108, 0x5c17, 0x210845d17, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0xf8000, 0x46318c631, 0x70000, 0x463174631, 0x40, 0x0, 0x40⟩,
  ⟨0x420004, 0x3e0003e0, 0x108421084, 0x36000360, 0x136421364, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0x7c1f00000, 0x84210842, 0x741d00000, 0x745d10842, 0x1, 0x0, 0x1⟩]
abbrev search23 (s : St) : Bool := !noptF 16220175 12943365 3276810 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states23 : List St := (iw23.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata23 : checkNode 16220175 12943365 3276810 0x7ffffffff 0x820 0x820 6 [(7569415,6), (14057485,6)] iw23 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed23 : states23.all search23 = true := by decide +kernel
lemma lower23 : SubRefute 16220175 6 := prove_submat metadata23 (ball_cons lower21 (ball_cons lower22 ball_nil)) closed23

def iw24 : List W := [
  ⟨0x7, 0xff, 0x11111111, 0xee, 0x111111ee, 0x0, 0x0, 0x0⟩,
  ⟨0xe0, 0xfff00, 0x0, 0xfff00, 0xfff00, 0x1, 0x0, 0x1⟩,
  ⟨0x38000, 0xff00000, 0x22222222, 0xdd00000, 0x2dd22222, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0xf0000000, 0xcccccccc, 0x30000000, 0x3ccccccc, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0xf00f0f, 0x44444444, 0xb00b0b, 0x44b44b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0xf00f000, 0x99999999, 0x6006000, 0x96996999, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0xf00f00f0, 0x22222222, 0xd00d00d0, 0xd22d22d2, 0x0, 0x0, 0x0⟩]
abbrev search24 (s : St) : Bool := !noptF 7569639 4292837 3276802 0xffffffff 0x20 6 s.ls s.pz s.ws
abbrev states24 : List St := (iw24.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata24 : checkNode 7569639 4292837 3276802 0xffffffff 0x20 0x20 6 [(7569415,6)] iw24 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed24 : states24.all search24 = true := by decide +kernel
lemma lower24 : SubRefute 7569639 6 := prove_submat metadata24 (ball_cons lower21 ball_nil) closed24

def iw25 : List W := [
  ⟨0xb, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x160, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0x3fff8000, 0x0, 0x3fff8000, 0x3fff8000, 0x1, 0x0, 0x1⟩,
  ⟨0xb00000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0xf83ff, 0x210842108, 0xb82f7, 0x2108ba2f7, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0x1f07c00, 0x46318c631, 0xe03800, 0x462e8ba31, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0x7fe000000, 0x18c6318c6, 0x672000000, 0x6726318c6, 0x0, 0x0, 0x0⟩]
abbrev search25 (s : St) : Bool := !noptF 11895147 8749153 3145994 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states25 : List St := (iw25.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata25 : checkNode 11895147 8749153 3145994 0x7ffffffff 0x20 0x20 6 [(11534699,6)] iw25 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed25 : states25.all search25 = true := by decide +kernel
lemma lower25 : SubRefute 11895147 6 := prove_submat metadata25 (ball_cons lower10 ball_nil) closed25

def iw26 : List W := [
  ⟨0xe, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0xf0, 0x99999, 0x60, 0x99969, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0xf00f, 0x44444, 0xb00b, 0x4b44b, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0xf0f00, 0x22222, 0xd0d00, 0xd2d22, 0x0, 0x0, 0x0⟩]
abbrev search26 (s : St) : Bool := !noptF 15138830 12910596 2228234 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states26 : List St := (iw26.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata26 : checkNode 15138830 12910596 2228234 0xfffff 0x0 0x0 5 [] iw26 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed26 : states26.all search26 = true := by decide +kernel
lemma lower26 : SubRefute 15138830 5 := prove_submat metadata26 ball_nil closed26

def iw27 : List W := [
  ⟨0xe, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x40, 0x0, 0x40⟩,
  ⟨0x70000, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x1, 0x0, 0x1⟩,
  ⟨0x210042, 0xf83e0, 0x46318c631, 0x701c0, 0x4631745d1, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3e007c1f, 0x210842108, 0x2e005c17, 0x22e845d17, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0x7c1f00000, 0x18c6318c6, 0x641900000, 0x64d9318c6, 0x0, 0x0, 0x0⟩]
abbrev search27 (s : St) : Bool := !noptF 15139278 12910788 2228490 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states27 : List St := (iw27.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata27 : checkNode 15139278 12910788 2228490 0x7ffffffff 0x820 0x820 6 [(459214,6), (15138830,6)] iw27 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed27 : states27.all search27 = true := by decide +kernel
lemma lower27 : SubRefute 15139278 6 := prove_submat metadata27 (ball_cons lower1 (ball_cons lower26 ball_nil)) closed27

def iw28 : List W := [
  ⟨0xf, 0xfff, 0xc30c30c30c30c3, 0xf3c, 0xc30c30c30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 0x1000, 0x0, 0x1000⟩,
  ⟨0x78000, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0x40000000040, 0x0, 0x40000000040⟩,
  ⟨0xf00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0x1000000001, 0x0, 0x1000000001⟩,
  ⟨0x108021, 0xfc003f03f, 0x410410410410410, 0xbc002f02f, 0x410410bd042f42f, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x210042, 0x3f000fc0000, 0x861861861861861, 0x1e000780000, 0x86185e8617a1861, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3f00003f000fc0, 0x208208208208208, 0x37000037000dc0, 0x237208237208dc8, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x840108, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0x40000, 0x0, 0x40000⟩]
abbrev search28 (s : St) : Bool := !noptF 16220655 12943589 3277066 0xfffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states28 : List St := (iw28.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820 0x8a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8a2861861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata28 : checkNode 16220655 12943589 3277066 0xfffffffffffffff 0x820820820820 0x8a2861861861 8 [(492015,7), (15729135,7), (16220175,7), (7569639,7), (11895147,7), (15139278,7), (459214,6), (11534699,6)] iw28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_0 : ((states28.drop 0).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_3 : ((states28.drop 3).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_6 : ((states28.drop 6).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_9 : ((states28.drop 9).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_12 : ((states28.drop 12).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_15 : ((states28.drop 15).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_18 : ((states28.drop 18).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_21 : ((states28.drop 21).take 3).all search28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part28_24 : (states28.drop 24).all search28 = true := by decide +kernel
lemma closed28 : states28.all search28 = true := by
  apply all_first states28 search28 3 part28_0
  apply all_next states28 search28 3 3 part28_3
  apply all_next states28 search28 6 3 part28_6
  apply all_next states28 search28 9 3 part28_9
  apply all_next states28 search28 12 3 part28_12
  apply all_next states28 search28 15 3 part28_15
  apply all_next states28 search28 18 3 part28_18
  apply all_next states28 search28 21 3 part28_21
  exact part28_24
lemma lower28 : SubRefute 16220655 8 := prove_submat metadata28 (ball_cons lower6 (ball_cons lower11 (ball_cons lower23 (ball_cons lower24 (ball_cons lower25 (ball_cons lower27 (ball_cons lower1 (ball_cons lower10 ball_nil)))))))) closed28

def iw29 : List W := [
  ⟨0x1c00, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108400, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0x7c00, 0x8c631, 0x3800, 0x8ba31, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0xf8000, 0x318c6, 0xc8000, 0xc98c6, 0x0, 0x0, 0x0⟩]
abbrev search29 (s : St) : Bool := !noptF 7576576 4293632 3282944 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states29 : List St := (iw29.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata29 : checkNode 7576576 4293632 3282944 0xfffff 0x0 0x0 5 [] iw29 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed29 : states29.all search29 = true := by decide +kernel
lemma lower29 : SubRefute 7576576 5 := prove_submat metadata29 ball_nil closed29

def iw30 : List W := [
  ⟨0x3c00, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108400, 0x7c1f, 0x210842108, 0x5c17, 0x210845d17, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xf8000, 0x46318c631, 0x70000, 0x463174631, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0x3e000000, 0x18c6318c6, 0x32000000, 0x1b26318c6, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0x7c1f003e0, 0x0, 0x7c1f003e0, 0x7c1f003e0, 0x1, 0x0, 0x1⟩]
abbrev search30 (s : St) : Bool := !noptF 16235520 12952576 3282944 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states30 : List St := (iw30.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata30 : checkNode 16235520 12952576 3282944 0x7ffffffff 0x20 0x20 6 [(7576576,6)] iw30 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed30 : states30.all search30 = true := by decide +kernel
lemma lower30 : SubRefute 16235520 6 := prove_submat metadata30 (ball_cons lower29 ball_nil) closed30

def iw31 : List W := [
  ⟨0x7, 0xfff, 0x41041041, 0xfbe, 0x41041fbe, 0x40, 0x0, 0x40⟩,
  ⟨0x1c00, 0x3f000, 0x186186186, 0x39000, 0x1861b9186, 0x1, 0x0, 0x1⟩,
  ⟨0x38000, 0x3ffc0000, 0x208208208, 0x37dc0000, 0x237dc8208, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0xfc0000000, 0xc30c30c30, 0x3c0000000, 0x3f0c30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xfff03f, 0x410410410, 0xbef02f, 0x410bef42f, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f000000, 0x8e38e38e3, 0x1c000000, 0x8dc8e38e3, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xfc0000fc0, 0x30c30c30c, 0xcc0000cc0, 0xccc30cccc, 0x0, 0x0, 0x0⟩]
abbrev search31 (s : St) : Bool := !noptF 7576583 4293637 3282946 0xfffffffff 0x820 6 s.ls s.pz s.ws
abbrev states31 : List St := (iw31.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata31 : checkNode 7576583 4293637 3282946 0xfffffffff 0x820 0x820 6 [(7569415,6), (7576576,6)] iw31 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed31 : states31.all search31 = true := by decide +kernel
lemma lower31 : SubRefute 7576583 6 := prove_submat metadata31 (ball_cons lower21 (ball_cons lower29 ball_nil)) closed31

def iw32 : List W := [
  ⟨0xe, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x40, 0x0, 0x40⟩,
  ⟨0x70000, 0xfff000, 0x410410410, 0xbef000, 0x410bef410, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0xfff000000, 0x820820820, 0x7df000000, 0x7df820820, 0x1, 0x0, 0x1⟩,
  ⟨0x210802, 0x3f000, 0x965965965, 0x1a000, 0x96595a965, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x3f00003f, 0x618618618, 0x27000027, 0x627618627, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xfc0fc0fc0, 0x82082082, 0xf40f40f40, 0xf42f42f42, 0x0, 0x0, 0x0⟩]
abbrev search32 (s : St) : Bool := !noptF 15153166 12918788 2234378 0xfffffffff 0x820 6 s.ls s.pz s.ws
abbrev states32 : List St := (iw32.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata32 : checkNode 15153166 12918788 2234378 0xfffffffff 0x820 0x820 6 [(473102,6), (15138830,6)] iw32 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed32 : states32.all search32 = true := by decide +kernel
lemma lower32 : SubRefute 15153166 6 := prove_submat metadata32 (ball_cons lower2 (ball_cons lower26 ball_nil)) closed32

def iw33 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x40000, 0x0, 0x40000⟩,
  ⟨0x3c00, 0xfffc000, 0xc183060c183060c, 0xe7cc000, 0xc183060ce7cc60c, 0x1000, 0x0, 0x1000⟩,
  ⟨0x78000, 0x1fffff0000000, 0x1020408102040810, 0x1bf7ef0000000, 0x1021bf7ef2040810, 0x40000000040, 0x0, 0x40000000040⟩,
  ⟨0xf00000, 0x7ffe000000000000, 0x60c183060c183060, 0x1f3e000000000000, 0x1f3f83060c183060, 0x1000000001, 0x0, 0x1000000001⟩,
  ⟨0x108401, 0x7f01fc07f, 0x2040810204081020, 0x5f017c05f, 0x20408105f417d05f, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x210802, 0x3f800000000, 0x458b162c58b162c5, 0x1d000000000, 0x458b15d458b162c5, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x421004, 0xfe000000003f80, 0x183060c183060c18, 0xce000000003380, 0x18ce60c183063398, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x7f01fc000fe00000, 0x204081020408102, 0x7d01f4000fa00000, 0x7d05f4102fa08102, 0x1000000, 0x0, 0x1000000⟩]
abbrev search33 (s : St) : Bool := !noptF 16235535 12952581 3282954 0x7fffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states33 : List St := (iw33.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8a2861861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata33 : checkNode 16235535 12952581 3282954 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8 [(506895,7), (15744015,7), (16220175,7), (16235520,7), (7576583,7), (15153166,7), (473102,6), (13644813,6)] iw33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_0 : ((states33.drop 0).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_3 : ((states33.drop 3).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_6 : ((states33.drop 6).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_9 : ((states33.drop 9).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_12 : ((states33.drop 12).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_15 : ((states33.drop 15).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_18 : ((states33.drop 18).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_21 : ((states33.drop 21).take 3).all search33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part33_24 : (states33.drop 24).all search33 = true := by decide +kernel
lemma closed33 : states33.all search33 = true := by
  apply all_first states33 search33 3 part33_0
  apply all_next states33 search33 3 3 part33_3
  apply all_next states33 search33 6 3 part33_6
  apply all_next states33 search33 9 3 part33_9
  apply all_next states33 search33 12 3 part33_12
  apply all_next states33 search33 15 3 part33_15
  apply all_next states33 search33 18 3 part33_18
  apply all_next states33 search33 21 3 part33_21
  exact part33_24
lemma lower33 : SubRefute 16235535 8 := prove_submat metadata33 (ball_cons lower7 (ball_cons lower13 (ball_cons lower23 (ball_cons lower30 (ball_cons lower31 (ball_cons lower32 (ball_cons lower2 (ball_cons lower12 ball_nil)))))))) closed33

def iw34 : List W := [
  ⟨0xe0, 0x7fff, 0x0, 0x7fff, 0x7fff, 0x1, 0x0, 0x1⟩,
  ⟨0x1c00, 0xf8000, 0xc6318c63, 0xe0000, 0xc63e0c63, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3ff00000, 0x108421084, 0x37b00000, 0x137b21084, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108420, 0x1ff801f, 0x210842108, 0x17b8017, 0x2117ba117, 0x0, 0x0, 0x0⟩,
  ⟨0x210840, 0x3e0003e0, 0x46318c631, 0x1c0001c0, 0x45d18c5d1, 0x0, 0x0, 0x0⟩,
  ⟨0x421080, 0x7c0007c00, 0x18c6318c6, 0x640006400, 0x64c6364c6, 0x0, 0x0, 0x0⟩]
abbrev search34 (s : St) : Bool := !noptF 7576800 4293856 3282944 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states34 : List St := (iw34.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata34 : checkNode 7576800 4293856 3282944 0x7ffffffff 0x20 0x20 6 [(7576576,6)] iw34 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed34 : states34.all search34 = true := by decide +kernel
lemma lower34 : SubRefute 7576800 6 := prove_submat metadata34 (ball_cons lower29 ball_nil) closed34

def iw35 : List W := [
  ⟨0x160, 0xff, 0x11111111, 0xee, 0x111111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0xff00, 0x22222222, 0xdd00, 0x2222dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0xfff0000, 0x0, 0xfff0000, 0xfff0000, 0x1, 0x0, 0x1⟩,
  ⟨0xb00000, 0xf0000000, 0xcccccccc, 0x30000000, 0x3ccccccc, 0x0, 0x0, 0x0⟩,
  ⟨0x108420, 0xf0f0f, 0x44444444, 0xb0b0b, 0x444b4b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x210840, 0xf000f0, 0xaaaaaaaa, 0x500050, 0xaa5aaa5a, 0x0, 0x0, 0x0⟩,
  ⟨0x842100, 0xff00f000, 0x11111111, 0xee00e000, 0xee11e111, 0x0, 0x0, 0x0⟩]
abbrev search35 (s : St) : Bool := !noptF 11906400 8758368 3148032 0xffffffff 0x20 6 s.ls s.pz s.ws
abbrev states35 : List St := (iw35.sublists.filter (okRoot 0xffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata35 : checkNode 11906400 8758368 3148032 0xffffffff 0x20 0x20 6 [(11545952,6)] iw35 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed35 : states35.all search35 = true := by decide +kernel
lemma lower35 : SubRefute 11906400 6 := prove_submat metadata35 (ball_cons lower14 ball_nil) closed35

def iw36 : List W := [
  ⟨0x1c0, 0x3ff, 0x42108421, 0x3de, 0x421087de, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0x7c00, 0x18c6318c6, 0x6400, 0x18c6364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0x40, 0x0, 0x40⟩,
  ⟨0xe00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x1, 0x0, 0x1⟩,
  ⟨0x210840, 0xf801f, 0x4a5294a52, 0x6800d, 0x4a526ca4d, 0x0, 0x0, 0x0⟩,
  ⟨0x421080, 0x3e0003e0, 0x318c6318c, 0x26000260, 0x326c6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x842100, 0x7c1f07c00, 0x42108421, 0x781e07800, 0x783e0f821, 0x0, 0x0, 0x0⟩]
abbrev search36 (s : St) : Bool := !noptF 15153600 12918976 2234624 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states36 : List St := (iw36.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata36 : checkNode 15153600 12918976 2234624 0x7ffffffff 0x820 0x820 6 [(473536,6), (14694848,6)] iw36 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed36 : states36.all search36 = true := by decide +kernel
lemma lower36 : SubRefute 15153600 6 := prove_submat metadata36 (ball_cons lower3 (ball_cons lower18 ball_nil)) closed36

def iw37 : List W := [
  ⟨0x1e0, 0x3ffff, 0x41041041041041, 0x3efbe, 0x4104104107efbe, 0x1000, 0x0, 0x1000⟩,
  ⟨0x3c00, 0x3ffc0000, 0x186186186186186, 0x39e40000, 0x1861861b9e46186, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0x40000000040, 0x0, 0x40000000040⟩,
  ⟨0xf00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0x1000000001, 0x0, 0x1000000001⟩,
  ⟨0x108420, 0xfc0fc003f, 0x410410410410410, 0xbc0bc002f, 0x410410bd0bd042f, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x210840, 0x3f000000fc0, 0x8a28a28a28a28a2, 0x1d000000740, 0x8a289d8a28a2762, 0x0, 0x0, 0x0⟩,
  ⟨0x421080, 0x3f00000003f000, 0x30c30c30c30c30c, 0x33000000033000, 0x33330c30c33330c, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x842100, 0xfc0fc003f000000, 0x41041041041041, 0xf80f8003e000000, 0xf81f8107e041041, 0x40000, 0x0, 0x40000⟩]
abbrev search37 (s : St) : Bool := !noptF 16236000 12952800 3283200 0xfffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states37 : List St := (iw37.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820 0x8a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8a2861861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata37 : checkNode 16236000 12952800 3283200 0xfffffffffffffff 0x820820820820 0x8a2861861861 8 [(507360,7), (15744480,7), (16235520,7), (7576800,7), (11906400,7), (15153600,7), (473536,6), (11545952,6)] iw37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_0 : ((states37.drop 0).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_3 : ((states37.drop 3).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_6 : ((states37.drop 6).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_9 : ((states37.drop 9).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_12 : ((states37.drop 12).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_15 : ((states37.drop 15).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_18 : ((states37.drop 18).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_21 : ((states37.drop 21).take 3).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_24 : (states37.drop 24).all search37 = true := by decide +kernel
lemma closed37 : states37.all search37 = true := by
  apply all_first states37 search37 3 part37_0
  apply all_next states37 search37 3 3 part37_3
  apply all_next states37 search37 6 3 part37_6
  apply all_next states37 search37 9 3 part37_9
  apply all_next states37 search37 12 3 part37_12
  apply all_next states37 search37 15 3 part37_15
  apply all_next states37 search37 18 3 part37_18
  apply all_next states37 search37 21 3 part37_21
  exact part37_24
lemma lower37 : SubRefute 16236000 8 := prove_submat metadata37 (ball_cons lower8 (ball_cons lower16 (ball_cons lower30 (ball_cons lower34 (ball_cons lower35 (ball_cons lower36 (ball_cons lower3 (ball_cons lower14 ball_nil)))))))) closed37

def iw38 : List W := [
  ⟨0x7, 0xfff, 0x1041041041041, 0xfbe, 0x1041041041fbe, 0x40, 0x0, 0x40⟩,
  ⟨0xe0, 0x3ffff000, 0x0, 0x3ffff000, 0x3ffff000, 0x40, 0x0, 0x40⟩,
  ⟨0x1c00, 0xfc0000000, 0x6186186186186, 0xe40000000, 0x6186e46186186, 0x1, 0x0, 0x1⟩,
  ⟨0x38000, 0xfff000000000, 0x8208208208208, 0xdf7000000000, 0x8df7208208208, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0x3f000000000000, 0x30c30c30c30c30, 0xf000000000000, 0xfc30c30c30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108421, 0x3ffc003f03f, 0x10410410410410, 0x2fbc002f02f, 0x1042fbd042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0xfc0000fc0000, 0x238e38e38e38e3, 0x700000700000, 0x237238e37238e3, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0x3f00003f000fc0, 0xc30c30c30c30c, 0x33000033000cc0, 0x3330c33330cccc, 0x0, 0x0, 0x0⟩]
abbrev search38 (s : St) : Bool := !noptF 7576807 4293861 3282946 0x3fffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states38 : List St := (iw38.sublists.filter (okRoot 0x3fffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata38 : checkNode 7576807 4293861 3282946 0x3fffffffffffff 0x820 0x860 7 [(7569639,7), (7576576,6)] iw38 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed38 : states38.all search38 = true := by decide +kernel
lemma lower38 : SubRefute 7576807 7 := prove_submat metadata38 (ball_cons lower24 (ball_cons lower29 ball_nil)) closed38

def iw39 : List W := [
  ⟨0xb, 0x3f, 0x30c30c30c30c3, 0x3c, 0x30c30c30c30fc, 0x40, 0x0, 0x40⟩,
  ⟨0x160, 0x3ffc0, 0x4104104104104, 0x3bec0, 0x410410413bec4, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0x3ffc0000, 0x8208208208208, 0x37dc0000, 0x8208237dc8208, 0x1, 0x0, 0x1⟩,
  ⟨0x58000, 0xffffc0000000, 0x0, 0xffffc0000000, 0xffffc0000000, 0x40, 0x0, 0x40⟩,
  ⟨0xb00000, 0x3f000000000000, 0x30c30c30c30c30, 0xf000000000000, 0xfc30c30c30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108421, 0xfc0fc0fff, 0x10410410410410, 0xbc0bc0bef, 0x10410bd0bd0bef, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0x3f00003f000, 0x29a69a69a69a69, 0x16000016000, 0x29a56a69a56a69, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0x3ffc003f000000, 0x6186186186186, 0x39e40039000000, 0x39e461b9186186, 0x0, 0x0, 0x0⟩]
abbrev search39 (s : St) : Bool := !noptF 11906411 8758369 3148042 0x3fffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states39 : List St := (iw39.sublists.filter (okRoot 0x3fffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata39 : checkNode 11906411 8758369 3148042 0x3fffffffffffff 0x820 0x860 7 [(11895147,7), (11545952,6)] iw39 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed39 : states39.all search39 = true := by decide +kernel
lemma lower39 : SubRefute 11906411 7 := prove_submat metadata39 (ball_cons lower25 (ball_cons lower14 ball_nil)) closed39

def iw40 : List W := [
  ⟨0xe, 0x7f, 0x60c183060c183, 0x7c, 0x60c183060c1fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0x1fff80, 0x8102040810204, 0x1efd80, 0x81020409efd84, 0x0, 0x0, 0x0⟩,
  ⟨0x3800, 0xfe00000, 0x3060c183060c18, 0xce00000, 0x3060c18ce60c18, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0x3fff0000000, 0x40810204081020, 0x2fdf0000000, 0x4082fdf4081020, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0xfffc0000000000, 0x81020408102040, 0x7efc0000000000, 0x7efe0408102040, 0x1, 0x0, 0x1⟩,
  ⟨0x210842, 0x7f0003f80, 0x93264c993264c9, 0x360001b00, 0x93264b69325b49, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0x1fc00001fc07f, 0x60c183060c1830, 0x13c000013c04f, 0x613d830613d84f, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0xfe03f80fe00000, 0xc183060c18306, 0xf203c80f200000, 0xf21bc86f218306, 0x0, 0x0, 0x0⟩]
abbrev search40 (s : St) : Bool := !noptF 15153614 12918980 2234634 0xffffffffffffff 0x20 7 s.ls s.pz s.ws
abbrev states40 : List St := (iw40.sublists.filter (okRoot 0xffffffffffffff 0x20 0x1f 7)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata40 : checkNode 15153614 12918980 2234634 0xffffffffffffff 0x20 0x1f 7 [(473550,8)] iw40 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed40 : states40.all search40 = true := by decide +kernel
lemma lower40 : SubRefute 15153614 7 := prove_submat metadata40 (ball_cons lower4 ball_nil) closed40

def iw41 : List W := [
  ⟨0xf, 0xffff, 0x30303030303030303030303, 0xfcfc, 0x3030303030303030303fcfc, 0x41040000000000041040000000000000001000000, 0x0, 0x41040000000000041040000000000000001000000⟩,
  ⟨0x1e0, 0xffffff0000, 0x40404040404040404040404, 0xfbfbfb0000, 0x4040404040404fbfbfb0404, 0x41041040000000001040000000040001041000000000000040000, 0x0, 0x41041040000000001040000000040001041000000000000040000⟩,
  ⟨0x3c00, 0xffff0000000000, 0x181818181818181818181818, 0xe7e70000000000, 0x1818181818e7e71818181818, 0x41040001040000000001041000000001000041000000000001000, 0x0, 0x41040001040000000001041000000001000041000000000001000⟩,
  ⟨0x78000, 0xffffff00000000000000, 0x202020202020202020202020, 0xdfdfdf00000000000000, 0x2020dfdfdf20202020202020, 0x1001001000000000000041001000040040040000000000040, 0x0, 0x1001001000000000000041001000040040040000000000040⟩,
  ⟨0xf00000, 0xffff00000000000000000000, 0xc0c0c0c0c0c0c0c0c0c0c0c0, 0x3f3f00000000000000000000, 0x3f3fc0c0c0c0c0c0c0c0c0c0, 0x40041000000000000000000040001001040000040000001, 0x0, 0x40041000000000000000000040001001040000040000001⟩,
  ⟨0x108421, 0xff00ff0000ff00ff, 0x404040404040404040404040, 0xbf00bf0000bf00bf, 0x40404040bf40bf4040bf40bf, 0x40000040041040001001000040000000000000001000040000000, 0x0, 0x40000040041040001001000040000000000000001000040000000⟩,
  ⟨0x210842, 0xff00000000ff000000, 0x898989898989898989898989, 0x760000000076000000, 0x898989768989898976898989, 0x1001000000000000000000000000000000000000000000000000, 0x0, 0x1001000000000000000000000000000000000000000000000000⟩,
  ⟨0x421084, 0xff0000000000ff0000ff00, 0x303030303030303030303030, 0xcf0000000000cf0000cf00, 0x30cf3030303030cf3030cf30, 0x1000001000000040001000000000000000040000000000, 0x0, 0x1000001000000040001000000000000000040000000000⟩,
  ⟨0x842108, 0xff00ff0000ff000000000000, 0x60606060606060606060606, 0xf900f90000f9000000000000, 0xf906f90606f9060606060606, 0x40000000000040040001000000000000000000001000000000, 0x0, 0x40000000000040040001000000000000000000001000000000⟩]
abbrev search41 (s : St) : Bool := !noptF 16236015 12952805 3283210 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
abbrev states41 : List St := (iw41.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249248e38e38e38e38e38e38e38e38e38e28a28a1861861 10)).map (fun l => ⟨0, Nat.sub 0x9249249249248e38e38e38e38e38e38e38e38e38e28a28a1861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata41 : checkNode 16236015 12952805 3283210 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249248e38e38e38e38e38e38e38e38e38e28a28a1861861 10 [(507375,9), (15744495,9), (16220655,9), (16235535,9), (16236000,9), (473550,8), (7576807,8), (11906411,8), (15153614,8), (15855,7), (492015,7), (15729135,7), (506895,7), (15744015,7), (16220175,7), (507360,7), (15744480,7), (16235520,7), (11545963,7), (14694862,7), (7569639,7), (11895147,7), (15139278,7), (7576583,7), (15153166,7), (7576800,7), (11906400,7), (15153600,7), (14798,6), (459214,6), (11534699,6), (473102,6), (13644813,6), (7569415,6), (14057485,6), (15138830,6)] iw41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_0 : ((states41.drop 0).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_1 : ((states41.drop 1).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_2 : ((states41.drop 2).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_3 : ((states41.drop 3).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_4 : ((states41.drop 4).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_5 : ((states41.drop 5).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_6 : ((states41.drop 6).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_7 : ((states41.drop 7).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_8 : ((states41.drop 8).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_9 : ((states41.drop 9).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_10 : ((states41.drop 10).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_11 : ((states41.drop 11).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_12 : ((states41.drop 12).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_13 : ((states41.drop 13).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_14 : ((states41.drop 14).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_15 : ((states41.drop 15).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_16 : ((states41.drop 16).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_17 : ((states41.drop 17).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_18 : ((states41.drop 18).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_19 : ((states41.drop 19).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_20 : ((states41.drop 20).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_21 : ((states41.drop 21).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_22 : ((states41.drop 22).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_23 : ((states41.drop 23).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_24 : ((states41.drop 24).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_25 : ((states41.drop 25).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_26 : ((states41.drop 26).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_27 : ((states41.drop 27).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_28 : ((states41.drop 28).take 1).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_29 : (states41.drop 29).all search41 = true := by decide +kernel
lemma closed41 : states41.all search41 = true := by
  apply all_first states41 search41 1 part41_0
  apply all_next states41 search41 1 1 part41_1
  apply all_next states41 search41 2 1 part41_2
  apply all_next states41 search41 3 1 part41_3
  apply all_next states41 search41 4 1 part41_4
  apply all_next states41 search41 5 1 part41_5
  apply all_next states41 search41 6 1 part41_6
  apply all_next states41 search41 7 1 part41_7
  apply all_next states41 search41 8 1 part41_8
  apply all_next states41 search41 9 1 part41_9
  apply all_next states41 search41 10 1 part41_10
  apply all_next states41 search41 11 1 part41_11
  apply all_next states41 search41 12 1 part41_12
  apply all_next states41 search41 13 1 part41_13
  apply all_next states41 search41 14 1 part41_14
  apply all_next states41 search41 15 1 part41_15
  apply all_next states41 search41 16 1 part41_16
  apply all_next states41 search41 17 1 part41_17
  apply all_next states41 search41 18 1 part41_18
  apply all_next states41 search41 19 1 part41_19
  apply all_next states41 search41 20 1 part41_20
  apply all_next states41 search41 21 1 part41_21
  apply all_next states41 search41 22 1 part41_22
  apply all_next states41 search41 23 1 part41_23
  apply all_next states41 search41 24 1 part41_24
  apply all_next states41 search41 25 1 part41_25
  apply all_next states41 search41 26 1 part41_26
  apply all_next states41 search41 27 1 part41_27
  apply all_next states41 search41 28 1 part41_28
  exact part41_29
lemma lower41 : SubRefute 16236015 10 := prove_submat metadata41 (ball_cons lower9 (ball_cons lower20 (ball_cons lower28 (ball_cons lower33 (ball_cons lower37 (ball_cons lower4 (ball_cons lower38 (ball_cons lower39 (ball_cons lower40 (ball_cons lower5 (ball_cons lower6 (ball_cons lower11 (ball_cons lower7 (ball_cons lower13 (ball_cons lower23 (ball_cons lower8 (ball_cons lower16 (ball_cons lower30 (ball_cons lower17 (ball_cons lower19 (ball_cons lower24 (ball_cons lower25 (ball_cons lower27 (ball_cons lower31 (ball_cons lower32 (ball_cons lower34 (ball_cons lower35 (ball_cons lower36 (ball_cons lower0 (ball_cons lower1 (ball_cons lower10 (ball_cons lower2 (ball_cons lower12 (ball_cons lower21 (ball_cons lower22 (ball_cons lower26 ball_nil)))))))))))))))))))))))))))))))))))) closed41

def iw42 : List W := [
  ⟨0x360, 0x3fff, 0x3060c183, 0x3e7c, 0x3060fe7c, 0x0, 0x0, 0x0⟩,
  ⟨0x6c00, 0xfffc000, 0xc183060c, 0xe7cc000, 0xce7cc60c, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0x7f0000000, 0x70e1c3870, 0xf0000000, 0xfe1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0x1fc07f, 0x102040810, 0x1bc06f, 0x1021bc86f, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0x3f80, 0x244891224, 0x2d80, 0x244892da4, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x7ffe00000, 0x10204081, 0x7efc00000, 0x7efc04081, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0x4a952a54a, 0x0, 0x4a952a54a, 0x1, 0x0, 0x1⟩]
abbrev search42 (s : St) : Bool := !noptF 28340064 8397920 19942144 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states42 : List St := (iw42.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata42 : checkNode 28340064 8397920 19942144 0x7ffffffff 0x20 0x20 6 [(11545952,6)] iw42 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed42 : states42.all search42 = true := by decide +kernel
lemma lower42 : SubRefute 28340064 6 := prove_submat metadata42 (ball_cons lower14 ball_nil) closed42

def iw43 : List W := [
  ⟨0x3e0, 0xffffff, 0x3030303030303, 0xfcfcfc, 0x3030303fcfcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0xffff000000, 0x1c1c1c1c1c1c1c, 0xe3e3000000, 0x1c1ce3e31c1c1c, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0xff0000ff, 0x20202020202020, 0xdf0000df, 0x202020df2020df, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xff00, 0x44444444444444, 0xbb00, 0x4444444444bb44, 0x40, 0x0, 0x40⟩,
  ⟨0x401080, 0xff0000ff0000, 0x8080808080808, 0xf70000f70000, 0x8f70808f70808, 0x1, 0x0, 0x1⟩,
  ⟨0x802100, 0xff00ff00000000, 0x1010101010101, 0xfe00fe00000000, 0xfe01fe01010101, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0x92929292929292, 0x0, 0x92929292929292, 0x40, 0x0, 0x40⟩]
abbrev search43 (s : St) : Bool := !noptF 32538592 12592352 19946240 0xffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states43 : List St := (iw43.sublists.filter (okRoot 0xffffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata43 : checkNode 32538592 12592352 19946240 0xffffffffffffff 0x820 0x860 7 [(28340064,7), (13645216,6)] iw43 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed43 : states43.all search43 = true := by decide +kernel
lemma lower43 : SubRefute 32538592 7 := prove_submat metadata43 (ball_cons lower42 (ball_cons lower15 ball_nil)) closed43

def iw44 : List W := [
  ⟨0x1d, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0xaaaaaaaaa, 0x0, 0xaaaaaaaaa, 0x1, 0x0, 0x1⟩]
abbrev search44 (s : St) : Bool := !noptF 30438429 12592133 17846296 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states44 : List St := (iw44.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata44 : checkNode 30438429 12592133 17846296 0xfffffffff 0x20 0x20 6 [(13644813,6)] iw44 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed44 : states44.all search44 = true := by decide +kernel
lemma lower44 : SubRefute 30438429 6 := prove_submat metadata44 (ball_cons lower12 ball_nil) closed44

def iw45 : List W := [
  ⟨0x3a0, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0xaaaaaaaaa, 0x0, 0xaaaaaaaaa, 0x1, 0x0, 0x1⟩]
abbrev search45 (s : St) : Bool := !noptF 30439328 12592288 17847040 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states45 : List St := (iw45.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata45 : checkNode 30439328 12592288 17847040 0xfffffffff 0x20 0x20 6 [(13645216,6)] iw45 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed45 : states45.all search45 = true := by decide +kernel
lemma lower45 : SubRefute 30439328 6 := prove_submat metadata45 (ball_cons lower15 ball_nil) closed45

def iw46 : List W := [
  ⟨0x3c0, 0x3fff, 0x3060c183, 0x3e7c, 0x3060fe7c, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0x1fc000, 0x1c3870e1c, 0x18c000, 0x1c398ce1c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0x7f, 0x244891224, 0x5b, 0x24489125b, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0xfe03f80, 0x81020408, 0xee03b80, 0x8ee23b88, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x7f01fc000, 0x10204081, 0x7e01f8000, 0x7e03f8081, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0x52a54a952, 0x0, 0x52a54a952, 0x1, 0x0, 0x1⟩]
abbrev search46 (s : St) : Bool := !noptF 31488960 12591296 18897664 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states46 : List St := (iw46.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata46 : checkNode 31488960 12591296 18897664 0x7ffffffff 0x20 0x20 6 [(14694848,6)] iw46 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed46 : states46.all search46 = true := by decide +kernel
lemma lower46 : SubRefute 31488960 6 := prove_submat metadata46 (ball_cons lower18 ball_nil) closed46

def iw47 : List W := [
  ⟨0x2e0, 0x1fffff, 0x10204081, 0x1fbf7e, 0x103fbf7e, 0x0, 0x0, 0x0⟩,
  ⟨0x5c00, 0xfe00000, 0xe1c3870e, 0xe200000, 0xee23870e, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7f0000000, 0x70e1c3870, 0xf0000000, 0xfe1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0xfe0007f, 0x102040810, 0xde0006f, 0x10de4086f, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0x3f80, 0x224489122, 0x2e80, 0x22448aea2, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0x7f01fc000, 0x40810204, 0x7b01ec000, 0x7b09ec204, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0x4993264c9, 0x0, 0x4993264c9, 0x0, 0x0, 0x0⟩]
abbrev search47 (s : St) : Bool := !noptF 24141536 4195552 19945984 0x7ffffffff 0x0 5 s.ls s.pz s.ws
abbrev states47 : List St := (iw47.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata47 : checkNode 24141536 4195552 19945984 0x7ffffffff 0x0 0x0 5 [] iw47 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed47 : states47.all search47 = true := by decide +kernel
lemma lower47 : SubRefute 24141536 5 := prove_submat metadata47 ball_nil closed47

def iw48 : List W := [
  ⟨0x7, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x200802, 0x0, 0x9ce73, 0x0, 0x9ce73, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0xf83e0, 0x21084, 0xd8360, 0xd9364, 0x0, 0x0, 0x0⟩]
abbrev search48 (s : St) : Bool := !noptF 7347207 4195333 3151874 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states48 : List St := (iw48.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata48 : checkNode 7347207 4195333 3151874 0xfffff 0x0 0x0 4 [] iw48 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed48 : states48.all search48 = true := by decide +kernel
lemma lower48 : SubRefute 7347207 4 := prove_submat metadata48 ball_nil closed48

def iw49 : List W := [
  ⟨0x15, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0x5400, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1500000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩]
abbrev search49 (s : St) : Bool := !noptF 22041621 4195333 17846288 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states49 : List St := (iw49.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata49 : checkNode 22041621 4195333 17846288 0xfffff 0x0 0x0 4 [] iw49 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed49 : states49.all search49 = true := by decide +kernel
lemma lower49 : SubRefute 22041621 4 := prove_submat metadata49 ball_nil closed49

def iw50 : List W := [
  ⟨0x17, 0x3ffff, 0xc06030180c0603, 0x3f9fc, 0xc06030180ff9fc, 0x1, 0x0, 0x1⟩,
  ⟨0x2e0, 0x1ffffffc0000, 0x100804020100804, 0x1fbfdfec0000, 0x1009fbfdfec0804, 0x1040, 0x0, 0x1040⟩,
  ⟨0x5c00, 0x3fe00000000000, 0xe070381c0e07038, 0x38e00000000000, 0xe38e381c0e07038, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7fc0000000000000, 0x70381c0e070381c0, 0xfc0000000000000, 0xff81c0e070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0x3fe00007fc01ff, 0x1008040201008040, 0x37e00006fc01bf, 0x1037e40206fc81bf, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0xff8000000, 0x225128944a251289, 0xbb0000000, 0x2251289bb2251289, 0x1000, 0x0, 0x1000⟩,
  ⟨0x401084, 0x7fc01ff00003fe00, 0x402010080402010, 0x7bc01ef00003de00, 0x7bc21ef08043de10, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x0, 0x49a4d269349a4d26, 0x0, 0x49a4d269349a4d26, 0x40, 0x0, 0x40⟩]
abbrev search50 (s : St) : Bool := !noptF 24141559 4195557 19946002 0x7fffffffffffffff 0x20820 6 s.ls s.pz s.ws
abbrev states50 : List St := (iw50.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 6)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata50 : checkNode 24141559 4195557 19946002 0x7fffffffffffffff 0x20820 0x21860 6 [(24141536,6), (7347207,5), (22041621,5)] iw50 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed50 : states50.all search50 = true := by decide +kernel
lemma lower50 : SubRefute 24141559 6 := prove_submat metadata50 (ball_cons lower47 (ball_cons lower48 (ball_cons lower49 ball_nil))) closed50

def iw51 : List W := [
  ⟨0x1b, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x360, 0x3ffffc00, 0x60180601806018, 0x3e7f9c00, 0x6018063e7f9c18, 0x0, 0x0, 0x0⟩,
  ⟨0x6c00, 0x3ffffc0000000, 0x180601806018060, 0x39fe7c0000000, 0x1839fe7c6018060, 0x1, 0x0, 0x1⟩,
  ⟨0x1b00000, 0xffc000000000000, 0xe0380e0380e0380, 0x1fc000000000000, 0x1ff80e0380e0380, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0xffc00fffff, 0x200802008020080, 0xdfc00dff7f, 0x20080dfc80dff7f, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0x3ff00000, 0x485214852148521, 0x2de00000, 0x48521486de48521, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xfffff0000000000, 0x280a0280a0280a, 0xfd7f50000000000, 0xfd7f50280a0280a, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x0, 0x952549525495254, 0x0, 0x952549525495254, 0x1, 0x0, 0x1⟩]
abbrev search51 (s : St) : Bool := !noptF 28340091 8397921 19942170 0xfffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states51 : List St := (iw51.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata51 : checkNode 28340091 8397921 19942170 0xfffffffffffffff 0x20 0x20 6 [(11534699,6)] iw51 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed51 : states51.all search51 = true := by decide +kernel
lemma lower51 : SubRefute 28340091 6 := prove_submat metadata51 (ball_cons lower10 ball_nil) closed51

def iw52 : List W := [
  ⟨0x1d, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x3a0, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x1, 0x0, 0x1⟩,
  ⟨0x7400, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0xff0000ff00ff00, 0x1010101010101010, 0xef0000ef00ef00, 0x10ef1010ef10ef10, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xff00ff0000000000, 0x505050505050505, 0xfa00fa0000000000, 0xfa05fa0505050505, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0x0, 0x0⟩]
abbrev search52 (s : St) : Bool := !noptF 30439357 12592293 17847064 0xffffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states52 : List St := (iw52.sublists.filter (okRoot 0xffffffffffffffff 0x20 0x1f 6)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata52 : checkNode 30439357 12592293 17847064 0xffffffffffffffff 0x20 0x1f 6 [(30438429,7)] iw52 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed52 : states52.all search52 = true := by decide +kernel
lemma lower52 : SubRefute 30439357 6 := prove_submat metadata52 (ball_cons lower44 ball_nil) closed52

def iw53 : List W := [
  ⟨0x1e, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0x3ffffc00, 0x60180601806018, 0x3e7f9c00, 0x6018063e7f9c18, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0xffc0000000, 0x380e0380e0380e0, 0xc7c0000000, 0x380e0c7ce0380e0, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0xfffff0000000000, 0xc0300c0300c0300, 0x3fcff0000000000, 0x3fcffc0300c0300, 0x1, 0x0, 0x1⟩,
  ⟨0x200842, 0xffc00, 0x485214852148521, 0xb7800, 0x4852148521b7921, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0x3ff003ff003ff, 0x100401004010040, 0x3bf003bf003bf, 0x103bf103bf103bf, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xffc00ffc0000000, 0x280a0280a0280a, 0xfd400fd40000000, 0xfd40afd40a0280a, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x0, 0xa5294a5294a5294, 0x0, 0xa5294a5294a5294, 0x1, 0x0, 0x1⟩]
abbrev search53 (s : St) : Bool := !noptF 31488990 12591300 18897690 0xfffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states53 : List St := (iw53.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata53 : checkNode 31488990 12591300 18897690 0xfffffffffffffff 0x20 0x20 6 [(14798,6)] iw53 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed53 : states53.all search53 = true := by decide +kernel
lemma lower53 : SubRefute 31488990 6 := prove_submat metadata53 (ball_cons lower0 ball_nil) closed53

def iw54 : List W := [
  ⟨0x1f, 0xffff, 0x7070707070707, 0xf8f8, 0x707070707f8f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0xffffff0000, 0x18181818181818, 0xe7e7e70000, 0x1818e7e7e71818, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0xff0000ff00ff, 0x0, 0xff0000ff00ff, 0xff0000ff00ff, 0x1, 0x0, 0x1⟩,
  ⟨0x842, 0xff000000, 0x21212121212121, 0xde000000, 0x212121de212121, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xff0000ff00, 0x40404040404040, 0xbf0000bf00, 0x4040bf4040bf40, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xff000000000000, 0xa0a0a0a0a0a0a, 0xf5000000000000, 0xf50a0a0a0a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x4210, 0x0, 0x94949494949494, 0x0, 0x94949494949494, 0x1, 0x0, 0x1⟩]
abbrev search54 (s : St) : Bool := !noptF 32767 9445 23322 0xffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states54 : List St := (iw54.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata54 : checkNode 32767 9445 23322 0xffffffffffffff 0x20 0x20 6 [(14798,6)] iw54 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed54 : states54.all search54 = true := by decide +kernel
lemma lower54 : SubRefute 32767 6 := prove_submat metadata54 (ball_cons lower0 ball_nil) closed54

def iw55 : List W := [
  ⟨0x1f, 0xffff, 0x7070707070707, 0xf8f8, 0x707070707f8f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0xffffff0000, 0x18181818181818, 0xe7e7e70000, 0x1818e7e7e71818, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x100021, 0xff00ff, 0x20202020202020, 0xdf00df, 0x20202020df20df, 0x0, 0x0, 0x0⟩,
  ⟨0x200042, 0xff000000, 0x41414141414141, 0xbe000000, 0x414141be414141, 0x0, 0x0, 0x0⟩,
  ⟨0x400084, 0xffff0000ff00, 0x0, 0xffff0000ff00, 0xffff0000ff00, 0x1, 0x0, 0x1⟩,
  ⟨0x800108, 0xff000000000000, 0xa0a0a0a0a0a0a, 0xf5000000000000, 0xf50a0a0a0a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x1000210, 0x0, 0x94949494949494, 0x0, 0x94949494949494, 0x1, 0x0, 0x1⟩]
abbrev search55 (s : St) : Bool := !noptF 32506879 12583141 19923738 0xffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states55 : List St := (iw55.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata55 : checkNode 32506879 12583141 19923738 0xffffffffffffff 0x20 0x20 6 [(11534699,6)] iw55 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed55 : states55.all search55 = true := by decide +kernel
lemma lower55 : SubRefute 32506879 6 := prove_submat metadata55 (ball_cons lower10 ball_nil) closed55

def iw56 : List W := [
  ⟨0x1f, 0x3ffff, 0xe070381c0e07, 0x3f1f8, 0xe070381ff1f8, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0xffffc0000, 0x70381c0e07038, 0xe3f1c0000, 0x7038e3f1c7038, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0x3ffff000000000, 0x381c0e070381c0, 0x7e3f000000000, 0x7e3fe070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x7fc01ff, 0x8040201008040, 0x6fc01bf, 0x8040206fc81bf, 0x0, 0x0, 0x0⟩,
  ⟨0x200802, 0x0, 0x1128944a251289, 0x0, 0x1128944a251289, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0x1ff00003fe00, 0x2010080402010, 0x1ef00003de00, 0x21ef08043de10, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0x3fe00ff8000000, 0x402010080402, 0x3fa00fe8000000, 0x3fa02fe8080402, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0x24924924924924, 0x0, 0x24924924924924, 0x1, 0x0, 0x1⟩]
abbrev search56 (s : St) : Bool := !noptF 32537631 12592133 19945498 0x3fffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states56 : List St := (iw56.sublists.filter (okRoot 0x3fffffffffffff 0x20 0x1f 6)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata56 : checkNode 32537631 12592133 19945498 0x3fffffffffffff 0x20 0x1f 6 [(15744015,7)] iw56 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed56 : states56.all search56 = true := by decide +kernel
lemma lower56 : SubRefute 32537631 6 := prove_submat metadata56 (ball_cons lower13 ball_nil) closed56

def iw57 : List W := [
  ⟨0x1e, 0xff, 0x7070707, 0xf8, 0x70707f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0xffff00, 0x18181818, 0xe7e700, 0x18e7e718, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0xff000000, 0xe0e0e0e0, 0x1f000000, 0x1fe0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0xff00, 0x21212121, 0xde00, 0x2121de21, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xff00ff, 0x40404040, 0xbf00bf, 0x40bf40bf, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xff000000, 0xa0a0a0a, 0xf5000000, 0xf50a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x4210, 0x0, 0x94949494, 0x0, 0x94949494, 0x0, 0x0, 0x0⟩]
abbrev search57 (s : St) : Bool := !noptF 31710 8388 23322 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states57 : List St := (iw57.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata57 : checkNode 31710 8388 23322 0xffffffff 0x0 0x0 5 [] iw57 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed57 : states57.all search57 = true := by decide +kernel
lemma lower57 : SubRefute 31710 5 := prove_submat metadata57 ball_nil closed57

def iw58 : List W := [
  ⟨0x1b, 0xff, 0x7070707, 0xf8, 0x70707f8, 0x0, 0x0, 0x0⟩,
  ⟨0x360, 0xffff00, 0x18181818, 0xe7e700, 0x18e7e718, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0xff000000, 0xe0e0e0e0, 0x1f000000, 0x1fe0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x100021, 0xffff, 0x20202020, 0xdfdf, 0x2020dfdf, 0x0, 0x0, 0x0⟩,
  ⟨0x200042, 0xff0000, 0x41414141, 0xbe0000, 0x41be4141, 0x0, 0x0, 0x0⟩,
  ⟨0x800108, 0xff000000, 0xa0a0a0a, 0xf5000000, 0xf50a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x1000210, 0x0, 0x94949494, 0x0, 0x94949494, 0x0, 0x0, 0x0⟩]
abbrev search58 (s : St) : Bool := !noptF 28312443 8388705 19923738 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states58 : List St := (iw58.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata58 : checkNode 28312443 8388705 19923738 0xffffffff 0x0 0x0 5 [] iw58 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed58 : states58.all search58 = true := by decide +kernel
lemma lower58 : SubRefute 28312443 5 := prove_submat metadata58 ball_nil closed58

def iw59 : List W := [
  ⟨0x19, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x6400, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0xffc00, 0x8421, 0xf7800, 0xf7821, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search59 (s : St) : Bool := !noptF 26240025 8397825 17842200 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states59 : List St := (iw59.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata59 : checkNode 26240025 8397825 17842200 0xfffff 0x0 0x0 4 [] iw59 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed59 : states59.all search59 = true := by decide +kernel
lemma lower59 : SubRefute 26240025 4 := prove_submat metadata59 ball_nil closed59

def iw60 : List W := [
  ⟨0x1c, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x7000, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0xf83e0, 0x8421, 0xf03c0, 0xf07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0xd6b5a, 0x0, 0xd6b5a, 0x0, 0x0, 0x0⟩]
abbrev search60 (s : St) : Bool := !noptF 29388828 12591108 16797720 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states60 : List St := (iw60.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata60 : checkNode 29388828 12591108 16797720 0xfffff 0x0 0x0 4 [] iw60 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed60 : states60.all search60 = true := by decide +kernel
lemma lower60 : SubRefute 29388828 4 := prove_submat metadata60 ball_nil closed60

def iw61 : List W := [
  ⟨0x2a0, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0x5400, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1500000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩]
abbrev search61 (s : St) : Bool := !noptF 22042272 4195488 17846784 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states61 : List St := (iw61.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata61 : checkNode 22042272 4195488 17846784 0xfffff 0x0 0x0 4 [] iw61 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed61 : states61.all search61 = true := by decide +kernel
lemma lower61 : SubRefute 22042272 4 := prove_submat metadata61 ball_nil closed61

def iw62 : List W := [
  ⟨0x320, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x6400, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xffc00, 0x8421, 0xf7800, 0xf7821, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search62 (s : St) : Bool := !noptF 26240800 8397856 17842944 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states62 : List St := (iw62.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata62 : checkNode 26240800 8397856 17842944 0xfffff 0x0 0x0 4 [] iw62 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed62 : states62.all search62 = true := by decide +kernel
lemma lower62 : SubRefute 26240800 4 := prove_submat metadata62 ball_nil closed62

def iw63 : List W := [
  ⟨0x380, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x7000, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x401080, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xf83e0, 0x8421, 0xf03c0, 0xf07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0x0, 0xd6b5a, 0x0, 0xd6b5a, 0x0, 0x0, 0x0⟩]
abbrev search63 (s : St) : Bool := !noptF 29389696 12591232 16798464 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states63 : List St := (iw63.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata63 : checkNode 29389696 12591232 16798464 0xfffff 0x0 0x0 4 [] iw63 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed63 : states63.all search63 = true := by decide +kernel
lemma lower63 : SubRefute 29389696 4 := prove_submat metadata63 ball_nil closed63

def iw64 : List W := [
  ⟨0x7, 0x3ff, 0x42108421, 0x3de, 0x421087de, 0x0, 0x0, 0x0⟩,
  ⟨0xe0, 0x1fffc00, 0x0, 0x1fffc00, 0x1fffc00, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0x3e000000, 0x18c6318c6, 0x32000000, 0x1b26318c6, 0x0, 0x0, 0x0⟩,
  ⟨0x700000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0x3e007c1f, 0x210842108, 0x2e005c17, 0x22e845d17, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0xf8000, 0x4e739ce73, 0x60000, 0x4e7364e73, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0x7c1f003e0, 0x108421084, 0x6c1b00360, 0x6c9b21364, 0x0, 0x0, 0x0⟩]
abbrev search64 (s : St) : Bool := !noptF 7347431 4195557 3151874 0x7ffffffff 0x0 5 s.ls s.pz s.ws
abbrev states64 : List St := (iw64.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata64 : checkNode 7347431 4195557 3151874 0x7ffffffff 0x0 0x0 5 [] iw64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed64 : states64.all search64 = true := by decide +kernel
lemma lower64 : SubRefute 7347431 5 := prove_submat metadata64 ball_nil closed64

def iw65 : List W := [
  ⟨0xd, 0xff, 0x11111111, 0xee, 0x111111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x1a0, 0xff00, 0x22222222, 0xdd00, 0x2222dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xff0000, 0x44444444, 0xbb0000, 0x44bb4444, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0xf0f0f, 0x88888888, 0x70707, 0x88878787, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0xf00f0f0, 0x44444444, 0xb00b0b0, 0x4b44b4b4, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xf0f00000, 0x33333333, 0xc0c00000, 0xc3c33333, 0x0, 0x0, 0x0⟩]
abbrev search65 (s : St) : Bool := !noptF 13645229 12592293 1052936 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states65 : List St := (iw65.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata65 : checkNode 13645229 12592293 1052936 0xffffffff 0x0 0x0 5 [] iw65 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed65 : states65.all search65 = true := by decide +kernel
lemma lower65 : SubRefute 13645229 5 := prove_submat metadata65 ball_nil closed65

def iw66 : List W := [
  ⟨0x1f, 0x3fffff, 0x700e01c0380700e01c03807, 0x3fc7f8, 0x700e01c0380700e01ffc7f8, 0x41040000040001041000000000040000000000000041040040, 0x0, 0x41040000040001041000000000040000000000000041040040⟩,
  ⟨0x3e0, 0x7fffffffc00000, 0x180300600c0180300600c018, 0x7e7fcff9c00000, 0x180300600c7e7fcff9c0c018, 0x1041000000000040001000001000000000000000001000, 0x0, 0x1041000000000040001000001000000000000000001000⟩,
  ⟨0x7c00, 0x1fffff80000000000000, 0xe01c0380700e01c0380700e0, 0x1c7f8f80000000000000, 0xe01c1c7f8f8e01c0380700e0, 0x1000000001000040000040000000000000000000, 0x0, 0x1000000001000040000040000000000000000000⟩,
  ⟨0x1f00000, 0x7ffffe0000000000000000000, 0x700e01c0380700e01c0380700, 0xff1fe0000000000000000000, 0xff1ffc0380700e01c0380700, 0x40000000040001000001000000000000000000, 0x0, 0x40000000040001000001000000000000000000⟩,
  ⟨0x100421, 0x3ff800001ffc007ff, 0x1002004008010020040080100, 0x37f800001bfc006ff, 0x1002004037f900201bfc806ff, 0x40001000000041000000040000000000040000040040000000, 0x0, 0x40001000000041000000040000000000040000040040000000⟩,
  ⟨0x200842, 0xffe00000000, 0x22144288510a2144288510a21, 0xbbc00000000, 0x22144288510a21bbc88510a21, 0x40041041041000000040040000000000000001000000001001000, 0x0, 0x40041041041000000040040000000000000001000000001001000⟩,
  ⟨0x401084, 0xffe000007ff000003ff800, 0x400801002004008010020040, 0xf7e000007bf000003df800, 0x40f7e100207bf080103df840, 0x1000040001000001001000000000000000040001000040000, 0x0, 0x1000040001000001001000000000000000040001000040000⟩,
  ⟨0x802108, 0x7ff001ffc0000000000000000, 0xa0140280500a0140280500a, 0x7f5001fd40000000000000000, 0x7f5015fd40500a0140280500a, 0x1000040001040000000000000000000000000001000000000000, 0x0, 0x1000040001040000000000000000000000000001000000000000⟩,
  ⟨0x1004210, 0x0, 0x4949292524a4949292524a494, 0x0, 0x4949292524a4949292524a494, 0x41000000000000001041041040000041041000000041000000001, 0x0, 0x41000000000000001041041040000041041000000041000000001⟩]
abbrev search66 (s : St) : Bool := !noptF 32538623 12592357 19946266 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states66 : List St := (iw66.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 9)).map (fun l => ⟨0, Nat.sub 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata66 : checkNode 32538623 12592357 19946266 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 9 [(15744495,9), (32538592,8), (30438429,7), (28340064,7), (30439328,7), (31488960,7), (11545963,7), (14694862,7), (24141559,7), (28340091,7), (30439357,7), (31488990,7), (15855,7), (15729135,7), (15744015,7), (15744480,7), (32767,7), (32506879,7), (32537631,7), (14798,6), (11534699,6), (13644813,6), (11545952,6), (13645216,6), (14694848,6), (31710,6), (28312443,6), (24141536,6), (22041621,5), (26240025,5), (29388828,5), (22042272,5), (26240800,5), (29389696,5), (7347431,6), (13645229,6)] iw66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_0 : ((states66.drop 0).take 1).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_1 : ((states66.drop 1).take 1).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_2 : ((states66.drop 2).take 1).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_3 : ((states66.drop 3).take 1).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_4 : (states66.drop 4).all search66 = true := by decide +kernel
lemma closed66 : states66.all search66 = true := by
  apply all_first states66 search66 1 part66_0
  apply all_next states66 search66 1 1 part66_1
  apply all_next states66 search66 2 1 part66_2
  apply all_next states66 search66 3 1 part66_3
  exact part66_4
lemma lower66 : SubRefute 32538623 9 := prove_submat metadata66 (ball_cons lower20 (ball_cons lower43 (ball_cons lower44 (ball_cons lower42 (ball_cons lower45 (ball_cons lower46 (ball_cons lower17 (ball_cons lower19 (ball_cons lower50 (ball_cons lower51 (ball_cons lower52 (ball_cons lower53 (ball_cons lower5 (ball_cons lower11 (ball_cons lower13 (ball_cons lower16 (ball_cons lower54 (ball_cons lower55 (ball_cons lower56 (ball_cons lower0 (ball_cons lower10 (ball_cons lower12 (ball_cons lower14 (ball_cons lower15 (ball_cons lower18 (ball_cons lower57 (ball_cons lower58 (ball_cons lower47 (ball_cons lower49 (ball_cons lower59 (ball_cons lower60 (ball_cons lower61 (ball_cons lower62 (ball_cons lower63 (ball_cons lower64 (ball_cons lower65 ball_nil)))))))))))))))))))))))))))))))))))) closed66

def iw67 : List W := [
  ⟨0x17, 0x3fff, 0x3060c183, 0x3e7c, 0x3060fe7c, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0xfffc000, 0xc183060c, 0xe7cc000, 0xce7cc60c, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7f0000000, 0x70e1c3870, 0xf0000000, 0xfe1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x1fc07f, 0x102040810, 0x1bc06f, 0x1021bc86f, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0xfe00000, 0x2142850a1, 0xbc00000, 0x21bc850a1, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x7f0003f80, 0x40810204, 0x7b0003d80, 0x7b0813d84, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0x4a952a54a, 0x0, 0x4a952a54a, 0x1, 0x0, 0x1⟩]
abbrev search67 (s : St) : Bool := !noptF 24870935 4292613 20578322 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states67 : List St := (iw67.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata67 : checkNode 24870935 4292613 20578322 0x7ffffffff 0x20 0x20 6 [(7569415,6)] iw67 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed67 : states67.all search67 = true := by decide +kernel
lemma lower67 : SubRefute 24870935 6 := prove_submat metadata67 (ball_cons lower21 ball_nil) closed67

def iw68 : List W := [
  ⟨0x2e0, 0x3ffff, 0x41041041, 0x3efbe, 0x4107efbe, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0x3ffc0000, 0x186186186, 0x39e40000, 0x1b9e46186, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xfc0000000, 0xe38e38e38, 0x1c0000000, 0x1f8e38e38, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0xfc003f, 0x208208208, 0xdc0037, 0x208dc8237, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x3f000fc0, 0x410410410, 0x2f000bc0, 0x42f410bd0, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0xfc003f000, 0x82082082, 0xf4003d000, 0xf420bd082, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0x965965965, 0x0, 0x965965965, 0x0, 0x0, 0x0⟩]
abbrev search68 (s : St) : Bool := !noptF 24871648 4292832 20578816 0xfffffffff 0x0 5 s.ls s.pz s.ws
abbrev states68 : List St := (iw68.sublists.filter (okRoot 0xfffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata68 : checkNode 24871648 4292832 20578816 0xfffffffff 0x0 0x0 5 [] iw68 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed68 : states68.all search68 = true := by decide +kernel
lemma lower68 : SubRefute 24871648 5 := prove_submat metadata68 ball_nil closed68

def iw69 : List W := [
  ⟨0x16, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x2c0, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0xb0000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0xf83e0, 0x8421, 0xf03c0, 0xf07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x80210, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search69 (s : St) : Bool := !noptF 721622 65732 655890 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states69 : List St := (iw69.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata69 : checkNode 721622 65732 655890 0xfffff 0x0 0x0 4 [] iw69 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed69 : states69.all search69 = true := by decide +kernel
lemma lower69 : SubRefute 721622 4 := prove_submat metadata69 ball_nil closed69

def iw70 : List W := [
  ⟨0x2a0, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0xa8000, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1500000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩]
abbrev search70 (s : St) : Bool := !noptF 22708896 4227232 18481664 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states70 : List St := (iw70.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata70 : checkNode 22708896 4227232 18481664 0xfffff 0x0 0x0 4 [] iw70 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed70 : states70.all search70 = true := by decide +kernel
lemma lower70 : SubRefute 22708896 4 := prove_submat metadata70 ball_nil closed70

def iw71 : List W := [
  ⟨0x2c0, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0xb0000, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1600000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩]
abbrev search71 (s : St) : Bool := !noptF 23790272 4260032 19530240 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states71 : List St := (iw71.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata71 : checkNode 23790272 4260032 19530240 0xfffff 0x0 0x0 4 [] iw71 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed71 : states71.all search71 = true := by decide +kernel
lemma lower71 : SubRefute 23790272 4 := prove_submat metadata71 ball_nil closed71

def iw72 : List W := [
  ⟨0x17, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x41001000, 0x0, 0x41001000⟩,
  ⟨0x2e0, 0xffffff0000, 0x404040404040404, 0xfbfbfb0000, 0x40404fbfbfb0404, 0x1, 0x0, 0x1⟩,
  ⟨0xb8000, 0xffff0000000000, 0x1818181818181818, 0xe7e70000000000, 0x18e7e71818181818, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xff00000000000000, 0xe0e0e0e0e0e0e0e0, 0x1f00000000000000, 0x1fe0e0e0e0e0e0e0, 0x40000, 0x0, 0x40000⟩,
  ⟨0x108021, 0xff0000ff00ff, 0x2020202020202020, 0xdf0000df00df, 0x2020df2020df20df, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x210042, 0xff0000ff000000, 0x4141414141414141, 0xbe0000be000000, 0x41be4141be414141, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x420084, 0xff0000ff0000ff00, 0x808080808080808, 0xf70000f70000f700, 0xf70808f70808f708, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x0, 0x9696969696969696, 0x0, 0x9696969696969696, 0x40, 0x0, 0x40⟩]
abbrev search72 (s : St) : Bool := !noptF 24871671 4292837 20578834 0xffffffffffffffff 0x820820820 7 s.ls s.pz s.ws
abbrev states72 : List St := (iw72.sublists.filter (okRoot 0xffffffffffffffff 0x820820820 0x8a28a1820 7)).map (fun l => ⟨0, Nat.sub 0x8a28a1820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata72 : checkNode 24871671 4292837 20578834 0xffffffffffffffff 0x820820820 0x8a28a1820 7 [(24870935,7), (7569639,7), (24871648,6), (721622,5), (22708896,5), (23790272,5)] iw72 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed72 : states72.all search72 = true := by decide +kernel
lemma lower72 : SubRefute 24871671 7 := prove_submat metadata72 (ball_cons lower67 (ball_cons lower24 (ball_cons lower68 (ball_cons lower69 (ball_cons lower70 (ball_cons lower71 ball_nil)))))) closed72

def iw73 : List W := [
  ⟨0x1b, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xfffff80, 0x81020408, 0xefdfb80, 0x8efdfb88, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0x7f0000000, 0x70e1c3870, 0xf0000000, 0xfe1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x3fff, 0x102040810, 0x37ef, 0x1020437ef, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0x1fc000, 0x2142850a1, 0x178000, 0x2143790a1, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0x7ffe00000, 0x20408102, 0x7dfa00000, 0x7dfa08102, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0x4c993264c, 0x0, 0x4c993264c, 0x0, 0x0, 0x0⟩]
abbrev search73 (s : St) : Bool := !noptF 29196315 8749057 20447258 0x7ffffffff 0x0 5 s.ls s.pz s.ws
abbrev states73 : List St := (iw73.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata73 : checkNode 29196315 8749057 20447258 0x7ffffffff 0x0 0x0 5 [] iw73 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed73 : states73.all search73 = true := by decide +kernel
lemma lower73 : SubRefute 29196315 5 := prove_submat metadata73 ball_nil closed73

def iw74 : List W := [
  ⟨0x360, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0x3ffff000, 0x104104104, 0x3befb000, 0x13befb104, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0xfc0000000, 0xe38e38e38, 0x1c0000000, 0x1f8e38e38, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x3f03f, 0x208208208, 0x37037, 0x208237237, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0xfc0fc0, 0x410410410, 0xbc0bc0, 0x410bd0bd0, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xfff000000, 0x41041041, 0xfbe000000, 0xfbe041041, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0x9a69a69a6, 0x0, 0x9a69a69a6, 0x0, 0x0, 0x0⟩]
abbrev search74 (s : St) : Bool := !noptF 29197152 8749152 20448000 0xfffffffff 0x0 5 s.ls s.pz s.ws
abbrev states74 : List St := (iw74.sublists.filter (okRoot 0xfffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata74 : checkNode 29197152 8749152 20448000 0xfffffffff 0x0 0x0 5 [] iw74 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed74 : states74.all search74 = true := by decide +kernel
lemma lower74 : SubRefute 29197152 5 := prove_submat metadata74 ball_nil closed74

def iw75 : List W := [
  ⟨0x19, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xc8000, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0xffc00, 0x8421, 0xf7800, 0xf7821, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search75 (s : St) : Bool := !noptF 27033625 8683521 18350104 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states75 : List St := (iw75.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata75 : checkNode 27033625 8683521 18350104 0xfffff 0x0 0x0 4 [] iw75 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed75 : states75.all search75 = true := by decide +kernel
lemma lower75 : SubRefute 27033625 4 := prove_submat metadata75 ball_nil closed75

def iw76 : List W := [
  ⟨0x320, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xc8000, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xffc00, 0x8421, 0xf7800, 0xf7821, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search76 (s : St) : Bool := !noptF 27034400 8683552 18350848 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states76 : List St := (iw76.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata76 : checkNode 27034400 8683552 18350848 0xfffff 0x0 0x0 4 [] iw76 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed76 : states76.all search76 = true := by decide +kernel
lemma lower76 : SubRefute 27034400 4 := prove_submat metadata76 ball_nil closed76

def iw77 : List W := [
  ⟨0x340, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xd0000, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x1a00000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xffc00, 0x8421, 0xf7800, 0xf7821, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xb5ad6, 0x0, 0xb5ad6, 0x0, 0x0, 0x0⟩]
abbrev search77 (s : St) : Bool := !noptF 28115776 8716352 19399424 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states77 : List St := (iw77.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata77 : checkNode 28115776 8716352 19399424 0xfffff 0x0 0x0 4 [] iw77 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed77 : states77.all search77 = true := by decide +kernel
lemma lower77 : SubRefute 28115776 4 := prove_submat metadata77 ball_nil closed77

def iw78 : List W := [
  ⟨0x1b, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x41001000000, 0x0, 0x41001000000⟩,
  ⟨0x360, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0xd8000, 0x3ffffff8000000, 0x804020100804020, 0x3bfdfef8000000, 0x83bfdfef8804020, 0x1040, 0x0, 0x1040⟩,
  ⟨0x1b00000, 0x7fc0000000000000, 0x70381c0e070381c0, 0xfc0000000000000, 0xff81c0e070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0xff803ffff, 0x1008040201008040, 0xdf8037fbf, 0x1008040df9037fbf, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x210042, 0x1ff007fc0000, 0x205028140a050281, 0x17e005f80000, 0x205037e40df90281, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x840108, 0x7fffe00000000000, 0x28140a05028140a, 0x7d7ea00000000000, 0x7d7ea0a05028140a, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x0, 0x4d269349a4d26934, 0x0, 0x4d269349a4d26934, 0x41, 0x0, 0x41⟩]
abbrev search78 (s : St) : Bool := !noptF 29197179 8749153 20448026 0x7fffffffffffffff 0x820820820820 7 s.ls s.pz s.ws
abbrev states78 : List St := (iw78.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 7)).map (fun l => ⟨0, Nat.sub 0x8a28a1861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata78 : checkNode 29197179 8749153 20448026 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 7 [(11895147,7), (11534699,6), (28312443,6), (29196315,6), (29197152,6), (27033625,5), (27034400,5), (28115776,5)] iw78 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed78 : states78.all search78 = true := by decide +kernel
lemma lower78 : SubRefute 29197179 7 := prove_submat metadata78 (ball_cons lower25 (ball_cons lower10 (ball_cons lower58 (ball_cons lower73 (ball_cons lower74 (ball_cons lower75 (ball_cons lower76 (ball_cons lower77 ball_nil)))))))) closed78

def iw79 : List W := [
  ⟨0x1e, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0xfe03f80, 0x10204081, 0xfc03f00, 0x1fc07f01, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0x1fc07f, 0x204081020, 0x17c05f, 0x20417d05f, 0x0, 0x0, 0x0⟩,
  ⟨0x40108, 0x7f0000000, 0xa142850a, 0x750000000, 0x75142850a, 0x0, 0x0, 0x0⟩,
  ⟨0x80210, 0x0, 0x54a952a54, 0x0, 0x54a952a54, 0x1, 0x0, 0x1⟩]
abbrev search79 (s : St) : Bool := !noptF 984030 327876 656154 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states79 : List St := (iw79.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata79 : checkNode 984030 327876 656154 0x7ffffffff 0x20 0x20 6 [(459214,6)] iw79 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed79 : states79.all search79 = true := by decide +kernel
lemma lower79 : SubRefute 984030 6 := prove_submat metadata79 (ball_cons lower1 ball_nil) closed79

def iw80 : List W := [
  ⟨0x1e, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0xfe0007f, 0x81020408, 0xee00077, 0x8ee20477, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0x7f01fc000, 0x20408102, 0x7d01f4000, 0x7d05f4102, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0x54a952a54, 0x0, 0x54a952a54, 0x1, 0x0, 0x1⟩]
abbrev search80 (s : St) : Bool := !noptF 32440350 12910596 19529754 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states80 : List St := (iw80.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata80 : checkNode 32440350 12910596 19529754 0x7ffffffff 0x20 0x20 6 [(15138830,6)] iw80 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed80 : states80.all search80 = true := by decide +kernel
lemma lower80 : SubRefute 32440350 6 := prove_submat metadata80 (ball_cons lower26 ball_nil) closed80

def iw81 : List W := [
  ⟨0x1e, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40, 0x0, 0x40⟩,
  ⟨0xf0000, 0x1ffff8000000, 0x180c06030180c060, 0x19fcf8000000, 0x180c19fcf980c060, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7fffe00000000000, 0x6030180c06030180, 0x1fcfe00000000000, 0x1fcff80c06030180, 0x1, 0x0, 0x1⟩,
  ⟨0x210042, 0xff803fe00, 0x205028140a050281, 0xbf002fc00, 0x2050281bf206fc81, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3fe00007fc01ff, 0x804020100804020, 0x3be000077c01df, 0x83be201077c41df, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0x7fc01ff000000000, 0x28140a05028140a, 0x7d401f5000000000, 0x7d415f505028140a, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x0, 0x552a954aa552a954, 0x0, 0x552a954aa552a954, 0x0, 0x0, 0x0⟩]
abbrev search81 (s : St) : Bool := !noptF 32441310 12910788 19530522 0x7fffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states81 : List St := (iw81.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata81 : checkNode 32441310 12910788 19530522 0x7fffffffffffffff 0x820 0x820 7 [(984030,7), (32440350,7)] iw81 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed81 : states81.all search81 = true := by decide +kernel
lemma lower81 : SubRefute 32441310 7 := prove_submat metadata81 (ball_cons lower79 (ball_cons lower80 ball_nil)) closed81

def iw82 : List W := [
  ⟨0x1f, 0x3fff, 0xe1c3870e1c387, 0x3c78, 0xe1c3870e1fc78, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0x7ffffc000, 0x3060c183060c18, 0x67cf9c000, 0x3060c67cf9cc18, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xfffff800000000, 0xc183060c183060, 0x3e7cf800000000, 0x3e7cfe0c183060, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0x3f8001fc07f, 0x0, 0x3f8001fc07f, 0x3f8001fc07f, 0x40, 0x0, 0x40⟩,
  ⟨0x10042, 0x1fc000fe00000, 0x2040810204081, 0x1f8000fc00000, 0x3f8081fc04081, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0x7f0003f80, 0x40810204081020, 0x5f0002f80, 0x408105f4082fa0, 0x0, 0x0, 0x0⟩,
  ⟨0x40108, 0xfe000000000000, 0x142850a142850a, 0xea000000000000, 0xea2850a142850a, 0x0, 0x0, 0x0⟩,
  ⟨0x80210, 0x0, 0xa952a54a952a54, 0x0, 0xa952a54a952a54, 0x1, 0x0, 0x1⟩]
abbrev search82 (s : St) : Bool := !noptF 1016831 360677 656154 0xffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states82 : List St := (iw82.sublists.filter (okRoot 0xffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata82 : checkNode 1016831 360677 656154 0xffffffffffffff 0x820 0x820 7 [(492015,7), (984030,7)] iw82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed82 : states82.all search82 = true := by decide +kernel
lemma lower82 : SubRefute 1016831 7 := prove_submat metadata82 (ball_cons lower6 (ball_cons lower79 ball_nil)) closed82

def iw83 : List W := [
  ⟨0x1f, 0xffff, 0x7070707070707, 0xf8f8, 0x707070707f8f8, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xffffff0000, 0x18181818181818, 0xe7e7e70000, 0x1818e7e7e71818, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0xff00ff, 0x20202020202020, 0xdf00df, 0x20202020df20df, 0x0, 0x0, 0x0⟩,
  ⟨0x210002, 0xff000000, 0x41414141414141, 0xbe000000, 0x414141be414141, 0x40, 0x0, 0x40⟩,
  ⟨0x420004, 0xff000000ff00, 0x8080808080808, 0xf7000000f700, 0x8f7080808f708, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0xff00ff00000000, 0x2020202020202, 0xfd00fd00000000, 0xfd02fd02020202, 0x1, 0x0, 0x1⟩,
  ⟨0x1080010, 0x0, 0x94949494949494, 0x0, 0x94949494949494, 0x40, 0x0, 0x40⟩]
abbrev search83 (s : St) : Bool := !noptF 33521695 12943365 20578330 0xffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states83 : List St := (iw83.sublists.filter (okRoot 0xffffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata83 : checkNode 33521695 12943365 20578330 0xffffffffffffff 0x820 0x860 7 [(24870935,7), (14057485,6)] iw83 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed83 : states83.all search83 = true := by decide +kernel
lemma lower83 : SubRefute 33521695 7 := prove_submat metadata83 (ball_cons lower67 (ball_cons lower22 ball_nil)) closed83

def iw84 : List W := [
  ⟨0x1d, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0xe8000, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0xaaaaaaaaa, 0x0, 0xaaaaaaaaa, 0x1, 0x0, 0x1⟩]
abbrev search84 (s : St) : Bool := !noptF 31359005 12877829 18481176 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states84 : List St := (iw84.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata84 : checkNode 31359005 12877829 18481176 0xfffffffff 0x20 0x20 6 [(14057485,6)] iw84 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed84 : states84.all search84 = true := by decide +kernel
lemma lower84 : SubRefute 31359005 6 := prove_submat metadata84 (ball_cons lower22 ball_nil) closed84

def iw85 : List W := [
  ⟨0x1a0, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search85 (s : St) : Bool := !noptF 14057888 12877984 1179904 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states85 : List St := (iw85.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata85 : checkNode 14057888 12877984 1179904 0x3ffff 0x0 0x0 5 [] iw85 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed85 : states85.all search85 = true := by decide +kernel
lemma lower85 : SubRefute 14057888 5 := prove_submat metadata85 ball_nil closed85

def iw86 : List W := [
  ⟨0x3a0, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0xe8000, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xaaaaaaaaa, 0x0, 0xaaaaaaaaa, 0x1, 0x0, 0x1⟩]
abbrev search86 (s : St) : Bool := !noptF 31359904 12877984 18481920 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states86 : List St := (iw86.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata86 : checkNode 31359904 12877984 18481920 0xfffffffff 0x20 0x20 6 [(14057888,6)] iw86 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed86 : states86.all search86 = true := by decide +kernel
lemma lower86 : SubRefute 31359904 6 := prove_submat metadata86 (ball_cons lower85 ball_nil) closed86

def iw87 : List W := [
  ⟨0x1c0, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x70000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search87 (s : St) : Bool := !noptF 15139264 12910784 2228480 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states87 : List St := (iw87.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata87 : checkNode 15139264 12910784 2228480 0x3ffff 0x0 0x0 5 [] iw87 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed87 : states87.all search87 = true := by decide +kernel
lemma lower87 : SubRefute 15139264 5 := prove_submat metadata87 ball_nil closed87

def iw88 : List W := [
  ⟨0x3c0, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0xaaaaaaaaa, 0x0, 0xaaaaaaaaa, 0x1, 0x0, 0x1⟩]
abbrev search88 (s : St) : Bool := !noptF 32441280 12910784 19530496 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states88 : List St := (iw88.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata88 : checkNode 32441280 12910784 19530496 0xfffffffff 0x20 0x20 6 [(15139264,6)] iw88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed88 : states88.all search88 = true := by decide +kernel
lemma lower88 : SubRefute 32441280 6 := prove_submat metadata88 (ball_cons lower87 ball_nil) closed88

def iw89 : List W := [
  ⟨0x1d, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x3a0, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x1, 0x0, 0x1⟩,
  ⟨0xe8000, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0xff0000ff00ff00, 0x1010101010101010, 0xef0000ef00ef00, 0x10ef1010ef10ef10, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0xff00ff0000000000, 0x505050505050505, 0xfa00fa0000000000, 0xfa05fa0505050505, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0x0, 0x0⟩]
abbrev search89 (s : St) : Bool := !noptF 31359933 12877989 18481944 0xffffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states89 : List St := (iw89.sublists.filter (okRoot 0xffffffffffffffff 0x20 0x1f 6)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata89 : checkNode 31359933 12877989 18481944 0xffffffffffffffff 0x20 0x1f 6 [(31359005,7)] iw89 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed89 : states89.all search89 = true := by decide +kernel
lemma lower89 : SubRefute 31359933 6 := prove_submat metadata89 (ball_cons lower84 ball_nil) closed89

def iw90 : List W := [
  ⟨0x3e0, 0x1fffff, 0x60c183060c183, 0x1f3e7c, 0x60c18307f3e7c, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0x3ffffe00000, 0x183060c183060c, 0x39f3e600000, 0x18339f3e63060c, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0xfffc0000000000, 0xe1c3870e1c3870, 0x1e3c0000000000, 0x1e3f870e1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0xfe0007f, 0x20408102040810, 0xde0006f, 0x2040810de4086f, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x7f0003f80, 0x40810204081020, 0x5f0002f80, 0x408105f4082fa0, 0x1, 0x0, 0x1⟩,
  ⟨0x420080, 0x1fc00001fc000, 0x8102040810204, 0x1ec00001ec000, 0x9ec20409ec204, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xfe03f800000000, 0x2040810204081, 0xfc03f000000000, 0xfc07f010204081, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x0, 0x952a54a952a54a, 0x0, 0x952a54a952a54a, 0x1, 0x0, 0x1⟩]
abbrev search90 (s : St) : Bool := !noptF 33522656 12943584 20579072 0xffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states90 : List St := (iw90.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata90 : checkNode 33522656 12943584 20579072 0xffffffffffffff 0x20 0x20 6 [(14057888,6)] iw90 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed90 : states90.all search90 = true := by decide +kernel
lemma lower90 : SubRefute 33522656 6 := prove_submat metadata90 (ball_cons lower85 ball_nil) closed90

def iw91 : List W := [
  ⟨0x15, 0x3ff, 0x8421, 0x3de, 0x87de, 0x0, 0x0, 0x0⟩,
  ⟨0xa8000, 0x7c00, 0x318c6, 0x6400, 0x364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1500000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108001, 0x7c1f, 0x42108, 0x5c17, 0x45d17, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0xf83e0, 0x10842, 0xe83a0, 0xe8ba2, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩]
abbrev search91 (s : St) : Bool := !noptF 22708245 4227077 18481168 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states91 : List St := (iw91.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata91 : checkNode 22708245 4227077 18481168 0xfffff 0x0 0x0 4 [] iw91 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed91 : states91.all search91 = true := by decide +kernel
lemma lower91 : SubRefute 22708245 4 := prove_submat metadata91 ball_nil closed91

def iw92 : List W := [
  ⟨0x1c, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xe0000, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x840008, 0xf83e0, 0x8421, 0xf03c0, 0xf07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0xd6b5a, 0x0, 0xd6b5a, 0x0, 0x0, 0x0⟩]
abbrev search92 (s : St) : Bool := !noptF 30277660 12845060 17432600 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states92 : List St := (iw92.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata92 : checkNode 30277660 12845060 17432600 0xfffff 0x0 0x0 4 [] iw92 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed92 : states92.all search92 = true := by decide +kernel
lemma lower92 : SubRefute 30277660 4 := prove_submat metadata92 ball_nil closed92

def iw93 : List W := [
  ⟨0x1f, 0xfffff, 0x1c0701c0701c0701c0701c07, 0xfe3f8, 0x1c0701c0701c0701c07fe3f8, 0x41000041000000001000000000000041000000000000000, 0x0, 0x41000041000000001000000000000041000000000000000⟩,
  ⟨0x3e0, 0x3fffffff00000, 0x601806018060180601806018, 0x3e7f9fe700000, 0x601806018063e7f9fe706018, 0x41040000040000041040000001000000000000041040040000000, 0x0, 0x41040000040000041040000001000000000000041040040000000⟩,
  ⟨0xf8000, 0xfffffffc000000000000, 0x1806018060180601806018060, 0xe7f9fe7c000000000000, 0x18060e7f9fe7c601806018060, 0x1000000001000040040000000000000000000000000, 0x0, 0x1000000001000040040000000000000000000000000⟩,
  ⟨0x1f00000, 0xfffff00000000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f00000000000000000000, 0x1fc7fe0380e0380e0380e0380, 0x1000000000000000040000001000000000000001001000000, 0x0, 0x1000000000000000040000001000000000000001001000000⟩,
  ⟨0x108021, 0xffc00003ff003ff, 0x2008020080200802008020080, 0xdfc000037f0037f, 0x2008020080dfc802037f2037f, 0x40001000000040040000040000000001000040040001000040000, 0x0, 0x40001000000040040000040000000001000040040001000040000⟩,
  ⟨0x210042, 0x3ff00000ffc0000000, 0x4050140501405014050140501, 0x2fe00000bf80000000, 0x40501406fe40501bf90140501, 0x41040000000001001000000000000040000001001000000000000, 0x0, 0x41040000000001001000000000000040000001001000000000000⟩,
  ⟨0x420084, 0x3ff00000003ff00000ffc00, 0x802008020080200802008020, 0x3df00000003df00000f7c00, 0x83df08020083df08020f7c20, 0x1000040041000000001000000000000040000000000000001000, 0x0, 0x1000040041000000001000000000000040000000000000001000⟩,
  ⟨0x840108, 0xffc00ffc00000000000000000, 0x280a0280a0280a0280a0280a, 0xfd400fd400000000000000000, 0xfd40afd40a0280a0280a0280a, 0x41001000000000040000000000000001000000040000000040, 0x0, 0x41001000000000040000000000000001000000040000000040⟩,
  ⟨0x1080210, 0x0, 0x9525495254952549525495254, 0x0, 0x9525495254952549525495254, 0x41041041040001041001041000000000000000001, 0x0, 0x41041041040001041001041000000000000000001⟩]
abbrev search93 (s : St) : Bool := !noptF 33522687 12943589 20579098 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states93 : List St := (iw93.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 9)).map (fun l => ⟨0, Nat.sub 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata93 : checkNode 33522687 12943589 20579098 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 9 [(16220655,9), (24871671,8), (29197179,8), (32441310,8), (1016831,8), (33521695,8), (984030,7), (24870935,7), (31359005,7), (32440350,7), (31359904,7), (32441280,7), (7569639,7), (11895147,7), (15139278,7), (31359933,7), (492015,7), (15729135,7), (16220175,7), (32506879,7), (33522656,7), (459214,6), (11534699,6), (7569415,6), (14057485,6), (15138830,6), (14057888,6), (15139264,6), (28312443,6), (29196315,6), (24871648,6), (29197152,6), (721622,5), (22708245,5), (27033625,5), (30277660,5)] iw93 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part93_0 : ((states93.drop 0).take 1).all search93 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part93_1 : ((states93.drop 1).take 1).all search93 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part93_2 : ((states93.drop 2).take 1).all search93 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part93_3 : ((states93.drop 3).take 1).all search93 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part93_4 : (states93.drop 4).all search93 = true := by decide +kernel
lemma closed93 : states93.all search93 = true := by
  apply all_first states93 search93 1 part93_0
  apply all_next states93 search93 1 1 part93_1
  apply all_next states93 search93 2 1 part93_2
  apply all_next states93 search93 3 1 part93_3
  exact part93_4
lemma lower93 : SubRefute 33522687 9 := prove_submat metadata93 (ball_cons lower28 (ball_cons lower72 (ball_cons lower78 (ball_cons lower81 (ball_cons lower82 (ball_cons lower83 (ball_cons lower79 (ball_cons lower67 (ball_cons lower84 (ball_cons lower80 (ball_cons lower86 (ball_cons lower88 (ball_cons lower24 (ball_cons lower25 (ball_cons lower27 (ball_cons lower89 (ball_cons lower6 (ball_cons lower11 (ball_cons lower23 (ball_cons lower55 (ball_cons lower90 (ball_cons lower1 (ball_cons lower10 (ball_cons lower21 (ball_cons lower22 (ball_cons lower26 (ball_cons lower85 (ball_cons lower87 (ball_cons lower58 (ball_cons lower73 (ball_cons lower68 (ball_cons lower74 (ball_cons lower69 (ball_cons lower91 (ball_cons lower75 (ball_cons lower92 ball_nil)))))))))))))))))))))))))))))))))))) closed93

def iw94 : List W := [
  ⟨0x17, 0xfffff, 0xc0300c0300c03, 0xff3fc, 0xc0300c03ff3fc, 0x0, 0x0, 0x0⟩,
  ⟨0x5c00, 0x3ff00000, 0x701c0701c0701c, 0x3e300000, 0x701c073e30701c, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0x3ffffc0000000, 0x180601806018060, 0x39fe7c0000000, 0x1839fe7c6018060, 0x1, 0x0, 0x1⟩,
  ⟨0x1700000, 0xffc000000000000, 0xe0380e0380e0380, 0x1fc000000000000, 0x1ff80e0380e0380, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xfffff003ff, 0x200802008020080, 0xdff7f0037f, 0x20080dff7f2037f, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3ff0000000000, 0x415054150541505, 0x2fa0000000000, 0x416fa4150541505, 0x1, 0x0, 0x1⟩,
  ⟨0x421004, 0xffc0000000ffc00, 0xa0280a0280a028, 0xf5c0000000f5c00, 0xf5c280a028f5c28, 0x0, 0x0, 0x0⟩,
  ⟨0x1084010, 0x0, 0x94a5294a5294a52, 0x0, 0x94a5294a5294a52, 0x0, 0x0, 0x0⟩]
abbrev search94 (s : St) : Bool := !noptF 24894487 4293637 20600850 0xfffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states94 : List St := (iw94.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata94 : checkNode 24894487 4293637 20600850 0xfffffffffffffff 0x20 0x21 6 [(22041621,5)] iw94 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed94 : states94.all search94 = true := by decide +kernel
lemma lower94 : SubRefute 24894487 6 := prove_submat metadata94 (ball_cons lower49 ball_nil) closed94

def iw95 : List W := [
  ⟨0xb, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x0, 0x0, 0x0⟩,
  ⟨0x100401, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x200802, 0x0, 0xad6b5, 0x0, 0xad6b5, 0x0, 0x0, 0x0⟩,
  ⟨0x802008, 0xffc00, 0x10842, 0xef400, 0xef442, 0x0, 0x0, 0x0⟩]
abbrev search95 (s : St) : Bool := !noptF 11545611 8397825 3147786 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states95 : List St := (iw95.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata95 : checkNode 11545611 8397825 3147786 0xfffff 0x0 0x0 4 [] iw95 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed95 : states95.all search95 = true := by decide +kernel
lemma lower95 : SubRefute 11545611 4 := prove_submat metadata95 ball_nil closed95

def iw96 : List W := [
  ⟨0x1b, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x6c00, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x1, 0x0, 0x1⟩,
  ⟨0xd8000, 0x3ffffff8000000, 0x804020100804020, 0x3bfdfef8000000, 0x83bfdfef8804020, 0x1040, 0x0, 0x1040⟩,
  ⟨0x1b00000, 0x7fc0000000000000, 0x70381c0e070381c0, 0xfc0000000000000, 0xff81c0e070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xff803ffff, 0x1008040201008040, 0xdf8037fbf, 0x1008040df9037fbf, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x1ff000000000, 0x225128944a251289, 0x176000000000, 0x225137644a251289, 0x1000, 0x0, 0x1000⟩,
  ⟨0x842008, 0x7fffe00007fc0000, 0x80402010080402, 0x7f7fa00007f40000, 0x7f7fa02017f40402, 0x0, 0x0, 0x0⟩,
  ⟨0x1084010, 0x0, 0x4d269349a4d26934, 0x0, 0x4d269349a4d26934, 0x40, 0x0, 0x40⟩]
abbrev search96 (s : St) : Bool := !noptF 29223963 8758273 20465690 0x7fffffffffffffff 0x20820 6 s.ls s.pz s.ws
abbrev states96 : List St := (iw96.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x21860 6)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata96 : checkNode 29223963 8758273 20465690 0x7fffffffffffffff 0x20820 0x21860 6 [(29196315,6), (11545611,5), (26240025,5)] iw96 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed96 : states96.all search96 = true := by decide +kernel
lemma lower96 : SubRefute 29223963 6 := prove_submat metadata96 (ball_cons lower73 (ball_cons lower95 (ball_cons lower59 ball_nil))) closed96

def iw97 : List W := [
  ⟨0x1d, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x0, 0x0, 0x0⟩,
  ⟨0xe8000, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x1, 0x0, 0x1⟩,
  ⟨0x1d00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xff00000000ff00, 0x1414141414141414, 0xeb00000000eb00, 0x14eb14141414eb14, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xff00ff00ff000000, 0x101010101010101, 0xfe00fe00fe000000, 0xfe01fe01fe010101, 0x0, 0x0, 0x0⟩,
  ⟨0x1084010, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0x0, 0x0⟩]
abbrev search97 (s : St) : Bool := !noptF 31388701 12887045 18501656 0xffffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states97 : List St := (iw97.sublists.filter (okRoot 0xffffffffffffffff 0x20 0x1f 6)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata97 : checkNode 31388701 12887045 18501656 0xffffffffffffffff 0x20 0x1f 6 [(30438429,7)] iw97 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed97 : states97.all search97 = true := by decide +kernel
lemma lower97 : SubRefute 31388701 6 := prove_submat metadata97 (ball_cons lower44 ball_nil) closed97

def iw98 : List W := [
  ⟨0x1e, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0xfffff00000, 0x300c0300c0300c0, 0xcff3f00000, 0x300c0cff3f300c0, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0xfffff0000000000, 0xc0300c0300c0300, 0x3fcff0000000000, 0x3fcffc0300c0300, 0x1, 0x0, 0x1⟩,
  ⟨0x210802, 0x3ff00000, 0x425094250942509, 0x2f600000, 0x42509426f642509, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x3ff00000003ff, 0x140501405014050, 0x3af00000003af, 0x143af14050143af, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xffc00ffc00ffc00, 0x8020080200802, 0xff400ff400ff400, 0xff402ff402ff402, 0x0, 0x0, 0x0⟩,
  ⟨0x1084010, 0x0, 0xa92a4a92a4a92a4, 0x0, 0xa92a4a92a4a92a4, 0x1, 0x0, 0x1⟩]
abbrev search98 (s : St) : Bool := !noptF 32471070 12918788 19552282 0xfffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states98 : List St := (iw98.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata98 : checkNode 32471070 12918788 19552282 0xfffffffffffffff 0x20 0x20 6 [(473102,6)] iw98 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed98 : states98.all search98 = true := by decide +kernel
lemma lower98 : SubRefute 32471070 6 := prove_submat metadata98 (ball_cons lower2 ball_nil) closed98

def iw99 : List W := [
  ⟨0x1f, 0xffff, 0x7070707070707, 0xf8f8, 0x707070707f8f8, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0xffff0000, 0x38383838383838, 0xc7c70000, 0x383838c7c73838, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xffffff00000000, 0xc0c0c0c0c0c0c0, 0x3f3f3f00000000, 0x3f3f3fc0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0xff00ff00ff, 0x0, 0xff00ff00ff, 0xff00ff00ff, 0x1, 0x0, 0x1⟩,
  ⟨0x10802, 0xff0000000000, 0x9090909090909, 0xf60000000000, 0x9f60909090909, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0xff00, 0x50505050505050, 0xaf00, 0x5050505050af50, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0xff0000ff000000, 0x2020202020202, 0xfd0000fd000000, 0xfd0202fd020202, 0x0, 0x0, 0x0⟩,
  ⟨0x84010, 0x0, 0xa4a4a4a4a4a4a4, 0x0, 0xa4a4a4a4a4a4a4, 0x1, 0x0, 0x1⟩]
abbrev search99 (s : St) : Bool := !noptF 1047583 369669 677914 0xffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states99 : List St := (iw99.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata99 : checkNode 1047583 369669 677914 0xffffffffffffff 0x20 0x20 6 [(473102,6)] iw99 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed99 : states99.all search99 = true := by decide +kernel
lemma lower99 : SubRefute 1047583 6 := prove_submat metadata99 (ball_cons lower2 ball_nil) closed99

def iw100 : List W := [
  ⟨0x7c00, 0xffff, 0x7070707070707, 0xf8f8, 0x707070707f8f8, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xffffff0000, 0x18181818181818, 0xe7e7e70000, 0x1818e7e7e71818, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x108400, 0xff00ff, 0x20202020202020, 0xdf00df, 0x20202020df20df, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xff000000, 0x41414141414141, 0xbe000000, 0x414141be414141, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0xff0000000000, 0xa0a0a0a0a0a0a, 0xf50000000000, 0xaf50a0a0a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0xff00ff0000ff00, 0x0, 0xff00ff0000ff00, 0xff00ff0000ff00, 0x1, 0x0, 0x1⟩,
  ⟨0x1084000, 0x0, 0x94949494949494, 0x0, 0x94949494949494, 0x1, 0x0, 0x1⟩]
abbrev search100 (s : St) : Bool := !noptF 33553408 12952576 20600832 0xffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states100 : List St := (iw100.sublists.filter (okRoot 0xffffffffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata100 : checkNode 33553408 12952576 20600832 0xffffffffffffff 0x20 0x20 6 [(7576576,6)] iw100 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed100 : states100.all search100 = true := by decide +kernel
lemma lower100 : SubRefute 33553408 6 := prove_submat metadata100 (ball_cons lower29 ball_nil) closed100

def iw101 : List W := [
  ⟨0x1e, 0xff, 0x7070707, 0xf8, 0x70707f8, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0xff00, 0x38383838, 0xc700, 0x3838c738, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0xffff0000, 0xc0c0c0c0, 0x3f3f0000, 0x3f3fc0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x10802, 0xff0000, 0x9090909, 0xf60000, 0x9f60909, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0xff, 0x50505050, 0xaf, 0x505050af, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0xff00ff00, 0x2020202, 0xfd00fd00, 0xfd02fd02, 0x0, 0x0, 0x0⟩,
  ⟨0x84010, 0x0, 0xa4a4a4a4, 0x0, 0xa4a4a4a4, 0x0, 0x0, 0x0⟩]
abbrev search101 (s : St) : Bool := !noptF 1013790 335876 677914 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states101 : List St := (iw101.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata101 : checkNode 1013790 335876 677914 0xffffffff 0x0 0x0 5 [] iw101 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed101 : states101.all search101 = true := by decide +kernel
lemma lower101 : SubRefute 1013790 5 := prove_submat metadata101 ball_nil closed101

def iw102 : List W := [
  ⟨0x5c00, 0xff, 0x7070707, 0xf8, 0x70707f8, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0xffff00, 0x18181818, 0xe7e700, 0x18e7e718, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xff000000, 0xe0e0e0e0, 0x1f000000, 0x1fe0e0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x108400, 0xffff, 0x20202020, 0xdfdf, 0x2020dfdf, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xff0000, 0x41414141, 0xbe0000, 0x41be4141, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0xff000000, 0xa0a0a0a, 0xf5000000, 0xf50a0a0a, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0x0, 0x94949494, 0x0, 0x94949494, 0x0, 0x0, 0x0⟩]
abbrev search102 (s : St) : Bool := !noptF 24894464 4293632 20600832 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states102 : List St := (iw102.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata102 : checkNode 24894464 4293632 20600832 0xffffffff 0x0 0x0 5 [] iw102 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed102 : states102.all search102 = true := by decide +kernel
lemma lower102 : SubRefute 24894464 5 := prove_submat metadata102 ball_nil closed102

def iw103 : List W := [
  ⟨0xb, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0x3fff8000, 0x0, 0x3fff8000, 0x3fff8000, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xf83ff, 0x210842108, 0xb82f7, 0x2108ba2f7, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x1f00000, 0x56b5ad6b5, 0xa00000, 0x56aaad6b5, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x7fe007c00, 0x84210842, 0x77a007400, 0x77a217442, 0x0, 0x0, 0x0⟩]
abbrev search103 (s : St) : Bool := !noptF 11906059 8758273 3147786 0x7ffffffff 0x0 5 s.ls s.pz s.ws
abbrev states103 : List St := (iw103.sublists.filter (okRoot 0x7ffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata103 : checkNode 11906059 8758273 3147786 0x7ffffffff 0x0 0x0 5 [] iw103 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed103 : states103.all search103 = true := by decide +kernel
lemma lower103 : SubRefute 11906059 5 := prove_submat metadata103 ball_nil closed103

def iw104 : List W := [
  ⟨0xd, 0xff, 0x11111111, 0xee, 0x111111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xff00, 0x22222222, 0xdd00, 0x2222dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xff0000, 0x44444444, 0xbb0000, 0x44bb4444, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xf0f0f, 0x88888888, 0x70707, 0x88878787, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xf0000f0, 0x66666666, 0x9000090, 0x69666696, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xf0f0f000, 0x11111111, 0xe0e0e000, 0xe1e1e111, 0x0, 0x0, 0x0⟩]
abbrev search104 (s : St) : Bool := !noptF 14070797 12887045 1183752 0xffffffff 0x0 5 s.ls s.pz s.ws
abbrev states104 : List St := (iw104.sublists.filter (okRoot 0xffffffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata104 : checkNode 14070797 12887045 1183752 0xffffffff 0x0 0x0 5 [] iw104 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed104 : states104.all search104 = true := by decide +kernel
lemma lower104 : SubRefute 14070797 5 := prove_submat metadata104 ball_nil closed104

def iw105 : List W := [
  ⟨0x1f, 0x3fffff, 0x700e01c0380700e01c03807, 0x3fc7f8, 0x700e01c0380700e01ffc7f8, 0x40001000000001000040000000000000000000000, 0x0, 0x40001000000001000040000000000000000000000⟩,
  ⟨0x7c00, 0xfffffc00000, 0x380700e01c0380700e01c038, 0xf8ff1c00000, 0x380700e01c038f8ff1c1c038, 0x41040000001000041040000000001000000000000041040040, 0x0, 0x41040000001000041040000000001000000000000041040040⟩,
  ⟨0xf8000, 0x1ffffffff00000000000, 0xc0180300600c0180300600c0, 0x1cff9ff3f00000000000, 0xc0181cff9ff3f180300600c0, 0x1041000000000001000040000040000000000000001000, 0x0, 0x1041000000000001000040000040000000000000001000⟩,
  ⟨0x1f00000, 0x7ffffe0000000000000000000, 0x700e01c0380700e01c0380700, 0xff1fe0000000000000000000, 0xff1ffc0380700e01c0380700, 0x40000000040001000001000000000000000000, 0x0, 0x40000000040001000001000000000000000000⟩,
  ⟨0x108401, 0x7ff001ffc007ff, 0x1002004008010020040080100, 0x6ff001bfc006ff, 0x100200400806ff201bfc806ff, 0x40001000000040040000040000000000040000040040000000, 0x0, 0x40001000000040040000040000000000040000040040000000⟩,
  ⟨0x210802, 0x3ff80000000000000, 0x20941282504a0941282504a09, 0x2fb00000000000000, 0x209412826fb20941282504a09, 0x40041041041000000001001000000000000001000000001001000, 0x0, 0x40041041041000000001001000000000000001000000001001000⟩,
  ⟨0x421004, 0xffe00000000000003ff800, 0x500a0140280500a014028050, 0xf5e00000000000003d7800, 0x50f5e140280500a0143d7850, 0x1001000040001000000000000000000000000040000000000000, 0x0, 0x1001000040001000000000000000000000000040000000000000⟩,
  ⟨0x842008, 0x7ff001ffc00000ffe00000000, 0x20040080100200400801002, 0x7fd001ff400000ffa00000000, 0x7fd005ff401002ffa00801002, 0x40001040001000040000000000000000001001000040000, 0x0, 0x40001040001000040000000000000000001001000040000⟩,
  ⟨0x1084010, 0x0, 0x4a4949292524a4949292524a4, 0x0, 0x4a4949292524a4949292524a4, 0x41000000000000001041041040000041041000000041000000001, 0x0, 0x41000000000000001041041040000041041000000041000000001⟩]
abbrev search105 (s : St) : Bool := !noptF 33553439 12952581 20600858 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states105 : List St := (iw105.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 9)).map (fun l => ⟨0, Nat.sub 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata105 : checkNode 33553439 12952581 20600858 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e39249249248e38e38e38e38e28a28a28a28a28a28a28a28a2860 9 [(16235535,9), (33521695,8), (30438429,7), (24870935,7), (31359005,7), (32440350,7), (7576583,7), (15153166,7), (24894487,7), (29223963,7), (31388701,7), (32471070,7), (506895,7), (15744015,7), (16220175,7), (16235520,7), (1047583,7), (32537631,7), (33553408,7), (473102,6), (13644813,6), (7569415,6), (14057485,6), (15138830,6), (7576576,6), (1013790,6), (29196315,6), (24894464,6), (22041621,5), (26240025,5), (29388828,5), (22708245,5), (27033625,5), (30277660,5), (11906059,6), (14070797,6)] iw105 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part105_0 : ((states105.drop 0).take 1).all search105 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part105_1 : ((states105.drop 1).take 1).all search105 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part105_2 : ((states105.drop 2).take 1).all search105 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part105_3 : ((states105.drop 3).take 1).all search105 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part105_4 : (states105.drop 4).all search105 = true := by decide +kernel
lemma closed105 : states105.all search105 = true := by
  apply all_first states105 search105 1 part105_0
  apply all_next states105 search105 1 1 part105_1
  apply all_next states105 search105 2 1 part105_2
  apply all_next states105 search105 3 1 part105_3
  exact part105_4
lemma lower105 : SubRefute 33553439 9 := prove_submat metadata105 (ball_cons lower33 (ball_cons lower83 (ball_cons lower44 (ball_cons lower67 (ball_cons lower84 (ball_cons lower80 (ball_cons lower31 (ball_cons lower32 (ball_cons lower94 (ball_cons lower96 (ball_cons lower97 (ball_cons lower98 (ball_cons lower7 (ball_cons lower13 (ball_cons lower23 (ball_cons lower30 (ball_cons lower99 (ball_cons lower56 (ball_cons lower100 (ball_cons lower2 (ball_cons lower12 (ball_cons lower21 (ball_cons lower22 (ball_cons lower26 (ball_cons lower29 (ball_cons lower101 (ball_cons lower73 (ball_cons lower102 (ball_cons lower49 (ball_cons lower59 (ball_cons lower60 (ball_cons lower91 (ball_cons lower75 (ball_cons lower92 (ball_cons lower103 (ball_cons lower104 ball_nil)))))))))))))))))))))))))))))))))))) closed105

def iw106 : List W := [
  ⟨0x2e0, 0x7ffffff, 0x40201008040201, 0x7fbfdfe, 0x4020100ffbfdfe, 0x1000040, 0x0, 0x1000040⟩,
  ⟨0x5c00, 0xff8000000, 0x381c0e070381c0e, 0xf88000000, 0x381c0ef88381c0e, 0x41000040000, 0x0, 0x41000040000⟩,
  ⟨0xb8000, 0x3ffff000000000, 0xc06030180c06030, 0x39fcf000000000, 0xc39fcf180c06030, 0x40001000, 0x0, 0x40001000⟩,
  ⟨0x1700000, 0x7fc0000000000000, 0x70381c0e070381c0, 0xfc0000000000000, 0xff81c0e070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108420, 0x1ffff80001ff, 0x1008040201008040, 0x1bfdf80001bf, 0x10081bfdf90081bf, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x210840, 0x3fe0000003fe00, 0x2090482412090482, 0x2fa0000002fa00, 0x20afa824120afa82, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x421080, 0x7fc0000007fc0000, 0x5028140a0502814, 0x7ac0000007ac0000, 0x7ac28140a7ac2814, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0x0, 0x4a6532994ca65329, 0x0, 0x4a6532994ca65329, 0x41, 0x0, 0x41⟩]
abbrev search106 (s : St) : Bool := !noptF 24895200 4293856 20601344 0x7fffffffffffffff 0x820820820820 7 s.ls s.pz s.ws
abbrev states106 : List St := (iw106.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 7)).map (fun l => ⟨0, Nat.sub 0x8a28a1861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata106 : checkNode 24895200 4293856 20601344 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 7 [(7576800,7), (7576576,6), (24141536,6), (24871648,6), (24894464,6), (22042272,5), (22708896,5), (23790272,5)] iw106 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed106 : states106.all search106 = true := by decide +kernel
lemma lower106 : SubRefute 24895200 7 := prove_submat metadata106 (ball_cons lower34 (ball_cons lower29 (ball_cons lower47 (ball_cons lower68 (ball_cons lower102 (ball_cons lower61 (ball_cons lower70 (ball_cons lower71 ball_nil)))))))) closed106

def iw107 : List W := [
  ⟨0x340, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x6800, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0xd0000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xf83e0, 0x8421, 0xf03c0, 0xf07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x84200, 0x0, 0xd6b5a, 0x0, 0xd6b5a, 0x0, 0x0, 0x0⟩]
abbrev search107 (s : St) : Bool := !noptF 879424 335936 543488 0xfffff 0x0 4 s.ls s.pz s.ws
abbrev states107 : List St := (iw107.sublists.filter (okRoot 0xfffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata107 : checkNode 879424 335936 543488 0xfffff 0x0 0x0 4 [] iw107 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed107 : states107.all search107 = true := by decide +kernel
lemma lower107 : SubRefute 879424 4 := prove_submat metadata107 ball_nil closed107

def iw108 : List W := [
  ⟨0x360, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x6c00, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x41001000, 0x0, 0x41001000⟩,
  ⟨0xd8000, 0xffffff00000000, 0x1010101010101010, 0xefefef00000000, 0x10efefef10101010, 0x1, 0x0, 0x1⟩,
  ⟨0x1b00000, 0xff00000000000000, 0xe0e0e0e0e0e0e0e0, 0x1f00000000000000, 0x1fe0e0e0e0e0e0e0, 0x40000, 0x0, 0x40000⟩,
  ⟨0x108420, 0xff00ff00ff, 0x2020202020202020, 0xdf00df00df, 0x202020df20df20df, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x210840, 0xff000000ff00, 0x4444444444444444, 0xbb000000bb00, 0x4444bb444444bb44, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x842100, 0xffff0000ff000000, 0x101010101010101, 0xfefe0000fe000000, 0xfefe0101fe010101, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0x0, 0x9a9a9a9a9a9a9a9a, 0x0, 0x9a9a9a9a9a9a9a9a, 0x40, 0x0, 0x40⟩]
abbrev search108 (s : St) : Bool := !noptF 29224800 8758368 20466432 0xffffffffffffffff 0x820820820 7 s.ls s.pz s.ws
abbrev states108 : List St := (iw108.sublists.filter (okRoot 0xffffffffffffffff 0x820820820 0x8a28a1820 7)).map (fun l => ⟨0, Nat.sub 0x8a28a1820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata108 : checkNode 29224800 8758368 20466432 0xffffffffffffffff 0x820820820 0x8a28a1820 7 [(28340064,7), (11906400,7), (29197152,6), (879424,5), (27034400,5), (28115776,5)] iw108 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed108 : states108.all search108 = true := by decide +kernel
lemma lower108 : SubRefute 29224800 7 := prove_submat metadata108 (ball_cons lower42 (ball_cons lower35 (ball_cons lower74 (ball_cons lower107 (ball_cons lower76 (ball_cons lower77 ball_nil)))))) closed108

def iw109 : List W := [
  ⟨0x3c0, 0x3fff, 0x3060c183, 0x3e7c, 0x3060fe7c, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0x1fc000, 0x1c3870e1c, 0x18c000, 0x1c398ce1c, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0xfe0007f, 0x40810204, 0xf60007b, 0x4f61027b, 0x0, 0x0, 0x0⟩,
  ⟨0x21080, 0x3f80, 0x2850a1428, 0x2b80, 0x2850a2ba8, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x7f01fc000, 0x10204081, 0x7e01f8000, 0x7e03f8081, 0x0, 0x0, 0x0⟩,
  ⟨0x84200, 0x0, 0x52a54a952, 0x0, 0x52a54a952, 0x1, 0x0, 0x1⟩]
abbrev search109 (s : St) : Bool := !noptF 1014720 336064 678656 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states109 : List St := (iw109.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata109 : checkNode 1014720 336064 678656 0x7ffffffff 0x20 0x20 6 [(473536,6)] iw109 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed109 : states109.all search109 = true := by decide +kernel
lemma lower109 : SubRefute 1014720 6 := prove_submat metadata109 (ball_cons lower3 ball_nil) closed109

def iw110 : List W := [
  ⟨0x3c0, 0x3ffff, 0xc06030180c0603, 0x3f9fc, 0xc06030180ff9fc, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0x7fc0000, 0x70381c0e070381c, 0x78c0000, 0x70381c0e78c381c, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x1ffff8000000, 0x180c06030180c060, 0x19fcf8000000, 0x180c19fcf980c060, 0x40, 0x0, 0x40⟩,
  ⟨0x1e00000, 0x7fffe00000000000, 0x6030180c06030180, 0x1fcfe00000000000, 0x1fcff80c06030180, 0x1, 0x0, 0x1⟩,
  ⟨0x210840, 0xff80001ff, 0x2110884422110884, 0xbd800017b, 0x2110884bda11097b, 0x0, 0x0, 0x0⟩,
  ⟨0x421080, 0x3fe0000003fe00, 0xa05028140a05028, 0x3ae0000003ae00, 0xa3ae28140a3ae28, 0x0, 0x0, 0x0⟩,
  ⟨0x842100, 0x7fc01ff007fc0000, 0x40201008040201, 0x7f801fe007f80000, 0x7f803fe00ff80201, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0x0, 0x54aa552a954aa552, 0x0, 0x54aa552a954aa552, 0x0, 0x0, 0x0⟩]
abbrev search110 (s : St) : Bool := !noptF 32472000 12918976 19553024 0x7fffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states110 : List St := (iw110.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata110 : checkNode 32472000 12918976 19553024 0x7fffffffffffffff 0x820 0x820 7 [(1014720,7), (31488960,7)] iw110 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed110 : states110.all search110 = true := by decide +kernel
lemma lower110 : SubRefute 32472000 7 := prove_submat metadata110 (ball_cons lower109 (ball_cons lower46 ball_nil)) closed110

def iw111 : List W := [
  ⟨0x3e0, 0x1fffff, 0x60c183060c183, 0x1f3e7c, 0x60c18307f3e7c, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0x7ffe00000, 0x3870e1c3870e1c, 0x63c600000, 0x3870e63c670e1c, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xfffff800000000, 0xc183060c183060, 0x3e7cf800000000, 0x3e7cfe0c183060, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0x3f80fe0007f, 0x0, 0x3f80fe0007f, 0x3f80fe0007f, 0x40, 0x0, 0x40⟩,
  ⟨0x10840, 0x1fc0000003f80, 0x8102040810204, 0x1ec0000003d80, 0x9ec2040813d84, 0x0, 0x0, 0x0⟩,
  ⟨0x21080, 0x1fc000, 0x50a142850a1428, 0x15c000, 0x50a1428515d428, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xfe0007f0000000, 0x2040810204081, 0xfc0007e0000000, 0xfc040fe0204081, 0x0, 0x0, 0x0⟩,
  ⟨0x84200, 0x0, 0xa54a952a54a952, 0x0, 0xa54a952a54a952, 0x1, 0x0, 0x1⟩]
abbrev search111 (s : St) : Bool := !noptF 1048544 369888 678656 0xffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states111 : List St := (iw111.sublists.filter (okRoot 0xffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata111 : checkNode 1048544 369888 678656 0xffffffffffffff 0x820 0x820 7 [(507360,7), (1014720,7)] iw111 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed111 : states111.all search111 = true := by decide +kernel
lemma lower111 : SubRefute 1048544 7 := prove_submat metadata111 (ball_cons lower8 (ball_cons lower109 ball_nil)) closed111

def iw112 : List W := [
  ⟨0x3a0, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x0, 0x0, 0x0⟩,
  ⟨0xe8000, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x1, 0x0, 0x1⟩,
  ⟨0x1d00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x108420, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0x0, 0x0, 0x0⟩,
  ⟨0x421080, 0xff00000000ff00, 0x1414141414141414, 0xeb00000000eb00, 0x14eb14141414eb14, 0x0, 0x0, 0x0⟩,
  ⟨0x842100, 0xff00ff00ff000000, 0x101010101010101, 0xfe00fe00fe000000, 0xfe01fe01fe010101, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0xaaaaaaaaaaaaaaaa, 0x0, 0x0, 0x0⟩]
abbrev search112 (s : St) : Bool := !noptF 31389600 12887200 18502400 0xffffffffffffffff 0x20 6 s.ls s.pz s.ws
abbrev states112 : List St := (iw112.sublists.filter (okRoot 0xffffffffffffffff 0x20 0x1f 6)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata112 : checkNode 31389600 12887200 18502400 0xffffffffffffffff 0x20 0x1f 6 [(30439328,7)] iw112 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed112 : states112.all search112 = true := by decide +kernel
lemma lower112 : SubRefute 31389600 6 := prove_submat metadata112 (ball_cons lower45 ball_nil) closed112

def iw113 : List W := [
  ⟨0x3e0, 0x3fffffff, 0xc0300c0300c0300c0300c03, 0x3fcff3fc, 0xc0300c0300c0300ffcff3fc, 0x40000040000000001001000000000000000000000000000, 0x0, 0x40000040000000001001000000000000000000000000000⟩,
  ⟨0x7c00, 0x3ffffc0000000, 0x701c0701c0701c0701c0701c, 0x3e3f8c0000000, 0x701c0701c073e3f8c1c0701c, 0x1040001040000000040000000000041000000000000000, 0x0, 0x1040001040000000040000000000041000000000000000⟩,
  ⟨0xf8000, 0xfffffffc000000000000, 0x1806018060180601806018060, 0xe7f9fe7c000000000000, 0x18060e7f9fe7c601806018060, 0x41040000001000001041000000040000000000041040040000000, 0x0, 0x41040000001000001041000000040000000000041040040000000⟩,
  ⟨0x1f00000, 0xfffff00000000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f00000000000000000000, 0x1fc7fe0380e0380e0380e0380, 0x1000000000000000040000001000000000000001001000000, 0x0, 0x1000000000000000040000001000000000000001001000000⟩,
  ⟨0x108420, 0xffc00ffc00003ff, 0x2008020080200802008020080, 0xdfc00dfc000037f, 0x2008020080dfc80dfc802037f, 0x40001000000001001000040000000001000040040001000040000, 0x0, 0x40001000000001001000040000000001000040040001000040000⟩,
  ⟨0x210840, 0x3ff0000000000ffc00, 0x4110441104411044110441104, 0x2fb0000000000bec00, 0x41104412fb4110441104bed04, 0x41040000000000040040000000000040000001001000000000000, 0x0, 0x41040000000000040040000000000040000001001000000000000⟩,
  ⟨0x421080, 0x3ff0000000000003ff00000, 0xa0280a0280a0280a0280a028, 0x3d70000000000003d700000, 0xa3d70a0280a0280a3d70a028, 0x1001001000000000001000000000000040000000040000001000, 0x0, 0x1001001000000000001000000000000040000000040000001000⟩,
  ⟨0x842100, 0xffc00ffc00003ff0000000000, 0x40100401004010040100401, 0xff800ff800003fe0000000000, 0xff801ff801007fe0040100401, 0x40040041040000000000000000000001000000000000000040, 0x0, 0x40040041040000000000000000000001000000000000000040⟩,
  ⟨0x1084200, 0x0, 0x94a5294a5294a5294a5294a52, 0x0, 0x94a5294a5294a5294a5294a52, 0x41041041040001041001041000000000000000001, 0x0, 0x41041041040001041001041000000000000000001⟩]
abbrev search113 (s : St) : Bool := !noptF 33554400 12952800 20601600 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states113 : List St := (iw113.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 9)).map (fun l => ⟨0, Nat.sub 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata113 : checkNode 33554400 12952800 20601600 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e28a28a28a28a28a28a28a2861861860 9 [(16236000,9), (24895200,8), (29224800,8), (32472000,8), (1048544,8), (32538592,8), (1014720,7), (28340064,7), (30439328,7), (31488960,7), (31359904,7), (32441280,7), (7576800,7), (11906400,7), (15153600,7), (31389600,7), (507360,7), (15744480,7), (16235520,7), (33522656,7), (33553408,7), (473536,6), (11545952,6), (13645216,6), (14694848,6), (14057888,6), (15139264,6), (7576576,6), (24141536,6), (24871648,6), (29197152,6), (24894464,6), (879424,5), (22042272,5), (26240800,5), (29389696,5)] iw113 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part113_0 : ((states113.drop 0).take 1).all search113 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part113_1 : ((states113.drop 1).take 1).all search113 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part113_2 : ((states113.drop 2).take 1).all search113 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part113_3 : ((states113.drop 3).take 1).all search113 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part113_4 : (states113.drop 4).all search113 = true := by decide +kernel
lemma closed113 : states113.all search113 = true := by
  apply all_first states113 search113 1 part113_0
  apply all_next states113 search113 1 1 part113_1
  apply all_next states113 search113 2 1 part113_2
  apply all_next states113 search113 3 1 part113_3
  exact part113_4
lemma lower113 : SubRefute 33554400 9 := prove_submat metadata113 (ball_cons lower37 (ball_cons lower106 (ball_cons lower108 (ball_cons lower110 (ball_cons lower111 (ball_cons lower43 (ball_cons lower109 (ball_cons lower42 (ball_cons lower45 (ball_cons lower46 (ball_cons lower86 (ball_cons lower88 (ball_cons lower34 (ball_cons lower35 (ball_cons lower36 (ball_cons lower112 (ball_cons lower8 (ball_cons lower16 (ball_cons lower30 (ball_cons lower90 (ball_cons lower100 (ball_cons lower3 (ball_cons lower14 (ball_cons lower15 (ball_cons lower18 (ball_cons lower85 (ball_cons lower87 (ball_cons lower29 (ball_cons lower47 (ball_cons lower68 (ball_cons lower74 (ball_cons lower102 (ball_cons lower107 (ball_cons lower61 (ball_cons lower62 (ball_cons lower63 ball_nil)))))))))))))))))))))))))))))))))))) closed113

def iw114 : List W := [
  ⟨0x17, 0x3fffff, 0x300600c0180300600c01803, 0x3fe7fc, 0x300600c0180300600ffe7fc, 0x40, 0x0, 0x40⟩,
  ⟨0x2e0, 0x7fffffffc00000, 0x40080100200400801002004, 0x7fbff7fec00000, 0x4008010027fbff7fec02004, 0x0, 0x0, 0x0⟩,
  ⟨0x5c00, 0x3ff80000000000000, 0x380700e01c0380700e01c038, 0x3e380000000000000, 0x380700e3e38380700e01c038, 0x1, 0x0, 0x1⟩,
  ⟨0xb8000, 0xfffffc0000000000000000, 0xc0180300600c0180300600c0, 0xe7fcfc0000000000000000, 0xc0e7fcfc600c0180300600c0, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7ff0000000000000000000000, 0x700e01c0380700e01c0380700, 0xff0000000000000000000000, 0xffe01c0380700e01c0380700, 0x0, 0x0, 0x0⟩,
  ⟨0x108421, 0x1fffff800001ffc007ff, 0x1002004008010020040080100, 0x1bff7f800001bfc006ff, 0x100201bff7f900201bfc806ff, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0xffe00000000ffe00000000, 0x20941282504a0941282504a09, 0xbec00000000bec00000000, 0x209bec82504a09bec82504a09, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0x7ff000000007ff000003ff800, 0x500a0140280500a014028050, 0x7af000000007af000003d7800, 0x7af0a0140287af0a0143d7850, 0x0, 0x0, 0x0⟩,
  ⟨0x1084210, 0x0, 0x4a694d29a534a694d29a534a6, 0x0, 0x4a694d29a534a694d29a534a6, 0x0, 0x0, 0x0⟩]
abbrev search114 (s : St) : Bool := !noptF 24895223 4293861 20601362 0x7ffffffffffffffffffffffff 0x820 8 s.ls s.pz s.ws
abbrev states114 : List St := (iw114.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820 0x820 8)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata114 : checkNode 24895223 4293861 20601362 0x7ffffffffffffffffffffffff 0x820 0x820 8 [(24871671,8), (24895200,8)] iw114 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed114 : states114.all search114 = true := by decide +kernel
lemma lower114 : SubRefute 24895223 8 := prove_submat metadata114 (ball_cons lower72 (ball_cons lower106 ball_nil)) closed114

def iw115 : List W := [
  ⟨0x1b, 0x7ff, 0x700e01c0380700e01c03807, 0x7f8, 0x700e01c0380700e01c03ff8, 0x40, 0x0, 0x40⟩,
  ⟨0x360, 0x1fffff800, 0x180300600c0180300600c018, 0x1f9ff3800, 0x180300600c018031f9ff3818, 0x0, 0x0, 0x0⟩,
  ⟨0x6c00, 0x7ffffe00000000, 0x600c0180300600c018030060, 0x79ff3e00000000, 0x600c01803079ff3e18030060, 0x1, 0x0, 0x1⟩,
  ⟨0xd8000, 0xffffffff80000000000000, 0x801002004008010020040080, 0xeffdffbf80000000000000, 0x80effdffbf88010020040080, 0x40, 0x0, 0x40⟩,
  ⟨0x1b00000, 0x7ff0000000000000000000000, 0x700e01c0380700e01c0380700, 0xff0000000000000000000000, 0xffe01c0380700e01c0380700, 0x0, 0x0, 0x0⟩,
  ⟨0x108421, 0x3ff800ffe003fffff, 0x1002004008010020040080100, 0x37f800dfe0037feff, 0x1002004037f900dfe4037feff, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0x1ffc00000001ffc00000, 0x22144288510a2144288510a21, 0x17780000000177800000, 0x22144377910a2144377910a21, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0x7ffffe000007ff00000000000, 0xa0140280500a0140280500a, 0x7f5fea000007f500000000000, 0x7f5fea028057f50140280500a, 0x0, 0x0, 0x0⟩,
  ⟨0x1084210, 0x0, 0x4d49a93526a4d49a93526a4d4, 0x0, 0x4d49a93526a4d49a93526a4d4, 0x0, 0x0, 0x0⟩]
abbrev search115 (s : St) : Bool := !noptF 29224827 8758369 20466458 0x7ffffffffffffffffffffffff 0x820 8 s.ls s.pz s.ws
abbrev states115 : List St := (iw115.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820 0x860 8)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata115 : checkNode 29224827 8758369 20466458 0x7ffffffffffffffffffffffff 0x820 0x860 8 [(29197179,8), (28340064,7)] iw115 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed115 : states115.all search115 = true := by decide +kernel
lemma lower115 : SubRefute 29224827 8 := prove_submat metadata115 (ball_cons lower78 (ball_cons lower42 ball_nil)) closed115

def iw116 : List W := [
  ⟨0x1e, 0xfff, 0x7007007007007007007007, 0xff8, 0x7007007007007007007ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0xffffff000, 0x18018018018018018018018, 0xfe7fe7000, 0x18018018018018fe7fe7018, 0x40, 0x0, 0x40⟩,
  ⟨0x7800, 0xfff000000000, 0xe00e00e00e00e00e00e00e0, 0xf1f000000000, 0xe00e00e00e0f1f0e00e00e0, 0x40, 0x0, 0x40⟩,
  ⟨0xf0000, 0xffffff000000000000, 0x300300300300300300300300, 0xcffcff000000000000, 0x300300cffcff300300300300, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0xffffff000000000000000000, 0xc00c00c00c00c00c00c00c00, 0x3ff3ff000000000000000000, 0x3ff3ffc00c00c00c00c00c00, 0x1, 0x0, 0x1⟩,
  ⟨0x210842, 0xfff000000fff000, 0x421421421421421421421421, 0xbde000000bde000, 0x421421421bde421421bde421, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0xfff000000000fff000fff, 0x140140140140140140140140, 0xebf000000000ebf000ebf, 0x140ebf140140140ebf140ebf, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0xfff000fff000fff000000000, 0xa00a00a00a00a00a00a00a, 0xff5000ff5000ff5000000000, 0xff500aff500aff500a00a00a, 0x0, 0x0, 0x0⟩,
  ⟨0x1084210, 0x0, 0xa94a94a94a94a94a94a94a94, 0x0, 0xa94a94a94a94a94a94a94a94, 0x1, 0x0, 0x1⟩]
abbrev search116 (s : St) : Bool := !noptF 32472030 12918980 19553050 0xffffffffffffffffffffffff 0x820 8 s.ls s.pz s.ws
abbrev states116 : List St := (iw116.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820 0x860 8)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata116 : checkNode 32472030 12918980 19553050 0xffffffffffffffffffffffff 0x820 0x860 8 [(473550,8), (32440350,7)] iw116 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed116 : states116.all search116 = true := by decide +kernel
lemma lower116 : SubRefute 32472030 8 := prove_submat metadata116 (ball_cons lower4 (ball_cons lower80 ball_nil)) closed116

def iw117 : List W := [
  ⟨0x1f, 0xfffff, 0x1c0701c0701c0701c0701c07, 0xfe3f8, 0x1c0701c0701c0701c07fe3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0x3fffffff00000, 0x601806018060180601806018, 0x3e7f9fe700000, 0x601806018063e7f9fe706018, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0x3ffffc000000000000, 0x380e0380e0380e0380e0380e0, 0x31fc7c000000000000, 0x380e03831fc7ce0380e0380e0, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xfffffffc00000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fc00000000000000000, 0x3fcff3ff00c0300c0300c0300, 0x0, 0x0, 0x0⟩,
  ⟨0x8421, 0xffc00ffc00003ff003ff, 0x0, 0xffc00ffc00003ff003ff, 0xffc00ffc00003ff003ff, 0x1, 0x0, 0x1⟩,
  ⟨0x10842, 0x3ff0000000000ffc0000000, 0x842108421084210842108421, 0x3de0000000000f780000000, 0x87de0842108421f782108421, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3ff00000ffc00, 0x5014050140501405014050140, 0x2bf00000afc00, 0x5014050140502bf50140afd40, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xffc00003ff000000000000000, 0x280a0280a0280a0280a0280a, 0xfd400003f5000000000000000, 0xfd40a02bf50280a0280a0280a, 0x0, 0x0, 0x0⟩,
  ⟨0x84210, 0x0, 0xa5294a5294a5294a5294a5294, 0x0, 0xa5294a5294a5294a5294a5294, 0x1, 0x0, 0x1⟩]
abbrev search117 (s : St) : Bool := !noptF 1048575 369893 678682 0xfffffffffffffffffffffffff 0x20 8 s.ls s.pz s.ws
abbrev states117 : List St := (iw117.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x20 0x20 8)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata117 : checkNode 1048575 369893 678682 0xfffffffffffffffffffffffff 0x20 0x20 8 [(473550,8)] iw117 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed117 : states117.all search117 = true := by decide +kernel
lemma lower117 : SubRefute 1048575 8 := prove_submat metadata117 (ball_cons lower4 ball_nil) closed117

def iw118 : List W := [
  ⟨0x1e, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0x3ffffc00, 0x60180601806018, 0x3e7f9c00, 0x6018063e7f9c18, 0x0, 0x0, 0x0⟩,
  ⟨0x7800, 0xffc0000000, 0x380e0380e0380e0, 0xc7c0000000, 0x380e0c7ce0380e0, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0xfffff0000000000, 0xc0300c0300c0300, 0x3fcff0000000000, 0x3fcffc0300c0300, 0x0, 0x0, 0x0⟩,
  ⟨0x10842, 0x3ff00000ffc00, 0x84210842108421, 0x3de00000f7800, 0x87de08421f7821, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3ff003ff, 0x501405014050140, 0x2bf002bf, 0x50140502bf502bf, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xffc00ffc0000000, 0x280a0280a0280a, 0xfd400fd40000000, 0xfd40afd40a0280a, 0x0, 0x0, 0x0⟩,
  ⟨0x84210, 0x0, 0xa5294a5294a5294, 0x0, 0xa5294a5294a5294, 0x1, 0x0, 0x1⟩]
abbrev search118 (s : St) : Bool := !noptF 1014750 336068 678682 0xfffffffffffffff 0x20 7 s.ls s.pz s.ws
abbrev states118 : List St := (iw118.sublists.filter (okRoot 0xfffffffffffffff 0x20 0x1f 7)).map (fun l => ⟨0, Nat.sub 0x1f (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata118 : checkNode 1014750 336068 678682 0xfffffffffffffff 0x20 0x1f 7 [(473550,8)] iw118 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed118 : states118.all search118 = true := by decide +kernel
lemma lower118 : SubRefute 1014750 7 := prove_submat metadata118 (ball_cons lower4 ball_nil) closed118

def iw119 : List W := [
  ⟨0x1f, 0x3ffffff, 0x3801c00e007003801c00e007003801c00e007, 0x3ff1ff8, 0x3801c00e007003801c00e007003801fff1ff8, 0x41041040000000041000041040000000001000000000001000000, 0x0, 0x41041040000000041000041040000000001000000000001000000⟩,
  ⟨0x3e0, 0x1fffffffffc000000, 0xc006003001800c006003001800c0060030018, 0x1fe7ff3ff9c000000, 0xc006003001800c0060031fe7ff3ff9c030018, 0x1041040000040000000000000000040000000000040000, 0x0, 0x1041040000040000000000000000040000000000040000⟩,
  ⟨0x7c00, 0x7fffffe0000000000000000, 0x7003801c00e007003801c00e007003801c00e0, 0x7c7fe3e0000000000000000, 0x7003801c00e00707c7fe3e0e007003801c00e0, 0x40000001041001000041000001041000000001000000000001000, 0x0, 0x40000001041001000041000001041000000001000000000001000⟩,
  ⟨0xf8000, 0x3fffffffff80000000000000000000000, 0x1800c006003001800c006003001800c00600300, 0x39ffcffe7f80000000000000000000000, 0x1800c039ffcffe7f8c006003001800c00600300, 0x1041000000040040000000000000000000000040000000000040, 0x0, 0x1041000000040040000000000000000000000040000000000040⟩,
  ⟨0x1f00000, 0xffffffc00000000000000000000000000000000, 0xe007003801c00e007003801c00e007003801c00, 0x1ff8ffc00000000000000000000000000000000, 0x1ff8fff801c00e007003801c00e007003801c00, 0x40000001001001000000000041040000001000000000000, 0x0, 0x40000001001001000000000041040000001000000000000⟩,
  ⟨0x108421, 0xfff8003ffe0000007ffc001fff, 0x200100080040020010008004002001000800400, 0xdff80037fe0000006ffc001bff, 0x2001000800400dff90037fe4002006ffc801bff, 0x1000041000001000000040001000041000000000040000000000, 0x0, 0x1000041000001000000040001000041000000000040000000000⟩,
  ⟨0x210842, 0x1fff0000000000000fff8000000000, 0x410a085042821410a085042821410a085042821, 0x17de0000000000000bef0000000000, 0x410a0850437de410a085042821bef2085042821, 0x40040000040040000000000000000000000000000000000000000, 0x0, 0x40040000040040000000000000000000000000000000000000000⟩,
  ⟨0x421084, 0x7ffc0000000000000001fff0000003ffe000, 0xa005002801400a005002801400a00500280140, 0x7afc0000000000000001ebf0000003d7e000, 0xa07afc2801400a00500281ebf0a00503d7e140, 0x1000000000000000001000040000000000000001000000000, 0x0, 0x1000000000000000001000040000000000000001000000000⟩,
  ⟨0x842108, 0xfff8003ffe0000007ffc0000000000000000000, 0x5002801400a005002801400a005002801400a, 0xffa8003fea0000007fd40000000000000000000, 0xffa802bfea00a0057fd401400a005002801400a, 0x1000000000000040001000000000000000040000000, 0x0, 0x1000000000000040001000000000000000040000000⟩,
  ⟨0x1084210, 0x0, 0x94a4a5252929494a4a5252929494a4a52529294, 0x0, 0x94a4a5252929494a4a5252929494a4a52529294, 0x1001041041000000000001, 0x0, 0x1001041041000000000001⟩]
abbrev search119 (s : St) : Bool := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 11 s.ls s.pz s.ws
abbrev states119 : List St := (iw119.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249249248e38e38e38e38e38e38a28a28a28a28a1861860 11)).map (fun l => ⟨0, Nat.sub 0x9249249249249248e38e38e38e38e38e38a28a28a28a28a1861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata119 : checkNode 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249249248e38e38e38e38e38e38a28a28a28a28a1861860 11 [(16236015,11), (32538623,10), (33522687,10), (33553439,10), (33554400,10), (24895223,9), (29224827,9), (32472030,9), (507375,9), (15744495,9), (16220655,9), (16235535,9), (16236000,9), (1048575,9), (473550,8), (1014750,8), (24871671,8), (29197179,8), (32441310,8), (24895200,8), (29224800,8), (32472000,8), (1016831,8), (33521695,8), (1048544,8), (32538592,8), (984030,7), (30438429,7), (24870935,7), (31359005,7), (32440350,7), (1014720,7), (28340064,7), (30439328,7), (31488960,7), (31359904,7)] iw119 = true := by decide +kernel
def root119_0 : List St := (states119.drop 0).take 1
def kids119_0 := (root119_0).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root119_1 : List St := (states119.drop 1).take 1
def kids119_1 := (root119_1).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root119_2 : List St := (states119.drop 2).take 1
def kids119_2 := (root119_2).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root119_3 : List St := (states119.drop 3).take 1
def kids119_3 := (root119_3).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root119_4 : List St := (states119.drop 4).take 1
def kids119_4 := (root119_4).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root119_5 : List St := (states119.drop 5).take 1
def kids119_5 := (root119_5).flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
abbrev smallSearch119 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_0 : ((kids119_0.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_2 : ((kids119_0.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_4 : ((kids119_0.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_6 : ((kids119_0.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_8 : ((kids119_0.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_10 : ((kids119_0.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_12 : ((kids119_0.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_14 : ((kids119_0.drop 14).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_16 : ((kids119_0.drop 16).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_18 : ((kids119_0.drop 18).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_20 : ((kids119_0.drop 20).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_22 : ((kids119_0.drop 22).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_24 : ((kids119_0.drop 24).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_26 : ((kids119_0.drop 26).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_0_28 : (kids119_0.drop 28).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_0 : kids119_0.all smallSearch119 = true := by
  apply all_first kids119_0 smallSearch119 2 shard119_0_0
  apply all_next kids119_0 smallSearch119 2 2 shard119_0_2
  apply all_next kids119_0 smallSearch119 4 2 shard119_0_4
  apply all_next kids119_0 smallSearch119 6 2 shard119_0_6
  apply all_next kids119_0 smallSearch119 8 2 shard119_0_8
  apply all_next kids119_0 smallSearch119 10 2 shard119_0_10
  apply all_next kids119_0 smallSearch119 12 2 shard119_0_12
  apply all_next kids119_0 smallSearch119 14 2 shard119_0_14
  apply all_next kids119_0 smallSearch119 16 2 shard119_0_16
  apply all_next kids119_0 smallSearch119 18 2 shard119_0_18
  apply all_next kids119_0 smallSearch119 20 2 shard119_0_20
  apply all_next kids119_0 smallSearch119 22 2 shard119_0_22
  apply all_next kids119_0 smallSearch119 24 2 shard119_0_24
  apply all_next kids119_0 smallSearch119 26 2 shard119_0_26
  exact shard119_0_28
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_0 : (root119_0).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_0) (by decide +kernel) children119_0
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_0 : ((kids119_1.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_2 : ((kids119_1.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_4 : ((kids119_1.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_6 : ((kids119_1.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_8 : ((kids119_1.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_10 : ((kids119_1.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_12 : ((kids119_1.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_14 : ((kids119_1.drop 14).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_16 : ((kids119_1.drop 16).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_18 : ((kids119_1.drop 18).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_20 : ((kids119_1.drop 20).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_22 : ((kids119_1.drop 22).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_24 : ((kids119_1.drop 24).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_26 : ((kids119_1.drop 26).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_28 : ((kids119_1.drop 28).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_30 : ((kids119_1.drop 30).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_32 : ((kids119_1.drop 32).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_34 : ((kids119_1.drop 34).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_36 : ((kids119_1.drop 36).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_1_38 : (kids119_1.drop 38).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_1 : kids119_1.all smallSearch119 = true := by
  apply all_first kids119_1 smallSearch119 2 shard119_1_0
  apply all_next kids119_1 smallSearch119 2 2 shard119_1_2
  apply all_next kids119_1 smallSearch119 4 2 shard119_1_4
  apply all_next kids119_1 smallSearch119 6 2 shard119_1_6
  apply all_next kids119_1 smallSearch119 8 2 shard119_1_8
  apply all_next kids119_1 smallSearch119 10 2 shard119_1_10
  apply all_next kids119_1 smallSearch119 12 2 shard119_1_12
  apply all_next kids119_1 smallSearch119 14 2 shard119_1_14
  apply all_next kids119_1 smallSearch119 16 2 shard119_1_16
  apply all_next kids119_1 smallSearch119 18 2 shard119_1_18
  apply all_next kids119_1 smallSearch119 20 2 shard119_1_20
  apply all_next kids119_1 smallSearch119 22 2 shard119_1_22
  apply all_next kids119_1 smallSearch119 24 2 shard119_1_24
  apply all_next kids119_1 smallSearch119 26 2 shard119_1_26
  apply all_next kids119_1 smallSearch119 28 2 shard119_1_28
  apply all_next kids119_1 smallSearch119 30 2 shard119_1_30
  apply all_next kids119_1 smallSearch119 32 2 shard119_1_32
  apply all_next kids119_1 smallSearch119 34 2 shard119_1_34
  apply all_next kids119_1 smallSearch119 36 2 shard119_1_36
  exact shard119_1_38
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_1 : (root119_1).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_1) (by decide +kernel) children119_1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_0 : ((kids119_2.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_2 : ((kids119_2.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_4 : ((kids119_2.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_6 : ((kids119_2.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_8 : ((kids119_2.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_10 : ((kids119_2.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_12 : ((kids119_2.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_14 : ((kids119_2.drop 14).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_16 : ((kids119_2.drop 16).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_18 : ((kids119_2.drop 18).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_20 : ((kids119_2.drop 20).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_22 : ((kids119_2.drop 22).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_24 : ((kids119_2.drop 24).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_26 : ((kids119_2.drop 26).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_28 : ((kids119_2.drop 28).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_30 : ((kids119_2.drop 30).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_32 : ((kids119_2.drop 32).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_34 : ((kids119_2.drop 34).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_36 : ((kids119_2.drop 36).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_38 : ((kids119_2.drop 38).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_2_40 : (kids119_2.drop 40).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_2 : kids119_2.all smallSearch119 = true := by
  apply all_first kids119_2 smallSearch119 2 shard119_2_0
  apply all_next kids119_2 smallSearch119 2 2 shard119_2_2
  apply all_next kids119_2 smallSearch119 4 2 shard119_2_4
  apply all_next kids119_2 smallSearch119 6 2 shard119_2_6
  apply all_next kids119_2 smallSearch119 8 2 shard119_2_8
  apply all_next kids119_2 smallSearch119 10 2 shard119_2_10
  apply all_next kids119_2 smallSearch119 12 2 shard119_2_12
  apply all_next kids119_2 smallSearch119 14 2 shard119_2_14
  apply all_next kids119_2 smallSearch119 16 2 shard119_2_16
  apply all_next kids119_2 smallSearch119 18 2 shard119_2_18
  apply all_next kids119_2 smallSearch119 20 2 shard119_2_20
  apply all_next kids119_2 smallSearch119 22 2 shard119_2_22
  apply all_next kids119_2 smallSearch119 24 2 shard119_2_24
  apply all_next kids119_2 smallSearch119 26 2 shard119_2_26
  apply all_next kids119_2 smallSearch119 28 2 shard119_2_28
  apply all_next kids119_2 smallSearch119 30 2 shard119_2_30
  apply all_next kids119_2 smallSearch119 32 2 shard119_2_32
  apply all_next kids119_2 smallSearch119 34 2 shard119_2_34
  apply all_next kids119_2 smallSearch119 36 2 shard119_2_36
  apply all_next kids119_2 smallSearch119 38 2 shard119_2_38
  exact shard119_2_40
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_2 : (root119_2).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_2) (by decide +kernel) children119_2
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_0 : ((kids119_3.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_2 : ((kids119_3.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_4 : ((kids119_3.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_6 : ((kids119_3.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_8 : ((kids119_3.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_10 : ((kids119_3.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_12 : ((kids119_3.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_14 : ((kids119_3.drop 14).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_16 : ((kids119_3.drop 16).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_18 : ((kids119_3.drop 18).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_20 : ((kids119_3.drop 20).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_22 : ((kids119_3.drop 22).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_24 : ((kids119_3.drop 24).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_26 : ((kids119_3.drop 26).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_28 : ((kids119_3.drop 28).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_30 : ((kids119_3.drop 30).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_32 : ((kids119_3.drop 32).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_34 : ((kids119_3.drop 34).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_36 : ((kids119_3.drop 36).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_3_38 : (kids119_3.drop 38).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_3 : kids119_3.all smallSearch119 = true := by
  apply all_first kids119_3 smallSearch119 2 shard119_3_0
  apply all_next kids119_3 smallSearch119 2 2 shard119_3_2
  apply all_next kids119_3 smallSearch119 4 2 shard119_3_4
  apply all_next kids119_3 smallSearch119 6 2 shard119_3_6
  apply all_next kids119_3 smallSearch119 8 2 shard119_3_8
  apply all_next kids119_3 smallSearch119 10 2 shard119_3_10
  apply all_next kids119_3 smallSearch119 12 2 shard119_3_12
  apply all_next kids119_3 smallSearch119 14 2 shard119_3_14
  apply all_next kids119_3 smallSearch119 16 2 shard119_3_16
  apply all_next kids119_3 smallSearch119 18 2 shard119_3_18
  apply all_next kids119_3 smallSearch119 20 2 shard119_3_20
  apply all_next kids119_3 smallSearch119 22 2 shard119_3_22
  apply all_next kids119_3 smallSearch119 24 2 shard119_3_24
  apply all_next kids119_3 smallSearch119 26 2 shard119_3_26
  apply all_next kids119_3 smallSearch119 28 2 shard119_3_28
  apply all_next kids119_3 smallSearch119 30 2 shard119_3_30
  apply all_next kids119_3 smallSearch119 32 2 shard119_3_32
  apply all_next kids119_3 smallSearch119 34 2 shard119_3_34
  apply all_next kids119_3 smallSearch119 36 2 shard119_3_36
  exact shard119_3_38
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_3 : (root119_3).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_3) (by decide +kernel) children119_3
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_0 : ((kids119_4.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_2 : ((kids119_4.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_4 : ((kids119_4.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_6 : ((kids119_4.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_8 : ((kids119_4.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_10 : ((kids119_4.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_12 : ((kids119_4.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_14 : ((kids119_4.drop 14).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_16 : ((kids119_4.drop 16).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_18 : ((kids119_4.drop 18).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_20 : ((kids119_4.drop 20).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_22 : ((kids119_4.drop 22).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_24 : ((kids119_4.drop 24).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_26 : ((kids119_4.drop 26).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_28 : ((kids119_4.drop 28).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_30 : ((kids119_4.drop 30).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_32 : ((kids119_4.drop 32).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_34 : ((kids119_4.drop 34).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_36 : ((kids119_4.drop 36).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_38 : ((kids119_4.drop 38).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_4_40 : (kids119_4.drop 40).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_4 : kids119_4.all smallSearch119 = true := by
  apply all_first kids119_4 smallSearch119 2 shard119_4_0
  apply all_next kids119_4 smallSearch119 2 2 shard119_4_2
  apply all_next kids119_4 smallSearch119 4 2 shard119_4_4
  apply all_next kids119_4 smallSearch119 6 2 shard119_4_6
  apply all_next kids119_4 smallSearch119 8 2 shard119_4_8
  apply all_next kids119_4 smallSearch119 10 2 shard119_4_10
  apply all_next kids119_4 smallSearch119 12 2 shard119_4_12
  apply all_next kids119_4 smallSearch119 14 2 shard119_4_14
  apply all_next kids119_4 smallSearch119 16 2 shard119_4_16
  apply all_next kids119_4 smallSearch119 18 2 shard119_4_18
  apply all_next kids119_4 smallSearch119 20 2 shard119_4_20
  apply all_next kids119_4 smallSearch119 22 2 shard119_4_22
  apply all_next kids119_4 smallSearch119 24 2 shard119_4_24
  apply all_next kids119_4 smallSearch119 26 2 shard119_4_26
  apply all_next kids119_4 smallSearch119 28 2 shard119_4_28
  apply all_next kids119_4 smallSearch119 30 2 shard119_4_30
  apply all_next kids119_4 smallSearch119 32 2 shard119_4_32
  apply all_next kids119_4 smallSearch119 34 2 shard119_4_34
  apply all_next kids119_4 smallSearch119 36 2 shard119_4_36
  apply all_next kids119_4 smallSearch119 38 2 shard119_4_38
  exact shard119_4_40
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_4 : (root119_4).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_4) (by decide +kernel) children119_4
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_0 : ((kids119_5.drop 0).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_2 : ((kids119_5.drop 2).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_4 : ((kids119_5.drop 4).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_6 : ((kids119_5.drop 6).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_8 : ((kids119_5.drop 8).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_10 : ((kids119_5.drop 10).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_12 : ((kids119_5.drop 12).take 2).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_14 : ((kids119_5.drop 14).take 2).all smallSearch119 = true := by decide +kernel
def selected119_5_16 := ((kids119_5.drop 16).take 2)
def grand119_5_16 := selected119_5_16.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_16 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_0 : ((grand119_5_16.drop 0).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_6 : ((grand119_5_16.drop 6).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_12 : ((grand119_5_16.drop 12).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_18 : ((grand119_5_16.drop 18).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_24 : ((grand119_5_16.drop 24).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_30 : ((grand119_5_16.drop 30).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_36 : ((grand119_5_16.drop 36).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_42 : ((grand119_5_16.drop 42).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_48 : ((grand119_5_16.drop 48).take 6).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_16_54 : (grand119_5_16.drop 54).all grandSearch119_5_16 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_16 : grand119_5_16.all grandSearch119_5_16 = true := by
  apply all_first grand119_5_16 grandSearch119_5_16 6 grandPart119_5_16_0
  apply all_next grand119_5_16 grandSearch119_5_16 6 6 grandPart119_5_16_6
  apply all_next grand119_5_16 grandSearch119_5_16 12 6 grandPart119_5_16_12
  apply all_next grand119_5_16 grandSearch119_5_16 18 6 grandPart119_5_16_18
  apply all_next grand119_5_16 grandSearch119_5_16 24 6 grandPart119_5_16_24
  apply all_next grand119_5_16 grandSearch119_5_16 30 6 grandPart119_5_16_30
  apply all_next grand119_5_16 grandSearch119_5_16 36 6 grandPart119_5_16_36
  apply all_next grand119_5_16 grandSearch119_5_16 42 6 grandPart119_5_16_42
  apply all_next grand119_5_16 grandSearch119_5_16 48 6 grandPart119_5_16_48
  exact grandPart119_5_16_54
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_16 : ((kids119_5.drop 16).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_16 (by decide +kernel) grandAll119_5_16
def selected119_5_18 := ((kids119_5.drop 18).take 2)
def grand119_5_18 := selected119_5_18.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_18 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_0 : ((grand119_5_18.drop 0).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_6 : ((grand119_5_18.drop 6).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_12 : ((grand119_5_18.drop 12).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_18 : ((grand119_5_18.drop 18).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_24 : ((grand119_5_18.drop 24).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_30 : ((grand119_5_18.drop 30).take 6).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_18_36 : (grand119_5_18.drop 36).all grandSearch119_5_18 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_18 : grand119_5_18.all grandSearch119_5_18 = true := by
  apply all_first grand119_5_18 grandSearch119_5_18 6 grandPart119_5_18_0
  apply all_next grand119_5_18 grandSearch119_5_18 6 6 grandPart119_5_18_6
  apply all_next grand119_5_18 grandSearch119_5_18 12 6 grandPart119_5_18_12
  apply all_next grand119_5_18 grandSearch119_5_18 18 6 grandPart119_5_18_18
  apply all_next grand119_5_18 grandSearch119_5_18 24 6 grandPart119_5_18_24
  apply all_next grand119_5_18 grandSearch119_5_18 30 6 grandPart119_5_18_30
  exact grandPart119_5_18_36
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_18 : ((kids119_5.drop 18).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_18 (by decide +kernel) grandAll119_5_18
def selected119_5_20 := ((kids119_5.drop 20).take 2)
def grand119_5_20 := selected119_5_20.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_20 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_20_0 : ((grand119_5_20.drop 0).take 6).all grandSearch119_5_20 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_20_6 : ((grand119_5_20.drop 6).take 6).all grandSearch119_5_20 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_20_12 : ((grand119_5_20.drop 12).take 6).all grandSearch119_5_20 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_20_18 : (grand119_5_20.drop 18).all grandSearch119_5_20 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_20 : grand119_5_20.all grandSearch119_5_20 = true := by
  apply all_first grand119_5_20 grandSearch119_5_20 6 grandPart119_5_20_0
  apply all_next grand119_5_20 grandSearch119_5_20 6 6 grandPart119_5_20_6
  apply all_next grand119_5_20 grandSearch119_5_20 12 6 grandPart119_5_20_12
  exact grandPart119_5_20_18
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_20 : ((kids119_5.drop 20).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_20 (by decide +kernel) grandAll119_5_20
def selected119_5_22 := ((kids119_5.drop 22).take 2)
def grand119_5_22 := selected119_5_22.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_22 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_0 : ((grand119_5_22.drop 0).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_6 : ((grand119_5_22.drop 6).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_12 : ((grand119_5_22.drop 12).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_18 : ((grand119_5_22.drop 18).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_24 : ((grand119_5_22.drop 24).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_30 : ((grand119_5_22.drop 30).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_36 : ((grand119_5_22.drop 36).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_42 : ((grand119_5_22.drop 42).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_48 : ((grand119_5_22.drop 48).take 6).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_22_54 : (grand119_5_22.drop 54).all grandSearch119_5_22 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_22 : grand119_5_22.all grandSearch119_5_22 = true := by
  apply all_first grand119_5_22 grandSearch119_5_22 6 grandPart119_5_22_0
  apply all_next grand119_5_22 grandSearch119_5_22 6 6 grandPart119_5_22_6
  apply all_next grand119_5_22 grandSearch119_5_22 12 6 grandPart119_5_22_12
  apply all_next grand119_5_22 grandSearch119_5_22 18 6 grandPart119_5_22_18
  apply all_next grand119_5_22 grandSearch119_5_22 24 6 grandPart119_5_22_24
  apply all_next grand119_5_22 grandSearch119_5_22 30 6 grandPart119_5_22_30
  apply all_next grand119_5_22 grandSearch119_5_22 36 6 grandPart119_5_22_36
  apply all_next grand119_5_22 grandSearch119_5_22 42 6 grandPart119_5_22_42
  apply all_next grand119_5_22 grandSearch119_5_22 48 6 grandPart119_5_22_48
  exact grandPart119_5_22_54
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_22 : ((kids119_5.drop 22).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_22 (by decide +kernel) grandAll119_5_22
def selected119_5_24 := ((kids119_5.drop 24).take 2)
def grand119_5_24 := selected119_5_24.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_24 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_0 : ((grand119_5_24.drop 0).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_6 : ((grand119_5_24.drop 6).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_12 : ((grand119_5_24.drop 12).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_18 : ((grand119_5_24.drop 18).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_24 : ((grand119_5_24.drop 24).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_30 : ((grand119_5_24.drop 30).take 6).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_24_36 : (grand119_5_24.drop 36).all grandSearch119_5_24 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_24 : grand119_5_24.all grandSearch119_5_24 = true := by
  apply all_first grand119_5_24 grandSearch119_5_24 6 grandPart119_5_24_0
  apply all_next grand119_5_24 grandSearch119_5_24 6 6 grandPart119_5_24_6
  apply all_next grand119_5_24 grandSearch119_5_24 12 6 grandPart119_5_24_12
  apply all_next grand119_5_24 grandSearch119_5_24 18 6 grandPart119_5_24_18
  apply all_next grand119_5_24 grandSearch119_5_24 24 6 grandPart119_5_24_24
  apply all_next grand119_5_24 grandSearch119_5_24 30 6 grandPart119_5_24_30
  exact grandPart119_5_24_36
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_24 : ((kids119_5.drop 24).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_24 (by decide +kernel) grandAll119_5_24
def selected119_5_26 := ((kids119_5.drop 26).take 2)
def grand119_5_26 := selected119_5_26.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_26 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_26_0 : ((grand119_5_26.drop 0).take 6).all grandSearch119_5_26 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_26_6 : ((grand119_5_26.drop 6).take 6).all grandSearch119_5_26 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_26_12 : (grand119_5_26.drop 12).all grandSearch119_5_26 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_26 : grand119_5_26.all grandSearch119_5_26 = true := by
  apply all_first grand119_5_26 grandSearch119_5_26 6 grandPart119_5_26_0
  apply all_next grand119_5_26 grandSearch119_5_26 6 6 grandPart119_5_26_6
  exact grandPart119_5_26_12
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_26 : ((kids119_5.drop 26).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_26 (by decide +kernel) grandAll119_5_26
def selected119_5_28 := ((kids119_5.drop 28).take 2)
def grand119_5_28 := selected119_5_28.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_28 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_28_0 : ((grand119_5_28.drop 0).take 6).all grandSearch119_5_28 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_28_6 : ((grand119_5_28.drop 6).take 6).all grandSearch119_5_28 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_28_12 : (grand119_5_28.drop 12).all grandSearch119_5_28 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_28 : grand119_5_28.all grandSearch119_5_28 = true := by
  apply all_first grand119_5_28 grandSearch119_5_28 6 grandPart119_5_28_0
  apply all_next grand119_5_28 grandSearch119_5_28 6 6 grandPart119_5_28_6
  exact grandPart119_5_28_12
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_28 : ((kids119_5.drop 28).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_28 (by decide +kernel) grandAll119_5_28
def selected119_5_30 := ((kids119_5.drop 30).take 2)
def grand119_5_30 := selected119_5_30.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_30 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_30_0 : ((grand119_5_30.drop 0).take 6).all grandSearch119_5_30 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_30_6 : ((grand119_5_30.drop 6).take 6).all grandSearch119_5_30 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_30_12 : ((grand119_5_30.drop 12).take 6).all grandSearch119_5_30 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_30_18 : (grand119_5_30.drop 18).all grandSearch119_5_30 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_30 : grand119_5_30.all grandSearch119_5_30 = true := by
  apply all_first grand119_5_30 grandSearch119_5_30 6 grandPart119_5_30_0
  apply all_next grand119_5_30 grandSearch119_5_30 6 6 grandPart119_5_30_6
  apply all_next grand119_5_30 grandSearch119_5_30 12 6 grandPart119_5_30_12
  exact grandPart119_5_30_18
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_30 : ((kids119_5.drop 30).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_30 (by decide +kernel) grandAll119_5_30
def selected119_5_32 := ((kids119_5.drop 32).take 2)
def grand119_5_32 := selected119_5_32.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_32 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_32_0 : ((grand119_5_32.drop 0).take 6).all grandSearch119_5_32 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_32_6 : (grand119_5_32.drop 6).all grandSearch119_5_32 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_32 : grand119_5_32.all grandSearch119_5_32 = true := by
  apply all_first grand119_5_32 grandSearch119_5_32 6 grandPart119_5_32_0
  exact grandPart119_5_32_6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_32 : ((kids119_5.drop 32).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_32 (by decide +kernel) grandAll119_5_32
def selected119_5_34 := ((kids119_5.drop 34).take 2)
def grand119_5_34 := selected119_5_34.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_34 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_34_0 : ((grand119_5_34.drop 0).take 6).all grandSearch119_5_34 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_34_6 : (grand119_5_34.drop 6).all grandSearch119_5_34 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_34 : grand119_5_34.all grandSearch119_5_34 = true := by
  apply all_first grand119_5_34 grandSearch119_5_34 6 grandPart119_5_34_0
  exact grandPart119_5_34_6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_34 : ((kids119_5.drop 34).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_34 (by decide +kernel) grandAll119_5_34
def selected119_5_36 := ((kids119_5.drop 36).take 2)
def grand119_5_36 := selected119_5_36.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_36 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_0 : ((grand119_5_36.drop 0).take 6).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_6 : ((grand119_5_36.drop 6).take 6).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_12 : ((grand119_5_36.drop 12).take 6).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_18 : ((grand119_5_36.drop 18).take 6).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_24 : ((grand119_5_36.drop 24).take 6).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_36_30 : (grand119_5_36.drop 30).all grandSearch119_5_36 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_36 : grand119_5_36.all grandSearch119_5_36 = true := by
  apply all_first grand119_5_36 grandSearch119_5_36 6 grandPart119_5_36_0
  apply all_next grand119_5_36 grandSearch119_5_36 6 6 grandPart119_5_36_6
  apply all_next grand119_5_36 grandSearch119_5_36 12 6 grandPart119_5_36_12
  apply all_next grand119_5_36 grandSearch119_5_36 18 6 grandPart119_5_36_18
  apply all_next grand119_5_36 grandSearch119_5_36 24 6 grandPart119_5_36_24
  exact grandPart119_5_36_30
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_36 : ((kids119_5.drop 36).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_36 (by decide +kernel) grandAll119_5_36
def selected119_5_38 := ((kids119_5.drop 38).take 2)
def grand119_5_38 := selected119_5_38.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_38 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_0 : ((grand119_5_38.drop 0).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_6 : ((grand119_5_38.drop 6).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_12 : ((grand119_5_38.drop 12).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_18 : ((grand119_5_38.drop 18).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_24 : ((grand119_5_38.drop 24).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_30 : ((grand119_5_38.drop 30).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_36 : ((grand119_5_38.drop 36).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_42 : ((grand119_5_38.drop 42).take 6).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_38_48 : (grand119_5_38.drop 48).all grandSearch119_5_38 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_38 : grand119_5_38.all grandSearch119_5_38 = true := by
  apply all_first grand119_5_38 grandSearch119_5_38 6 grandPart119_5_38_0
  apply all_next grand119_5_38 grandSearch119_5_38 6 6 grandPart119_5_38_6
  apply all_next grand119_5_38 grandSearch119_5_38 12 6 grandPart119_5_38_12
  apply all_next grand119_5_38 grandSearch119_5_38 18 6 grandPart119_5_38_18
  apply all_next grand119_5_38 grandSearch119_5_38 24 6 grandPart119_5_38_24
  apply all_next grand119_5_38 grandSearch119_5_38 30 6 grandPart119_5_38_30
  apply all_next grand119_5_38 grandSearch119_5_38 36 6 grandPart119_5_38_36
  apply all_next grand119_5_38 grandSearch119_5_38 42 6 grandPart119_5_38_42
  exact grandPart119_5_38_48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_38 : ((kids119_5.drop 38).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_38 (by decide +kernel) grandAll119_5_38
def selected119_5_40 := ((kids119_5.drop 40).take 2)
def grand119_5_40 := selected119_5_40.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_40 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_40_0 : ((grand119_5_40.drop 0).take 6).all grandSearch119_5_40 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_40_6 : (grand119_5_40.drop 6).all grandSearch119_5_40 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_40 : grand119_5_40.all grandSearch119_5_40 = true := by
  apply all_first grand119_5_40 grandSearch119_5_40 6 grandPart119_5_40_0
  exact grandPart119_5_40_6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_40 : ((kids119_5.drop 40).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_40 (by decide +kernel) grandAll119_5_40
def selected119_5_42 := ((kids119_5.drop 42).take 2)
def grand119_5_42 := selected119_5_42.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_42 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_42_0 : ((grand119_5_42.drop 0).take 6).all grandSearch119_5_42 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_42_6 : ((grand119_5_42.drop 6).take 6).all grandSearch119_5_42 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_42_12 : ((grand119_5_42.drop 12).take 6).all grandSearch119_5_42 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_42_18 : (grand119_5_42.drop 18).all grandSearch119_5_42 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_42 : grand119_5_42.all grandSearch119_5_42 = true := by
  apply all_first grand119_5_42 grandSearch119_5_42 6 grandPart119_5_42_0
  apply all_next grand119_5_42 grandSearch119_5_42 6 6 grandPart119_5_42_6
  apply all_next grand119_5_42 grandSearch119_5_42 12 6 grandPart119_5_42_12
  exact grandPart119_5_42_18
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_42 : ((kids119_5.drop 42).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_42 (by decide +kernel) grandAll119_5_42
def selected119_5_44 := ((kids119_5.drop 44).take 2)
def grand119_5_44 := selected119_5_44.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_44 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_44_0 : ((grand119_5_44.drop 0).take 6).all grandSearch119_5_44 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_44_6 : ((grand119_5_44.drop 6).take 6).all grandSearch119_5_44 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_44_12 : (grand119_5_44.drop 12).all grandSearch119_5_44 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_44 : grand119_5_44.all grandSearch119_5_44 = true := by
  apply all_first grand119_5_44 grandSearch119_5_44 6 grandPart119_5_44_0
  apply all_next grand119_5_44 grandSearch119_5_44 6 6 grandPart119_5_44_6
  exact grandPart119_5_44_12
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_44 : ((kids119_5.drop 44).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_44 (by decide +kernel) grandAll119_5_44
def selected119_5_46 := ((kids119_5.drop 46).take 2)
def grand119_5_46 := selected119_5_46.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_46 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_46_0 : ((grand119_5_46.drop 0).take 6).all grandSearch119_5_46 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_46_6 : ((grand119_5_46.drop 6).take 6).all grandSearch119_5_46 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_46_12 : (grand119_5_46.drop 12).all grandSearch119_5_46 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_46 : grand119_5_46.all grandSearch119_5_46 = true := by
  apply all_first grand119_5_46 grandSearch119_5_46 6 grandPart119_5_46_0
  apply all_next grand119_5_46 grandSearch119_5_46 6 6 grandPart119_5_46_6
  exact grandPart119_5_46_12
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_46 : ((kids119_5.drop 46).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_46 (by decide +kernel) grandAll119_5_46
def selected119_5_48 := ((kids119_5.drop 48).take 2)
def grand119_5_48 := selected119_5_48.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_48 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_48_0 : ((grand119_5_48.drop 0).take 6).all grandSearch119_5_48 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_48_6 : ((grand119_5_48.drop 6).take 6).all grandSearch119_5_48 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_48_12 : ((grand119_5_48.drop 12).take 6).all grandSearch119_5_48 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_48_18 : (grand119_5_48.drop 18).all grandSearch119_5_48 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_48 : grand119_5_48.all grandSearch119_5_48 = true := by
  apply all_first grand119_5_48 grandSearch119_5_48 6 grandPart119_5_48_0
  apply all_next grand119_5_48 grandSearch119_5_48 6 6 grandPart119_5_48_6
  apply all_next grand119_5_48 grandSearch119_5_48 12 6 grandPart119_5_48_12
  exact grandPart119_5_48_18
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_48 : ((kids119_5.drop 48).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_48 (by decide +kernel) grandAll119_5_48
def selected119_5_50 := ((kids119_5.drop 50).take 2)
def grand119_5_50 := selected119_5_50.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_50 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_50_0 : ((grand119_5_50.drop 0).take 6).all grandSearch119_5_50 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_50_6 : ((grand119_5_50.drop 6).take 6).all grandSearch119_5_50 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_50_12 : ((grand119_5_50.drop 12).take 6).all grandSearch119_5_50 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_50_18 : (grand119_5_50.drop 18).all grandSearch119_5_50 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_50 : grand119_5_50.all grandSearch119_5_50 = true := by
  apply all_first grand119_5_50 grandSearch119_5_50 6 grandPart119_5_50_0
  apply all_next grand119_5_50 grandSearch119_5_50 6 6 grandPart119_5_50_6
  apply all_next grand119_5_50 grandSearch119_5_50 12 6 grandPart119_5_50_12
  exact grandPart119_5_50_18
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_50 : ((kids119_5.drop 50).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_50 (by decide +kernel) grandAll119_5_50
def selected119_5_52 := ((kids119_5.drop 52).take 2)
def grand119_5_52 := selected119_5_52.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_52 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_52_0 : ((grand119_5_52.drop 0).take 6).all grandSearch119_5_52 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_52_6 : (grand119_5_52.drop 6).all grandSearch119_5_52 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_52 : grand119_5_52.all grandSearch119_5_52 = true := by
  apply all_first grand119_5_52 grandSearch119_5_52 6 grandPart119_5_52_0
  exact grandPart119_5_52_6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_52 : ((kids119_5.drop 52).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_52 (by decide +kernel) grandAll119_5_52
def selected119_5_54 := ((kids119_5.drop 54).take 2)
def grand119_5_54 := selected119_5_54.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_54 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_0 : ((grand119_5_54.drop 0).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_6 : ((grand119_5_54.drop 6).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_12 : ((grand119_5_54.drop 12).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_18 : ((grand119_5_54.drop 18).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_24 : ((grand119_5_54.drop 24).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_30 : ((grand119_5_54.drop 30).take 6).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_54_36 : (grand119_5_54.drop 36).all grandSearch119_5_54 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_54 : grand119_5_54.all grandSearch119_5_54 = true := by
  apply all_first grand119_5_54 grandSearch119_5_54 6 grandPart119_5_54_0
  apply all_next grand119_5_54 grandSearch119_5_54 6 6 grandPart119_5_54_6
  apply all_next grand119_5_54 grandSearch119_5_54 12 6 grandPart119_5_54_12
  apply all_next grand119_5_54 grandSearch119_5_54 18 6 grandPart119_5_54_18
  apply all_next grand119_5_54 grandSearch119_5_54 24 6 grandPart119_5_54_24
  apply all_next grand119_5_54 grandSearch119_5_54 30 6 grandPart119_5_54_30
  exact grandPart119_5_54_36
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_54 : ((kids119_5.drop 54).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_54 (by decide +kernel) grandAll119_5_54
def selected119_5_56 := ((kids119_5.drop 56).take 2)
def grand119_5_56 := selected119_5_56.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev grandSearch119_5_56 (s : St) := !noptF 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_56_0 : ((grand119_5_56.drop 0).take 6).all grandSearch119_5_56 = true := by decide +kernel
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma grandPart119_5_56_6 : (grand119_5_56.drop 6).all grandSearch119_5_56 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma grandAll119_5_56 : grand119_5_56.all grandSearch119_5_56 = true := by
  apply all_first grand119_5_56 grandSearch119_5_56 6 grandPart119_5_56_0
  exact grandPart119_5_56_6
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_56 : ((kids119_5.drop 56).take 2).all smallSearch119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 selected119_5_56 (by decide +kernel) grandAll119_5_56
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma shard119_5_58 : (kids119_5.drop 58).all smallSearch119 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children119_5 : kids119_5.all smallSearch119 = true := by
  apply all_first kids119_5 smallSearch119 2 shard119_5_0
  apply all_next kids119_5 smallSearch119 2 2 shard119_5_2
  apply all_next kids119_5 smallSearch119 4 2 shard119_5_4
  apply all_next kids119_5 smallSearch119 6 2 shard119_5_6
  apply all_next kids119_5 smallSearch119 8 2 shard119_5_8
  apply all_next kids119_5 smallSearch119 10 2 shard119_5_10
  apply all_next kids119_5 smallSearch119 12 2 shard119_5_12
  apply all_next kids119_5 smallSearch119 14 2 shard119_5_14
  apply all_next kids119_5 smallSearch119 16 2 shard119_5_16
  apply all_next kids119_5 smallSearch119 18 2 shard119_5_18
  apply all_next kids119_5 smallSearch119 20 2 shard119_5_20
  apply all_next kids119_5 smallSearch119 22 2 shard119_5_22
  apply all_next kids119_5 smallSearch119 24 2 shard119_5_24
  apply all_next kids119_5 smallSearch119 26 2 shard119_5_26
  apply all_next kids119_5 smallSearch119 28 2 shard119_5_28
  apply all_next kids119_5 smallSearch119 30 2 shard119_5_30
  apply all_next kids119_5 smallSearch119 32 2 shard119_5_32
  apply all_next kids119_5 smallSearch119 34 2 shard119_5_34
  apply all_next kids119_5 smallSearch119 36 2 shard119_5_36
  apply all_next kids119_5 smallSearch119 38 2 shard119_5_38
  apply all_next kids119_5 smallSearch119 40 2 shard119_5_40
  apply all_next kids119_5 smallSearch119 42 2 shard119_5_42
  apply all_next kids119_5 smallSearch119 44 2 shard119_5_44
  apply all_next kids119_5 smallSearch119 46 2 shard119_5_46
  apply all_next kids119_5 smallSearch119 48 2 shard119_5_48
  apply all_next kids119_5 smallSearch119 50 2 shard119_5_50
  apply all_next kids119_5 smallSearch119 52 2 shard119_5_52
  apply all_next kids119_5 smallSearch119 54 2 shard119_5_54
  apply all_next kids119_5 smallSearch119 56 2 shard119_5_56
  exact shard119_5_58
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part119_5 : (root119_5).all search119 = true :=
  expand_refute 33554431 12952805 20601626 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root119_5) (by decide +kernel) children119_5
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma rest119 : (states119.drop 5).all search119 = true := by
  have hlen : (states119.drop 5).length ≤ 1 := by decide +kernel
  simpa only [root119_5, List.take_of_length_le hlen] using part119_5
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed119 : states119.all search119 = true := by
  apply all_first states119 search119 1 part119_0
  apply all_next states119 search119 1 1 part119_1
  apply all_next states119 search119 2 1 part119_2
  apply all_next states119 search119 3 1 part119_3
  apply all_next states119 search119 4 1 part119_4
  exact rest119
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower119 : SubRefute 33554431 11 := prove_submat metadata119 (ball_cons lower41 (ball_cons lower66 (ball_cons lower93 (ball_cons lower105 (ball_cons lower113 (ball_cons lower114 (ball_cons lower115 (ball_cons lower116 (ball_cons lower9 (ball_cons lower20 (ball_cons lower28 (ball_cons lower33 (ball_cons lower37 (ball_cons lower117 (ball_cons lower4 (ball_cons lower118 (ball_cons lower72 (ball_cons lower78 (ball_cons lower81 (ball_cons lower106 (ball_cons lower108 (ball_cons lower110 (ball_cons lower82 (ball_cons lower83 (ball_cons lower111 (ball_cons lower43 (ball_cons lower79 (ball_cons lower44 (ball_cons lower67 (ball_cons lower84 (ball_cons lower80 (ball_cons lower109 (ball_cons lower42 (ball_cons lower45 (ball_cons lower46 (ball_cons lower86 ball_nil)))))))))))))))))))))))))))))))))))) closed119

lemma main_refute : SubRefute CELL_FULL 11 := lower119
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (12952805 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩,
  ⟨.or, [10, 8]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [12, 7]⟩,
  ⟨.and, [13, 11]⟩,
  ⟨.or, [14, 4]⟩,
  ⟨.or, [15, 5]⟩,
  ⟨.or, [1, 3]⟩,
  ⟨.and, [17, 6]⟩,
  ⟨.or, [18, 16]⟩,
  ⟨.or, [13, 11]⟩,
  ⟨.and, [20, 19]⟩], 21⟩
lemma legal : FanInTwo witness := by simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_123782__k12

open PEqualNP.Outside.V_meta_123782__k12 in
theorem PEqualNP.Outside.V_meta_123782__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952805 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952805 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, legal, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra h
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
