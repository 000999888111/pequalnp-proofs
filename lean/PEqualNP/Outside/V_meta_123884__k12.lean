import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123884__k12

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
def TARGET_FULL : ℕ := 16065764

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
lemma hGOAL_eq : enc (allCells.map (fun p => (16065764 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def rawAv (raw : List ℕ) (M : ℕ) : Finset ℕ :=
  (raw.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def rawRefute (raw : List ℕ) (M k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (rawAv raw M)

theorem raw_of_lower {raw : List ℕ} {M k : ℕ} (sub : rawAv raw M ⊆ avM M)
    (h : SubRefute M k) : rawRefute raw M k := fun hb => h (build_subset hb sub)

theorem lower_weaken {M a b : ℕ} (h : SubRefute M a) (le : b ≤ a) : SubRefute M b :=
  fun hb => h (build_mono hb le)

def excludesLive (M target K : ℕ) (raw : List ℕ) : Prop :=
  ∀ zs : List ℕ, zs.length ≤ K → ¬ liveTrace (bopM M) (uopM M) target zs raw.toFinset

theorem excludesLive_of_raw {raw : List ℕ} {M U K B : ℕ}
    (hsub : U &&& M = U)
    (ht0 : (TARGET_FULL &&& M) &&& U ≠ 0) (ht1 : (TARGET_FULL &&& M) &&& U ≠ U)
    (hcost : K ≤ B + (raw.toFinset.filter (fun x => isFlatOn U x = true)).card)
    (h : rawRefute raw U B) : excludesLive M (TARGET_FULL &&& M) K raw := by
  intro zs hlen trace
  have cover : ∀ w ∈ raw.toFinset, inAvailM U (rawAv raw U) (w &&& U) := by
    intro w hw
    by_cases a : w &&& U = 0
    · exact Or.inl a
    by_cases b : w &&& U = U
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩), a, b⟩))
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submat hsub ht0 ht1 zs raw.toFinset (rawAv raw U) trace cover
  have eqT : (TARGET_FULL &&& M) &&& U = TARGET_FULL &&& U := by
    rw [Nat.and_assoc, Nat.and_comm M U, hsub]
  rw [eqT] at hb
  exact h (build_mono hb (by omega))

def rawMeta (raw : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  raw.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (raw.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_raw {raw : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : rawMeta raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, rawRefute raw p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    rawRefute raw M K := by
  unfold rawMeta at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) ((rawAv raw) p.1) := by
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
      simp only [rawAv, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hinv_l : LaneInv (rawAv raw) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hsmall := (hL_chk _ hmem).2
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, (rawAv raw) (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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

theorem prove_mixed {pin : List ℕ → Bool} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hPin : ∀ xs, pin xs = true → excludesLive M target K xs)
    (hRoots : (((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).filter
      (fun s => !(pin (s.ws.map W.tt)))).all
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
  by_cases isPin : pin (l.map W.tt) = true
  · exact hPin _ isPin zs hzs_le htr'
  have keep : !(pin (l.map W.tt)) = true := by simpa using isPin
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl_root, rfl⟩, keep⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

structure BankNode where
  mask : ℕ
  bound : ℕ
  target : ℕ
  neg : ℕ
  pairsMask : ℕ
  guard : ℕ
  init : ℕ
  lanes : List (ℕ × ℕ)
  words : List W

def bankWords (bank : List ℕ) (M : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M (TARGET_FULL &&& M) (List.range NM)
  let xs := (bank.map (· &&& M)).filter (fun w => !Nat.beq w 0 && !Nat.beq w M)
  (dedupNat xs []).map (mkW pairs lanes)

def bankOK (raw : List ℕ) (d : BankNode) : Bool :=
  rawMeta raw d.mask d.target d.neg d.pairsMask d.guard d.init d.bound d.lanes d.words &&
  ((d.words.sublists.filter (okRoot d.pairsMask d.guard d.init d.bound)).map
     (fun l => (⟨0, Nat.sub d.init (sumC l), l⟩ : St))).all
     (fun s => !noptF d.mask d.target d.neg d.pairsMask d.guard d.bound s.ls s.pz s.ws)

theorem bankOK_sound {raw : List ℕ} {d : BankNode} (ok : bankOK raw d = true)
    (deps : ∀ p ∈ d.lanes, rawRefute raw p.1 (p.2-1)) : rawRefute raw d.mask d.bound := by
  have good := Bool.and_eq_true_iff.mp ok
  exact prove_raw good.1 deps good.2

theorem raw_shrink {xs ys : List ℕ} {M k b : ℕ} (h : rawRefute ys M b)
    (incl : rawAv xs M ⊆ rawAv ys M) (le : k ≤ b) : rawRefute xs M k :=
  fun v => h (build_mono (build_subset v incl) le)
def rb0 : List ℕ := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208]
def rb1 : List ℕ := [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208]
def rb2 : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
def rb3 : List ℕ := [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
def rb4 : List ℕ := [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
theorem nextChunk {β : Type} {l : List β} {f : β → Bool} {s : ℕ} (n : ℕ)
    (h : ((l.drop s).take n).all f = true) (tail : (l.drop (s+n)).all f = true) :
    (l.drop s).all f = true := all_next l f s n h tail

def bankData (raw : List ℕ) (M K : ℕ) (lanes : List (ℕ × ℕ)) (precomputed : List W) : BankNode :=
  let t := TARGET_FULL &&& M
  let p := mkPairs M t (List.range NM)
  let words := if precomputed.isEmpty then bankWords raw M lanes else precomputed
  ⟨M, K, t, M ^^^ t, 2 ^ p.length - 1, packedGuard lanes.length, packedBInit K lanes, lanes, words⟩

theorem check_bank {raw : List ℕ} {M K : ℕ} (lanes : List (ℕ × ℕ)) (words : List W)
    (h : bankOK raw (bankData raw M K lanes words) = true)
    (deps : ∀ p ∈ lanes, rawRefute raw p.1 (p.2-1)) : rawRefute raw M K :=
  bankOK_sound h deps

theorem check_regular {M K : ℕ} (lanes : List (ℕ × ℕ)) (words : List W)
    (h : bankOK INP_ALL (bankData INP_ALL M K lanes words) = true)
    (deps : ∀ p ∈ lanes, SubRefute p.1 (p.2-1)) : SubRefute M K :=
  check_bank lanes words h deps

theorem inferred_bank {raw : List ℕ} {M K : ℕ} (lanes : List (ℕ × ℕ)) (words : List W)
    (deps : ∀ p ∈ lanes, rawRefute raw p.1 (p.2-1))
    (checked : bankOK raw (bankData raw M K lanes words) = true := by decide +kernel) :
    rawRefute raw M K := check_bank lanes words checked deps

theorem from_global {raw : List ℕ} {M k : ℕ} (h : SubRefute M k)
    (sub : rawAv raw M ⊆ avM M := by decide +kernel) : rawRefute raw M k :=
  raw_of_lower sub h

theorem from_bank {xs ys : List ℕ} {M k b : ℕ} (h : rawRefute ys M b)
    (sub : rawAv xs M ⊆ rawAv ys M := by decide +kernel) (le : k ≤ b := by decide) :
    rawRefute xs M k := raw_shrink h sub le

theorem empty_bank {raw : List ℕ} {M K : ℕ}
    (checked : bankOK raw (bankData raw M K [] []) = true := by decide +kernel) :
    rawRefute raw M K := check_bank [] [] checked ball_nil
def bankStates (d : BankNode) : List St :=
  (d.words.sublists.filter (okRoot d.pairsMask d.guard d.init d.bound)).map
    (fun l => ⟨0, Nat.sub d.init (sumC l), l⟩)

def bankSearch (d : BankNode) (s : St) : Bool :=
  !noptF d.mask d.target d.neg d.pairsMask d.guard d.bound s.ls s.pz s.ws

theorem bank_parts {raw : List ℕ} (d : BankNode)
    (deps : ∀ p ∈ d.lanes, rawRefute raw p.1 (p.2-1))
    (roots : (bankStates d).all (bankSearch d) = true)
    (dataOK : rawMeta raw d.mask d.target d.neg d.pairsMask d.guard d.init d.bound d.lanes d.words = true := by decide +kernel) :
    rawRefute raw d.mask d.bound := prove_raw dataOK deps roots
def swapIndex (i j u : ℕ) : ℕ := if u=i then j else if u=j then i else u

def swapWord (i j n : ℕ) : ℕ :=
  if n.testBit i = n.testBit j then n else n ^^^ ((2^i) ||| (2^j))

theorem swap_word_bit (i j n u : ℕ) :
    (swapWord i j n).testBit u = n.testBit (swapIndex i j u) := by
  by_cases h : i=j
  · subst j
    by_cases hu : u=i <;> simp [swapWord, swapIndex, hu] <;> subst u <;> rfl
  have h' := Ne.symm h
  by_cases a : u=i
  · subst u
    cases ai : n.testBit i <;> cases bj : n.testBit j <;>
      simp [swapWord, swapIndex, ai, bj, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, h, h']
  by_cases b : u=j
  · subst u
    cases ai : n.testBit i <;> cases bj : n.testBit j <;>
      simp [swapWord, swapIndex, ai, bj, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, h, h']
  by_cases eqv : n.testBit i = n.testBit j <;>
    simp [swapWord, swapIndex, a, b, eqv, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Ne.symm a, Ne.symm b]

theorem swapped_twice (i j u : ℕ) : swapIndex i j (swapIndex i j u) = u := by
  by_cases a : u=i <;> by_cases b : u=j <;> by_cases c : i=j <;> simp_all [swapIndex]

theorem swap_word_inj (i j : ℕ) : Function.Injective (swapWord i j) := by
  intro a b eqv
  apply Nat.eq_of_testBit_eq
  intro u
  have hh := congrArg (fun n : ℕ => n.testBit (swapIndex i j u)) eqv
  simpa only [swap_word_bit, swapped_twice] using hh

def changeCells : List (ℕ × ℕ) → ℕ → ℕ
  | [], n => n
  | (i,j)::tail, n => swapWord i j (changeCells tail n)

theorem change_inj (p : List (ℕ × ℕ)) : Function.Injective (changeCells p) := by
  induction p with
  | nil => exact fun _ _ h => h
  | cons v p ih => exact (swap_word_inj v.1 v.2).comp ih

theorem change_zero (p : List (ℕ × ℕ)) : changeCells p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons v p ih => simp [changeCells, ih, swapWord]

theorem change_and (p : List (ℕ × ℕ)) (a b : ℕ) :
    changeCells p (a &&& b) = changeCells p a &&& changeCells p b := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    apply Nat.eq_of_testBit_eq
    intro u
    simp only [changeCells, swap_word_bit, ih, Nat.testBit_and]

theorem change_or (p : List (ℕ × ℕ)) (a b : ℕ) :
    changeCells p (a ||| b) = changeCells p a ||| changeCells p b := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    apply Nat.eq_of_testBit_eq
    intro u
    simp only [changeCells, swap_word_bit, ih, Nat.testBit_or]

theorem change_xor (p : List (ℕ × ℕ)) (a b : ℕ) :
    changeCells p (a ^^^ b) = changeCells p a ^^^ changeCells p b := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    apply Nat.eq_of_testBit_eq
    intro u
    simp only [changeCells, swap_word_bit, ih, Nat.testBit_xor]

theorem change_build (p : List (ℕ × ℕ)) {M t k : ℕ} {av : Finset ℕ}
    (h : build (bopM M) (uopM M) t k av) :
    build (bopM (changeCells p M)) (uopM (changeCells p M)) (changeCells p t) k (av.image (changeCells p)) := by
  induction k generalizing av with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,hz,rest⟩ | ⟨a,ha,z,hz,rest⟩
    · exact Or.inl (ih skip)
    · obtain ⟨mem,nz,nm⟩ := Finset.mem_filter.mp hz
      have binary : changeCells p z ∈ bopM (changeCells p M) (changeCells p a) (changeCells p b) := by
        apply Finset.mem_filter.mpr
        constructor
        · rcases Finset.mem_insert.mp mem with eqv | eqv
          · exact Finset.mem_insert.mpr (Or.inl (eqv ▸ change_and p a b))
          · have eqz := Finset.mem_singleton.mp eqv
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eqz ▸ change_or p a b)))
        · exact ⟨fun eqv => nz (change_inj p (eqv.trans (change_zero p).symm)), fun eqv => nm (change_inj p eqv)⟩
      exact Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
        fun eqv => ne (change_inj p eqv), _, binary, by simpa only [Finset.image_insert] using ih rest⟩)
    · obtain ⟨mem,nz,nm⟩ := Finset.mem_filter.mp hz
      have eqz := Finset.mem_singleton.mp mem
      have unary : changeCells p z ∈ uopM (changeCells p M) (changeCells p a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (eqz ▸ change_xor p M a),
          fun eqv => nz (change_inj p (eqv.trans (change_zero p).symm)), fun eqv => nm (change_inj p eqv)⟩
      exact Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ ha, _, unary, by simpa only [Finset.image_insert] using ih rest⟩)

theorem renamed_lower {p : List (ℕ × ℕ)} {M D k : ℕ}
    (mask : changeCells p M = D) (tar : changeCells p (TARGET_FULL &&& M) = TARGET_FULL &&& D)
    (inputs : (avM M).image (changeCells p) ⊆ avM D) (lower : SubRefute D k) : SubRefute M k := by
  intro spec
  have mapped := change_build p spec
  rw [mask,tar] at mapped
  exact lower (build_subset mapped inputs)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : SubRefute 13741 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : SubRefute 426413 5 := check_regular [] [] (by decide +kernel) ball_nil
def rename2 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower2 : SubRefute 439309 5 :=
  renamed_lower (p := rename2) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def rename3 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower3 : SubRefute 439712 5 :=
  renamed_lower (p := rename3) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def iw4 : List W := [
  ⟨0xd, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1a0, 0x3ffc0, 0x104104104, 0x3bec0, 0x10413bec4, 0x1000, 0x0, 0x1000⟩,
  ⟨0x3400, 0x3ffc0000, 0x208208208, 0x37dc0000, 0x237dc8208, 0x40, 0x0, 0x40⟩,
  ⟨0x68000, 0xfc0000000, 0xc30c30c30, 0x3c0000000, 0x3f0c30c30, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3f03f, 0xa28a28a28, 0x17017, 0xa28a17a17, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xfff000000, 0x186186186, 0xe79000000, 0xe79186186, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : SubRefute 439725 7 := check_regular [(13741,6), (426413,6), (439309,6), (439712,6)] iw4 (by decide +kernel) (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 ball_nil))))
def rename5 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower5 : SubRefute 14798 5 :=
  renamed_lower (p := rename5) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def rename6 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower6 : SubRefute 459214 5 :=
  renamed_lower (p := rename6) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def rename7 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower7 : SubRefute 473102 5 :=
  renamed_lower (p := rename7) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def rename8 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower8 : SubRefute 473536 5 :=
  renamed_lower (p := rename8) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def rename9 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower9 : SubRefute 473550 7 :=
  renamed_lower (p := rename9) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : SubRefute 15855 6 := check_regular [(13741,6), (14798,6)] [] (by decide +kernel) (ball_cons lower0 (ball_cons lower5 ball_nil))
def rename11 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower11 : SubRefute 492015 6 :=
  renamed_lower (p := rename11) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower10
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower12 : SubRefute 506895 6 := check_regular [(439309,6), (473102,6)] [] (by decide +kernel) (ball_cons lower2 (ball_cons lower7 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower13 : SubRefute 372064 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower14 : SubRefute 507360 6 := check_regular [(372064,6), (439712,6)] [] (by decide +kernel) (ball_cons lower13 (ball_cons lower3 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower15 : SubRefute 372075 6 := check_regular [(372064,6)] [] (by decide +kernel) (ball_cons lower13 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower16 : SubRefute 236775 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower17 : SubRefute 15840 4 := check_regular [] [] (by decide +kernel) ball_nil
def rename18 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower18 : SubRefute 492000 4 :=
  renamed_lower (p := rename18) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower17
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower19 : SubRefute 405900 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower20 : SubRefute 11627 4 := check_regular [] [] (by decide +kernel) ball_nil
def rename21 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower21 : SubRefute 360811 4 :=
  renamed_lower (p := rename21) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower22 : SubRefute 236551 4 := check_regular [] [] (by decide +kernel) ball_nil
def rename23 : List (ℕ × ℕ) := [(0,3), (0,1), (5,13), (5,16), (6,10), (6,18), (7,12), (7,17), (8,11), (8,15), (9,14), (9,19), (20,23), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower23 : SubRefute 371723 4 :=
  renamed_lower (p := rename23) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower24 : SubRefute 13325 3 := check_regular [] [] (by decide +kernel) ball_nil
def rename25 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower25 : SubRefute 458766 3 :=
  renamed_lower (p := rename25) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower24
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower26 : SubRefute 11616 3 := check_regular [] [] (by decide +kernel) ball_nil
def rename27 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (16,17), (21,22)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower27 : SubRefute 13728 3 :=
  renamed_lower (p := rename27) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename28 : List (ℕ × ℕ) := [(0,11), (0,5), (0,1), (0,10), (0,6), (2,13), (2,7), (2,3), (2,12), (2,8), (4,14), (4,9), (15,16), (17,18), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower28 : SubRefute 14784 3 :=
  renamed_lower (p := rename28) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower24
def rename29 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower29 : SubRefute 360800 3 :=
  renamed_lower (p := rename29) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename30 : List (ℕ × ℕ) := [(0,15), (0,10), (0,5), (1,16), (1,11), (1,6), (2,18), (2,12), (2,8), (3,17), (3,13), (3,7), (4,19), (4,14), (4,9), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower30 : SubRefute 426400 3 :=
  renamed_lower (p := rename30) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower24
def rename31 : List (ℕ × ℕ) := [(0,1), (0,2), (5,6), (5,7), (10,16), (10,12), (10,15), (10,11), (10,17), (13,18), (14,19), (20,21), (20,22)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower31 : SubRefute 459200 3 :=
  renamed_lower (p := rename31) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename32 : List (ℕ × ℕ) := [(0,3), (0,1), (5,13), (5,16), (6,10), (6,18), (7,12), (7,17), (8,11), (8,15), (9,14), (9,19), (20,23), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower32 : SubRefute 371712 3 :=
  renamed_lower (p := rename32) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename33 : List (ℕ × ℕ) := [(0,6), (0,10), (0,7), (0,15), (0,8), (1,11), (1,12), (1,17), (1,18), (1,3), (2,16), (2,13), (4,21), (4,14), (4,22), (4,19), (4,23), (9,20)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower33 : SubRefute 5285 3 :=
  renamed_lower (p := rename33) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename34 : List (ℕ × ℕ) := [(0,3), (0,8), (0,5), (1,18), (1,6), (1,15), (2,13), (2,7), (2,10), (4,23), (4,9), (4,20), (11,17), (14,22), (19,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower34 : SubRefute 12684 3 :=
  renamed_lower (p := rename34) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower24
def rename35 : List (ℕ × ℕ) := [(0,5), (0,6), (0,16), (0,18), (0,3), (1,15), (1,8), (2,10), (2,7), (2,11), (2,17), (2,13), (4,20), (4,9), (4,21), (4,19), (4,23), (14,22)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower35 : SubRefute 196806 3 :=
  renamed_lower (p := rename35) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def iw36 : List W := [
  ⟨0xf, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x1041041041000000000001040041040000000000040000000, 0x0, 0x1041041041000000000001040041040000000000040000000⟩,
  ⟨0x1e0, 0xffffff00, 0x808080808080808, 0xf7f7f700, 0x8080808f7f7f708, 0x1000000000041041000000000000001040000000001000000, 0x0, 0x1000000000041041000000000000001040000000001000000⟩,
  ⟨0x3c00, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x40000041040000040000040001000000000001040000000040000, 0x0, 0x40000041040000040000040001000000000001040000000040000⟩,
  ⟨0x78000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x1040000001041001000001000040000000000001040000001000, 0x0, 0x1040000001041001000001000040000000000001040000001000⟩,
  ⟨0x8421, 0xff0000ff00, 0x4141414141414141, 0xbe0000be00, 0x414141be4141be41, 0x41000040001000040000000040000040001001001000000000040, 0x0, 0x41000040001000040000000040000040001001001000000000040⟩,
  ⟨0x10842, 0xff000000ff0000, 0x1212121212121212, 0xed000000ed0000, 0x12ed121212ed1212, 0x1040001000040001000000040000001000040040040000000001, 0x0, 0x1040001000040001000000040000001000040040040000000001⟩,
  ⟨0x21084, 0xff0000ff, 0xa0a0a0a0a0a0a0a0, 0x5f00005f, 0xa0a0a0a05fa0a05f, 0x1000040001000040041000000000040000000001000000000, 0x0, 0x1000040001000040041000000000040000000001000000000⟩,
  ⟨0x42108, 0xff00ff0000000000, 0xc0c0c0c0c0c0c0c, 0xf300f30000000000, 0xf30cf30c0c0c0c0c, 0x40040000000000000001000000001000000000000000000000000, 0x0, 0x40040000000000000001000000001000000000000000000000000⟩]
abbrev search36 (s : St) : Bool := !noptF 507375 337124 170251 0xffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states36 : List St := (iw36.sublists.filter (okRoot 0xffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659659659659659659249249249238e38e38e38e38e28a28a2861 9)).map (fun l => ⟨0, Nat.sub 0x9659659659659659659249249249238e38e38e38e38e28a28a2861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata36 : checkNode 507375 337124 170251 0xffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659659659659659659249249249238e38e38e38e38e28a28a2861 9 [(439725,8), (473550,8), (15855,7), (492015,7), (506895,7), (507360,7), (372075,7), (13741,6), (14798,6), (426413,6), (459214,6), (439309,6), (473102,6), (372064,6), (439712,6), (473536,6), (236775,6), (15840,5), (492000,5), (405900,5), (11627,5), (360811,5), (236551,5), (371723,5), (13325,4), (458766,4), (11616,4), (13728,4), (14784,4), (360800,4), (426400,4), (459200,4), (371712,4), (5285,4), (12684,4), (196806,4)] iw36 = true := by decide +kernel
namespace Trim36
namespace Pin36Case0
def bank : List ℕ := [15, 480, 15360, 33825, 67650, 135300]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 295200 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x160, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0x2c00, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x1, 0x0, 0x1⟩,
  ⟨0x8420, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x7038, 0x12492, 0x5028, 0x154aa, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 372064 7 := by
  apply check_bank [(295200,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 372064) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case0
namespace Pin36Case1
def bank : List ℕ := [15, 480, 491520, 33825, 67650, 135300]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 10560 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0xe, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x1, 0x0, 0x1⟩,
  ⟨0x1c0, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0x3e0, 0x4a529, 0x2c0, 0x4a6c9, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0x7c1f, 0x84210, 0x3c0f, 0x83e0f, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 14798 7 := by
  apply check_bank [(10560,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 14798) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case1
namespace Pin36Case2
def bank : List ℕ := [15, 15360, 491520, 33825, 67650, 135300]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 12672 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x3400, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x1, 0x0, 0x1⟩,
  ⟨0x8420, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x1, 0x0, 0x1⟩,
  ⟨0x21080, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439712 7 := by
  apply check_bank [(12672,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 439712) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case2
namespace Pin36Case3
def bank : List ℕ := [480, 15360, 491520, 33825, 67650, 135300]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439309 6 := by
  apply check_bank [(12300,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 473102 6 := by
  apply check_bank [(12300,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
def iw3 : List W := [
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x40, 0x0, 0x40⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1, 0x0, 0x1⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 506895 8 := by
  apply check_bank [(439309,7), (473102,7)] iw3 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower2 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower3
end Pin36Case3
namespace Pin36Case4
def bank : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 304416 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439712 6 := by
  apply check_bank [(304416,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 338240 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 473536 6 := by
  apply check_bank [(338240,5)] [] (by decide +kernel)
  exact (ball_cons lower2 ball_nil)
def iw4 : List W := [
  ⟨0x1e0, 0x7fff, 0x42108421, 0x7bde, 0x4210fbde, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0x1ff8000, 0x18c6318c6, 0x19c8000, 0x18d9c98c6, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x40, 0x0, 0x40⟩,
  ⟨0x10840, 0x3e0003e0, 0x84210842, 0x3a0003a0, 0xba210ba2, 0x1, 0x0, 0x1⟩,
  ⟨0x21080, 0x7c00, 0x5294a5294, 0x2c00, 0x5294a2e94, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 507360 8 := by
  apply check_bank [(439712,7), (473536,7)] iw4 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower3 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 507360) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
end Pin36Case4
namespace Pin36Case5
def bank : List ℕ := [15, 480, 15360, 33825, 67650, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0x30c3, 0x3c, 0x30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xfc0, 0xc30c, 0xcc0, 0xcccc, 0x1, 0x0, 0x1⟩,
  ⟨0x8401, 0xfc0, 0x11451, 0xb80, 0x11b91, 0x1, 0x0, 0x1⟩,
  ⟨0x10802, 0x3f000, 0x6186, 0x39000, 0x39186, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 7 := by
  apply check_bank [(196614,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case5
namespace Pin36Case6
def bank : List ℕ := [15, 480, 491520, 33825, 67650, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0xd, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0x1a0, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x1, 0x0, 0x1⟩,
  ⟨0x421, 0xf0f0, 0x11111, 0xe0e0, 0x1e1e1, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xf0000, 0x66666, 0x90000, 0x96666, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 13741 7 := by
  apply check_bank [(5125,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 13741) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case6
namespace Pin36Case7
def bank : List ℕ := [15, 15360, 491520, 33825, 67650, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5285 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0x3f000000, 0x30c30c30c, 0x33000000, 0x33330c30c, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0xfc0000000, 0xc30c30c30, 0x3c0000000, 0x3f0c30c30, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0x3f000fc0, 0x451451451, 0x2e000b80, 0x46e451b91, 0x0, 0x0, 0x0⟩,
  ⟨0x10842, 0xfc003f000, 0x186186186, 0xe40039000, 0xe461b9186, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236775 8 := by
  apply check_bank [(5285,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236775) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case7
namespace Pin36Case8
def bank : List ℕ := [480, 15360, 491520, 33825, 67650, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x3400, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xf8000, 0xc6318, 0x38000, 0x3e318, 0x1, 0x0, 0x1⟩,
  ⟨0x8401, 0x3e0, 0x4a529, 0x2c0, 0x4a6c9, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0xffc00, 0x10842, 0xef400, 0xef442, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439309 7 := by
  apply check_bank [(5125,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 439309) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case8
namespace Pin36Case9
def bank : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 393228 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 439309 6 := by
  apply check_bank [(5125,4), (393228,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 473102 6 := by
  apply check_bank [(12300,4), (196614,4)] [] (by decide +kernel)
  exact (ball_cons lower3 (ball_cons lower4 ball_nil))
def iw6 : List W := [
  ⟨0xf, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x40, 0x0, 0x40⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1, 0x0, 0x1⟩,
  ⟨0x42008, 0x7f01fc000, 0x40810204, 0x7b01ec000, 0x7b09ec204, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 506895 8 := by
  apply check_bank [(439309,7), (473102,7)] iw6 (by decide +kernel)
  exact (ball_cons lower2 (ball_cons lower5 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
end Pin36Case9
namespace Pin36Case10
def bank : List ℕ := [15, 480, 15360, 33825, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x160, 0x3f, 0x9249, 0x36, 0x9276, 0x1, 0x0, 0x1⟩,
  ⟨0x2c00, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 372064 7 := by
  apply check_bank [(101376,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 372064) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case10
namespace Pin36Case11
def bank : List ℕ := [15, 480, 491520, 33825, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0x30c3, 0x3c, 0x30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x38000, 0x3f000, 0x30c30, 0xf000, 0xfc30, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0xfc0, 0x11451, 0xb80, 0x11b91, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0x3f, 0x28a28, 0x17, 0x28a17, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 7 := by
  apply check_bank [(101376,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case11
namespace Pin36Case12
def bank : List ℕ := [15, 15360, 491520, 33825, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 10560 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x2c00, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x1, 0x0, 0x1⟩,
  ⟨0x8420, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x1, 0x0, 0x1⟩,
  ⟨0x42100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 372064 7 := by
  apply check_bank [(10560,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 372064) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case12
namespace Pin36Case13
def bank : List ℕ := [480, 15360, 491520, 33825, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x1c00, 0xfc0, 0xc30c, 0xcc0, 0xcccc, 0x1, 0x0, 0x1⟩,
  ⟨0x38000, 0x3f000, 0x30c30, 0xf000, 0xfc30, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0xfc0, 0x11451, 0xb80, 0x11b91, 0x1, 0x0, 0x1⟩,
  ⟨0x21004, 0x3f, 0x28a28, 0x17, 0x28a17, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 7 := by
  apply check_bank [(196614,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case13
namespace Pin36Case15
def bank : List ℕ := [15, 480, 15360, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0x30c3, 0x3c, 0x30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x1c00, 0xfc0, 0xc30c, 0xcc0, 0xcccc, 0x0, 0x0, 0x0⟩,
  ⟨0x10802, 0x3f000, 0x6186, 0x39000, 0x39186, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0x3f, 0x28a28, 0x17, 0x28a17, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 7 := by
  apply check_bank [(101376,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case15
namespace Pin36Case16
def bank : List ℕ := [15, 480, 491520, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x160, 0x3f, 0x9249, 0x36, 0x9276, 0x1, 0x0, 0x1⟩,
  ⟨0x58000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 372064 7 := by
  apply check_bank [(101376,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 372064) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case16
namespace Pin36Case17
def bank : List ℕ := [15, 15360, 491520, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 295200 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x2c00, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x1, 0x0, 0x1⟩,
  ⟨0x58000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x7038, 0x12492, 0x5028, 0x154aa, 0x1, 0x0, 0x1⟩,
  ⟨0x42100, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 372064 7 := by
  apply check_bank [(295200,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 372064) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case17
namespace Pin36Case18
def bank : List ℕ := [480, 15360, 491520, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x1c00, 0xfc0, 0xc30c, 0xcc0, 0xcccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0x30c30, 0xf000, 0xfc30, 0x1, 0x0, 0x1⟩,
  ⟨0x10802, 0x3f000, 0x6186, 0x39000, 0x39186, 0x1, 0x0, 0x1⟩,
  ⟨0x21004, 0x3f, 0x28a28, 0x17, 0x28a17, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 7 := by
  apply check_bank [(5125,4)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin36Case18
namespace Pin36Case22
def bank : List ℕ := [15, 15360, 491520, 33825, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 13728 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439712 6 := by
  apply check_bank [(13728,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 459200 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 473536 6 := by
  apply check_bank [(459200,5)] [] (by decide +kernel)
  exact (ball_cons lower2 ball_nil)
def iw4 : List W := [
  ⟨0x3c00, 0x1ff8000, 0x18c6318c6, 0x19c8000, 0x18d9c98c6, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x40, 0x0, 0x40⟩,
  ⟨0x10840, 0x3e0003e0, 0x84210842, 0x3a0003a0, 0xba210ba2, 0x1, 0x0, 0x1⟩,
  ⟨0x21080, 0x7c00, 0x5294a5294, 0x2c00, 0x5294a2e94, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x7c1f00000, 0x42108421, 0x781e00000, 0x783e08421, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 507360 8 := by
  apply check_bank [(439712,7), (473536,7)] iw4 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower3 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 507360) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
end Pin36Case22
namespace Pin36Case23
def bank : List ℕ := [480, 15360, 491520, 33825, 67650, 135300, 270600]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 439309 6 := by
  apply check_bank [(5125,4), (12300,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 473102 6 := by
  apply check_bank [(12300,4), (196614,4)] [] (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower3 ball_nil))
def iw5 : List W := [
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x40, 0x0, 0x40⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1, 0x0, 0x1⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0x7f01fc000, 0x40810204, 0x7b01ec000, 0x7b09ec204, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 506895 8 := by
  apply check_bank [(439309,7), (473102,7)] iw5 (by decide +kernel)
  exact (ball_cons lower2 (ball_cons lower4 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 507375 337124 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower5
end Pin36Case23
def banks : List (List ℕ) := [Pin36Case0.bank, Pin36Case1.bank, Pin36Case2.bank, Pin36Case3.bank, Pin36Case4.bank, Pin36Case5.bank, Pin36Case6.bank, Pin36Case7.bank, Pin36Case8.bank, Pin36Case9.bank, Pin36Case10.bank, Pin36Case11.bank, Pin36Case12.bank, Pin36Case13.bank, Pin36Case15.bank, Pin36Case16.bank, Pin36Case17.bank, Pin36Case18.bank, Pin36Case22.bank, Pin36Case23.bank]
def marked (ws : List ℕ) := banks.contains ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma sound : ∀ ws, marked ws=true → excludesLive 507375 337124 9 ws := by
  intro ws h
  have member := List.contains_iff_mem.mp h
  change ws ∈ banks at member
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst ws; exact Pin36Case0.excludes
  · subst ws; exact Pin36Case1.excludes
  · subst ws; exact Pin36Case2.excludes
  · subst ws; exact Pin36Case3.excludes
  · subst ws; exact Pin36Case4.excludes
  · subst ws; exact Pin36Case5.excludes
  · subst ws; exact Pin36Case6.excludes
  · subst ws; exact Pin36Case7.excludes
  · subst ws; exact Pin36Case8.excludes
  · subst ws; exact Pin36Case9.excludes
  · subst ws; exact Pin36Case10.excludes
  · subst ws; exact Pin36Case11.excludes
  · subst ws; exact Pin36Case12.excludes
  · subst ws; exact Pin36Case13.excludes
  · subst ws; exact Pin36Case15.excludes
  · subst ws; exact Pin36Case16.excludes
  · subst ws; exact Pin36Case17.excludes
  · subst ws; exact Pin36Case18.excludes
  · subst ws; exact Pin36Case22.excludes
  · subst ws; exact Pin36Case23.excludes
def rest := states36.filter (fun s => !(marked (s.ws.map W.tt)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed : rest.all search36 = true := by
  apply all_first rest search36 1 (by decide +kernel)
  apply all_next rest search36 1 1 (by decide +kernel)
  apply all_next rest search36 2 1 (by decide +kernel)
  apply all_next rest search36 3 1 (by decide +kernel)
  exact (by decide +kernel)
end Trim36
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower36 : SubRefute 507375 9 := prove_mixed (pin := Trim36.marked) metadata36 (ball_cons lower4 (ball_cons lower9 (ball_cons lower10 (ball_cons lower11 (ball_cons lower12 (ball_cons lower14 (ball_cons lower15 (ball_cons lower0 (ball_cons lower5 (ball_cons lower1 (ball_cons lower6 (ball_cons lower2 (ball_cons lower7 (ball_cons lower13 (ball_cons lower3 (ball_cons lower8 (ball_cons lower16 (ball_cons lower17 (ball_cons lower18 (ball_cons lower19 (ball_cons lower20 (ball_cons lower21 (ball_cons lower22 (ball_cons lower23 (ball_cons lower24 (ball_cons lower25 (ball_cons lower26 (ball_cons lower27 (ball_cons lower28 (ball_cons lower29 (ball_cons lower30 (ball_cons lower31 (ball_cons lower32 (ball_cons lower33 (ball_cons lower34 (ball_cons lower35 ball_nil)))))))))))))))))))))))))))))))))))) Trim36.sound Trim36.closed
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower37 : SubRefute 13645229 6 := check_regular [(13741,6)] [] (by decide +kernel) (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower38 : SubRefute 14057901 6 := check_regular [(426413,6)] [] (by decide +kernel) (ball_cons lower1 ball_nil)
def rename39 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower39 : SubRefute 14070797 6 :=
  renamed_lower (p := rename39) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower38
def rename40 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower40 : SubRefute 14071200 6 :=
  renamed_lower (p := rename40) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower37
def iw41 : List W := [
  ⟨0xd, 0x3f, 0x30c30c30c30c3, 0x3c, 0x30c30c30c30fc, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x1a0, 0x3ffc0, 0x4104104104104, 0x3bec0, 0x410410413bec4, 0x40000, 0x0, 0x40000⟩,
  ⟨0x3400, 0x3ffc0000, 0x8208208208208, 0x37dc0000, 0x8208237dc8208, 0x1000, 0x0, 0x1000⟩,
  ⟨0x68000, 0xfc0000000, 0x30c30c30c30c30, 0x3c0000000, 0x30c303f0c30c30, 0x40, 0x0, 0x40⟩,
  ⟨0xd00000, 0x3ffff000000000, 0x0, 0x3ffff000000000, 0x3ffff000000000, 0x1, 0x0, 0x1⟩,
  ⟨0x108421, 0x3f000fc0fc0, 0x11451451451451, 0x2e000b80b80, 0x1146e451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0xfc000003f03f, 0x28a28a28a28a28, 0x5c0000017017, 0x285e8a28a17a17, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0x3f000fff000000, 0x6186186186186, 0x39000e79000000, 0x39186e79186186, 0x0, 0x0, 0x0⟩]
abbrev search41 (s : St) : Bool := !noptF 14071213 13903012 168201 0x3fffffffffffff 0x20820820 8 s.ls s.pz s.ws
abbrev states41 : List St := (iw41.sublists.filter (okRoot 0x3fffffffffffff 0x20820820 0x21861860 8)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata41 : checkNode 14071213 13903012 168201 0x3fffffffffffff 0x20820820 0x21861860 8 [(439725,8), (13645229,7), (14057901,7), (14070797,7), (14071200,7)] iw41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_0 : ((states41.drop 0).take 3).all search41 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part41_3 : (states41.drop 3).all search41 = true := by decide +kernel
lemma closed41 : states41.all search41 = true := by
  apply all_first states41 search41 3 part41_0
  exact part41_3
lemma lower41 : SubRefute 14071213 8 := prove_submat metadata41 (ball_cons lower4 (ball_cons lower37 (ball_cons lower38 (ball_cons lower39 (ball_cons lower40 ball_nil))))) closed41
def rename42 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower42 : SubRefute 14694862 6 :=
  renamed_lower (p := rename42) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower38
def rename43 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower43 : SubRefute 15139278 6 :=
  renamed_lower (p := rename43) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower37
def rename44 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower44 : SubRefute 15153166 6 :=
  renamed_lower (p := rename44) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower38
def rename45 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower45 : SubRefute 15153600 6 :=
  renamed_lower (p := rename45) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower37
def rename46 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower46 : SubRefute 15153614 8 :=
  renamed_lower (p := rename46) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower41
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower47 : SubRefute 15744495 7 := check_regular [(13645229,7), (14694862,7)] [] (by decide +kernel) (ball_cons lower37 (ball_cons lower42 ball_nil))
def rename48 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower48 : SubRefute 16220655 7 :=
  renamed_lower (p := rename48) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower47
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower49 : SubRefute 16235535 7 := check_regular [(14070797,7), (15153166,7)] [] (by decide +kernel) (ball_cons lower39 (ball_cons lower44 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower50 : SubRefute 16236000 7 := check_regular [(14071200,7), (15153600,7)] [] (by decide +kernel) (ball_cons lower40 (ball_cons lower45 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower51 : SubRefute 7576807 6 := check_regular [(236775,6)] [] (by decide +kernel) (ball_cons lower16 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower52 : SubRefute 11906411 6 := check_regular [(11627,5)] [] (by decide +kernel) (ball_cons lower20 ball_nil)
def rename53 : List (ℕ × ℕ) := [(5,20), (6,21), (7,22), (8,23), (9,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower53 : SubRefute 7576583 5 :=
  renamed_lower (p := rename53) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower16
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower54 : SubRefute 11906400 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower55 : SubRefute 13644813 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw56 : List W := [
  ⟨0xf, 0xff, 0x70707070707070707070707, 0xf8, 0x707070707070707070707f8, 0x1001041000000000000001000001040000000000001000000000, 0x0, 0x1001041000000000000001000001040000000000001000000000⟩,
  ⟨0x1e0, 0xffffff00, 0x80808080808080808080808, 0xf7f7f700, 0x808080808080808f7f7f708, 0x40040000041000000000000040000001040000000000040000000, 0x0, 0x40040000041000000000000040000001040000000000040000000⟩,
  ⟨0x3c00, 0xffff00000000, 0x303030303030303030303030, 0xcfcf00000000, 0x303030303030cfcf30303030, 0x41000000000001000000001040000000001000000, 0x0, 0x41000000000001000000001040000000001000000⟩,
  ⟨0x78000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0xc0c0c0c03f3fc0c0c0c0c0c0, 0x40000000000000041000000000040000000001040000000040000, 0x0, 0x40000000000000041000000000040000000001040000000040000⟩,
  ⟨0xf00000, 0xffffffff0000000000000000, 0x0, 0xffffffff0000000000000000, 0xffffffff0000000000000000, 0x1041041041041000041041040000000000001040000000001, 0x0, 0x1041041041041000041041040000000000001040000000001⟩,
  ⟨0x108421, 0xff000000ff0000ff00, 0x414141414141414141414141, 0xbe000000be0000be00, 0x414141be414141be4141be41, 0x1000040040040000000000001001001001001000000001000, 0x0, 0x1000040040040000000000001001001001001000000001000⟩,
  ⟨0x210842, 0xff0000ff000000ff0000, 0x121212121212121212121212, 0xed0000ed000000ed0000, 0x1212ed1212ed121212ed1212, 0x40000040001001001000000000000040040040040040000000040, 0x0, 0x40000040001001001000000000000040040040040040000000040⟩,
  ⟨0x421084, 0xff000000000000ff0000ff, 0xa0a0a0a0a0a0a0a0a0a0a0a0, 0x5f0000000000005f00005f, 0xa05fa0a0a0a0a0a05fa0a05f, 0x1000001000000000040040000000000000000000000000000000, 0x0, 0x1000001000000000040040000000000000000000000000000000⟩,
  ⟨0x842108, 0xff000000ff00ff0000000000, 0xc0c0c0c0c0c0c0c0c0c0c0c, 0xf3000000f300f30000000000, 0xf30c0c0cf30cf30c0c0c0c0c, 0x40000000000000001000000000000000000000000000000000, 0x0, 0x40000000000000001000000000000000000000000000000000⟩]
abbrev search56 (s : St) : Bool := !noptF 16236015 16065764 170251 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
abbrev states56 : List St := (iw56.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9649249249249249248e38e38e38e38e38e38e38e28a28a28a1860 10)).map (fun l => ⟨0, Nat.sub 0x9649249249249249248e38e38e38e38e38e38e38e28a28a28a1860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata56 : checkNode 16236015 16065764 170251 0xffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9649249249249249248e38e38e38e38e38e38e38e28a28a28a1860 10 [(507375,10), (14071213,9), (15153614,9), (15744495,8), (16220655,8), (16235535,8), (16236000,8), (439725,8), (473550,8), (13645229,7), (14694862,7), (14057901,7), (15139278,7), (14070797,7), (15153166,7), (14071200,7), (15153600,7), (15855,7), (492015,7), (506895,7), (507360,7), (372075,7), (7576807,7), (11906411,7), (13741,6), (14798,6), (426413,6), (459214,6), (439309,6), (473102,6), (372064,6), (439712,6), (473536,6), (7576583,6), (11906400,6), (13644813,5)] iw56 = true := by decide +kernel
namespace Trim56
namespace Pin56Case0
def bank : List ℕ := [15, 480, 15360, 491520, 1082401, 2164802, 4329604]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 9732384 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0xd, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x1, 0x0, 0x1⟩,
  ⟨0x1a0, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x0, 0x0, 0x0⟩,
  ⟨0x68000, 0xf8000, 0x6318c6318, 0x38000, 0x63183e318, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0x1f003e0, 0x25294a529, 0x16002c0, 0x25364a6c9, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3e007c1f, 0x421084210, 0x1e003c0f, 0x41f083e0f, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 14057901 8 := by
  apply check_bank [(9732384,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 16236015 16065764 10 bank :=
  excludesLive_of_raw (U := 14057901) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin56Case0
namespace Pin56Case1
def bank : List ℕ := [15, 480, 15360, 491520, 1082401, 2164802, 8659208]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5248005 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 7576583 8 := by
  apply check_bank [(5248005,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 16236015 16065764 10 bank :=
  excludesLive_of_raw (U := 7576583) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin56Case1
namespace Pin56Case2
def bank : List ℕ := [15, 480, 15360, 491520, 1082401, 4329604, 8659208]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 7576583 8 := by
  apply check_bank [(3247104,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 16236015 16065764 10 bank :=
  excludesLive_of_raw (U := 7576583) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin56Case2
namespace Pin56Case3
def bank : List ℕ := [15, 480, 15360, 491520, 2164802, 4329604, 8659208]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 7576583 8 := by
  apply check_bank [(3247104,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 16236015 16065764 10 bank :=
  excludesLive_of_raw (U := 7576583) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin56Case3
def banks : List (List ℕ) := [Pin56Case0.bank, Pin56Case1.bank, Pin56Case2.bank, Pin56Case3.bank]
def marked (ws : List ℕ) := banks.contains ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma sound : ∀ ws, marked ws=true → excludesLive 16236015 16065764 10 ws := by
  intro ws h
  have member := List.contains_iff_mem.mp h
  change ws ∈ banks at member
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h
  · subst ws; exact Pin56Case0.excludes
  · subst ws; exact Pin56Case1.excludes
  · subst ws; exact Pin56Case2.excludes
  · subst ws; exact Pin56Case3.excludes
def rest := states56.filter (fun s => !(marked (s.ws.map W.tt)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed : rest.all search56 = true := by
  exact (by decide +kernel)
end Trim56
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower56 : SubRefute 16236015 10 := prove_mixed (pin := Trim56.marked) metadata56 (ball_cons lower36 (ball_cons lower41 (ball_cons lower46 (ball_cons lower47 (ball_cons lower48 (ball_cons lower49 (ball_cons lower50 (ball_cons lower4 (ball_cons lower9 (ball_cons lower37 (ball_cons lower42 (ball_cons lower38 (ball_cons lower43 (ball_cons lower39 (ball_cons lower44 (ball_cons lower40 (ball_cons lower45 (ball_cons lower10 (ball_cons lower11 (ball_cons lower12 (ball_cons lower14 (ball_cons lower15 (ball_cons lower51 (ball_cons lower52 (ball_cons lower0 (ball_cons lower5 (ball_cons lower1 (ball_cons lower6 (ball_cons lower2 (ball_cons lower7 (ball_cons lower13 (ball_cons lower3 (ball_cons lower8 (ball_cons lower53 (ball_cons lower54 (ball_cons lower55 ball_nil)))))))))))))))))))))))))))))))))))) Trim56.sound Trim56.closed
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower57 : SubRefute 980925 7 := check_regular [(439725,8)] [] (by decide +kernel) (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower58 : SubRefute 30653 6 := check_regular [(13741,6)] [] (by decide +kernel) (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower59 : SubRefute 30438429 5 := check_regular [] [] (by decide +kernel) ball_nil
def rename60 : List (ℕ × ℕ) := [(0,24), (0,18), (0,11), (1,4), (1,19), (1,16), (2,9), (2,17), (2,6), (3,14), (3,15), (3,21), (5,22), (5,8), (5,12), (10,20), (10,23), (10,13)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower60 : SubRefute 22041621 4 :=
  renamed_lower (p := rename60) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename61 : List (ℕ × ℕ) := [(0,24), (0,16), (1,4), (1,19), (1,15), (1,20), (1,21), (2,9), (2,17), (2,5), (2,22), (2,6), (3,14), (3,18), (3,10), (3,23), (3,11), (8,12)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower61 : SubRefute 29388828 4 :=
  renamed_lower (p := rename61) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename62 : List (ℕ × ℕ) := [(0,24), (0,16), (0,5), (0,22), (0,1), (0,9), (0,17), (2,4), (2,19), (2,15), (2,20), (2,21), (2,6), (2,7), (3,14), (3,18), (3,10), (3,23), (3,11), (3,8), (3,12)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower62 : SubRefute 29389696 4 :=
  renamed_lower (p := rename62) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def iw63 : List W := [
  ⟨0x1d, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x3a0, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0x1041000, 0x0, 0x1041000⟩,
  ⟨0x7400, 0xffff000000, 0x6060606060606060, 0x9f9f000000, 0x6060609f9f606060, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x1, 0x0, 0x1⟩,
  ⟨0x100421, 0xff00ff00ff00, 0x101010101010101, 0xfe00fe00fe00, 0x101fe01fe01fe01, 0x41000000, 0x0, 0x41000000⟩,
  ⟨0x401084, 0xff000000ff00ff, 0x2020202020202020, 0xdf000000df00df, 0x20df202020df20df, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xff0000ff00000000, 0xa0a0a0a0a0a0a0a, 0xf50000f500000000, 0xf50a0af50a0a0a0a, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1004210, 0x0, 0xd4d4d4d4d4d4d4d4, 0x0, 0xd4d4d4d4d4d4d4d4, 0x40, 0x0, 0x40⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower63 : SubRefute 30439357 7 := check_regular [(30653,7), (13645229,7), (30438429,6), (22041621,5), (29388828,5), (29389696,5)] iw63 (by decide +kernel) (ball_cons lower58 (ball_cons lower37 (ball_cons lower59 (ball_cons lower60 (ball_cons lower61 (ball_cons lower62 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower64 : SubRefute 951229 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower65 : SubRefute 31359005 5 := check_regular [] [] (by decide +kernel) ball_nil
def rename66 : List (ℕ × ℕ) := [(0,15), (0,10), (0,5), (1,16), (1,11), (1,6), (2,18), (2,12), (2,8), (3,17), (3,13), (3,7), (4,19), (4,14), (4,9), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower66 : SubRefute 31359904 5 :=
  renamed_lower (p := rename66) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower59
def rename67 : List (ℕ × ℕ) := [(0,24), (0,11), (0,3), (0,19), (0,10), (0,23), (0,16), (1,4), (1,14), (1,13), (1,18), (1,15), (1,20), (1,21), (2,9), (2,12), (2,8), (2,17), (2,5), (2,22), (2,6)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower67 : SubRefute 30277660 4 :=
  renamed_lower (p := rename67) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename68 : List (ℕ × ℕ) := [(0,24), (0,12), (0,3), (0,19), (0,11), (0,8), (0,15), (0,21), (0,7), (1,9), (1,10), (1,23), (1,17), (2,4), (2,14), (2,13), (2,18), (2,16), (2,6), (2,5), (2,20), (2,22)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower68 : SubRefute 27034400 4 :=
  renamed_lower (p := rename68) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename69 : List (ℕ × ℕ) := [(0,24), (0,11), (0,8), (0,17), (1,9), (1,12), (1,3), (1,19), (1,10), (1,23), (1,16), (1,5), (1,22), (2,4), (2,14), (2,13), (2,18), (2,15), (2,20), (2,21), (2,6), (2,7)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower69 : SubRefute 30278528 4 :=
  renamed_lower (p := rename69) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def iw70 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x41001000000, 0x0, 0x41001000000⟩,
  ⟨0x3a0, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0xe8000, 0xff8000000, 0x381c0e070381c0e0, 0x8f8000000, 0x381c0e08fb81c0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1040, 0x0, 0x1040⟩,
  ⟨0x108021, 0x1ff00003fe00, 0x844221108844221, 0x1de00003bc00, 0x8443de10887bc21, 0x40040000000, 0x0, 0x40040000000⟩,
  ⟨0x420084, 0x3fe00007fc01ff, 0x1008040201008040, 0x37e00006fc01bf, 0x1037e40206fc81bf, 0x1000000000, 0x0, 0x1000000000⟩,
  ⟨0x840108, 0x7fc0000ff8000000, 0x28140a05028140a, 0x7d40000fa8000000, 0x7d4140afa828140a, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x0, 0x6532994ca6532994, 0x0, 0x6532994ca6532994, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower70 : SubRefute 31359933 7 := check_regular [(14057901,7), (426413,6), (951229,6), (31359005,6), (31359904,6), (30277660,5), (27034400,5), (30278528,5)] iw70 (by decide +kernel) (ball_cons lower38 (ball_cons lower1 (ball_cons lower64 (ball_cons lower65 (ball_cons lower66 (ball_cons lower67 (ball_cons lower68 (ball_cons lower69 ball_nil))))))))
def rename71 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower71 : SubRefute 979997 5 :=
  renamed_lower (p := rename71) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower64
def rename72 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower72 : SubRefute 31388701 7 :=
  renamed_lower (p := rename72) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower70
def rename73 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower73 : SubRefute 980896 6 :=
  renamed_lower (p := rename73) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower58
def rename74 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower74 : SubRefute 31389600 7 :=
  renamed_lower (p := rename74) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower63
def rename75 : List (ℕ × ℕ) := [(0,9), (0,22), (0,18), (0,11), (1,4), (1,24), (1,23), (1,13), (1,10), (1,5), (1,7), (1,17), (1,16), (2,19), (2,21), (2,3), (2,14), (2,20), (2,8), (2,12), (2,15), (2,6)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower75 : SubRefute 22197 4 :=
  renamed_lower (p := rename75) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename76 : List (ℕ × ℕ) := [(0,14), (0,23), (0,17), (0,1), (0,9), (0,20), (0,12), (0,3), (0,19), (0,21), (0,7), (2,4), (2,24), (2,22), (5,10), (5,13), (5,18), (5,16), (5,6), (8,15), (8,11)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower76 : SubRefute 845600 4 :=
  renamed_lower (p := rename76) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower77 : SubRefute 12988812 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower78 : SubRefute 22730421 5 := check_regular [] [] (by decide +kernel) ball_nil
def rename79 : List (ℕ × ℕ) := [(0,15), (1,16), (2,18), (3,17), (4,19), (5,10), (6,11), (7,13), (8,12), (9,14), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower79 : SubRefute 27060025 5 :=
  renamed_lower (p := rename79) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower78
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower80 : SubRefute 30307228 5 := check_regular [] [] (by decide +kernel) ball_nil
def rename81 : List (ℕ × ℕ) := [(0,20), (0,24), (0,19), (0,16), (0,1), (2,5), (2,22), (2,9), (2,17), (2,6), (3,10), (3,23), (3,14), (3,18), (3,11), (4,15), (4,21), (8,12)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower81 : SubRefute 12595596 4 :=
  renamed_lower (p := rename81) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower17
def iw82 : List W := [
  ⟨0x1d, 0x7ff, 0x700e01c0380700e01c03807, 0x7f8, 0x700e01c0380700e01c03ff8, 0x41041000000040000001000001000001001000000000, 0x0, 0x41041000000040000001000001000001001000000000⟩,
  ⟨0x3a0, 0x1fffff800, 0x180300600c0180300600c018, 0x1f9ff3800, 0x180300600c018031f9ff3818, 0x41040001041000040000040000000040000000, 0x0, 0x41040001041000040000040000000040000000⟩,
  ⟨0x7400, 0x7ffffe00000000, 0x600c0180300600c018030060, 0x79ff3e00000000, 0x600c01803079ff3e18030060, 0x41000040000041000040001000001000000001000000, 0x0, 0x41000040000041000040001000001000000001000000⟩,
  ⟨0xe8000, 0x3ff80000000000000, 0x380700e01c0380700e01c0380, 0x23f80000000000000, 0x380700e023fb80700e01c0380, 0x40000000000040001041000040000000040000040040000040000, 0x0, 0x40000000000040001041000040000000040000040040000040000⟩,
  ⟨0x1d00000, 0x7fffffffc0000000000000000, 0x4008010020040080100200400, 0x3ff7feffc0000000000000000, 0x3ff7feffe0040080100200400, 0x1000000000001000001000001041041040000001040000001040, 0x0, 0x1000000000001000001000001041041040000001040000001040⟩,
  ⟨0x108421, 0x1ffc00000ffe003ff800, 0x811022044088110220440881, 0x1df800000efc003bf000, 0x81103df840881efc207bf081, 0x41040001040040041000000000000000000000000000000000000, 0x0, 0x41040001040040041000000000000000000000000000000000000⟩,
  ⟨0x421084, 0xffe00000000001ffc007ff, 0x1202404809012024048090120, 0xdbe00000000001b7c006df, 0x120dbe48090120241b7c906df, 0x1000001001000000000000000000000000000000000000000, 0x0, 0x1000001001000000000000000000000000000000000000000⟩,
  ⟨0x842108, 0x7ff000003fffff00000000000, 0xa0140280500a0140280500a, 0x7f5000003faff500000000000, 0x7f501402bfaff50140280500a, 0x40000000000041000000000000000000000000000000000, 0x0, 0x40000000000041000000000000000000000000000000000⟩,
  ⟨0x1084210, 0x0, 0x654ca99532a654ca99532a654, 0x0, 0x654ca99532a654ca99532a654, 0x41000001000000000000000000001041041041040000000000041, 0x0, 0x41000001000000000000000000001041041041040000000000041⟩]
abbrev search82 (s : St) : Bool := !noptF 31389629 13903012 17486617 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states82 : List St := (iw82.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9248e38e39249249249248e38e38e38e38e28a28a28a1861861860 9)).map (fun l => ⟨0, Nat.sub 0x9248e38e39249249249248e38e38e38e38e28a28a28a1861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata82 : checkNode 31389629 13903012 17486617 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9248e38e39249249249248e38e38e38e38e28a28a28a1861861860 9 [(14071213,9), (439725,8), (980925,8), (30439357,8), (31359933,8), (31388701,8), (31389600,8), (30653,7), (980896,7), (13645229,7), (14057901,7), (14070797,7), (14071200,7), (13741,6), (426413,6), (439309,6), (439712,6), (951229,6), (979997,6), (30438429,6), (31359005,6), (31359904,6), (22197,5), (22041621,5), (29388828,5), (30277660,5), (845600,5), (29389696,5), (27034400,5), (30278528,5), (12988812,6), (22730421,6), (27060025,6), (30307228,6), (405900,5), (12595596,5)] iw82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_0 : ((states82.drop 0).take 1).all search82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_1 : ((states82.drop 1).take 1).all search82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_2 : ((states82.drop 2).take 1).all search82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_3 : ((states82.drop 3).take 1).all search82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_4 : ((states82.drop 4).take 1).all search82 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part82_5 : (states82.drop 5).all search82 = true := by decide +kernel
lemma closed82 : states82.all search82 = true := by
  apply all_first states82 search82 1 part82_0
  apply all_next states82 search82 1 1 part82_1
  apply all_next states82 search82 2 1 part82_2
  apply all_next states82 search82 3 1 part82_3
  apply all_next states82 search82 4 1 part82_4
  exact part82_5
lemma lower82 : SubRefute 31389629 9 := prove_submat metadata82 (ball_cons lower41 (ball_cons lower4 (ball_cons lower57 (ball_cons lower63 (ball_cons lower70 (ball_cons lower72 (ball_cons lower74 (ball_cons lower58 (ball_cons lower73 (ball_cons lower37 (ball_cons lower38 (ball_cons lower39 (ball_cons lower40 (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower64 (ball_cons lower71 (ball_cons lower59 (ball_cons lower65 (ball_cons lower66 (ball_cons lower75 (ball_cons lower60 (ball_cons lower61 (ball_cons lower67 (ball_cons lower76 (ball_cons lower62 (ball_cons lower68 (ball_cons lower69 (ball_cons lower77 (ball_cons lower78 (ball_cons lower79 (ball_cons lower80 (ball_cons lower19 (ball_cons lower81 ball_nil)))))))))))))))))))))))))))))))))))) closed82
def rename83 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower83 : SubRefute 1014750 7 :=
  renamed_lower (p := rename83) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower57
def rename84 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower84 : SubRefute 31710 5 :=
  renamed_lower (p := rename84) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower64
def rename85 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower85 : SubRefute 31488030 5 :=
  renamed_lower (p := rename85) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename86 : List (ℕ × ℕ) := [(0,11), (0,5), (0,1), (0,10), (0,6), (2,13), (2,7), (2,3), (2,12), (2,8), (4,14), (4,9), (15,16), (17,18), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower86 : SubRefute 31488960 5 :=
  renamed_lower (p := rename86) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower59
def rename87 : List (ℕ × ℕ) := [(0,24), (0,17), (1,9), (1,16), (1,5), (1,21), (1,7), (2,4), (2,19), (2,15), (2,20), (2,22), (3,14), (3,18), (3,10), (3,23), (3,12), (8,11)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower87 : SubRefute 27290432 4 :=
  renamed_lower (p := rename87) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename88 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower88 : SubRefute 31488990 7 :=
  renamed_lower (p := rename88) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower70
def rename89 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower89 : SubRefute 984030 6 :=
  renamed_lower (p := rename89) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower58
def rename90 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower90 : SubRefute 32440350 5 :=
  renamed_lower (p := rename90) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower59
def rename91 : List (ℕ × ℕ) := [(0,24), (0,13), (0,16), (1,4), (1,14), (1,11), (2,9), (2,12), (2,6), (3,19), (3,10), (3,21), (5,22), (5,8), (5,17), (15,20), (15,23), (15,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower91 : SubRefute 23789590 4 :=
  renamed_lower (p := rename91) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename92 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower92 : SubRefute 32441310 7 :=
  renamed_lower (p := rename92) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower63
def rename93 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower93 : SubRefute 1013790 5 :=
  renamed_lower (p := rename93) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower64
def rename94 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower94 : SubRefute 32471070 7 :=
  renamed_lower (p := rename94) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower70
def rename95 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower95 : SubRefute 1014720 6 :=
  renamed_lower (p := rename95) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower58
def rename96 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower96 : SubRefute 32472000 7 :=
  renamed_lower (p := rename96) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower63
def rename97 : List (ℕ × ℕ) := [(0,9), (0,22), (0,13), (0,16), (1,4), (1,24), (1,23), (1,18), (1,15), (1,5), (1,7), (1,12), (1,11), (2,14), (2,21), (2,3), (2,19), (2,20), (2,8), (2,17), (2,10), (2,6)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower97 : SubRefute 721622 4 :=
  renamed_lower (p := rename97) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename98 : List (ℕ × ℕ) := [(0,19), (0,20), (0,17), (1,9), (1,21), (1,7), (2,4), (2,24), (2,22), (3,14), (3,23), (3,12), (5,16), (8,11), (10,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower98 : SubRefute 879424 4 :=
  renamed_lower (p := rename98) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename99 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower99 : SubRefute 23812822 5 :=
  renamed_lower (p := rename99) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower78
def rename100 : List (ℕ × ℕ) := [(0,11), (0,5), (0,16), (1,10), (1,6), (1,15), (2,13), (2,7), (2,18), (3,12), (3,8), (3,17), (4,14), (4,9), (4,19), (20,21), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower100 : SubRefute 28142426 5 :=
  renamed_lower (p := rename100) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower78
def rename101 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower101 : SubRefute 32472030 9 :=
  renamed_lower (p := rename101) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower82
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower102 : SubRefute 1048575 9 := check_regular [(507375,10)] [] (by decide +kernel) (ball_cons lower36 ball_nil)
def rename103 : List (ℕ × ℕ) := [(0,1), (0,3), (5,6), (5,8), (10,16), (10,13), (10,15), (10,11), (10,18), (12,17), (14,19), (20,21), (20,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower103 : SubRefute 24140823 5 :=
  renamed_lower (p := rename103) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename104 : List (ℕ × ℕ) := [(1,3), (6,8), (11,13), (16,18), (21,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower104 : SubRefute 24870935 5 :=
  renamed_lower (p := rename104) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename105 : List (ℕ × ℕ) := [(0,12), (0,5), (0,2), (0,10), (0,7), (1,13), (1,6), (1,3), (1,11), (1,8), (4,14), (4,9), (15,17), (16,18), (20,22), (21,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower105 : SubRefute 24894464 5 :=
  renamed_lower (p := rename105) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename106 : List (ℕ × ℕ) := [(0,24), (0,8), (0,15), (0,22), (0,3), (0,19), (0,7), (1,14), (1,6), (1,10), (1,21), (1,13), (1,16), (1,12), (2,4), (2,9), (2,5), (2,20), (2,23), (2,18), (2,17)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower106 : SubRefute 20564992 4 :=
  renamed_lower (p := rename106) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def iw107 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x1000001000, 0x0, 0x1000001000⟩,
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x40000040, 0x0, 0x40000040⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x1000001, 0x0, 0x1000001⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x1000000000, 0x0, 0x1000000000⟩,
  ⟨0x1084010, 0x0, 0xc9324c9324c9324, 0x0, 0xc9324c9324c9324, 0x40000040000, 0x0, 0x40000040000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower107 : SubRefute 24894487 7 := check_regular [(24140823,6), (24870935,6), (24894464,6), (7576583,6), (22041621,5), (23789590,5), (20564992,5), (236551,5)] iw107 (by decide +kernel) (ball_cons lower103 (ball_cons lower104 (ball_cons lower105 (ball_cons lower53 (ball_cons lower60 (ball_cons lower91 (ball_cons lower106 (ball_cons lower22 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower108 : SubRefute 1047583 6 := check_regular [(439309,6)] [] (by decide +kernel) (ball_cons lower2 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower109 : SubRefute 32537631 6 := check_regular [(30438429,6), (24140823,6)] [] (by decide +kernel) (ball_cons lower59 (ball_cons lower103 ball_nil))
def rename110 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower110 : SubRefute 33521695 6 :=
  renamed_lower (p := rename110) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower109
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower111 : SubRefute 33553408 6 := check_regular [(24894464,6)] [] (by decide +kernel) (ball_cons lower105 ball_nil)
def rename112 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower112 : SubRefute 15138830 4 :=
  renamed_lower (p := rename112) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower55
def rename113 : List (ℕ × ℕ) := [(0,20), (0,24), (0,9), (0,8), (0,3), (1,10), (1,22), (1,19), (1,6), (1,13), (1,2), (1,15), (1,21), (1,14), (1,7), (1,18), (4,5), (4,23), (11,12), (11,17), (11,16)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower113 : SubRefute 12988428 4 :=
  renamed_lower (p := rename113) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower17
def rename114 : List (ℕ × ℕ) := [(0,12), (0,3), (0,17), (0,1), (0,7), (4,22), (5,10), (5,13), (5,18), (5,16), (5,6), (8,15), (8,11), (9,20), (9,14), (9,23), (9,19), (9,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower114 : SubRefute 405516 3 :=
  renamed_lower (p := rename114) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower24
def rename115 : List (ℕ × ℕ) := [(0,21), (0,14), (0,17), (0,8), (1,11), (1,12), (1,7), (1,5), (1,20), (1,24), (1,19), (1,18), (1,3), (2,6), (2,10), (2,22), (2,9), (2,15), (2,23), (2,4), (2,16), (2,13)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower115 : SubRefute 5248005 3 :=
  renamed_lower (p := rename115) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def rename116 : List (ℕ × ℕ) := [(0,20), (0,24), (0,19), (0,16), (0,1), (2,5), (2,22), (2,9), (2,17), (2,6), (3,10), (3,23), (3,14), (3,18), (3,11), (4,15), (4,21), (8,12)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower116 : SubRefute 12595212 3 :=
  renamed_lower (p := rename116) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower26
def iw117 : List W := [
  ⟨0x1f, 0x7ff, 0xf01e03c0780f01e03c0780f, 0x7f0, 0xf01e03c0780f01e03c07ff0, 0x40000000000001000000000000001000000000000000000, 0x0, 0x40000000000001000000000000001000000000000000000⟩,
  ⟨0x7c00, 0x1fffff800, 0x700e01c0380700e01c038070, 0x1e3fc7800, 0x700e01c0380700e1e3fc7870, 0x1041000000000041040000000000040000000000000000, 0x0, 0x1041000000000041040000000000040000000000000000⟩,
  ⟨0xf8000, 0x7ffffe00000000, 0x380700e01c0380700e01c0380, 0x47f8fe00000000, 0x380700e01c047f8fee01c0380, 0x41000000000041040000000001041000000001000000000000000, 0x0, 0x41000000000041040000000001041000000001000000000000000⟩,
  ⟨0x1f00000, 0x7ffffffffff80000000000000, 0x4008010020040080100200400, 0x3ff7feffdff80000000000000, 0x3ff7feffdffc0080100200400, 0x40000000000001040000000000041000000041041000000000, 0x0, 0x40000000000001040000000000041000000041041000000000⟩,
  ⟨0x108401, 0x3ff800000003ff800, 0x811022044088110220440881, 0x3bf000000003bf000, 0x81102207bf081102207bf081, 0x40041001041040000000040001000040000000001000040040000, 0x0, 0x40041001041040000000040001000040000000001000040040000⟩,
  ⟨0x210802, 0x1ffc00000ffe00000000, 0x120240480901202404809012, 0x1fb400000fda00000000, 0x12025fb409012fda04809012, 0x41041001000041040000001000040001000000000040001001000, 0x0, 0x41041001000041040000001000040001000000000040001001000⟩,
  ⟨0x421004, 0xffe00000000000000007ff, 0x1202404809012024048090120, 0xdbe00000000000000006df, 0x120dbe48090120240480906df, 0x40000000001000000000000000000000000000000000000, 0x0, 0x40000000001000000000000000000000000000000000000⟩,
  ⟨0x842008, 0x7ff000000007ff001ffc00000, 0x40080100200400801002004, 0x7fb000000007fb001fec00000, 0x7fb008010027fb009fec02004, 0x1000040040001000041000040001000040000000000000000040, 0x0, 0x1000040040001000041000040001000040000000000000000040⟩,
  ⟨0x1084010, 0x0, 0x648c9192324648c9192324648, 0x0, 0x648c9192324648c9192324648, 0x41041000001000041040000000000000040000001041041000001, 0x0, 0x41041000001000041040000000000000040000001041041000001⟩]
abbrev search117 (s : St) : Bool := !noptF 33553439 16065540 17487899 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states117 : List St := (iw117.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659649249249249249238e38e38e38e38e28a28a38e28a2861861 9)).map (fun l => ⟨0, Nat.sub 0x9659649249249249249238e38e38e38e38e28a28a38e28a2861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata117 : checkNode 33553439 16065540 17487899 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659649249249249249238e38e38e38e38e28a28a38e28a2861861 9 [(16235535,8), (24894487,8), (31388701,8), (32471070,8), (14070797,7), (15153166,7), (506895,7), (439309,6), (473102,6), (1047583,7), (32537631,7), (33521695,7), (33553408,7), (7576583,6), (979997,6), (1013790,6), (24140823,6), (30438429,6), (31488030,6), (24870935,6), (31359005,6), (32440350,6), (24894464,6), (236551,5), (371723,5), (13644813,5), (22041621,5), (29388828,5), (15138830,5), (23789590,5), (30277660,5), (20564992,5), (12988428,5), (405516,4), (5248005,4), (12595212,4)] iw117 = true := by decide +kernel
namespace Trim117
namespace Pin117Case0
def bank : List ℕ := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 22041621 4 := from_global PEqualNP.Outside.V_meta_123884__k12.lower60
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 22729749 6 := by
  apply check_bank [(22041621,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 22708245 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 31359005 6 := by
  apply check_bank [(22708245,5)] [] (by decide +kernel)
  exact (ball_cons lower2 ball_nil)
def iw4 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40, 0x0, 0x40⟩,
  ⟨0xe8000, 0xff8000000, 0x381c0e070381c0e0, 0x8f8000000, 0x381c0e08fb81c0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0x1ff00003fe00, 0x844221108844221, 0x1de00003bc00, 0x8443de10887bc21, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x3fe000000001ff, 0x1209048241209048, 0x36e000000001b7, 0x1236e482412091b7, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x7fc0000ffffc0000, 0x80402010080402, 0x7f40000feff40000, 0x7f40402feff40402, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 31388701 8 := by
  apply check_bank [(22729749,7), (31359005,7)] iw4 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower3 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 31388701) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
end Pin117Case0
namespace Pin117Case1
def bank : List ℕ := [31, 31744, 32505856, 1082369, 2164738, 4329476, 8658952]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 777239 6 := by
  apply check_bank [(101376,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 912411 6 := by
  apply check_bank [(101376,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 1013790 6 := by
  apply check_bank [(196614,4)] [] (by decide +kernel)
  exact (ball_cons lower3 ball_nil)
def iw5 : List W := [
  ⟨0x1f, 0x3ff, 0xf03c0f03c0f, 0x3f0, 0xf03c0f03ff0, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0x3ffffc00, 0x701c0701c070, 0x38fe3c00, 0x701c38fe3c70, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0xffc00, 0x812048120481, 0xdf800, 0x8120481df881, 0x1000, 0x0, 0x1000⟩,
  ⟨0x10802, 0xffc0000000, 0x120481204812, 0xfb40000000, 0x12fb41204812, 0x0, 0x0, 0x0⟩,
  ⟨0x21004, 0x3ff, 0x1204812048120, 0x2df, 0x12048120482df, 0x40, 0x0, 0x40⟩,
  ⟨0x42008, 0x3ff003ff00000, 0x40100401004, 0x3fb003fb00000, 0x3fb013fb01004, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 1047583 8 := by
  apply check_bank [(777239,7), (912411,7), (1013790,7)] iw5 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower2 (ball_cons lower4 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 1047583) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower5
end Pin117Case1
namespace Pin117Case2
def bank : List ℕ := [31, 1015808, 32505856, 1082369, 2164738, 4329476, 8658952]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 777239 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 912411 6 := by
  apply check_bank [(101376,4)] [] (by decide +kernel)
  exact (ball_cons lower2 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 979997 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
def iw5 : List W := [
  ⟨0x1f, 0x3ff, 0xf03c0f03c0f, 0x3f0, 0xf03c0f03ff0, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0x3ffffc0000000, 0x380e0380e0380, 0x7f1fc0000000, 0x7f1ff80e0380, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0xffc00, 0x812048120481, 0xdf800, 0x8120481df881, 0x0, 0x0, 0x0⟩,
  ⟨0x10802, 0xffc0000000, 0x120481204812, 0xfb40000000, 0x12fb41204812, 0x1000, 0x0, 0x1000⟩,
  ⟨0x21004, 0x3ff, 0x1204812048120, 0x2df, 0x12048120482df, 0x40, 0x0, 0x40⟩,
  ⟨0x42008, 0x3ff003ff00000, 0x40100401004, 0x3fb003fb00000, 0x3fb013fb01004, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 1047583 8 := by
  apply check_bank [(777239,7), (912411,7), (979997,7)] iw5 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower3 (ball_cons lower4 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 1047583) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower5
end Pin117Case2
namespace Pin117Case3
def bank : List ℕ := [31744, 1015808, 32505856, 1082369, 2164738, 4329476, 8658952]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 777239 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 24140823 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 24870935 6 := by
  apply check_bank [(196614,4)] [] (by decide +kernel)
  exact (ball_cons lower3 ball_nil)
def iw5 : List W := [
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x1000, 0x0, 0x1000⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x40, 0x0, 0x40⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 24894487 8 := by
  apply check_bank [(777239,7), (24140823,7), (24870935,7)] iw5 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower2 (ball_cons lower4 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24894487) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower5
end Pin117Case3
namespace Pin117Case5
def bank : List ℕ := [31, 31744, 1015808, 1082369, 2164738, 4329476, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 12595212 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 12988428 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 14057485 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 12976140 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw4 : List W := [
  ⟨0xd, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x41000, 0x0, 0x41000⟩,
  ⟨0x68000, 0xf8000, 0x6318c6318, 0x38000, 0x63183e318, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0x1f003e0, 0x25294a529, 0x16002c0, 0x25364a6c9, 0x40041, 0x0, 0x40041⟩,
  ⟨0x421004, 0x3e00001f, 0x5294a5294, 0x1600000b, 0x5174a528b, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 14070797 7 := by
  apply check_bank [(12595212,5), (12988428,6), (14057485,6), (12976140,5)] iw4 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 14070797) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
end Pin117Case5
namespace Pin117Case6
def bank : List ℕ := [31, 31744, 32505856, 1082369, 2164738, 4329476, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 393228 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 506880 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 371723 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 439309 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower2
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 473102 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower7
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 371712 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 425997 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw7 : List W := [
  ⟨0xf, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x40000040, 0x0, 0x40000040⟩,
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x1000000001, 0x0, 0x1000000001⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x1000001, 0x0, 0x1000001⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1000040001, 0x0, 0x1000040001⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x40001000, 0x0, 0x40001000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 506895 7 := by
  apply check_bank [(393228,4), (506880,6), (371723,6), (439309,6), (473102,6), (371712,5), (425997,5)] iw7 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower7
end Pin117Case6
namespace Pin117Case7
def bank : List ℕ := [31, 1015808, 32505856, 1082369, 2164738, 4329476, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 506880 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 371723 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 439309 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower2
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 473102 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower7
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 14350 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 371712 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw7 : List W := [
  ⟨0xf, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x1000000040, 0x0, 0x1000000040⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x40000001, 0x0, 0x40000001⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x41000001, 0x0, 0x41000001⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x40001, 0x0, 0x40001⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x1000001000, 0x0, 0x1000001000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 506895 7 := by
  apply check_bank [(12300,4), (506880,6), (371723,6), (439309,6), (473102,6), (14350,5), (371712,5)] iw7 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower7
end Pin117Case7
namespace Pin117Case8
def bank : List ℕ := [31744, 1015808, 32505856, 1082369, 2164738, 4329476, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439309 6 := by
  apply check_bank [(12300,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 439309) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case8
namespace Pin117Case9
def bank : List ℕ := [31, 31744, 1015808, 32505856, 1082369, 2164738, 4329476, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 439309 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower2
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 473102 5 := from_global PEqualNP.Outside.V_meta_123884__k12.lower7
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 14350 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 425997 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 393228 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw6 : List W := [
  ⟨0xf, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x1001000, 0x0, 0x1001000⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x41001040, 0x0, 0x41001040⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x41040001, 0x0, 0x41040001⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 506895 7 := by
  apply check_bank [(439309,6), (473102,6), (14350,5), (425997,5), (12300,4), (393228,4)] iw6 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 506895) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
end Pin117Case9
namespace Pin117Case10
def bank : List ℕ := [31, 31744, 1015808, 1082369, 2164738, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5248005 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 5411845 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 6494214 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 7347207 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 7569415 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 6488070 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw6 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x41000000, 0x0, 0x41000000⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x40001, 0x0, 0x40001⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x40001000, 0x0, 0x40001000⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 7576583 7 := by
  apply check_bank [(5248005,5), (5411845,6), (6494214,6), (7347207,6), (7569415,6), (6488070,5)] iw6 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 7576583) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
end Pin117Case10
namespace Pin117Case11
def bank : List ℕ := [31, 31744, 32505856, 1082369, 2164738, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(196614,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case11
namespace Pin117Case12
def bank : List ℕ := [31, 1015808, 32505856, 1082369, 2164738, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case12
namespace Pin117Case13
def bank : List ℕ := [31744, 1015808, 32505856, 1082369, 2164738, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 439309 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 439309) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case13
namespace Pin117Case14
def bank : List ℕ := [31, 31744, 1015808, 32505856, 1082369, 2164738, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 393228 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 439309 6 := by
  apply check_bank [(5125,4), (393228,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 439309) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
end Pin117Case14
namespace Pin117Case15
def bank : List ℕ := [31, 31744, 1015808, 1082369, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 3247107 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 6494214 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 7569415 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 7576576 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 6488070 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw6 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1000001, 0x0, 0x1000001⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x40001000, 0x0, 0x40001000⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 7576583 7 := by
  apply check_bank [(3247104,5), (3247107,6), (6494214,6), (7569415,6), (7576576,6), (6488070,5)] iw6 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 7576583) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
end Pin117Case15
namespace Pin117Case16
def bank : List ℕ := [31, 31744, 32505856, 1082369, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 753687 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7569415 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 23789590 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 229383 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 720918 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 6488070 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw7 : List W := [
  ⟨0x17, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7ffffc000, 0x408102040, 0x3f7efc000, 0x3f7efe040, 0x41000041, 0x0, 0x41000041⟩,
  ⟨0x108001, 0x1fc000, 0x91224489, 0x1d8000, 0x913d8489, 0x1040040001, 0x0, 0x1040040001⟩,
  ⟨0x420004, 0x7f000007f, 0x102040810, 0x6f000006f, 0x6f204086f, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x0, 0x64c993264, 0x0, 0x64c993264, 0x1001001001, 0x0, 0x1001001001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 24870935 7 := by
  apply check_bank [(196614,4), (753687,6), (7569415,6), (23789590,6), (229383,5), (720918,5), (6488070,5)] iw7 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24870935) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower7
end Pin117Case16
namespace Pin117Case17
def bank : List ℕ := [31, 1015808, 32505856, 1082369, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(101376,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case17
namespace Pin117Case18
def bank : List ℕ := [31744, 1015808, 32505856, 1082369, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(196614,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case18
namespace Pin117Case19
def bank : List ℕ := [31, 31744, 1015808, 32505856, 1082369, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 196614 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7576583 6 := by
  apply check_bank [(3247104,5), (196614,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 20565011 6 := by
  apply check_bank [(3247104,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 6488070 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 23812118 6 := by
  apply check_bank [(6488070,5)] [] (by decide +kernel)
  exact (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 236551 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 777239 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower6 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : rawRefute bank 24870935 6 := by
  apply check_bank [(6488070,5)] [] (by decide +kernel)
  exact (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower9 : rawRefute bank 24894464 6 := by
  apply check_bank [(3247104,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : rawRefute bank 7569415 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw11 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1000040000, 0x0, 0x1000040000⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x1000, 0x0, 0x1000⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x40, 0x0, 0x40⟩,
  ⟨0x1084010, 0x0, 0xc9324c9324c9324, 0x0, 0xc9324c9324c9324, 0x41000000001, 0x0, 0x41000000001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower11 : rawRefute bank 24894487 8 := by
  apply check_bank [(7576583,7), (20565011,7), (23812118,7), (777239,7), (24870935,7), (24894464,7), (236551,6), (7569415,6)] iw11 (by decide +kernel)
  exact (ball_cons lower2 (ball_cons lower3 (ball_cons lower5 (ball_cons lower7 (ball_cons lower8 (ball_cons lower9 (ball_cons lower6 (ball_cons lower10 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24894487) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower11
end Pin117Case19
namespace Pin117Case20
def bank : List ℕ := [31, 31744, 1015808, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 3247107 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 5411845 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 7347207 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 7576576 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 5248005 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw6 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1000001, 0x0, 0x1000001⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x40001000, 0x0, 0x40001000⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 7576583 7 := by
  apply check_bank [(3247104,5), (3247107,6), (5411845,6), (7347207,6), (7576576,6), (5248005,5)] iw6 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 7576583) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
end Pin117Case20
namespace Pin117Case21
def bank : List ℕ := [31, 31744, 32505856, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 101376 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(101376,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case21
namespace Pin117Case22
def bank : List ℕ := [31, 1015808, 32505856, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 23575 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7347207 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 22041621 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 7175 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 21525 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 5248005 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw7 : List W := [
  ⟨0x17, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7ffffc000, 0x408102040, 0x3f7efc000, 0x3f7efe040, 0x41000041, 0x0, 0x41000041⟩,
  ⟨0x200802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1040040001, 0x0, 0x1040040001⟩,
  ⟨0x401004, 0x7f000007f, 0x102040810, 0x6f000006f, 0x6f204086f, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x0, 0x64c993264, 0x0, 0x64c993264, 0x1001001001, 0x0, 0x1001001001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 24140823 7 := by
  apply check_bank [(5125,4), (23575,6), (7347207,6), (22041621,6), (7175,5), (21525,5), (5248005,5)] iw7 (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24140823) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower7
end Pin117Case22
namespace Pin117Case23
def bank : List ℕ := [31744, 1015808, 32505856, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 236551 6 := by
  apply check_bank [(5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 236551) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case23
namespace Pin117Case24
def bank : List ℕ := [31, 31744, 1015808, 32505856, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7576583 6 := by
  apply check_bank [(3247104,5), (5125,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 20565011 6 := by
  apply check_bank [(3247104,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 5248005 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 22729749 6 := by
  apply check_bank [(5248005,5)] [] (by decide +kernel)
  exact (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 236551 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 777239 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower6 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : rawRefute bank 24140823 6 := by
  apply check_bank [(5248005,5)] [] (by decide +kernel)
  exact (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower9 : rawRefute bank 24894464 6 := by
  apply check_bank [(3247104,5)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : rawRefute bank 7347207 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw11 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1000040000, 0x0, 0x1000040000⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x1000, 0x0, 0x1000⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x40, 0x0, 0x40⟩,
  ⟨0x1084010, 0x0, 0xc9324c9324c9324, 0x0, 0xc9324c9324c9324, 0x41000000001, 0x0, 0x41000000001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower11 : rawRefute bank 24894487 8 := by
  apply check_bank [(7576583,7), (20565011,7), (22729749,7), (777239,7), (24140823,7), (24894464,7), (236551,6), (7347207,6)] iw11 (by decide +kernel)
  exact (ball_cons lower2 (ball_cons lower3 (ball_cons lower5 (ball_cons lower7 (ball_cons lower8 (ball_cons lower9 (ball_cons lower6 (ball_cons lower10 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24894487) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower11
end Pin117Case24
namespace Pin117Case25
def bank : List ℕ := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 7347207 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 7576583 7 := by
  apply check_bank [(7347207,5)] iw1 (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 7576583) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin117Case25
namespace Pin117Case26
def bank : List ℕ := [31, 31744, 32505856, 1082369, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 236551 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 777239 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7576583 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 3247107 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 6494214 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 101379 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 202758 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw8 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1040001001, 0x0, 0x1040001001⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x1001000000, 0x0, 0x1001000000⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x40040040000, 0x0, 0x40040040000⟩,
  ⟨0x1084010, 0x0, 0xc9324c9324c9324, 0x0, 0xc9324c9324c9324, 0x41041041040, 0x0, 0x41041041040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : rawRefute bank 24894487 8 := by
  apply check_bank [(777239,7), (7576583,7), (236551,6), (3247107,6), (6494214,6), (101379,5), (202758,5), (3247104,5)] iw8 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower2 (ball_cons lower0 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 (ball_cons lower7 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24894487) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower8
end Pin117Case26
namespace Pin117Case27
def bank : List ℕ := [31, 1015808, 32505856, 1082369, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 236551 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 777239 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 7576583 6 := by
  apply check_bank [(236551,6)] [] (by decide +kernel)
  exact (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 3247107 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 5411845 5 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 101379 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 168965 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 3247104 4 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
def iw8 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1040001001, 0x0, 0x1040001001⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x1001000000, 0x0, 0x1001000000⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x40040040000, 0x0, 0x40040040000⟩,
  ⟨0x1084010, 0x0, 0xc9324c9324c9324, 0x0, 0xc9324c9324c9324, 0x41041041040, 0x0, 0x41041041040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : rawRefute bank 24894487 8 := by
  apply check_bank [(777239,7), (7576583,7), (236551,6), (3247107,6), (5411845,6), (101379,5), (168965,5), (3247104,5)] iw8 (by decide +kernel)
  exact (ball_cons lower1 (ball_cons lower2 (ball_cons lower0 (ball_cons lower3 (ball_cons lower4 (ball_cons lower5 (ball_cons lower6 (ball_cons lower7 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 24894487) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower8
end Pin117Case27
namespace Pin117Case28
def bank : List ℕ := [31744, 1015808, 32505856, 1082369, 2164738, 4329476, 8658952, 17317904]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 5125 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 12300 3 := by
  apply check_bank [] [] (by decide +kernel)
  exact ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 439309 6 := by
  apply check_bank [(5125,4), (12300,4)] [] (by decide +kernel)
  exact (ball_cons lower0 (ball_cons lower1 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33553439 16065540 9 bank :=
  excludesLive_of_raw (U := 439309) (B := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
end Pin117Case28
def banks : List (List ℕ) := [Pin117Case0.bank, Pin117Case1.bank, Pin117Case2.bank, Pin117Case3.bank, Pin117Case5.bank, Pin117Case6.bank, Pin117Case7.bank, Pin117Case8.bank, Pin117Case9.bank, Pin117Case10.bank, Pin117Case11.bank, Pin117Case12.bank, Pin117Case13.bank, Pin117Case14.bank, Pin117Case15.bank, Pin117Case16.bank, Pin117Case17.bank, Pin117Case18.bank, Pin117Case19.bank, Pin117Case20.bank, Pin117Case21.bank, Pin117Case22.bank, Pin117Case23.bank, Pin117Case24.bank, Pin117Case25.bank, Pin117Case26.bank, Pin117Case27.bank, Pin117Case28.bank]
def marked (ws : List ℕ) := banks.contains ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma sound : ∀ ws, marked ws=true → excludesLive 33553439 16065540 9 ws := by
  intro ws h
  have member := List.contains_iff_mem.mp h
  change ws ∈ banks at member
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst ws; exact Pin117Case0.excludes
  · subst ws; exact Pin117Case1.excludes
  · subst ws; exact Pin117Case2.excludes
  · subst ws; exact Pin117Case3.excludes
  · subst ws; exact Pin117Case5.excludes
  · subst ws; exact Pin117Case6.excludes
  · subst ws; exact Pin117Case7.excludes
  · subst ws; exact Pin117Case8.excludes
  · subst ws; exact Pin117Case9.excludes
  · subst ws; exact Pin117Case10.excludes
  · subst ws; exact Pin117Case11.excludes
  · subst ws; exact Pin117Case12.excludes
  · subst ws; exact Pin117Case13.excludes
  · subst ws; exact Pin117Case14.excludes
  · subst ws; exact Pin117Case15.excludes
  · subst ws; exact Pin117Case16.excludes
  · subst ws; exact Pin117Case17.excludes
  · subst ws; exact Pin117Case18.excludes
  · subst ws; exact Pin117Case19.excludes
  · subst ws; exact Pin117Case20.excludes
  · subst ws; exact Pin117Case21.excludes
  · subst ws; exact Pin117Case22.excludes
  · subst ws; exact Pin117Case23.excludes
  · subst ws; exact Pin117Case24.excludes
  · subst ws; exact Pin117Case25.excludes
  · subst ws; exact Pin117Case26.excludes
  · subst ws; exact Pin117Case27.excludes
  · subst ws; exact Pin117Case28.excludes
def rest := states117.filter (fun s => !(marked (s.ws.map W.tt)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed : rest.all search117 = true := by
  apply all_first rest search117 1 (by decide +kernel)
  exact (by decide +kernel)
end Trim117
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower117 : SubRefute 33553439 9 := prove_mixed (pin := Trim117.marked) metadata117 (ball_cons lower49 (ball_cons lower107 (ball_cons lower72 (ball_cons lower94 (ball_cons lower39 (ball_cons lower44 (ball_cons lower12 (ball_cons lower2 (ball_cons lower7 (ball_cons lower108 (ball_cons lower109 (ball_cons lower110 (ball_cons lower111 (ball_cons lower53 (ball_cons lower71 (ball_cons lower93 (ball_cons lower103 (ball_cons lower59 (ball_cons lower85 (ball_cons lower104 (ball_cons lower65 (ball_cons lower90 (ball_cons lower105 (ball_cons lower22 (ball_cons lower23 (ball_cons lower55 (ball_cons lower60 (ball_cons lower61 (ball_cons lower112 (ball_cons lower91 (ball_cons lower67 (ball_cons lower106 (ball_cons lower113 (ball_cons lower114 (ball_cons lower115 (ball_cons lower116 ball_nil)))))))))))))))))))))))))))))))))))) Trim117.sound Trim117.closed
def rename118 : List (ℕ × ℕ) := [(0,1), (0,3), (5,16), (5,13), (5,20), (5,6), (5,18), (5,10), (5,21), (5,8), (5,15), (5,11), (5,23), (7,17), (7,12), (7,22), (9,19), (9,14), (9,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower118 : SubRefute 24311 5 :=
  renamed_lower (p := rename118) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename119 : List (ℕ × ℕ) := [(1,3), (5,10), (5,20), (6,13), (6,21), (6,8), (6,11), (6,23), (7,12), (7,22), (9,14), (9,24), (16,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower119 : SubRefute 754423 5 :=
  renamed_lower (p := rename119) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename120 : List (ℕ × ℕ) := [(0,12), (0,20), (0,7), (1,13), (1,21), (1,8), (2,10), (2,22), (2,5), (3,11), (3,23), (3,6), (4,14), (4,24), (4,9), (15,17), (16,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower120 : SubRefute 777952 5 :=
  renamed_lower (p := rename120) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower65
def rename121 : List (ℕ × ℕ) := [(0,9), (0,20), (0,8), (0,15), (0,7), (1,14), (1,21), (1,13), (1,16), (1,12), (2,4), (2,24), (2,23), (2,18), (2,17), (3,19), (3,22), (6,10)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower121 : SubRefute 642656 4 :=
  renamed_lower (p := rename121) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename122 : List (ℕ × ℕ) := [(5,20), (6,21), (7,22), (8,23), (9,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower122 : SubRefute 777975 7 :=
  renamed_lower (p := rename122) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower107
def iw123 : List W := [
  ⟨0x17, 0x7ff, 0x700e01c0380700e01c03807, 0x7f8, 0x700e01c0380700e01c03ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x2e0, 0xffffffff800, 0x80100200400801002004008, 0xfeffdffb800, 0x801002004008feffdffb808, 0x40, 0x0, 0x40⟩,
  ⟨0x5c00, 0x7ff00000000000, 0x700e01c0380700e01c038070, 0x78f00000000000, 0x700e01c03878f0e01c038070, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0x3ff80000000000000, 0x380700e01c0380700e01c0380, 0x23f80000000000000, 0x380700e023fb80700e01c0380, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7fffffffc0000000000000000, 0x4008010020040080100200400, 0x3ff7feffc0000000000000000, 0x3ff7feffe0040080100200400, 0x1, 0x0, 0x1⟩,
  ⟨0x108421, 0x1ffc007ff000003ff800, 0x811022044088110220440881, 0x1df80077e000003bf000, 0x81103df840f7e102207bf081, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0xffe003ff800001ffc00000, 0x120240480901202404809012, 0xfda003f6800001fb400000, 0x12fda04bf6812025fb409012, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0x7ff00000000000ffe000007ff, 0x1202404809012024048090120, 0x6df00000000000dbe000006df, 0x6df24048090120dbe480906df, 0x0, 0x0, 0x0⟩,
  ⟨0x1084210, 0x0, 0x64cc999332664cc999332664c, 0x0, 0x64cc999332664cc999332664c, 0x1000, 0x0, 0x1000⟩]
abbrev search123 (s : St) : Bool := !noptF 24895223 7406820 17488403 0x7ffffffffffffffffffffffff 0x20820 8 s.ls s.pz s.ws
abbrev states123 : List St := (iw123.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820 0x21820 8)).map (fun l => ⟨0, Nat.sub 0x21820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata123 : checkNode 24895223 7406820 17488403 0x7ffffffffffffffffffffffff 0x20820 0x21820 8 [(777975,8), (24894487,8), (7576807,7)] iw123 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part123_0 : ((states123.drop 0).take 3).all search123 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part123_3 : (states123.drop 3).all search123 = true := by decide +kernel
lemma closed123 : states123.all search123 = true := by
  apply all_first states123 search123 3 part123_0
  exact part123_3
lemma lower123 : SubRefute 24895223 8 := prove_submat metadata123 (ball_cons lower122 (ball_cons lower107 (ball_cons lower51 ball_nil))) closed123
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower124 : SubRefute 32538623 8 := check_regular [(30439357,8), (14694862,7)] [] (by decide +kernel) (ball_cons lower63 (ball_cons lower42 ball_nil))
def rename125 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower125 : SubRefute 33522687 8 :=
  renamed_lower (p := rename125) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower124
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower126 : SubRefute 33554400 8 := check_regular [(31389600,8), (15153600,7)] [] (by decide +kernel) (ball_cons lower74 (ball_cons lower45 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower127 : SubRefute 32767 7 := check_regular [(30653,7), (14798,6)] [] (by decide +kernel) (ball_cons lower58 (ball_cons lower5 ball_nil))
def rename128 : List (ℕ × ℕ) := [(0,1), (5,6), (10,16), (11,15), (12,17), (13,18), (14,19), (20,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower128 : SubRefute 1016831 7 :=
  renamed_lower (p := rename128) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower127
def rename129 : List (ℕ × ℕ) := [(0,9), (0,20), (0,7), (1,14), (1,21), (1,12), (2,4), (2,24), (2,22), (3,19), (3,23), (3,17), (6,10), (8,15), (13,16)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower129 : SubRefute 913248 6 :=
  renamed_lower (p := rename129) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower15
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower130 : SubRefute 1048544 7 := check_regular [(913248,7), (439712,6)] [] (by decide +kernel) (ball_cons lower129 (ball_cons lower3 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower131 : SubRefute 29224827 7 := check_regular [(913248,7)] [] (by decide +kernel) (ball_cons lower129 ball_nil)
def iw132 : List W := [
  ⟨0x1f, 0x1fff, 0x7803c01e00f007803c01e00f007803c01e00f, 0x1ff0, 0x7803c01e00f007803c01e00f007803c01fff0, 0x40001000000040001000001000000040000001000000041040001000041000000000000000000040000000000000000, 0x0, 0x40001000000040001000001000000040000001000000041040001000041000000000000000000040000000000000000⟩,
  ⟨0x3e0, 0xfffffffffe000, 0x1800c006003001800c006003001800c0060030, 0xfe7ff3ff9e000, 0x1800c006003001800c0060030fe7ff3ff9e030, 0x1000000000041040040000040001001000000040000000000000000000041040000000000000000000000040000000, 0x0, 0x1000000000041040040000040001001000000040000000000000000000041040000000000000000000000040000000⟩,
  ⟨0x7c00, 0x3ffffff0000000000000, 0xe007003801c00e007003801c00e007003801c0, 0x3c7fe3f0000000000000, 0xe007003801c00e00703c7fe3f0e007003801c0, 0x40000000001000001000001000000040000001000000001000040000000001040000000000001000000000000000, 0x0, 0x40000000001000001000001000000040000001000000001000040000000001040000000000001000000000000000⟩,
  ⟨0xf8000, 0xffffffc0000000000000000000, 0x7003801c00e007003801c00e007003801c00e00, 0x8ffc7fc0000000000000000000, 0x7003801c00e008ffc7fdc00e007003801c00e00, 0x41041000040000040000040000000040000040000000040001000000000001040000000000040000000000000, 0x0, 0x41041000040000040000040000000040000040000000040001000000000001040000000000040000000000000⟩,
  ⟨0x1f00000, 0xfffffffffffff00000000000000000000000000, 0x800400200100080040020010008004002001000, 0x7ffbffdffefff00000000000000000000000000, 0x7ffbffdffefff80040020010008004002001000, 0x41041041041000000000000000001041041040000000041041041041000000000000001041041000000000001040000, 0x0, 0x41041041041000000000000000001041041040000000041041041041000000000000001041041000000000001040000⟩,
  ⟨0x108421, 0x1fff0000000001fff0000003ffe000, 0x100880440220110088044022011008804402201, 0x1dfe0000000001dfe0000003bfc000, 0x1008804403dfe1008804403dfe1008807bfc201, 0x40040000001041040000000000000000000000040001000000040040001001001000040000000040000001000, 0x0, 0x40040000001041040000000000000000000000040001000000040040001001001000040000000040000001000⟩,
  ⟨0x210842, 0x3ffe0000007ffc0000000007ffc000000, 0x21010808404202101080840420210108084042, 0x3f7a0000007ef40000000007ef4000000, 0x21010bf7a0420217ef40840420217ef4084042, 0x41040000001000000000001041040000000000000000001000040000001001000040040040001000000001000000040, 0x0, 0x41040000001000000000001041040000000000000000001000040000001001000040040040001000000001000000040⟩,
  ⟨0x421084, 0x7ffc0000000000000000000fff8000001fff, 0x240120090048024012009004802401200900480, 0x6dfc0000000000000000000dbf8000001b7f, 0x2406dfc9004802401200900480dbf9200901b7f, 0x1000000000000000000000000000001000000001000040000000000000000000000000000000000000000000000, 0x0, 0x1000000000000000000000000000001000000001000040000000000000000000000000000000000000000000000⟩,
  ⟨0x842108, 0xfff8000000000fff8003ffe0000000000000000, 0xa005002801400a005002801400a0050028014, 0xff58000000000ff58003fd60000000000000000, 0xff58050028014ff58053fd601400a0050028014, 0x1000000000000000000000000000000000000000000000000000000040000000001000000001000000000000, 0x0, 0x1000000000000000000000000000000000000000000000000000000040000000001000000001000000000000⟩,
  ⟨0x1084210, 0x0, 0xc9464a3251928c9464a3251928c9464a3251928, 0x0, 0xc9464a3251928c9464a3251928c9464a3251928, 0x41041000041000001041041041040041041041041040000000000000000000000000000000041000000041000040001, 0x0, 0x41041000041000001041041041040041041041041040000000000000000000000000000000041000000041000040001⟩]
abbrev search132 (s : St) : Bool := !noptF 33554431 16065764 17488667 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 11 s.ls s.pz s.ws
abbrev states132 : List St := (iw132.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9659659659659249249249249249249249249238e38e39249249238e38e38e38e38e38e38e38e38a28a28a2861861860 11)).map (fun l => ⟨0, Nat.sub 0x9659659659659249249249249249249249249238e38e39249249238e38e38e38e38e38e38e38e38a28a28a2861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata132 : checkNode 33554431 16065764 17488667 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9659659659659249249249249249249249249238e38e39249249238e38e38e38e38e38e38e38e38a28a28a2861861860 11 [(16236015,11), (31389629,10), (32472030,10), (507375,10), (1048575,10), (33553439,10), (14071213,9), (15153614,9), (24895223,9), (32538623,9), (33522687,9), (33554400,9), (439725,8), (473550,8), (777975,8), (980925,8), (1014750,8), (30439357,8), (31488990,8), (31359933,8), (32441310,8), (24894487,8), (31388701,8), (32471070,8), (31389600,8), (32472000,8), (32767,8), (1016831,8), (1048544,8), (30653,7), (984030,7), (913248,7), (980896,7), (1014720,7), (29224827,8), (15744495,8), (16220655,8), (16235535,8), (16236000,8), (15855,7), (372075,7), (492015,7), (506895,7), (507360,7), (1047583,7), (13645229,7), (14057901,7), (14070797,7), (14071200,7), (14694862,7), (15139278,7), (15153166,7), (15153600,7), (32537631,7), (33521695,7), (33553408,7), (13741,6), (14798,6), (24311,6), (31710,6), (372064,6), (426413,6), (439309,6), (439712,6)] iw132 = true := by decide +kernel
def root132_5 : List St := (states132.drop 5).take 1
def kids132_5 := root132_5.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10)
abbrev smallSearch132 (s : St) := !noptF 33554431 16065764 17488667 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock0 : ((kids132_5.drop 0).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock2 : ((kids132_5.drop 2).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock4 : ((kids132_5.drop 4).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock6 : ((kids132_5.drop 6).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock8 : ((kids132_5.drop 8).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock10 : ((kids132_5.drop 10).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock12 : ((kids132_5.drop 12).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock14 : ((kids132_5.drop 14).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock16 : ((kids132_5.drop 16).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock18 : ((kids132_5.drop 18).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock20 : ((kids132_5.drop 20).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock22 : ((kids132_5.drop 22).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock24 : ((kids132_5.drop 24).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock26 : ((kids132_5.drop 26).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock28 : ((kids132_5.drop 28).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock30 : ((kids132_5.drop 30).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock32 : ((kids132_5.drop 32).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock34 : ((kids132_5.drop 34).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock36 : ((kids132_5.drop 36).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock38 : ((kids132_5.drop 38).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock40 : ((kids132_5.drop 40).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock42 : ((kids132_5.drop 42).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock44 : ((kids132_5.drop 44).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock46 : ((kids132_5.drop 46).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock48 : ((kids132_5.drop 48).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock50 : ((kids132_5.drop 50).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock52 : ((kids132_5.drop 52).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock54 : ((kids132_5.drop 54).take 2).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma smallBlock56 : (kids132_5.drop 56).all smallSearch132 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children132_5 : kids132_5.all smallSearch132 = true := by
  apply all_first kids132_5 smallSearch132 2 smallBlock0
  apply all_next kids132_5 smallSearch132 2 2 smallBlock2
  apply all_next kids132_5 smallSearch132 4 2 smallBlock4
  apply all_next kids132_5 smallSearch132 6 2 smallBlock6
  apply all_next kids132_5 smallSearch132 8 2 smallBlock8
  apply all_next kids132_5 smallSearch132 10 2 smallBlock10
  apply all_next kids132_5 smallSearch132 12 2 smallBlock12
  apply all_next kids132_5 smallSearch132 14 2 smallBlock14
  apply all_next kids132_5 smallSearch132 16 2 smallBlock16
  apply all_next kids132_5 smallSearch132 18 2 smallBlock18
  apply all_next kids132_5 smallSearch132 20 2 smallBlock20
  apply all_next kids132_5 smallSearch132 22 2 smallBlock22
  apply all_next kids132_5 smallSearch132 24 2 smallBlock24
  apply all_next kids132_5 smallSearch132 26 2 smallBlock26
  apply all_next kids132_5 smallSearch132 28 2 smallBlock28
  apply all_next kids132_5 smallSearch132 30 2 smallBlock30
  apply all_next kids132_5 smallSearch132 32 2 smallBlock32
  apply all_next kids132_5 smallSearch132 34 2 smallBlock34
  apply all_next kids132_5 smallSearch132 36 2 smallBlock36
  apply all_next kids132_5 smallSearch132 38 2 smallBlock38
  apply all_next kids132_5 smallSearch132 40 2 smallBlock40
  apply all_next kids132_5 smallSearch132 42 2 smallBlock42
  apply all_next kids132_5 smallSearch132 44 2 smallBlock44
  apply all_next kids132_5 smallSearch132 46 2 smallBlock46
  apply all_next kids132_5 smallSearch132 48 2 smallBlock48
  apply all_next kids132_5 smallSearch132 50 2 smallBlock50
  apply all_next kids132_5 smallSearch132 52 2 smallBlock52
  apply all_next kids132_5 smallSearch132 54 2 smallBlock54
  exact smallBlock56
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part132_5 : root132_5.all search132 = true := expand_refute 33554431 16065764 17488667 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 8 root132_5 (by decide +kernel) children132_5
set_option maxRecDepth 180000 in
lemma hb0 : rawRefute rb0 7347207 4 := empty_bank
def hw1 : List W := [
  ⟨0x7, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x3f000, 0xc30c30c30, 0xf000, 0xc30c0fc30, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0xfc0fc0, 0x451451451, 0xb80b80, 0x451b91b91, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f03f000, 0x186186186, 0x39039000, 0x1b91b9186, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xfc000003f, 0xa28a28a28, 0x5c0000017, 0x5e8a28a17, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb1 : rawRefute rb0 7576583 7 := inferred_bank [(7347207,5)] hw1 (ball_cons hb0 ball_nil)
set_option maxRecDepth 180000 in
lemma hb2 : rawRefute rb0 19942419 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb3 : rawRefute rb0 20565011 6 := inferred_bank [(19942419,5)] [] (ball_cons hb2 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb4 : rawRefute rb0 22729749 6 := inferred_bank [(22041621,5)] [] (ball_cons (from_global lower60) ball_nil)
set_option maxRecDepth 180000 in
lemma hb5 : rawRefute rb0 23091222 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb6 : rawRefute rb0 23812118 6 := inferred_bank [(23091222,5)] [] (ball_cons hb5 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb7 : rawRefute rb0 24140823 6 := inferred_bank [(19942419,5)] [] (ball_cons hb2 ball_nil)
set_option maxRecDepth 180000 in
lemma hb8 : rawRefute rb0 20545555 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb9 : rawRefute rb0 24870935 6 := inferred_bank [(20545555,5)] [] (ball_cons hb8 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb10 : rawRefute rb0 24894464 6 := inferred_bank [(20564992,5)] [] (ball_cons (from_global lower106) ball_nil)
set_option maxRecDepth 180000 in
lemma hb11 : rawRefute rb0 22708245 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb12 : rawRefute rb0 22729728 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb13 : rawRefute rb0 23812096 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb14 : rawRefute rb0 3247107 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb15 : rawRefute rb0 5411845 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb16 : rawRefute rb0 6494214 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb17 : rawRefute rb0 7569415 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb18 : rawRefute rb0 7576576 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb19 : rawRefute rb0 3247104 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb20 : rawRefute rb0 6488070 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb21 : rawRefute rb0 24117271 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb22 : rawRefute rb0 24140800 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb23 : rawRefute rb0 24870912 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb24 : rawRefute rb0 18382865 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb25 : rawRefute rb0 18892818 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb26 : rawRefute rb0 19922963 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb27 : rawRefute rb0 19942400 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb28 : rawRefute rb0 20545536 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb29 : rawRefute rb0 21647360 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb30 : rawRefute rb0 22020117 2 := empty_bank
set_option maxRecDepth 180000 in
lemma hb31 : rawRefute rb0 22041600 2 := empty_bank
def hw32 : List W := [
  ⟨0x17, 0x3ff, 0x1c0701c0701c07, 0x3f8, 0x1c0701c0701ff8, 0x40041040000041000001040000000040001000040001000000000, 0x0, 0x40041040000041000001040000000040001000040001000000000⟩,
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x1001001001040041000001000000001000040001000040000000, 0x0, 0x1001001001040041000001000000001000040001000040000000⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x41000041040001040040000040000000040001000040001000000, 0x0, 0x41000041040001040040000040000000040001000040001000000⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x40000040000001000000001000041040000000000000040000, 0x0, 0x40000040000001000000001000041040000000000000040000⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x41040000001000000040000000040000001041000000000001000, 0x0, 0x41040000001000000040000000040000001041000000000001000⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x1041041000000001000000001000000000041040000000040, 0x0, 0x1041041000000001000000001000000000041040000000040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb32 : rawRefute rb0 24894487 9 := by
  apply check_bank [(7576583,8), (20565011,7), (22729749,7), (23812118,7), (24140823,7), (24870935,7), (24894464,7), (19942419,5), (20545555,5), (20564992,5), (22041621,5), (22708245,5), (22729728,5), (23091222,5), (23789590,5), (23812096,5), (3247107,5), (5411845,5), (6494214,5), (7347207,5), (7569415,5), (7576576,5), (3247104,4), (5248005,4), (6488070,4), (24117271,4), (24140800,4), (24870912,4), (18382865,3), (18892818,3), (19922963,3), (19942400,3), (20545536,3), (21647360,3), (22020117,3), (22041600,3)] hw32 (by decide +kernel)
  exact (ball_cons hb1 (ball_cons hb3 (ball_cons hb4 (ball_cons hb6 (ball_cons hb7 (ball_cons hb9 (ball_cons hb10 (ball_cons hb2 (ball_cons hb8 (ball_cons (from_global lower106) (ball_cons (from_global lower60) (ball_cons hb11 (ball_cons hb12 (ball_cons hb5 (ball_cons (from_global lower91) (ball_cons hb13 (ball_cons hb14 (ball_cons hb15 (ball_cons hb16 (ball_cons hb0 (ball_cons hb17 (ball_cons hb18 (ball_cons hb19 (ball_cons (from_global lower115) (ball_cons hb20 (ball_cons hb21 (ball_cons hb22 (ball_cons hb23 (ball_cons hb24 (ball_cons hb25 (ball_cons hb26 (ball_cons hb27 (ball_cons hb28 (ball_cons hb29 (ball_cons hb30 (ball_cons hb31 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb33 : rawRefute rb1 101376 3 := empty_bank
def hw34 : List W := [
  ⟨0x360, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x1, 0x0, 0x1⟩,
  ⟨0x6c00, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb34 : rawRefute rb1 913248 7 := inferred_bank [(101376,4)] hw34 (ball_cons hb33 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb35 : rawRefute rb1 777952 6 := inferred_bank [(101376,4)] [] (ball_cons hb33 ball_nil)
set_option maxRecDepth 180000 in
lemma hb36 : rawRefute rb1 1016800 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb37 : rawRefute rb1 101472 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb38 : rawRefute rb1 304416 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb39 : rawRefute rb1 360800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb40 : rawRefute rb1 371712 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb41 : rawRefute rb1 459200 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb42 : rawRefute rb1 885600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb43 : rawRefute rb1 912384 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb44 : rawRefute rb1 951200 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb45 : rawRefute rb1 984000 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb46 : rawRefute rb1 295200 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb47 : rawRefute rb1 393600 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb48 : rawRefute rb1 642048 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb49 : rawRefute rb1 820000 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb50 : rawRefute rb1 918400 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb51 : rawRefute rb1 506880 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb52 : rawRefute rb1 236768 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb53 : rawRefute rb1 1047552 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb54 : rawRefute rb1 236544 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb55 : rawRefute rb1 338240 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb56 : rawRefute rb1 405888 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb57 : rawRefute rb1 777216 3 := empty_bank
def hw58 : List W := [
  ⟨0x3e0, 0xffffff, 0x3030303030303, 0xfcfcfc, 0x3030303fcfcfc, 0x40000041001000001000040000000040001000000000000000000, 0x0, 0x40000041001000001000040000000040001000000000000000000⟩,
  ⟨0x7c00, 0xffff000000, 0x1c1c1c1c1c1c1c, 0xe3e3000000, 0x1c1ce3e31c1c1c, 0x1000000000041040041000000041001040040001000000000000, 0x0, 0x1000000000041040041000000041001040040001000000000000⟩,
  ⟨0x8420, 0xff0000ff, 0x20202020202020, 0xdf0000df, 0x202020df2020df, 0x41000000001000040001000040000040000000040000040000, 0x0, 0x41000000001000040001000040000040000000040000040000⟩,
  ⟨0x10840, 0xff000000ff00, 0x4040404040404, 0xfb000000fb00, 0x4fb040404fb04, 0x1040000000001040041000040001000000001000001000001000, 0x0, 0x1040000000001040041000040001000000001000001000001000⟩,
  ⟨0x21080, 0xff0000, 0x48484848484848, 0xb70000, 0x48484848b74848, 0x1000000000041001041041000041001041040000040000001, 0x0, 0x1000000000041001041041000041001041040000040000001⟩,
  ⟨0x42100, 0xff00ff00000000, 0x1010101010101, 0xfe00fe00000000, 0xfe01fe01010101, 0x40000040040000001000040001000000000000040000000000040, 0x0, 0x40000040040000001000040001000000000000040000000000040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb58 : rawRefute rb1 1048544 9 := by
  apply check_bank [(913248,8), (777952,7), (980896,7), (1014720,7), (507360,7), (372064,6), (439712,6), (473536,6), (1016800,6), (101472,5), (304416,5), (360800,5), (371712,5), (459200,5), (885600,5), (912384,5), (951200,5), (984000,5), (642656,5), (845600,5), (879424,5), (101376,4), (295200,4), (393600,4), (642048,4), (820000,4), (918400,4), (492000,5), (506880,5), (236768,5), (1047552,5), (236544,4), (338240,4), (405888,4), (426400,4), (777216,4)] hw58 (by decide +kernel)
  exact (ball_cons hb34 (ball_cons hb35 (ball_cons (from_global lower73) (ball_cons (from_global lower95) (ball_cons (from_global lower14) (ball_cons (from_global lower13) (ball_cons (from_global lower3) (ball_cons (from_global lower8) (ball_cons hb36 (ball_cons hb37 (ball_cons hb38 (ball_cons hb39 (ball_cons hb40 (ball_cons hb41 (ball_cons hb42 (ball_cons hb43 (ball_cons hb44 (ball_cons hb45 (ball_cons (from_global lower121) (ball_cons (from_global lower76) (ball_cons (from_global lower98) (ball_cons hb33 (ball_cons hb46 (ball_cons hb47 (ball_cons hb48 (ball_cons hb49 (ball_cons hb50 (ball_cons (from_global lower18) (ball_cons hb51 (ball_cons hb52 (ball_cons hb53 (ball_cons hb54 (ball_cons hb55 (ball_cons hb56 (ball_cons (from_global lower30) (ball_cons hb57 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb59 : rawRefute rb2 10560 3 := empty_bank
def hw60 : List W := [
  ⟨0x360, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x1, 0x0, 0x1⟩,
  ⟨0x8420, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x1, 0x0, 0x1⟩,
  ⟨0x10840, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb60 : rawRefute rb2 913248 7 := inferred_bank [(10560,4)] hw60 (ball_cons hb59 ball_nil)
set_option maxRecDepth 180000 in
lemma hb61 : rawRefute rb2 101376 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb62 : rawRefute rb2 777952 6 := inferred_bank [(101376,4)] [] (ball_cons hb61 ball_nil)
set_option maxRecDepth 180000 in
lemma hb63 : rawRefute rb2 32736 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb64 : rawRefute rb2 11616 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb65 : rawRefute rb2 13728 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb66 : rawRefute rb2 101472 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb67 : rawRefute rb2 338240 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb68 : rawRefute rb2 371712 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb69 : rawRefute rb2 28512 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb70 : rawRefute rb2 30624 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb71 : rawRefute rb2 31680 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb72 : rawRefute rb2 912384 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb73 : rawRefute rb2 12672 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb74 : rawRefute rb2 27456 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb75 : rawRefute rb2 29568 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb76 : rawRefute rb2 642048 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb77 : rawRefute rb2 506880 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb78 : rawRefute rb2 236768 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb79 : rawRefute rb2 1047552 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb80 : rawRefute rb2 236544 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb81 : rawRefute rb2 304416 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb82 : rawRefute rb2 405888 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb83 : rawRefute rb2 777216 3 := empty_bank
def hw84 : List W := [
  ⟨0x3e0, 0xffffff, 0x3030303030303, 0xfcfcfc, 0x3030303fcfcfc, 0x40001001001001000040000000040000040000000000000000000, 0x0, 0x40001001001001000040000000040000040000000000000000000⟩,
  ⟨0xf8000, 0xffff0000000000, 0xe0e0e0e0e0e0e0, 0x1f1f0000000000, 0x1f1fe0e0e0e0e0, 0x40000040041001040000001041000001041000000000000, 0x0, 0x40000040041001040000001041000001041000000000000⟩,
  ⟨0x8420, 0xff0000ff, 0x20202020202020, 0xdf0000df, 0x202020df2020df, 0x1000040000000041001041000001000001000000040000040000, 0x0, 0x1000040000000041001041000001000001000000040000040000⟩,
  ⟨0x10840, 0xff000000ff00, 0x4040404040404, 0xfb000000fb00, 0x4fb040404fb04, 0x1040000000000040001000040000040000001000001000001000, 0x0, 0x1040000000000040001000040000040000001000001000001000⟩,
  ⟨0x21080, 0xff0000, 0x48484848484848, 0xb70000, 0x48484848b74848, 0x40000000001001040041041040001041040040000040000001, 0x0, 0x40000000001001040041041040001041040040000040000001⟩,
  ⟨0x42100, 0xff00ff00000000, 0x1010101010101, 0xfe00fe00000000, 0xfe01fe01010101, 0x40001000040001000040000001000000000040000000000000040, 0x0, 0x40001000040001000040000001000000000040000000000000040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb84 : rawRefute rb2 1048544 9 := by
  apply check_bank [(913248,8), (777952,7), (980896,7), (1014720,7), (507360,7), (372064,6), (439712,6), (473536,6), (32736,6), (11616,5), (13728,5), (101472,5), (338240,5), (371712,5), (28512,5), (30624,5), (31680,5), (912384,5), (642656,5), (845600,5), (879424,5), (10560,4), (12672,4), (101376,4), (27456,4), (29568,4), (642048,4), (15840,5), (506880,5), (236768,5), (1047552,5), (14784,4), (236544,4), (304416,4), (405888,4), (777216,4)] hw84 (by decide +kernel)
  exact (ball_cons hb60 (ball_cons hb62 (ball_cons (from_global lower73) (ball_cons (from_global lower95) (ball_cons (from_global lower14) (ball_cons (from_global lower13) (ball_cons (from_global lower3) (ball_cons (from_global lower8) (ball_cons hb63 (ball_cons hb64 (ball_cons hb65 (ball_cons hb66 (ball_cons hb67 (ball_cons hb68 (ball_cons hb69 (ball_cons hb70 (ball_cons hb71 (ball_cons hb72 (ball_cons (from_global lower121) (ball_cons (from_global lower76) (ball_cons (from_global lower98) (ball_cons hb59 (ball_cons hb73 (ball_cons hb61 (ball_cons hb74 (ball_cons hb75 (ball_cons hb76 (ball_cons (from_global lower17) (ball_cons hb77 (ball_cons hb78 (ball_cons hb79 (ball_cons (from_global lower28) (ball_cons hb80 (ball_cons hb81 (ball_cons hb82 (ball_cons hb83 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb85 : rawRefute rb3 10560 3 := empty_bank
def hw86 : List W := [
  ⟨0x6c00, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x1, 0x0, 0x1⟩,
  ⟨0x8420, 0x3f03f, 0x410410410, 0x2f02f, 0x41042f42f, 0x1, 0x0, 0x1⟩,
  ⟨0x10840, 0x3f000fc0, 0x104104104, 0x3b000ec0, 0x13b104ec4, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xfc0fc0000, 0x41041041, 0xf80f80000, 0xf81f81041, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb86 : rawRefute rb3 913248 7 := inferred_bank [(10560,4)] hw86 (ball_cons hb85 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb87 : rawRefute rb3 28539 6 := inferred_bank [(10560,4)] [] (ball_cons hb85 ball_nil)
set_option maxRecDepth 180000 in
lemma hb88 : rawRefute rb3 20083 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb89 : rawRefute rb3 642675 6 := inferred_bank [(20083,5)] [] (ball_cons hb88 ball_nil)
set_option maxRecDepth 180000 in
lemma hb90 : rawRefute rb3 295200 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb91 : rawRefute rb3 885627 6 := inferred_bank [(295200,4)] [] (ball_cons hb90 ball_nil)
set_option maxRecDepth 180000 in
lemma hb92 : rawRefute rb3 304425 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb93 : rawRefute rb3 338250 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb94 : rawRefute rb3 11627 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb95 : rawRefute rb3 360811 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb96 : rawRefute rb3 845625 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb97 : rawRefute rb3 879450 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb98 : rawRefute rb3 10570 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb99 : rawRefute rb3 11616 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb100 : rawRefute rb3 295209 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb101 : rawRefute rb3 304416 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb102 : rawRefute rb3 338240 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb103 : rawRefute rb3 360800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb104 : rawRefute rb3 28512 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb105 : rawRefute rb3 885600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb106 : rawRefute rb3 27482 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb107 : rawRefute rb3 623219 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb108 : rawRefute rb3 820025 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb109 : rawRefute rb3 27456 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb110 : rawRefute rb3 820000 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb111 : rawRefute rb3 101475 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb112 : rawRefute rb3 101472 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb113 : rawRefute rb3 26425 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb114 : rawRefute rb3 852826 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb115 : rawRefute rb3 627 2 := empty_bank
def hw116 : List W := [
  ⟨0x1b, 0x0, 0x3c0f03c0f03c0f, 0x0, 0x3c0f03c0f03c0f, 0x1001041041040040000041041040040000040000000000001, 0x0, 0x1001041041040040000041041040040000040000000000001⟩,
  ⟨0x6c00, 0xfffff00000, 0x300c0300c0300c0, 0xcff3f00000, 0x300c0cff3f300c0, 0x41000001001000001001000040040001000000001000000040000, 0x0, 0x41000001001000001001000040040001000000001000000040000⟩,
  ⟨0xd8000, 0xfffff0000000000, 0xc0300c0300c0300, 0x3fcff0000000000, 0x3fcffc0300c0300, 0x40040000040040000000041001000000041000000040000000040, 0x0, 0x40040000040040000000041001000000041000000040000000040⟩,
  ⟨0x8421, 0x3ff003ff, 0x405014050140501, 0x2fe002fe, 0x40501406fe406fe, 0x1000000040041000000040000001000001040000001000000000, 0x0, 0x1000000040041000000040000001000001040000001000000000⟩,
  ⟨0x10842, 0x3ff00000ffc00, 0x108421084210842, 0x3bd00000ef400, 0x10bbd10842ef442, 0x40001001000041000000000000041000001000000040000000, 0x0, 0x40001001000041000000000000041000001000000040000000⟩,
  ⟨0x42108, 0xffc00ffc0000000, 0x50140501405014, 0xfac00fac0000000, 0xfac14fac1405014, 0x40001040000000000041001000000000000000000000000001000, 0x0, 0x40001040000000000041001000000000000000000000000001000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb116 : rawRefute rb3 913275 9 := by
  apply check_bank [(913248,8), (28539,7), (642675,7), (885627,7), (372075,7), (304425,6), (338250,6), (11627,6), (360811,6), (372064,6), (845625,6), (879450,6), (10570,5), (11616,5), (295209,5), (304416,5), (338240,5), (360800,5), (28512,5), (885600,5), (20083,5), (27482,5), (623219,5), (642656,5), (820025,5), (845600,5), (879424,5), (10560,4), (295200,4), (27456,4), (820000,4), (101475,5), (101472,4), (26425,4), (852826,4), (627,3)] hw116 (by decide +kernel)
  exact (ball_cons hb86 (ball_cons hb87 (ball_cons hb89 (ball_cons hb91 (ball_cons (from_global lower15) (ball_cons hb92 (ball_cons hb93 (ball_cons hb94 (ball_cons hb95 (ball_cons (from_global lower13) (ball_cons hb96 (ball_cons hb97 (ball_cons hb98 (ball_cons hb99 (ball_cons hb100 (ball_cons hb101 (ball_cons hb102 (ball_cons hb103 (ball_cons hb104 (ball_cons hb105 (ball_cons hb88 (ball_cons hb106 (ball_cons hb107 (ball_cons (from_global lower121) (ball_cons hb108 (ball_cons (from_global lower76) (ball_cons (from_global lower98) (ball_cons hb85 (ball_cons hb90 (ball_cons hb109 (ball_cons hb110 (ball_cons hb111 (ball_cons hb112 (ball_cons hb113 (ball_cons hb114 (ball_cons hb115 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb117 : rawRefute rb4 5125 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb118 : rawRefute rb4 12300 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb119 : rawRefute rb4 439309 6 := inferred_bank [(5125,4), (12300,4)] [] (ball_cons hb117 (ball_cons hb118 ball_nil))
set_option maxRecDepth 180000 in
lemma hb120 : rawRefute rb4 196614 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb121 : rawRefute rb4 473102 6 := inferred_bank [(12300,4), (196614,4)] [] (ball_cons hb118 (ball_cons hb120 ball_nil))
def hw122 : List W := [
  ⟨0x3c00, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x8401, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x40, 0x0, 0x40⟩,
  ⟨0x10802, 0xfe00000, 0xa142850a, 0xea00000, 0xaea2850a, 0x1, 0x0, 0x1⟩,
  ⟨0x21004, 0x7f, 0x50a142850, 0x2f, 0x50a14282f, 0x0, 0x0, 0x0⟩,
  ⟨0x42008, 0x7f01fc000, 0x40810204, 0x7b01ec000, 0x7b09ec204, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb122 : rawRefute rb4 506895 8 := inferred_bank [(439309,7), (473102,7)] hw122 (ball_cons hb119 (ball_cons hb121 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb123 : rawRefute rb4 16235535 9 := inferred_bank [(506895,9)] [] (ball_cons hb122 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb124 : rawRefute rb4 1047583 8 := inferred_bank [(506895,9)] [] (ball_cons hb122 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb125 : rawRefute rb4 777239 6 := inferred_bank [(5125,4)] [] (ball_cons hb117 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb126 : rawRefute rb4 24140823 6 := inferred_bank [(5125,4)] [] (ball_cons hb117 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb127 : rawRefute rb4 24870935 6 := inferred_bank [(196614,4)] [] (ball_cons hb120 ball_nil)
def hw128 : List W := [
  ⟨0x5c00, 0xffc00, 0xe0380e0380e038, 0xf1c00, 0xe0380e038f1c38, 0x1000, 0x0, 0x1000⟩,
  ⟨0xb8000, 0x3ff00000, 0x701c0701c0701c0, 0x23f00000, 0x701c07023f701c0, 0x40, 0x0, 0x40⟩,
  ⟨0x1700000, 0xfffffffc0000000, 0x802008020080200, 0x7fdff7fc0000000, 0x7fdff7fe0080200, 0x1, 0x0, 0x1⟩,
  ⟨0x108401, 0xffc00ffc00, 0x104411044110441, 0xef800ef800, 0x10441ef841ef841, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3ff003ff00000, 0x280a0280a0280a, 0x3f5003f500000, 0x2bf502bf50280a, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0xffc0000000003ff, 0x240902409024090, 0xdbc00000000036f, 0xdbc90240902436f, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb128 : rawRefute rb4 24894487 8 := inferred_bank [(777239,7), (24140823,7), (24870935,7)] hw128 (ball_cons hb125 (ball_cons hb126 (ball_cons hb127 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb129 : rawRefute rb4 14070797 7 := inferred_bank [(439309,7)] [] (ball_cons hb119 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb130 : rawRefute rb4 979997 6 := inferred_bank [(439309,7)] [] (ball_cons hb119 ball_nil)
set_option maxRecDepth 180000 in
lemma hb131 : rawRefute rb4 393228 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb132 : rawRefute rb4 31359005 6 := inferred_bank [(393228,4)] [] (ball_cons hb131 ball_nil)
def hw133 : List W := [
  ⟨0x7400, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40000, 0x0, 0x40000⟩,
  ⟨0xe8000, 0xff8000000, 0x381c0e070381c0e0, 0x8f8000000, 0x381c0e08fb81c0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1001, 0x0, 0x1001⟩,
  ⟨0x108401, 0x1ff00003fe00, 0x844221108844221, 0x1de00003bc00, 0x8443de10887bc21, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x3fe000000001ff, 0x1209048241209048, 0x36e000000001b7, 0x1236e482412091b7, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x7fc0000ffffc0000, 0x80402010080402, 0x7f40000feff40000, 0x7f40402feff40402, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb133 : rawRefute rb4 31388701 8 := by
  apply check_bank [(439309,7), (14070797,8), (979997,7), (31359005,7)] hw133 (by decide +kernel)
  exact (ball_cons hb119 (ball_cons hb129 (ball_cons hb130 (ball_cons hb132 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb134 : rawRefute rb4 15153166 7 := inferred_bank [(473102,7)] [] (ball_cons hb121 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb135 : rawRefute rb4 1013790 6 := inferred_bank [(473102,7)] [] (ball_cons hb121 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb136 : rawRefute rb4 31488030 6 := inferred_bank [(12300,4)] [] (ball_cons hb118 ball_nil)
def hw137 : List W := [
  ⟨0x7800, 0x3fe00, 0xe070381c0e07038, 0x38e00, 0xe070381c0e38e38, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0xffffc0000, 0x30180c06030180c0, 0x9fcfc0000, 0x30180c09fcfd80c0, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1e00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1001, 0x0, 0x1001⟩,
  ⟨0x210802, 0x1ff007fc0000, 0x241209048241209, 0x1f6007d80000, 0x2413f604fd81209, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x3fe000000001ff, 0x140a05028140a050, 0x35e000000001af, 0x1435e5028140a1af, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x7fc0000ff803fe00, 0x80402010080402, 0x7f40000fe803fa00, 0x7f40402fe80bfa02, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb137 : rawRefute rb4 32471070 8 := by
  apply check_bank [(473102,7), (15153166,8), (1013790,7), (31488030,7)] hw137 (by decide +kernel)
  exact (ball_cons hb121 (ball_cons hb134 (ball_cons hb135 (ball_cons hb136 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb138 : rawRefute rb4 32537631 7 := inferred_bank [(24140823,7)] [] (ball_cons hb126 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb139 : rawRefute rb4 33521695 7 := inferred_bank [(24870935,7)] [] (ball_cons hb127 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb140 : rawRefute rb4 24894464 6 := inferred_bank [(20564992,5)] [] (ball_cons (from_global lower106) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb141 : rawRefute rb4 33553408 7 := inferred_bank [(24894464,7)] [] (ball_cons hb140 ball_nil)
set_option maxRecDepth 180000 in
lemma hb142 : rawRefute rb4 236551 5 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb143 : rawRefute rb4 7576583 6 := inferred_bank [(236551,6)] [] (ball_cons hb142 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb144 : rawRefute rb4 29223963 6 := inferred_bank [(371723,5)] [] (ball_cons (from_global lower23) ball_nil)
set_option maxRecDepth 180000 in
lemma hb145 : rawRefute rb4 5411845 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb146 : rawRefute rb4 6494214 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb147 : rawRefute rb4 12988428 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb148 : rawRefute rb4 22729749 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb149 : rawRefute rb4 23812118 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb150 : rawRefute rb4 30306332 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb151 : rawRefute rb4 168965 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb152 : rawRefute rb4 202758 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb153 : rawRefute rb4 405516 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb154 : rawRefute rb4 5248005 4 := empty_bank
def hw155 : List W := [
  ⟨0x7c00, 0x1fffff800, 0x700e01c0380700e01c038070, 0x1e3fc7800, 0x700e01c0380700e1e3fc7870, 0x40000000000000000000041000000000040000000000000, 0x0, 0x40000000000000000000041000000000040000000000000⟩,
  ⟨0xf8000, 0x7ffffe00000000, 0x380700e01c0380700e01c0380, 0x47f8fe00000000, 0x380700e01c047f8fee01c0380, 0x40000001000000000000000001000040000000001000000000000, 0x0, 0x40000001000000000000000001000040000000001000000000000⟩,
  ⟨0x1f00000, 0x7ffffffffff80000000000000, 0x4008010020040080100200400, 0x3ff7feffdff80000000000000, 0x3ff7feffdffc0080100200400, 0x1041000000001000000000000000001041041000000000001001, 0x0, 0x1041000000001000000000000000001041041000000000001001⟩,
  ⟨0x108401, 0x3ff800000003ff800, 0x811022044088110220440881, 0x3bf000000003bf000, 0x81102207bf081102207bf081, 0x1040040041000041000000001000001000040000040040000000, 0x0, 0x1040040041000041000000001000001000040000040040000000⟩,
  ⟨0x210802, 0x1ffc00000ffe00000000, 0x120240480901202404809012, 0x1fb400000fda00000000, 0x12025fb409012fda04809012, 0x41001001040040040040000000040000040001000001001000000, 0x0, 0x41001001040040040040000000040000040001000001001000000⟩,
  ⟨0x421004, 0xffe00000000000000007ff, 0x1202404809012024048090120, 0xdbe00000000000000006df, 0x120dbe48090120240480906df, 0x1000000000000000000000000000000000, 0x0, 0x1000000000000000000000000000000000⟩,
  ⟨0x842008, 0x7ff000000007ff001ffc00000, 0x40080100200400801002004, 0x7fb000000007fb001fec00000, 0x7fb008010027fb009fec02004, 0x40041000001041001040041000001040001000000000000040000, 0x0, 0x40041000001041001040041000001040001000000000000040000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb155 : rawRefute rb4 33553439 10 := by
  apply check_bank [(506895,9), (16235535,10), (1047583,9), (24894487,9), (31388701,9), (32471070,9), (14070797,8), (15153166,8), (32537631,8), (33521695,8), (439309,7), (473102,7), (777239,7), (979997,7), (1013790,7), (24140823,7), (24870935,7), (31359005,7), (31488030,7), (33553408,8), (7576583,7), (24894464,7), (29223963,7), (5411845,6), (6494214,6), (12988428,6), (236551,6), (22729749,6), (23812118,6), (30306332,6), (30438429,6), (32440350,6), (168965,5), (202758,5), (405516,5), (5248005,5)] hw155 (by decide +kernel)
  exact (ball_cons hb122 (ball_cons hb123 (ball_cons hb124 (ball_cons hb128 (ball_cons hb133 (ball_cons hb137 (ball_cons hb129 (ball_cons hb134 (ball_cons hb138 (ball_cons hb139 (ball_cons hb119 (ball_cons hb121 (ball_cons hb125 (ball_cons hb130 (ball_cons hb135 (ball_cons hb126 (ball_cons hb127 (ball_cons hb132 (ball_cons hb136 (ball_cons hb141 (ball_cons hb143 (ball_cons hb140 (ball_cons hb144 (ball_cons hb145 (ball_cons hb146 (ball_cons hb147 (ball_cons hb142 (ball_cons hb148 (ball_cons hb149 (ball_cons hb150 (ball_cons (from_global lower59) (ball_cons (from_global lower90) (ball_cons hb151 (ball_cons hb152 (ball_cons hb153 (ball_cons hb154 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp0 : excludesLive 33554431 16065764 11 rb0 :=
  excludesLive_of_raw (U := 24894487) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb32
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp1 : excludesLive 33554431 16065764 11 rb1 :=
  excludesLive_of_raw (U := 1048544) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb58
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp2 : excludesLive 33554431 16065764 11 rb2 :=
  excludesLive_of_raw (U := 1048544) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb84
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp3 : excludesLive 33554431 16065764 11 rb3 :=
  excludesLive_of_raw (U := 913275) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb116
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp4 : excludesLive 33554431 16065764 11 rb4 :=
  excludesLive_of_raw (U := 33553439) (B := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb155
def markedBanks : List (List ℕ) := [rb0, rb1, rb2, rb3, rb4]
def marked (xs : List ℕ) : Bool := markedBanks.contains xs
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma pin_sound : ∀ xs, marked xs = true → excludesLive 33554431 16065764 11 xs := by
  intro xs hit
  have belongs := List.contains_iff_mem.mp hit
  change xs ∈ markedBanks at belongs
  simp only [markedBanks, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with eqn | eqn | eqn | eqn | eqn
  · subst xs; exact hp0
  · subst xs; exact hp1
  · subst xs; exact hp2
  · subst xs; exact hp3
  · subst xs; exact hp4
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma left_list : (states132.filter (fun s => !(marked (s.ws.map W.tt)))) = root132_5 := by rfl
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma left_search : (states132.filter (fun s => !(marked (s.ws.map W.tt)))).all search132 = true := by
  rw [left_list]
  simp only [List.all_append, part132_5, Bool.and_true]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower132 : SubRefute 33554431 11 := prove_mixed (pin := marked) metadata132 (ball_cons lower56 (ball_cons lower82 (ball_cons lower101 (ball_cons lower36 (ball_cons lower102 (ball_cons lower117 (ball_cons lower41 (ball_cons lower46 (ball_cons lower123 (ball_cons lower124 (ball_cons lower125 (ball_cons lower126 (ball_cons lower4 (ball_cons lower9 (ball_cons lower122 (ball_cons lower57 (ball_cons lower83 (ball_cons lower63 (ball_cons lower88 (ball_cons lower70 (ball_cons lower92 (ball_cons lower107 (ball_cons lower72 (ball_cons lower94 (ball_cons lower74 (ball_cons lower96 (ball_cons lower127 (ball_cons lower128 (ball_cons lower130 (ball_cons lower58 (ball_cons lower89 (ball_cons lower129 (ball_cons lower73 (ball_cons lower95 (ball_cons lower131 (ball_cons lower47 (ball_cons lower48 (ball_cons lower49 (ball_cons lower50 (ball_cons lower10 (ball_cons lower15 (ball_cons lower11 (ball_cons lower12 (ball_cons lower14 (ball_cons lower108 (ball_cons lower37 (ball_cons lower38 (ball_cons lower39 (ball_cons lower40 (ball_cons lower42 (ball_cons lower43 (ball_cons lower44 (ball_cons lower45 (ball_cons lower109 (ball_cons lower110 (ball_cons lower111 (ball_cons lower0 (ball_cons lower5 (ball_cons lower118 (ball_cons lower84 (ball_cons lower13 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) pin_sound left_search
lemma main_refute : SubRefute CELL_FULL 11 := lower132
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (16065764 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

def witness : Circuit := ⟨[⟨.not, [7]⟩,
  ⟨.or, [0, 2]⟩,
  ⟨.and, [11, 10]⟩,
  ⟨.or, [12, 8]⟩,
  ⟨.or, [13, 4]⟩,
  ⟨.or, [1, 6]⟩,
  ⟨.or, [15, 0]⟩,
  ⟨.or, [16, 14]⟩,
  ⟨.and, [13, 16]⟩,
  ⟨.or, [18, 9]⟩,
  ⟨.not, [19]⟩,
  ⟨.and, [20, 17]⟩], 21⟩
lemma legal : FanInTwo witness := by simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_123884__k12

open PEqualNP.Outside.V_meta_123884__k12 in
theorem PEqualNP.Outside.V_meta_123884__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065764 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065764 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, legal, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra h
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
