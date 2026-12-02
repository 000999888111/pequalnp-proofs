import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123967__k12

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
def TARGET_FULL : ℕ := 22658497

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
lemma hGOAL_eq : enc (allCells.map (fun p => (22658497 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
theorem nextChunk {β : Type} {l : List β} {f : β → Bool} {s : ℕ} (n : ℕ)
    (h : ((l.drop s).take n).all f = true) (tail : (l.drop (s+n)).all f = true) :
    (l.drop s).all f = true := all_next l f s n h tail

def iw0 : List W := [
  ⟨0x7, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0xe0, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0xf00f, 0x44444, 0xb00b, 0x4b44b, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0xf00f0, 0x11111, 0xe00e0, 0xe11e1, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0xf00, 0xaaaaa, 0x500, 0xaa5aa, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 229607 98497 131110 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : checkNode 229607 98497 131110 0xfffff 0x0 0x0 5 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : SubRefute 229607 5 := prove_submat metadata0 ball_nil closed0
def iw1 : List W := [
  ⟨0x15, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x2a0, 0x3e0, 0x6318c, 0x260, 0x6326c, 0x0, 0x0, 0x0⟩,
  ⟨0xa8000, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x20084, 0x3e0, 0x8c631, 0x1c0, 0x8c5d1, 0x0, 0x0, 0x0⟩,
  ⟨0x80210, 0xf8000, 0x5294a, 0xa8000, 0xaa94a, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 688821 557185 131636 0xfffff 0x0 5 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : checkNode 688821 557185 131636 0xfffff 0x0 0x0 5 [] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : SubRefute 688821 5 := prove_submat metadata1 ball_nil closed1
def iw2 : List W := [
  ⟨0x17, 0x3f, 0x1c71c71c7, 0x38, 0x1c71c71f8, 0x0, 0x0, 0x0⟩,
  ⟨0x2e0, 0x3ffc0, 0x618618618, 0x279c0, 0x6186279d8, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0xffffc0000, 0x820820820, 0x7df7c0000, 0x7df7e0820, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0xfc003f, 0x208208208, 0xdc0037, 0x208dc8237, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0x3f000fc0, 0x41041041, 0x3e000f80, 0x7e041f81, 0x40, 0x0, 0x40⟩,
  ⟨0x20084, 0x3f000, 0x8a28a28a2, 0x1d000, 0x8a289d8a2, 0x0, 0x0, 0x0⟩,
  ⟨0x80210, 0xfc0000000, 0x514514514, 0xac0000000, 0xad4514514, 0x1, 0x0, 0x1⟩]
abbrev search2 (s : St) : Bool := !noptF 754423 622785 131638 0xfffffffff 0x820 6 s.ls s.pz s.ws
abbrev states2 : List St := (iw2.sublists.filter (okRoot 0xfffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata2 : checkNode 754423 622785 131638 0xfffffffff 0x820 0x820 6 [(229607,6), (688821,6)] iw2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed2 : states2.all search2 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : SubRefute 754423 6 := prove_submat metadata2 (ball_cons lower0 (ball_cons lower1 ball_nil)) closed2
def rename5 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower5 : SubRefute 24118007 6 :=
  renamed_lower (p := rename5) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
def rename3 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower3 : SubRefute 7340263 5 :=
  renamed_lower (p := rename3) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def iw6 : List W := [
  ⟨0x7, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xe0, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x0, 0x0, 0x0⟩,
  ⟨0x38000, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0x40, 0x0, 0x40⟩,
  ⟨0x700000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x1, 0x0, 0x1⟩,
  ⟨0x108021, 0x3e0f801f, 0x108421084, 0x360d801b, 0x1364d909b, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0x1f003e0, 0x46318c631, 0xe001c0, 0x462e8c5d1, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x7c0007c00, 0x294a5294a, 0x540005400, 0x554a5554a, 0x0, 0x0, 0x0⟩]
abbrev search6 (s : St) : Bool := !noptF 7569639 5341377 2228262 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states6 : List St := (iw6.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata6 : checkNode 7569639 5341377 2228262 0x7ffffffff 0x820 0x820 6 [(229607,6), (7340263,6)] iw6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed6 : states6.all search6 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : SubRefute 7569639 6 := prove_submat metadata6 (ball_cons lower0 (ball_cons lower3 ball_nil)) closed6
def rename4 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower4 : SubRefute 19923571 5 :=
  renamed_lower (p := rename4) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def iw7 : List W := [
  ⟨0x13, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x260, 0x3e0, 0x318c6318c, 0x260, 0x318c6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x98000, 0x1fffc00, 0x0, 0x1fffc00, 0x1fffc00, 0x1, 0x0, 0x1⟩,
  ⟨0x1300000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x0, 0x0, 0x0⟩,
  ⟨0x108021, 0x3e007c1f, 0x108421084, 0x36006c1b, 0x136426c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0xf83e0, 0x46318c631, 0x701c0, 0x4631745d1, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x7c1f00000, 0x294a5294a, 0x541500000, 0x55555294a, 0x0, 0x0, 0x0⟩]
abbrev search7 (s : St) : Bool := !noptF 20546163 18448449 2097714 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states7 : List St := (iw7.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata7 : checkNode 20546163 18448449 2097714 0x7ffffffff 0x20 0x20 6 [(19923571,6)] iw7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed7 : states7.all search7 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : SubRefute 20546163 6 := prove_submat metadata7 (ball_cons lower4 ball_nil) closed7
def rename8 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower8 : SubRefute 22708917 6 :=
  renamed_lower (p := rename8) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower7
def iw9 : List W := [
  ⟨0x2c0, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0xb0000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0x1600000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search9 (s : St) : Bool := !noptF 23790272 21561536 2228736 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states9 : List St := (iw9.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata9 : checkNode 23790272 21561536 2228736 0x3ffff 0x0 0x0 5 [] iw9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed9 : states9.all search9 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower9 : SubRefute 23790272 5 := prove_submat metadata9 ball_nil closed9
def iw10 : List W := [
  ⟨0x16, 0x0, 0x1c71c71c7, 0x0, 0x1c71c71c7, 0x1, 0x0, 0x1⟩,
  ⟨0x2c0, 0xfff, 0x208208208, 0xdf7, 0x208208df7, 0x0, 0x0, 0x0⟩,
  ⟨0xb0000, 0xfff000, 0x410410410, 0xbef000, 0x410bef410, 0x0, 0x0, 0x0⟩,
  ⟨0x1600000, 0xfff000000, 0x820820820, 0x7df000000, 0x7df820820, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0x3f03f, 0x861861861, 0x1e01e, 0x86185e85e, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3f000fc0, 0x492492492, 0x2d000b40, 0x4ad492b52, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0xfc0fc0000, 0x30c30c30c, 0xcc0cc0000, 0xcccccc30c, 0x0, 0x0, 0x0⟩]
abbrev search10 (s : St) : Bool := !noptF 23790294 21561536 2228758 0xfffffffff 0x20 6 s.ls s.pz s.ws
abbrev states10 : List St := (iw10.sublists.filter (okRoot 0xfffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata10 : checkNode 23790294 21561536 2228758 0xfffffffff 0x20 0x20 6 [(23790272,6)] iw10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed10 : states10.all search10 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : SubRefute 23790294 6 := prove_submat metadata10 (ball_cons lower9 ball_nil) closed10
def iw11 : List W := [
  ⟨0x17, 0x7f, 0x70e1c3870e1c387, 0x78, 0x70e1c3870e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x2e0, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0xb8000, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0x40, 0x0, 0x40⟩,
  ⟨0x1700000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x41000000001, 0x0, 0x41000000001⟩,
  ⟨0x108021, 0x1fc000fe0007f, 0x810204081020408, 0x1dc000ee00077, 0x811dc408ee20477, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x210042, 0x7f0003f80, 0x4183060c183060c1, 0x3e0001f00, 0x4183060be8305f41, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x420084, 0xfe0000001fc000, 0x2244891224489122, 0xba000000174000, 0x22ba891224575122, 0x40000, 0x0, 0x40000⟩,
  ⟨0x1080210, 0x7f0003f800000000, 0x142850a142850a14, 0x6b00035800000000, 0x6b28535942850a14, 0x1000001000, 0x0, 0x1000001000⟩]
abbrev search11 (s : St) : Bool := !noptF 24871671 22642881 2228790 0x7fffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states11 : List St := (iw11.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8)).map (fun l => ⟨0, Nat.sub 0x8a2861861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata11 : checkNode 24871671 22642881 2228790 0x7fffffffffffffff 0x820820820820 0x8a2861861861 8 [(754423,7), (24118007,7), (7569639,7), (20546163,7), (22708917,7), (23790294,7), (229607,6), (688821,6)] iw11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_0 : ((states11.drop 0).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_3 : ((states11.drop 3).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_6 : ((states11.drop 6).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_9 : ((states11.drop 9).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_12 : ((states11.drop 12).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_15 : ((states11.drop 15).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_18 : ((states11.drop 18).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_21 : ((states11.drop 21).take 3).all search11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part11_24 : (states11.drop 24).all search11 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed11 : states11.all search11 = true := by
  apply all_first states11 search11 3 part11_0
  apply all_next states11 search11 3 3 part11_3
  apply all_next states11 search11 6 3 part11_6
  apply all_next states11 search11 9 3 part11_9
  apply all_next states11 search11 12 3 part11_12
  apply all_next states11 search11 15 3 part11_15
  apply all_next states11 search11 18 3 part11_18
  apply all_next states11 search11 21 3 part11_21
  exact part11_24
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower11 : SubRefute 24871671 8 := prove_submat metadata11 (ball_cons lower2 (ball_cons lower5 (ball_cons lower6 (ball_cons lower7 (ball_cons lower8 (ball_cons lower10 (ball_cons lower0 (ball_cons lower1 ball_nil)))))))) closed11
def rename14 : List (ℕ × ℕ) := [(2,3), (7,8), (12,13), (17,18), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower14 : SubRefute 885627 6 :=
  renamed_lower (p := rename14) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
def rename15 : List (ℕ × ℕ) := [(2,3), (7,8), (12,13), (15,20), (16,21), (17,23), (18,22), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower15 : SubRefute 26215225 5 :=
  renamed_lower (p := rename15) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def iw16 : List W := [
  ⟨0x1b, 0x7f, 0x70e1c387, 0x78, 0x70e1c3f8, 0x0, 0x0, 0x0⟩,
  ⟨0x360, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0x0, 0x0, 0x0⟩,
  ⟨0x100021, 0xfe0007f, 0x81020408, 0xee00077, 0x8ee20477, 0x0, 0x0, 0x0⟩,
  ⟨0x200042, 0x3f80, 0x2142850a1, 0x2f00, 0x214286f21, 0x40, 0x0, 0x40⟩,
  ⟨0x800108, 0x1fc000, 0x42850a142, 0xf4000, 0x4284f6142, 0x1, 0x0, 0x1⟩,
  ⟨0x1000210, 0x7f0000000, 0x142850a14, 0x6b0000000, 0x6b2850a14, 0x0, 0x0, 0x0⟩]
abbrev search16 (s : St) : Bool := !noptF 28312443 17826113 10486330 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states16 : List St := (iw16.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata16 : checkNode 28312443 17826113 10486330 0x7ffffffff 0x820 0x820 6 [(19923571,6), (26215225,6)] iw16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed16 : states16.all search16 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower16 : SubRefute 28312443 6 := prove_submat metadata16 (ball_cons lower4 (ball_cons lower15 ball_nil)) closed16
def rename17 : List (ℕ × ℕ) := [(0,20), (0,10), (1,21), (1,11), (2,23), (2,12), (2,3), (2,22), (2,13), (4,24), (4,14), (7,8), (17,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower17 : SubRefute 11895136 5 :=
  renamed_lower (p := rename17) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def rename18 : List (ℕ × ℕ) := [(0,24), (0,12), (0,3), (0,20), (0,14), (0,2), (0,23), (0,10), (0,4), (0,22), (0,13), (1,21), (1,11), (5,9), (5,7), (5,8), (15,19), (15,17), (15,18)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower18 : SubRefute 28115776 5 :=
  renamed_lower (p := rename18) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def iw19 : List W := [
  ⟨0x360, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x3e007c00, 0x42108421, 0x3c007800, 0x7c10f821, 0x40, 0x0, 0x40⟩,
  ⟨0x210040, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0x3e0, 0x5294a5294, 0x160, 0x5294a5174, 0x0, 0x0, 0x0⟩,
  ⟨0x1080200, 0x7c1f00000, 0x84210842, 0x741d00000, 0x745d10842, 0x1, 0x0, 0x1⟩]
abbrev search19 (s : St) : Bool := !noptF 29197152 18448704 10748448 0x7ffffffff 0x820 6 s.ls s.pz s.ws
abbrev states19 : List St := (iw19.sublists.filter (okRoot 0x7ffffffff 0x820 0x820 6)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata19 : checkNode 29197152 18448704 10748448 0x7ffffffff 0x820 0x820 6 [(11895136,6), (28115776,6)] iw19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed19 : states19.all search19 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower19 : SubRefute 29197152 6 := prove_submat metadata19 (ball_cons lower17 (ball_cons lower18 ball_nil)) closed19
def iw20 : List W := [
  ⟨0x1a, 0x0, 0x70e1c387, 0x0, 0x70e1c387, 0x1, 0x0, 0x1⟩,
  ⟨0x340, 0x3fff, 0x81020408, 0x3bf7, 0x81023bf7, 0x0, 0x0, 0x0⟩,
  ⟨0xd0000, 0xfffc000, 0x102040810, 0xdfbc000, 0x10dfbc810, 0x0, 0x0, 0x0⟩,
  ⟨0x1a00000, 0x7f0000000, 0x60c183060, 0x1f0000000, 0x1fc183060, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0x1fc07f, 0x2142850a1, 0x17805e, 0x2143790de, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0x3f80, 0x52a54a952, 0x1680, 0x52a5496d2, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0x7ffe00000, 0xc183060c, 0x73e600000, 0x73e63060c, 0x0, 0x0, 0x0⟩]
abbrev search20 (s : St) : Bool := !noptF 28115802 17367360 10748442 0x7ffffffff 0x20 6 s.ls s.pz s.ws
abbrev states20 : List St := (iw20.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 6)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata20 : checkNode 28115802 17367360 10748442 0x7ffffffff 0x20 0x20 6 [(28115776,6)] iw20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed20 : states20.all search20 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower20 : SubRefute 28115802 6 := prove_submat metadata20 (ball_cons lower18 ball_nil) closed20
def rename12 : List (ℕ × ℕ) := [(2,3), (7,8), (12,13), (17,18), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower12 : SubRefute 360811 5 :=
  renamed_lower (p := rename12) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def rename13 : List (ℕ × ℕ) := [(2,3), (7,8), (12,13), (17,18), (22,23)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower13 : SubRefute 820025 5 :=
  renamed_lower (p := rename13) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
def iw21 : List W := [
  ⟨0x1b, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x1000, 0x0, 0x1000⟩,
  ⟨0x360, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 0x40000000040, 0x0, 0x40000000040⟩,
  ⟨0x1b00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x1040000001, 0x0, 0x1040000001⟩,
  ⟨0x108021, 0xff0000ff0000ff, 0x808080808080808, 0xf70000f70000f7, 0x8f70808f70808f7, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x210042, 0xff0000ff00, 0x4141414141414141, 0xbe0000be00, 0x414141be4141be41, 0x1000000000, 0x0, 0x1000000000⟩,
  ⟨0x840108, 0xff0000, 0xa2a2a2a2a2a2a2a2, 0x5d0000, 0xa2a2a2a2a25da2a2, 0x40000040000, 0x0, 0x40000040000⟩,
  ⟨0x1080210, 0xff00ff0000000000, 0x1414141414141414, 0xeb00eb0000000000, 0xeb14eb1414141414, 0x40000000, 0x0, 0x40000000⟩]
abbrev search21 (s : St) : Bool := !noptF 29197179 18448705 10748474 0xffffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states21 : List St := (iw21.sublists.filter (okRoot 0xffffffffffffffff 0x820820820820 0x8a28a1861861 8)).map (fun l => ⟨0, Nat.sub 0x8a28a1861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata21 : checkNode 29197179 18448705 10748474 0xffffffffffffffff 0x820820820820 0x8a28a1861861 8 [(885627,7), (28312443,7), (29197152,7), (20546163,7), (28115802,7), (360811,6), (820025,6), (19923571,6)] iw21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_0 : ((states21.drop 0).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_3 : ((states21.drop 3).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_6 : ((states21.drop 6).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_9 : ((states21.drop 9).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_12 : ((states21.drop 12).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_15 : ((states21.drop 15).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_18 : ((states21.drop 18).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_21 : ((states21.drop 21).take 3).all search21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part21_24 : (states21.drop 24).all search21 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed21 : states21.all search21 = true := by
  apply all_first states21 search21 3 part21_0
  apply all_next states21 search21 3 3 part21_3
  apply all_next states21 search21 6 3 part21_6
  apply all_next states21 search21 9 3 part21_9
  apply all_next states21 search21 12 3 part21_12
  apply all_next states21 search21 15 3 part21_15
  apply all_next states21 search21 18 3 part21_18
  apply all_next states21 search21 21 3 part21_21
  exact part21_24
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower21 : SubRefute 29197179 8 := prove_submat metadata21 (ball_cons lower14 (ball_cons lower16 (ball_cons lower19 (ball_cons lower7 (ball_cons lower20 (ball_cons lower12 (ball_cons lower13 (ball_cons lower4 ball_nil)))))))) closed21
def rename29 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower29 : SubRefute 31359933 8 :=
  renamed_lower (p := rename29) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower21
def rename31 : List (ℕ × ℕ) := [(0,8), (1,18), (2,23), (4,13), (6,15), (7,20), (9,10), (11,19), (12,24), (17,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower31 : SubRefute 16220640 6 :=
  renamed_lower (p := rename31) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
def iw32 : List W := [
  ⟨0xf, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x1, 0x0, 0x1⟩,
  ⟨0x1e0, 0xffffff00, 0x808080808080808, 0xf7f7f700, 0x8080808f7f7f708, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xffff00000000, 0x3030303030303030, 0xcfcf00000000, 0x3030cfcf30303030, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0x1040, 0x0, 0x1040⟩,
  ⟨0x108021, 0xff00ff000000ff, 0x808080808080808, 0xf700f7000000f7, 0x8f708f7080808f7, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0xff000000ff00, 0x4141414141414141, 0xbe000000be00, 0x4141be414141be41, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0xff00000000ff0000, 0x1212121212121212, 0xed00000000ed0000, 0xed12121212ed1212, 0x1000, 0x0, 0x1000⟩,
  ⟨0x840108, 0xff000000, 0xa4a4a4a4a4a4a4a4, 0x5b000000, 0xa4a4a4a45ba4a4a4, 0x40, 0x0, 0x40⟩]
abbrev search32 (s : St) : Bool := !noptF 16220655 5341633 10879022 0xffffffffffffffff 0x20820 7 s.ls s.pz s.ws
abbrev states32 : List St := (iw32.sublists.filter (okRoot 0xffffffffffffffff 0x20820 0x21860 7)).map (fun l => ⟨0, Nat.sub 0x21860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata32 : checkNode 16220655 5341633 10879022 0xffffffffffffffff 0x20820 0x21860 7 [(16220640,7), (229607,6), (360811,6)] iw32 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed32 : states32.all search32 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower32 : SubRefute 16220655 7 := prove_submat metadata32 (ball_cons lower31 (ball_cons lower0 (ball_cons lower12 ball_nil))) closed32
def iw33 : List W := [
  ⟨0x1e, 0x0, 0x3c1e0f0783c1e0f, 0x0, 0x3c1e0f0783c1e0f, 0x0, 0x0, 0x0⟩,
  ⟨0x3c0, 0x7ffffff, 0x402010080402010, 0x7bfdfef, 0x402010087bfdfef, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x1ffff8000000, 0x180c06030180c060, 0x19fcf8000000, 0x180c19fcf980c060, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7fffe00000000000, 0x6030180c06030180, 0x1fcfe00000000000, 0x1fcff80c06030180, 0x0, 0x0, 0x0⟩,
  ⟨0x210042, 0xff80001ff, 0x205028140a050281, 0xbf000017e, 0x2050281bf205037e, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0x3fe0000003fe00, 0x884422110884422, 0x3ba0000003ba00, 0x8bba221108bba22, 0x40, 0x0, 0x40⟩,
  ⟨0x840108, 0x7fc0000, 0x5128944a25128944, 0x2ec0000, 0x5128944a22ee8944, 0x1, 0x0, 0x1⟩,
  ⟨0x1080210, 0x7fc01ff000000000, 0x6030180c0603018, 0x79c01e7000000000, 0x79c31e70c0603018, 0x0, 0x0, 0x0⟩]
abbrev search33 (s : St) : Bool := !noptF 32441310 21561792 10879518 0x7fffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states33 : List St := (iw33.sublists.filter (okRoot 0x7fffffffffffffff 0x820 0x820 7)).map (fun l => ⟨0, Nat.sub 0x820 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata33 : checkNode 32441310 21561792 10879518 0x7fffffffffffffff 0x820 0x820 7 [(23790294,7), (28115802,7)] iw33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed33 : states33.all search33 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower33 : SubRefute 32441310 7 := prove_submat metadata33 (ball_cons lower10 (ball_cons lower20 ball_nil)) closed33
def rename22 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower22 : SubRefute 951229 6 :=
  renamed_lower (p := rename22) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower16
def iw34 : List W := [
  ⟨0x1f, 0xff, 0xf0f0f0f0f0f0f, 0xf0, 0xf0f0f0f0f0ff0, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0xffffff00, 0x30303030303030, 0xcfcfcf00, 0x303030cfcfcf30, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xffffff00000000, 0xc0c0c0c0c0c0c0, 0x3f3f3f00000000, 0x3f3f3fc0c0c0c0, 0x0, 0x0, 0x0⟩,
  ⟨0x8021, 0xff000000ff, 0x10101010101010, 0xef000000ef, 0x1010ef101010ef, 0x0, 0x0, 0x0⟩,
  ⟨0x10042, 0xff000000ff00, 0x1010101010101, 0xfe000000fe00, 0x1fe010101fe01, 0x1, 0x0, 0x1⟩,
  ⟨0x20084, 0xff0000, 0x42424242424242, 0xbd0000, 0x42424242bd4242, 0x0, 0x0, 0x0⟩,
  ⟨0x40108, 0xff000000, 0x84848484848484, 0x7b000000, 0x8484847b848484, 0x40, 0x0, 0x40⟩,
  ⟨0x80210, 0xff000000000000, 0x28282828282828, 0xd7000000000000, 0xd7282828282828, 0x40, 0x0, 0x40⟩]
abbrev search34 (s : St) : Bool := !noptF 1016831 623041 393790 0xffffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states34 : List St := (iw34.sublists.filter (okRoot 0xffffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata34 : checkNode 1016831 623041 393790 0xffffffffffffff 0x820 0x860 7 [(951229,7), (229607,6)] iw34 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed34 : states34.all search34 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower34 : SubRefute 1016831 7 := prove_submat metadata34 (ball_cons lower22 (ball_cons lower0 ball_nil)) closed34
def rename35 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower35 : SubRefute 32506879 7 :=
  renamed_lower (p := rename35) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower34
def rename30 : List (ℕ × ℕ) := [(0,3), (0,4), (5,8), (5,9), (10,13), (10,14), (15,18), (15,19), (20,23), (20,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower30 : SubRefute 7569632 5 :=
  renamed_lower (p := rename30) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower9
def iw36 : List W := [
  ⟨0x3e0, 0x3ffff, 0x30c30c30c30c3, 0x3cf3c, 0x30c30c30fcf3c, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0xffffc0000, 0xc30c30c30c30c, 0xcf3cc0000, 0xc30ccf3ccc30c, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0x3ffff000000000, 0x30c30c30c30c30, 0xf3cf000000000, 0xf3cfc30c30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x108020, 0x3f000fc0000, 0x1041041041041, 0x3e000f80000, 0x107e041f81041, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x3f00003f, 0x10410410410410, 0x2f00002f, 0x1041042f41042f, 0x0, 0x0, 0x0⟩,
  ⟨0x420080, 0xfc0000000fc0, 0x4104104104104, 0xec0000000ec0, 0x4ec4104104ec4, 0x1, 0x0, 0x1⟩,
  ⟨0x840100, 0x3f000, 0x28a28a28a28a28, 0x17000, 0x28a28a28a17a28, 0x40, 0x0, 0x40⟩,
  ⟨0x1080200, 0x3f000fc0000000, 0x2082082082082, 0x3d000f40000000, 0x3d082f42082082, 0x40, 0x0, 0x40⟩]
abbrev search36 (s : St) : Bool := !noptF 33522656 22643136 10879520 0x3fffffffffffff 0x820 7 s.ls s.pz s.ws
abbrev states36 : List St := (iw36.sublists.filter (okRoot 0x3fffffffffffff 0x820 0x860 7)).map (fun l => ⟨0, Nat.sub 0x860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata36 : checkNode 33522656 22643136 10879520 0x3fffffffffffff 0x820 0x860 7 [(29197152,7), (7569632,6)] iw36 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed36 : states36.all search36 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower36 : SubRefute 33522656 7 := prove_submat metadata36 (ball_cons lower19 (ball_cons lower30 ball_nil)) closed36
def rename28 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower28 : SubRefute 30278556 6 :=
  renamed_lower (p := rename28) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower20
def rename24 : List (ℕ × ℕ) := [(1,2), (1,3), (6,7), (6,8), (11,12), (11,13), (15,20), (16,22), (16,18), (16,21), (16,17), (16,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower24 : SubRefute 30409661 6 :=
  renamed_lower (p := rename24) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
def rename27 : List (ℕ × ℕ) := [(1,2), (6,7), (11,12), (15,20), (16,22), (17,21), (18,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower27 : SubRefute 31359904 6 :=
  renamed_lower (p := rename27) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower19
def rename37 : List (ℕ × ℕ) := [(0,8), (0,4), (0,13), (1,18), (2,23), (5,9), (5,14), (5,10), (6,19), (6,11), (6,15), (7,24), (7,12), (7,20), (17,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower37 : SubRefute 32441280 6 :=
  renamed_lower (p := rename37) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower6
def rename23 : List (ℕ × ℕ) := [(1,2), (1,3), (6,7), (6,8), (11,12), (11,13), (15,20), (16,22), (16,18), (16,21), (16,17), (16,23), (19,24)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower23 : SubRefute 13631917 5 :=
  renamed_lower (p := rename23) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def rename25 : List (ℕ × ℕ) := [(0,15), (0,20), (0,10), (1,17), (1,23), (1,11), (1,2), (1,18), (1,21), (1,12), (1,3), (1,16), (1,22), (1,13), (4,19), (4,24), (4,14), (6,7), (6,8)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower25 : SubRefute 14057888 5 :=
  renamed_lower (p := rename25) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower0
def iw38 : List W := [
  ⟨0x1f, 0x3ff, 0x3c0f03c0f03c0f03c0f03c0f, 0x3f0, 0x3c0f03c0f03c0f03c0f03ff0, 0x41041000000000000041041000000000000000000040000000000, 0x0, 0x41041000000000000041041000000000000000000040000000000⟩,
  ⟨0x3e0, 0xfffffffc00, 0xc0300c0300c0300c0300c030, 0xf3fcff3c00, 0xc0300c0300c030f3fcff3c30, 0x0, 0x0, 0x0⟩,
  ⟨0xf8000, 0x3fffffff0000000000, 0x300c0300c0300c0300c0300c0, 0x33fcff3f0000000000, 0x300c03033fcff3f300c0300c0, 0x41041000000000000041040000000000000001000000000, 0x0, 0x41041000000000000041040000000000000001000000000⟩,
  ⟨0x1f00000, 0xfffffffc00000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fc00000000000000000, 0x3fcff3ff00c0300c0300c0300, 0x41041000000000001041000000000000040000000, 0x0, 0x41041000000000001041000000000000040000000⟩,
  ⟨0x108021, 0xffc00003ff00000003ff, 0x401004010040100401004010, 0xfbc00003ef00000003ef, 0x4010fbc10043ef04010043ef, 0x40000000000000000040000000000000041040000000001000000, 0x0, 0x40000000000000000040000000000000041040000000001000000⟩,
  ⟨0x210042, 0xffc0000000ffc00, 0x4050140501405014050140501, 0xbf80000000bf800, 0x4050140501bf90140501bf901, 0x1000041000041000001000040001000040001000000000001000, 0x0, 0x1000041000041000001000040001000040001000000000001000⟩,
  ⟨0x420084, 0x3ff0000000000003ff00000, 0x1084210842108421084210842, 0x3bd0000000000003bd00000, 0x10bbd108421084210bbd10842, 0x40040040040040000040001000040001000040000000000040, 0x0, 0x40040040040040000040001000040001000040000000000040⟩,
  ⟨0x840108, 0xffc0000000, 0xa1284a1284a1284a1284a1284, 0x5ec0000000, 0xa1284a1284a12845ee84a1284, 0x40001000041001001000000000040001000041041000000000001, 0x0, 0x40001000041001001000000000040001000041041000000000001⟩,
  ⟨0x1080210, 0xffc00003ff000000000000000, 0xa0280a0280a0280a0280a028, 0xf5c00003d7000000000000000, 0xf5c280a3d70a0280a0280a028, 0x1041001001000041000001000000000000000001000000040000, 0x0, 0x1041001001000041000001000000000000000001000000040000⟩]
abbrev search38 (s : St) : Bool := !noptF 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
abbrev states38 : List St := (iw38.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249249249248e38e38e38e38e38e38e38e38a28a28a1861 10)).map (fun l => ⟨0, Nat.sub 0x9249249249249249248e38e38e38e38e38e38e38e38a28a28a1861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata38 : checkNode 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249249249248e38e38e38e38e38e38e38e38a28a28a1861 10 [(24871671,9), (29197179,9), (31359933,9), (16220655,8), (32441310,8), (1016831,8), (32506879,8), (33522656,8), (7569639,7), (20546163,7), (22708917,7), (23790294,7), (28115802,7), (30278556,7), (754423,7), (885627,7), (951229,7), (24118007,7), (28312443,7), (30409661,7), (16220640,7), (29197152,7), (31359904,7), (32441280,7), (229607,6), (360811,6), (688821,6), (820025,6), (7340263,6), (19923571,6), (13631917,6), (26215225,6), (7569632,6), (11895136,6), (14057888,6), (23790272,6)] iw38 = true := by decide +kernel
def root38_0 : List St := (states38.drop 0).take 1
def kids38_0 := (root38_0).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_1 : List St := (states38.drop 1).take 1
def kids38_1 := (root38_1).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_2 : List St := (states38.drop 2).take 1
def kids38_2 := (root38_2).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_3 : List St := (states38.drop 3).take 1
def kids38_3 := (root38_3).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_4 : List St := (states38.drop 4).take 1
def kids38_4 := (root38_4).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_5 : List St := (states38.drop 5).take 1
def kids38_5 := (root38_5).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_6 : List St := (states38.drop 6).take 1
def kids38_6 := (root38_6).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_7 : List St := (states38.drop 7).take 1
def kids38_7 := (root38_7).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_8 : List St := (states38.drop 8).take 1
def kids38_8 := (root38_8).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_9 : List St := (states38.drop 9).take 1
def kids38_9 := (root38_9).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_10 : List St := (states38.drop 10).take 1
def kids38_10 := (root38_10).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_11 : List St := (states38.drop 11).take 1
def kids38_11 := (root38_11).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_12 : List St := (states38.drop 12).take 1
def kids38_12 := (root38_12).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_13 : List St := (states38.drop 13).take 1
def kids38_13 := (root38_13).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_14 : List St := (states38.drop 14).take 1
def kids38_14 := (root38_14).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_15 : List St := (states38.drop 15).take 1
def kids38_15 := (root38_15).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_16 : List St := (states38.drop 16).take 1
def kids38_16 := (root38_16).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_17 : List St := (states38.drop 17).take 1
def kids38_17 := (root38_17).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_18 : List St := (states38.drop 18).take 1
def kids38_18 := (root38_18).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_19 : List St := (states38.drop 19).take 1
def kids38_19 := (root38_19).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_20 : List St := (states38.drop 20).take 1
def kids38_20 := (root38_20).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_21 : List St := (states38.drop 21).take 1
def kids38_21 := (root38_21).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_22 : List St := (states38.drop 22).take 1
def kids38_22 := (root38_22).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_23 : List St := (states38.drop 23).take 1
def kids38_23 := (root38_23).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_24 : List St := (states38.drop 24).take 1
def kids38_24 := (root38_24).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_25 : List St := (states38.drop 25).take 1
def kids38_25 := (root38_25).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_26 : List St := (states38.drop 26).take 1
def kids38_26 := (root38_26).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_27 : List St := (states38.drop 27).take 1
def kids38_27 := (root38_27).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_28 : List St := (states38.drop 28).take 1
def kids38_28 := (root38_28).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
def root38_29 : List St := (states38.drop 29).take 1
def kids38_29 := (root38_29).flatMap (kidsL 33522687 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9)
abbrev smallSearch38 (s : St) := !noptF 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_0 : kids38_0.all smallSearch38 = true := by
  apply all_first kids38_0 smallSearch38 2 (by decide +kernel)
  iterate 13 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_0 : (root38_0).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_0) (by decide +kernel) children38_0
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_1 : kids38_1.all smallSearch38 = true := by
  apply all_first kids38_1 smallSearch38 2 (by decide +kernel)
  iterate 13 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_1 : (root38_1).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_1) (by decide +kernel) children38_1
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_2 : kids38_2.all smallSearch38 = true := by
  apply all_first kids38_2 smallSearch38 2 (by decide +kernel)
  iterate 12 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_2 : (root38_2).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_2) (by decide +kernel) children38_2
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_3 : kids38_3.all smallSearch38 = true := by
  apply all_first kids38_3 smallSearch38 2 (by decide +kernel)
  iterate 13 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_3 : (root38_3).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_3) (by decide +kernel) children38_3
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_4 : kids38_4.all smallSearch38 = true := by
  apply all_first kids38_4 smallSearch38 2 (by decide +kernel)
  iterate 19 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_4 : (root38_4).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_4) (by decide +kernel) children38_4
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_5 : kids38_5.all smallSearch38 = true := by
  apply all_first kids38_5 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_5 : (root38_5).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_5) (by decide +kernel) children38_5
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_6 : kids38_6.all smallSearch38 = true := by
  apply all_first kids38_6 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_6 : (root38_6).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_6) (by decide +kernel) children38_6
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_7 : kids38_7.all smallSearch38 = true := by
  apply all_first kids38_7 smallSearch38 2 (by decide +kernel)
  iterate 13 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_7 : (root38_7).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_7) (by decide +kernel) children38_7
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_8 : kids38_8.all smallSearch38 = true := by
  apply all_first kids38_8 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_8 : (root38_8).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_8) (by decide +kernel) children38_8
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_9 : kids38_9.all smallSearch38 = true := by
  apply all_first kids38_9 smallSearch38 2 (by decide +kernel)
  iterate 22 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_9 : (root38_9).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_9) (by decide +kernel) children38_9
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_10 : kids38_10.all smallSearch38 = true := by
  apply all_first kids38_10 smallSearch38 2 (by decide +kernel)
  iterate 17 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_10 : (root38_10).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_10) (by decide +kernel) children38_10
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_11 : kids38_11.all smallSearch38 = true := by
  apply all_first kids38_11 smallSearch38 2 (by decide +kernel)
  iterate 18 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_11 : (root38_11).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_11) (by decide +kernel) children38_11
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_12 : kids38_12.all smallSearch38 = true := by
  apply all_first kids38_12 smallSearch38 2 (by decide +kernel)
  iterate 14 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_12 : (root38_12).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_12) (by decide +kernel) children38_12
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_13 : kids38_13.all smallSearch38 = true := by
  apply all_first kids38_13 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_13 : (root38_13).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_13) (by decide +kernel) children38_13
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_14 : kids38_14.all smallSearch38 = true := by
  apply all_first kids38_14 smallSearch38 2 (by decide +kernel)
  iterate 22 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_14 : (root38_14).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_14) (by decide +kernel) children38_14
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_15 : kids38_15.all smallSearch38 = true := by
  apply all_first kids38_15 smallSearch38 2 (by decide +kernel)
  iterate 18 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_15 : (root38_15).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_15) (by decide +kernel) children38_15
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_16 : kids38_16.all smallSearch38 = true := by
  apply all_first kids38_16 smallSearch38 2 (by decide +kernel)
  iterate 17 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_16 : (root38_16).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_16) (by decide +kernel) children38_16
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_17 : kids38_17.all smallSearch38 = true := by
  apply all_first kids38_17 smallSearch38 2 (by decide +kernel)
  iterate 14 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_17 : (root38_17).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_17) (by decide +kernel) children38_17
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_18 : kids38_18.all smallSearch38 = true := by
  apply all_first kids38_18 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_18 : (root38_18).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_18) (by decide +kernel) children38_18
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_19 : kids38_19.all smallSearch38 = true := by
  apply all_first kids38_19 smallSearch38 2 (by decide +kernel)
  iterate 22 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_19 : (root38_19).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_19) (by decide +kernel) children38_19
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_20 : kids38_20.all smallSearch38 = true := by
  apply all_first kids38_20 smallSearch38 2 (by decide +kernel)
  iterate 10 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_20 : (root38_20).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_20) (by decide +kernel) children38_20
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_21 : kids38_21.all smallSearch38 = true := by
  apply all_first kids38_21 smallSearch38 2 (by decide +kernel)
  iterate 10 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_21 : (root38_21).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_21) (by decide +kernel) children38_21
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_22 : kids38_22.all smallSearch38 = true := by
  apply all_first kids38_22 smallSearch38 2 (by decide +kernel)
  iterate 10 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_22 : (root38_22).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_22) (by decide +kernel) children38_22
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_23 : kids38_23.all smallSearch38 = true := by
  apply all_first kids38_23 smallSearch38 2 (by decide +kernel)
  iterate 11 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_23 : (root38_23).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_23) (by decide +kernel) children38_23
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_24 : kids38_24.all smallSearch38 = true := by
  apply all_first kids38_24 smallSearch38 2 (by decide +kernel)
  iterate 16 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_24 : (root38_24).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_24) (by decide +kernel) children38_24
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_25 : kids38_25.all smallSearch38 = true := by
  apply all_first kids38_25 smallSearch38 2 (by decide +kernel)
  iterate 22 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_25 : (root38_25).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_25) (by decide +kernel) children38_25
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_26 : kids38_26.all smallSearch38 = true := by
  apply all_first kids38_26 smallSearch38 2 (by decide +kernel)
  iterate 22 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_26 : (root38_26).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_26) (by decide +kernel) children38_26
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_27 : kids38_27.all smallSearch38 = true := by
  apply all_first kids38_27 smallSearch38 2 (by decide +kernel)
  iterate 17 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_27 : (root38_27).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_27) (by decide +kernel) children38_27
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_28 : kids38_28.all smallSearch38 = true := by
  apply all_first kids38_28 smallSearch38 2 (by decide +kernel)
  iterate 24 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_28 : (root38_28).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_28) (by decide +kernel) children38_28
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children38_29 : kids38_29.all smallSearch38 = true := by
  apply all_first kids38_29 smallSearch38 2 (by decide +kernel)
  iterate 39 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part38_29 : (root38_29).all search38 = true :=
  expand_refute 33522687 22643137 10879550 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 (root38_29) (by decide +kernel) children38_29
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma rest38 : (states38.drop 29).all search38 = true := by
  have hlen : (states38.drop 29).length ≤ 1 := by decide +kernel
  simpa only [root38_29, List.take_of_length_le hlen] using part38_29
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed38 : states38.all search38 = true := by
  apply all_first states38 search38 1 part38_0
  apply all_next states38 search38 1 1 part38_1
  apply all_next states38 search38 2 1 part38_2
  apply all_next states38 search38 3 1 part38_3
  apply all_next states38 search38 4 1 part38_4
  apply all_next states38 search38 5 1 part38_5
  apply all_next states38 search38 6 1 part38_6
  apply all_next states38 search38 7 1 part38_7
  apply all_next states38 search38 8 1 part38_8
  apply all_next states38 search38 9 1 part38_9
  apply all_next states38 search38 10 1 part38_10
  apply all_next states38 search38 11 1 part38_11
  apply all_next states38 search38 12 1 part38_12
  apply all_next states38 search38 13 1 part38_13
  apply all_next states38 search38 14 1 part38_14
  apply all_next states38 search38 15 1 part38_15
  apply all_next states38 search38 16 1 part38_16
  apply all_next states38 search38 17 1 part38_17
  apply all_next states38 search38 18 1 part38_18
  apply all_next states38 search38 19 1 part38_19
  apply all_next states38 search38 20 1 part38_20
  apply all_next states38 search38 21 1 part38_21
  apply all_next states38 search38 22 1 part38_22
  apply all_next states38 search38 23 1 part38_23
  apply all_next states38 search38 24 1 part38_24
  apply all_next states38 search38 25 1 part38_25
  apply all_next states38 search38 26 1 part38_26
  apply all_next states38 search38 27 1 part38_27
  apply all_next states38 search38 28 1 part38_28
  exact rest38
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower38 : SubRefute 33522687 10 := prove_submat metadata38 (ball_cons lower11 (ball_cons lower21 (ball_cons lower29 (ball_cons lower32 (ball_cons lower33 (ball_cons lower34 (ball_cons lower35 (ball_cons lower36 (ball_cons lower6 (ball_cons lower7 (ball_cons lower8 (ball_cons lower10 (ball_cons lower20 (ball_cons lower28 (ball_cons lower2 (ball_cons lower14 (ball_cons lower22 (ball_cons lower5 (ball_cons lower16 (ball_cons lower24 (ball_cons lower31 (ball_cons lower19 (ball_cons lower27 (ball_cons lower37 (ball_cons lower0 (ball_cons lower12 (ball_cons lower1 (ball_cons lower13 (ball_cons lower3 (ball_cons lower4 (ball_cons lower23 (ball_cons lower15 (ball_cons lower30 (ball_cons lower17 (ball_cons lower25 (ball_cons lower9 ball_nil)))))))))))))))))))))))))))))))))))) closed38
def rename49 : List (ℕ × ℕ) := [(0,5), (0,9), (0,14), (0,12), (0,2), (1,15), (1,6), (1,19), (1,11), (1,17), (3,20), (3,8), (3,24), (3,13), (3,22), (4,10), (4,7), (18,21)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lower49 : SubRefute 28142400 6 :=
  renamed_lower (p := rename49) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower19
def iw108 : List W := [
  ⟨0x1f, 0x7ff, 0x780f01e03c0780f01e03c0780f01e03c0780f, 0x7f0, 0x780f01e03c0780f01e03c0780f01e03c07ff0, 0x0, 0x0, 0x0⟩,
  ⟨0x3e0, 0xffffffff800, 0x180300600c0180300600c0180300600c018030, 0xf9ff3fe7800, 0x180300600c0180300600c018030f9ff3fe7830, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0xfffffffffff00000000000, 0x20040080100200400801002004008010020040, 0xf7feffdffbf00000000000, 0x2004008010020040f7feffdffbf08010020040, 0x1, 0x0, 0x1⟩,
  ⟨0xf8000, 0x1ffffffff0000000000000000000000, 0xc0180300600c0180300600c0180300600c0180, 0x19ff3fe7f0000000000000000000000, 0xc01803019ff3fe7f300600c0180300600c0180, 0x0, 0x0, 0x0⟩,
  ⟨0x1f00000, 0x3fffffffe000000000000000000000000000000, 0x300600c0180300600c0180300600c0180300600, 0xff9ff3fe000000000000000000000000000000, 0xff9ff3ff80300600c0180300600c0180300600, 0x0, 0x0, 0x0⟩,
  ⟨0x108421, 0xffe000007ff000000007ff000000007ff, 0x8010020040080100200400801002004008010, 0xfde000007ef000000007ef000000007ef, 0x8010fde040087ef020040087ef020040087ef, 0x0, 0x0, 0x0⟩,
  ⟨0x210842, 0x3ff800000003ff800000003ff800, 0x100a0140280500a0140280500a0140280500a01, 0x2ff000000002ff000000002ff000, 0x100a01402806ff201402806ff201402806ff201, 0x0, 0x0, 0x0⟩,
  ⟨0x421084, 0x7ff00000000000001ffc00000001ffc00000, 0x41082104208410821042084108210420841082, 0x77d00000000000001df400000001df400000, 0x4177d10420841082105df441082105df441082, 0x0, 0x0, 0x0⟩,
  ⟨0x842108, 0xffe00000000ffe00000000, 0x282504a0941282504a0941282504a0941282504, 0x5f6000000005f600000000, 0x282504a09412825045f7412825045f741282504, 0x0, 0x0, 0x0⟩,
  ⟨0x1084210, 0x3ff800001ffc000000000000000000000000000, 0x340680d01a0340680d01a0340680d01a034068, 0x3cb800001e5c000000000000000000000000000, 0x3cb8680d1e5c340680d01a0340680d01a034068, 0x0, 0x0, 0x0⟩]
abbrev search108 (s : St) : Bool := !noptF 33554431 22658497 10895934 0x3ffffffffffffffffffffffffffffffffffffff 0x20 11 s.ls s.pz s.ws
abbrev states108 : List St := (iw108.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 11)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata108 : checkNode 33554431 22658497 10895934 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 11 [(33522687,11)] iw108 = true := by decide +kernel
namespace Pin108Case0
def bank : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
def iw0 : List W := [
  ⟨0xc0000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0x3, 0xa, 0x1, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 811008 532480 278528 0xf 0x0 3 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 811008 532480 278528 0xf 0x0 0x0 3 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 811008 3 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0xd0000, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x1a00000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x1, 0x0, 0x1⟩,
  ⟨0x842000, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 28141568 17377280 10764288 0xfffff 0x20 7 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x20 0x23 7)).map (fun l => ⟨0, Nat.sub 0x23 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 28141568 17377280 10764288 0xfffff 0x20 0x23 7 [(811008,4)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 28141568 7 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 28141568) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin108Case0
namespace Pin108Case1
def bank : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
def iw0 : List W := [
  ⟨0xc0000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc, 0x5, 0x8, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 811008 532480 278528 0xf 0x0 3 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 811008 532480 278528 0xf 0x0 0x0 3 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 811008 3 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0x320, 0xf, 0x33333, 0xc, 0x3333c, 0x1, 0x0, 0x1⟩,
  ⟨0xc8000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x8420, 0xf0f0, 0x11111, 0xe0e0, 0x1e1e1, 0x1, 0x0, 0x1⟩,
  ⟨0x84200, 0xf0000, 0x66666, 0x90000, 0x96666, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 845600 566528 279072 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x20 0x22 6)).map (fun l => ⟨0, Nat.sub 0x22 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 845600 566528 279072 0xfffff 0x20 0x22 6 [(811008,4)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 845600 6 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
def iw2 : List W := [
  ⟨0x19, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x320, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0xc8000, 0xfff000000, 0x820820820, 0x7df000000, 0x7df820820, 0x0, 0x0, 0x0⟩,
  ⟨0x8421, 0x3f03f03f, 0x104104104, 0x3b03b03b, 0x13b13b13b, 0x0, 0x0, 0x0⟩,
  ⟨0x84210, 0xfc0000000, 0x69a69a69a, 0x940000000, 0x95a69a69a, 0x0, 0x0, 0x0⟩]
abbrev search2 (s : St) : Bool := !noptF 845625 566529 279096 0xfffffffff 0x20 8 s.ls s.pz s.ws
abbrev states2 : List St := (iw2.sublists.filter (okRoot 0xfffffffff 0x20 0x21 8)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata2 : rawMeta bank 845625 566529 279096 0xfffffffff 0x20 0x21 8 [(845600,7)] iw2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed2 : states2.all search2 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 845625 8 := prove_raw metadata2 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower1) closed2
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 845625) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower2
end Pin108Case1
namespace Pin108Case2
def bank : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
def iw0 : List W := [
  ⟨0xa0000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc, 0x5, 0x8, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 675840 528384 147456 0xf 0x0 3 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 675840 528384 147456 0xf 0x0 0x0 3 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 675840 3 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0xb0000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0x1600000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0x1c7, 0x24924, 0xc3, 0x248e3, 0x1, 0x0, 0x1⟩,
  ⟨0x1084000, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 23812096 21567488 2244608 0x3ffff 0x20 7 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0x3ffff 0x20 0x23 7)).map (fun l => ⟨0, Nat.sub 0x23 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 23812096 21567488 2244608 0x3ffff 0x20 0x23 7 [(675840,4)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 23812096 7 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 23812096) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin108Case2
namespace Pin108Case3
def bank : List ℕ := [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
def iw0 : List W := [
  ⟨0x1200000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x1004000, 0xc, 0x5, 0x8, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 18892800 16779264 2113536 0xf 0x0 3 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 18892800 16779264 2113536 0xf 0x0 0x0 3 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 18892800 3 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0xb0000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x1, 0x0, 0x1⟩,
  ⟨0x1600000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0x7038, 0x12492, 0x5028, 0x154aa, 0x1, 0x0, 0x1⟩,
  ⟨0x1084000, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 23812096 21567488 2244608 0x3ffff 0x20 7 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0x3ffff 0x20 0x23 7)).map (fun l => ⟨0, Nat.sub 0x23 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 23812096 21567488 2244608 0x3ffff 0x20 0x23 7 [(18892800,4)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 23812096 7 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 23812096) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower1
end Pin108Case3
namespace Pin108Case4
def bank : List ℕ := [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def iw0 : List W := [
  ⟨0x120, 0x3, 0x55, 0x2, 0x56, 0x0, 0x0, 0x0⟩,
  ⟨0x48000, 0xc0, 0xaa, 0x40, 0x6a, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x33, 0xaa, 0x11, 0x99, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 304416 42240 262176 0xff 0x0 4 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 304416 42240 262176 0xff 0x0 0x0 4 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 304416 4 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0x320, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0xc8000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0xf0f, 0x88888, 0x707, 0x88787, 0x0, 0x0, 0x0⟩,
  ⟨0x84200, 0xf0000, 0x66666, 0x90000, 0x96666, 0x1, 0x0, 0x1⟩]
abbrev search1 (s : St) : Bool := !noptF 845600 566528 279072 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 845600 566528 279072 0xfffff 0x20 0x21 6 [(304416,5)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 845600 6 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
def iw2 : List W := [
  ⟨0x360, 0xff, 0x33333333, 0xcc, 0x333333cc, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0xf00f00f, 0x0, 0xf00f00f, 0xf00f00f, 0x1, 0x0, 0x1⟩,
  ⟨0x42100, 0xf00f0, 0x88888888, 0x70070, 0x88878878, 0x0, 0x0, 0x0⟩,
  ⟨0x84200, 0xf0000000, 0x66666666, 0x90000000, 0x96666666, 0x0, 0x0, 0x0⟩]
abbrev search2 (s : St) : Bool := !noptF 913248 634176 279072 0xffffffff 0x20 7 s.ls s.pz s.ws
abbrev states2 : List St := (iw2.sublists.filter (okRoot 0xffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata2 : rawMeta bank 913248 634176 279072 0xffffffff 0x20 0x20 7 [(845600,7)] iw2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed2 : states2.all search2 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 913248 7 := prove_raw metadata2 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower1) closed2
def iw3 : List W := [
  ⟨0x60, 0x3, 0x55, 0x2, 0x56, 0x0, 0x0, 0x0⟩,
  ⟨0x18000, 0x3c, 0x0, 0x3c, 0x3c, 0x0, 0x0, 0x0⟩,
  ⟨0x300000, 0xc0, 0xaa, 0x40, 0x6a, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0x33, 0xaa, 0x11, 0x99, 0x0, 0x0, 0x0⟩]
abbrev search3 (s : St) : Bool := !noptF 3244128 1146944 2097184 0xff 0x0 4 s.ls s.pz s.ws
abbrev states3 : List St := (iw3.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata3 : rawMeta bank 3244128 1146944 2097184 0xff 0x0 0x0 4 [] iw3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed3 : states3.all search3 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 3244128 4 := prove_raw metadata3 (by simp) closed3
def iw4 : List W := [
  ⟨0x160, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x210040, 0xf00f, 0x44444, 0xb00b, 0x4b44b, 0x0, 0x0, 0x0⟩,
  ⟨0x840100, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x1, 0x0, 0x1⟩]
abbrev search4 (s : St) : Bool := !noptF 11895136 1147200 10747936 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states4 : List St := (iw4.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata4 : rawMeta bank 11895136 1147200 10747936 0xfffff 0x20 0x21 6 [(3244128,5)] iw4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed4 : states4.all search4 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 11895136 6 := prove_raw metadata4 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower3) closed4
def iw5 : List W := [
  ⟨0x120, 0x7, 0x1249, 0x6, 0x124e, 0x0, 0x0, 0x0⟩,
  ⟨0x48000, 0xe00, 0x2492, 0xa00, 0x2a92, 0x0, 0x0, 0x0⟩,
  ⟨0x900000, 0x7000, 0x4924, 0x3000, 0x3924, 0x0, 0x0, 0x0⟩,
  ⟨0x842100, 0x1c7, 0x6db6, 0x41, 0x6c71, 0x0, 0x0, 0x0⟩]
abbrev search5 (s : St) : Bool := !noptF 9741600 1090816 8650784 0x7fff 0x0 5 s.ls s.pz s.ws
abbrev states5 : List St := (iw5.sublists.filter (okRoot 0x7fff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata5 : rawMeta bank 9741600 1090816 8650784 0x7fff 0x0 0x0 5 [] iw5 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed5 : states5.all search5 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : rawRefute bank 9741600 5 := prove_raw metadata5 (by simp) closed5
def iw6 : List W := [
  ⟨0x160, 0xf, 0x1555, 0xa, 0x155a, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0x3c00, 0x2aaa, 0x1400, 0x16aa, 0x0, 0x0, 0x0⟩,
  ⟨0x10840, 0x30c3, 0x0, 0x30c3, 0x30c3, 0x0, 0x0, 0x0⟩,
  ⟨0x42100, 0x30c, 0x2aaa, 0x104, 0x29a6, 0x0, 0x0, 0x0⟩]
abbrev search6 (s : St) : Bool := !noptF 372064 109888 262176 0x3fff 0x0 5 s.ls s.pz s.ws
abbrev states6 : List St := (iw6.sublists.filter (okRoot 0x3fff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata6 : rawMeta bank 372064 109888 262176 0x3fff 0x0 0x0 5 [] iw6 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed6 : states6.all search6 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : rawRefute bank 372064 5 := prove_raw metadata6 (by simp) closed6
def iw7 : List W := [
  ⟨0x160, 0x3f, 0x9249, 0x36, 0x9276, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0x38000, 0x36db6, 0x8000, 0xedb6, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xe07, 0x12492, 0xa05, 0x12a95, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x7038, 0x24924, 0x3018, 0x2391c, 0x0, 0x0, 0x0⟩]
abbrev search7 (s : St) : Bool := !noptF 11545952 1060160 10485792 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states7 : List St := (iw7.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata7 : rawMeta bank 11545952 1060160 10485792 0x3ffff 0x0 0x0 5 [] iw7 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed7 : states7.all search7 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : rawRefute bank 11545952 5 := prove_raw metadata7 (by simp) closed7
def iw8 : List W := [
  ⟨0x60, 0x3, 0x55, 0x2, 0x56, 0x0, 0x0, 0x0⟩,
  ⟨0x300000, 0xc0, 0xaa, 0x40, 0x6a, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0x33, 0xaa, 0x11, 0x99, 0x0, 0x0, 0x0⟩]
abbrev search8 (s : St) : Bool := !noptF 3148896 1051712 2097184 0xff 0x0 4 s.ls s.pz s.ws
abbrev states8 : List St := (iw8.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata8 : rawMeta bank 3148896 1051712 2097184 0xff 0x0 0x0 4 [] iw8 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed8 : states8.all search8 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : rawRefute bank 3148896 4 := prove_raw metadata8 (by simp) closed8
def iw9 : List W := [
  ⟨0x120, 0x3, 0x55, 0x2, 0x56, 0x0, 0x0, 0x0⟩,
  ⟨0x900000, 0xc0, 0xaa, 0x40, 0x6a, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x33, 0xaa, 0x11, 0x99, 0x0, 0x0, 0x0⟩]
abbrev search9 (s : St) : Bool := !noptF 9446688 1058048 8388640 0xff 0x0 4 s.ls s.pz s.ws
abbrev states9 : List St := (iw9.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata9 : rawMeta bank 9446688 1058048 8388640 0xff 0x0 0x0 4 [] iw9 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed9 : states9.all search9 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower9 : rawRefute bank 9446688 4 := prove_raw metadata9 (by simp) closed9
def iw10 : List W := [
  ⟨0x160, 0xff, 0x11111111, 0xee, 0x111111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0xff00000, 0x22222222, 0xdd00000, 0x2dd22222, 0x1041000000, 0x0, 0x1041000000⟩,
  ⟨0xb00000, 0xf0000000, 0xcccccccc, 0x30000000, 0x3ccccccc, 0x40001, 0x0, 0x40001⟩,
  ⟨0x210840, 0xf00f00f, 0x44444444, 0xb00b00b, 0x4b44b44b, 0x1000001001, 0x0, 0x1000001001⟩,
  ⟨0x842100, 0xf00f0, 0xaaaaaaaa, 0x50050, 0xaaa5aa5a, 0x40000000, 0x0, 0x40000000⟩]
abbrev search10 (s : St) : Bool := !noptF 11906400 1158464 10747936 0xffffffff 0x20820820820 7 s.ls s.pz s.ws
abbrev states10 : List St := (iw10.sublists.filter (okRoot 0xffffffff 0x20820820820 0x228a1861822 7)).map (fun l => ⟨0, Nat.sub 0x228a1861822 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata10 : rawMeta bank 11906400 1158464 10747936 0xffffffff 0x20820820820 0x228a1861822 7 [(304416,5), (11895136,7), (9741600,6), (372064,6), (11545952,6), (3148896,5), (9446688,5)] iw10 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed10 : states10.all search10 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : rawRefute bank 11906400 7 := prove_raw metadata10 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    · subst p; exact lower0
    · subst p; exact lower4
    · subst p; exact lower5
    · subst p; exact lower6
    · subst p; exact lower7
    · subst p; exact lower8
    · subst p; exact lower9) closed10
def iw11 : List W := [
  ⟨0x260, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0x1300000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xf0f, 0x88888, 0x707, 0x88787, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0xf0000, 0x66666, 0x90000, 0x96666, 0x1, 0x0, 0x1⟩]
abbrev search11 (s : St) : Bool := !noptF 19943008 17828928 2114080 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states11 : List St := (iw11.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata11 : rawMeta bank 19943008 17828928 2114080 0xfffff 0x20 0x21 6 [(3148896,5)] iw11 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed11 : states11.all search11 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower11 : rawRefute bank 19943008 6 := prove_raw metadata11 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower8) closed11
def iw12 : List W := [
  ⟨0x260, 0xf, 0x33333333, 0xc, 0x3333333c, 0x0, 0x0, 0x0⟩,
  ⟨0x98000, 0xfff000, 0x0, 0xfff000, 0xfff000, 0x1, 0x0, 0x1⟩,
  ⟨0x1300000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0x0, 0x0, 0x0⟩,
  ⟨0x210840, 0xf0f0f, 0x88888888, 0x70707, 0x88878787, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0xf0f00000, 0x66666666, 0x90900000, 0x96966666, 0x0, 0x0, 0x0⟩]
abbrev search12 (s : St) : Bool := !noptF 20565600 18451520 2114080 0xffffffff 0x20 7 s.ls s.pz s.ws
abbrev states12 : List St := (iw12.sublists.filter (okRoot 0xffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata12 : rawMeta bank 20565600 18451520 2114080 0xffffffff 0x20 0x20 7 [(19943008,7)] iw12 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed12 : states12.all search12 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower12 : rawRefute bank 20565600 7 := prove_raw metadata12 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower11) closed12
def iw13 : List W := [
  ⟨0x320, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0xc8000, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x1, 0x0, 0x1⟩,
  ⟨0x842100, 0x7c1f, 0x6318c6318, 0x1c07, 0x6318c1f07, 0x0, 0x0, 0x0⟩,
  ⟨0x1084200, 0x7c1f00000, 0x18c6318c6, 0x641900000, 0x64d9318c6, 0x0, 0x0, 0x0⟩]
abbrev search13 (s : St) : Bool := !noptF 27060000 18392320 8667680 0x7ffffffff 0x20 7 s.ls s.pz s.ws
abbrev states13 : List St := (iw13.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata13 : rawMeta bank 27060000 18392320 8667680 0x7ffffffff 0x20 0x20 7 [(845600,7)] iw13 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed13 : states13.all search13 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower13 : rawRefute bank 27060000 7 := prove_raw metadata13 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower1) closed13
def iw14 : List W := [
  ⟨0x360, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x200840, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x1f003e0, 0x421084210, 0xf001e0, 0x420f841f0, 0x1, 0x0, 0x1⟩,
  ⟨0x1004200, 0x7c0000000, 0x18c6318c6, 0x640000000, 0x64c6318c6, 0x0, 0x0, 0x0⟩]
abbrev search14 (s : St) : Bool := !noptF 28340064 17837376 10502688 0x7ffffffff 0x20 7 s.ls s.pz s.ws
abbrev states14 : List St := (iw14.sublists.filter (okRoot 0x7ffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata14 : rawMeta bank 28340064 17837376 10502688 0x7ffffffff 0x20 0x20 7 [(19943008,7)] iw14 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed14 : states14.all search14 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower14 : rawRefute bank 28340064 7 := prove_raw metadata14 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower11) closed14
def iw15 : List W := [
  ⟨0xc8000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search15 (s : St) : Bool := !noptF 844800 566272 278528 0xff 0x0 4 s.ls s.pz s.ws
abbrev states15 : List St := (iw15.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata15 : rawMeta bank 844800 566272 278528 0xff 0x0 0x0 4 [] iw15 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed15 : states15.all search15 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower15 : rawRefute bank 844800 4 := prove_raw metadata15 (by simp) closed15
def iw16 : List W := [
  ⟨0xd0000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x10800, 0x33, 0x0, 0x33, 0x33, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search16 (s : St) : Bool := !noptF 878592 600064 278528 0xff 0x0 4 s.ls s.pz s.ws
abbrev states16 : List St := (iw16.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata16 : rawMeta bank 878592 600064 278528 0xff 0x0 0x0 4 [] iw16 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed16 : states16.all search16 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower16 : rawRefute bank 878592 4 := prove_raw metadata16 (by simp) closed16
def iw17 : List W := [
  ⟨0xd0000, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x1a00000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xff000, 0x11111, 0xee000, 0xee111, 0x0, 0x0, 0x0⟩]
abbrev search17 (s : St) : Bool := !noptF 28141568 17377280 10764288 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states17 : List St := (iw17.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata17 : rawMeta bank 28141568 17377280 10764288 0xfffff 0x20 0x21 6 [(878592,5)] iw17 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed17 : states17.all search17 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower17 : rawRefute bank 28141568 6 := prove_raw metadata17 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower16) closed17
def iw18 : List W := [
  ⟨0x1b00000, 0x7e00, 0x6db6, 0x1200, 0x13b6, 0x0, 0x0, 0x0⟩,
  ⟨0x200800, 0x38, 0x2492, 0x28, 0x24aa, 0x0, 0x0, 0x0⟩,
  ⟨0x802000, 0x1c0, 0x4924, 0xc0, 0x48e4, 0x0, 0x0, 0x0⟩,
  ⟨0x1004000, 0x7000, 0x1249, 0x6000, 0x6249, 0x0, 0x0, 0x0⟩]
abbrev search18 (s : St) : Bool := !noptF 28339200 17837056 10502144 0x7fff 0x0 5 s.ls s.pz s.ws
abbrev states18 : List St := (iw18.sublists.filter (okRoot 0x7fff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata18 : rawMeta bank 28339200 17837056 10502144 0x7fff 0x0 0x0 5 [] iw18 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed18 : states18.all search18 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower18 : rawRefute bank 28339200 5 := prove_raw metadata18 (by simp) closed18
def iw19 : List W := [
  ⟨0x98000, 0x3f0, 0x0, 0x3f0, 0x3f0, 0x0, 0x0, 0x0⟩,
  ⟨0x1300000, 0x3c00, 0x2aaa, 0x1400, 0x16aa, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xcc, 0x2aaa, 0x44, 0x2a66, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0x3300, 0x1555, 0x2200, 0x2655, 0x0, 0x0, 0x0⟩]
abbrev search19 (s : St) : Bool := !noptF 20564992 18451456 2113536 0x3fff 0x0 5 s.ls s.pz s.ws
abbrev states19 : List St := (iw19.sublists.filter (okRoot 0x3fff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata19 : rawMeta bank 20564992 18451456 2113536 0x3fff 0x0 0x0 5 [] iw19 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed19 : states19.all search19 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower19 : rawRefute bank 20564992 5 := prove_raw metadata19 (by simp) closed19
def iw20 : List W := [
  ⟨0xc8000, 0xfc0, 0x12492, 0xb40, 0x12b52, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0x3f000, 0x24924, 0x1b000, 0x1b924, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0x38, 0x36db6, 0x8, 0x36d8e, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0x38e00, 0x9249, 0x30c00, 0x31c49, 0x0, 0x0, 0x0⟩]
abbrev search20 (s : St) : Bool := !noptF 27059200 18392064 8667136 0x3ffff 0x0 5 s.ls s.pz s.ws
abbrev states20 : List St := (iw20.sublists.filter (okRoot 0x3ffff 0x0 0x0 5)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata20 : rawMeta bank 27059200 18392064 8667136 0x3ffff 0x0 0x0 5 [] iw20 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed20 : states20.all search20 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower20 : rawRefute bank 27059200 5 := prove_raw metadata20 (by simp) closed20
def iw21 : List W := [
  ⟨0x1300000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x200800, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x1004000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search21 (s : St) : Bool := !noptF 19942400 17828864 2113536 0xff 0x0 4 s.ls s.pz s.ws
abbrev states21 : List St := (iw21.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata21 : rawMeta bank 19942400 17828864 2113536 0xff 0x0 0x0 4 [] iw21 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed21 : states21.all search21 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower21 : rawRefute bank 19942400 4 := prove_raw metadata21 (by simp) closed21
def iw22 : List W := [
  ⟨0x1900000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x802000, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x1004000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search22 (s : St) : Bool := !noptF 26240000 17835008 8404992 0xff 0x0 4 s.ls s.pz s.ws
abbrev states22 : List St := (iw22.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata22 : rawMeta bank 26240000 17835008 8404992 0xff 0x0 0x0 4 [] iw22 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed22 : states22.all search22 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower22 : rawRefute bank 26240000 4 := prove_raw metadata22 (by simp) closed22
def iw23 : List W := [
  ⟨0xd8000, 0xfff000, 0x22222222, 0xddd000, 0x22ddd222, 0x1040001000, 0x0, 0x1040001000⟩,
  ⟨0x1b00000, 0xff000000, 0xcccccccc, 0x33000000, 0x33cccccc, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0xf00f0, 0x44444444, 0xb00b0, 0x444b44b4, 0x1001000001, 0x0, 0x1001000001⟩,
  ⟨0x842000, 0xf00, 0xaaaaaaaa, 0x500, 0xaaaaa5aa, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x1084000, 0xf0f00000, 0x11111111, 0xe0e00000, 0xe1e11111, 0x0, 0x0, 0x0⟩]
abbrev search23 (s : St) : Bool := !noptF 29223936 18459648 10764288 0xffffffff 0x20820820820 7 s.ls s.pz s.ws
abbrev states23 : List St := (iw23.sublists.filter (okRoot 0xffffffff 0x20820820820 0x228a1861822 7)).map (fun l => ⟨0, Nat.sub 0x228a1861822 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata23 : rawMeta bank 29223936 18459648 10764288 0xffffffff 0x20820820820 0x228a1861822 7 [(844800,5), (28141568,7), (28339200,6), (20564992,6), (27059200,6), (19942400,5), (26240000,5)] iw23 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed23 : states23.all search23 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower23 : rawRefute bank 29223936 7 := prove_raw metadata23 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    · subst p; exact lower15
    · subst p; exact lower17
    · subst p; exact lower18
    · subst p; exact lower19
    · subst p; exact lower20
    · subst p; exact lower21
    · subst p; exact lower22) closed23
def iw24 : List W := [
  ⟨0x320, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0x1900000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xf0f, 0x88888, 0x707, 0x88787, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0xf0000, 0x66666, 0x90000, 0x96666, 0x1, 0x0, 0x1⟩]
abbrev search24 (s : St) : Bool := !noptF 26240800 17835264 8405536 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states24 : List St := (iw24.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata24 : rawMeta bank 26240800 17835264 8405536 0xfffff 0x20 0x21 6 [(9446688,5)] iw24 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed24 : states24.all search24 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower24 : rawRefute bank 26240800 6 := prove_raw metadata24 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower9) closed24
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma lower25 : rawRefute bank 28142400 6 := raw_of_lower (by decide +kernel) PEqualNP.Outside.V_meta_123967__k12.lower49
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma lower26 : rawRefute bank 29197152 6 := raw_of_lower (by decide +kernel) PEqualNP.Outside.V_meta_123967__k12.lower19
def iw27 : List W := [
  ⟨0x160, 0xf, 0x55, 0xa, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x10040, 0xc3, 0x0, 0xc3, 0xc3, 0x0, 0x0, 0x0⟩,
  ⟨0x40100, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩]
abbrev search27 (s : St) : Bool := !noptF 360800 98624 262176 0xff 0x0 4 s.ls s.pz s.ws
abbrev states27 : List St := (iw27.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata27 : rawMeta bank 360800 98624 262176 0xff 0x0 0x0 4 [] iw27 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed27 : states27.all search27 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower27 : rawRefute bank 360800 4 := prove_raw metadata27 (by simp) closed27
def iw28 : List W := [
  ⟨0x160, 0x3f, 0x49, 0x36, 0x76, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0x1c0, 0x1b6, 0x40, 0x76, 0x0, 0x0, 0x0⟩,
  ⟨0x200040, 0x7, 0x92, 0x5, 0x95, 0x0, 0x0, 0x0⟩,
  ⟨0x800100, 0x38, 0x124, 0x18, 0x11c, 0x0, 0x0, 0x0⟩]
abbrev search28 (s : St) : Bool := !noptF 11534688 1048896 10485792 0x1ff 0x0 4 s.ls s.pz s.ws
abbrev states28 : List St := (iw28.sublists.filter (okRoot 0x1ff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata28 : rawMeta bank 11534688 1048896 10485792 0x1ff 0x0 0x0 4 [] iw28 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed28 : states28.all search28 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower28 : rawRefute bank 11534688 4 := prove_raw metadata28 (by simp) closed28
def iw29 : List W := [
  ⟨0x90000, 0x3c, 0x0, 0x3c, 0x3c, 0x0, 0x0, 0x0⟩,
  ⟨0x1200000, 0xc0, 0xaa, 0x40, 0x6a, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xf, 0xaa, 0x5, 0xa5, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xf0, 0x55, 0xa0, 0xa5, 0x0, 0x0, 0x0⟩]
abbrev search29 (s : St) : Bool := !noptF 19482624 17369088 2113536 0xff 0x0 4 s.ls s.pz s.ws
abbrev states29 : List St := (iw29.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata29 : rawMeta bank 19482624 17369088 2113536 0xff 0x0 0x0 4 [] iw29 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed29 : states29.all search29 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower29 : rawRefute bank 19482624 4 := prove_raw metadata29 (by simp) closed29
def iw30 : List W := [
  ⟨0xc0000, 0x38, 0x92, 0x28, 0xaa, 0x0, 0x0, 0x0⟩,
  ⟨0x1800000, 0x1c0, 0x124, 0xc0, 0xe4, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0x7, 0x1b6, 0x1, 0x1b1, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0x1f8, 0x49, 0x1b0, 0x1b1, 0x0, 0x0, 0x0⟩]
abbrev search30 (s : St) : Bool := !noptF 25976832 17309696 8667136 0x1ff 0x0 4 s.ls s.pz s.ws
abbrev states30 : List St := (iw30.sublists.filter (okRoot 0x1ff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata30 : rawMeta bank 25976832 17309696 8667136 0x1ff 0x0 0x0 4 [] iw30 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed30 : states30.all search30 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower30 : rawRefute bank 25976832 4 := prove_raw metadata30 (by simp) closed30
def iw31 : List W := [
  ⟨0xd8000, 0xfc0, 0xaaa, 0x540, 0x56a, 0x0, 0x0, 0x0⟩,
  ⟨0x10800, 0x30c, 0x0, 0x30c, 0x30c, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0x30, 0xaaa, 0x10, 0xa9a, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc00, 0x555, 0x800, 0x955, 0x0, 0x0, 0x0⟩]
abbrev search31 (s : St) : Bool := !noptF 912384 633856 278528 0xfff 0x0 4 s.ls s.pz s.ws
abbrev states31 : List St := (iw31.sublists.filter (okRoot 0xfff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata31 : rawMeta bank 912384 633856 278528 0xfff 0x0 0x0 4 [] iw31 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed31 : states31.all search31 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower31 : rawRefute bank 912384 4 := prove_raw metadata31 (by simp) closed31
def iw32 : List W := [
  ⟨0x60, 0x3, 0x555, 0x2, 0x556, 0x0, 0x0, 0x0⟩,
  ⟨0x18000, 0x3c0, 0x0, 0x3c0, 0x3c0, 0x0, 0x0, 0x0⟩,
  ⟨0x300000, 0xc00, 0xaaa, 0x400, 0x6aa, 0x0, 0x0, 0x0⟩,
  ⟨0x210840, 0x333, 0xaaa, 0x111, 0x999, 0x0, 0x0, 0x0⟩]
abbrev search32 (s : St) : Bool := !noptF 3247200 1150016 2097184 0xfff 0x0 4 s.ls s.pz s.ws
abbrev states32 : List St := (iw32.sublists.filter (okRoot 0xfff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata32 : rawMeta bank 3247200 1150016 2097184 0xfff 0x0 0x0 4 [] iw32 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed32 : states32.all search32 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower32 : rawRefute bank 3247200 4 := prove_raw metadata32 (by simp) closed32
def iw33 : List W := [
  ⟨0x58000, 0x7e00, 0x9249, 0x6c00, 0xec49, 0x0, 0x0, 0x0⟩,
  ⟨0xb00000, 0x38000, 0x36db6, 0x8000, 0xedb6, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0x7038, 0x12492, 0x5028, 0x154aa, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0x1c0, 0x2db6d, 0x80, 0x2daad, 0x0, 0x0, 0x0⟩]
abbrev search33 (s : St) : Bool := !noptF 11906048 1158144 10747904 0x3ffff 0x0 4 s.ls s.pz s.ws
abbrev states33 : List St := (iw33.sublists.filter (okRoot 0x3ffff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata33 : rawMeta bank 11906048 1158144 10747904 0x3ffff 0x0 0x0 4 [] iw33 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed33 : states33.all search33 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower33 : rawRefute bank 11906048 4 := prove_raw metadata33 (by simp) closed33
def iw34 : List W := [
  ⟨0x120, 0x3, 0x5, 0x2, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x48000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x40100, 0x3, 0xa, 0x1, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search34 (s : St) : Bool := !noptF 295200 33024 262176 0xf 0x0 3 s.ls s.pz s.ws
abbrev states34 : List St := (iw34.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata34 : rawMeta bank 295200 33024 262176 0xf 0x0 0x0 3 [] iw34 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed34 : states34.all search34 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower34 : rawRefute bank 295200 3 := prove_raw metadata34 (by simp) closed34
def iw35 : List W := [
  ⟨0xc0000, 0xc, 0xa, 0x4, 0x6, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0x3, 0xa, 0x1, 0x9, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc, 0x5, 0x8, 0x9, 0x0, 0x0, 0x0⟩]
abbrev search35 (s : St) : Bool := !noptF 811008 532480 278528 0xf 0x0 3 s.ls s.pz s.ws
abbrev states35 : List St := (iw35.sublists.filter (okRoot 0xf 0x0 0x0 3)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata35 : rawMeta bank 811008 532480 278528 0xf 0x0 0x0 3 [] iw35 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed35 : states35.all search35 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower35 : rawRefute bank 811008 3 := prove_raw metadata35 (by simp) closed35
def iw36 : List W := [
  ⟨0x360, 0xfff, 0xc30c30c30c30c3, 0xf3c, 0xc30c30c30c3f3c, 0x40040041040001000001040001001040001001000001000000000, 0x0, 0x40040041040001000001040001001040001001000001000000000⟩,
  ⟨0xd8000, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0x1000000001041040000001001000001040040000000, 0x0, 0x1000000001041040000001001000001040040000000⟩,
  ⟨0x1b00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0x41000040000001040000000001040000040000000000000000041, 0x0, 0x41000040000001040000000001040000040000000000000000041⟩,
  ⟨0x210840, 0x3f000fc003f, 0x410410410410410, 0x2f000bc002f, 0x41042f410bd042f, 0x41000001000000000001001001041000000040001000001000001, 0x0, 0x41000001000000000001001001041000000040001000001000001⟩,
  ⟨0x842100, 0x3f000fc0, 0xa28a28a28a28a28, 0x170005c0, 0xa28a28a17a285e8, 0x1000040040000000040040000040000000000040000040000, 0x0, 0x1000040040000000040040000040000000000040000040000⟩,
  ⟨0x1084200, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0x1041000001040040000001040040001040040040000000001000, 0x0, 0x1041000001040040000001040040001040040040000000001000⟩]
abbrev search36 (s : St) : Bool := !noptF 29224800 18459968 10764832 0xfffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states36 : List St := (iw36.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659249249249249228a49249249238e38e38e28a28a1861861862 9)).map (fun l => ⟨0, Nat.sub 0x9659249249249249228a49249249238e38e38e28a28a1861861862 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata36 : rawMeta bank 29224800 18459968 10764832 0xfffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9659249249249249228a49249249238e38e38e28a28a1861861862 9 [(845600,7), (913248,8), (11906400,8), (20565600,8), (27060000,8), (28340064,8), (29223936,8), (19943008,7), (26240800,7), (11895136,7), (28141568,7), (9741600,6), (28339200,6), (372064,6), (11545952,6), (20564992,6), (27059200,6), (304416,5), (844800,5), (3148896,5), (9446688,5), (19942400,5), (26240000,5), (28142400,7), (29197152,7), (360800,5), (878592,5), (3244128,5), (11534688,5), (19482624,5), (25976832,5), (912384,5), (3247200,5), (11906048,5), (295200,4), (811008,4)] iw36 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed36 : states36.all search36 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower36 : rawRefute bank 29224800 9 := prove_raw metadata36 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · subst p; exact lower1
    · subst p; exact lower2
    · subst p; exact lower10
    · subst p; exact lower12
    · subst p; exact lower13
    · subst p; exact lower14
    · subst p; exact lower23
    · subst p; exact lower11
    · subst p; exact lower24
    · subst p; exact lower4
    · subst p; exact lower17
    · subst p; exact lower5
    · subst p; exact lower18
    · subst p; exact lower6
    · subst p; exact lower7
    · subst p; exact lower19
    · subst p; exact lower20
    · subst p; exact lower0
    · subst p; exact lower15
    · subst p; exact lower8
    · subst p; exact lower9
    · subst p; exact lower21
    · subst p; exact lower22
    · subst p; exact lower25
    · subst p; exact lower26
    · subst p; exact lower27
    · subst p; exact lower16
    · subst p; exact lower3
    · subst p; exact lower28
    · subst p; exact lower29
    · subst p; exact lower30
    · subst p; exact lower31
    · subst p; exact lower32
    · subst p; exact lower33
    · subst p; exact lower34
    · subst p; exact lower35) closed36
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 29224800) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower36
end Pin108Case4
namespace Pin108Case5
def bank : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def iw0 : List W := [
  ⟨0xd0000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x10800, 0x33, 0x0, 0x33, 0x33, 0x0, 0x0, 0x0⟩,
  ⟨0x42000, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x84000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search0 (s : St) : Bool := !noptF 878592 600064 278528 0xff 0x0 4 s.ls s.pz s.ws
abbrev states0 : List St := (iw0.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata0 : rawMeta bank 878592 600064 278528 0xff 0x0 0x0 4 [] iw0 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed0 : states0.all search0 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : rawRefute bank 878592 4 := prove_raw metadata0 (by simp) closed0
def iw1 : List W := [
  ⟨0xd0000, 0xff00, 0x22222, 0xdd00, 0x2dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x1a00000, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0xf0f, 0x44444, 0xb0b, 0x44b4b, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0xf0, 0xaaaaa, 0x50, 0xaaa5a, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xff000, 0x11111, 0xee000, 0xee111, 0x0, 0x0, 0x0⟩]
abbrev search1 (s : St) : Bool := !noptF 28141568 17377280 10764288 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states1 : List St := (iw1.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata1 : rawMeta bank 28141568 17377280 10764288 0xfffff 0x20 0x21 6 [(878592,5)] iw1 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed1 : states1.all search1 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : rawRefute bank 28141568 6 := prove_raw metadata1 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower0) closed1
def iw2 : List W := [
  ⟨0x1c00000, 0xf0, 0xaa, 0x50, 0x5a, 0x0, 0x0, 0x0⟩,
  ⟨0x401000, 0x33, 0x0, 0x33, 0x33, 0x0, 0x0, 0x0⟩,
  ⟨0x802000, 0xc, 0xaa, 0x4, 0xa6, 0x0, 0x0, 0x0⟩,
  ⟨0x1004000, 0xc0, 0x55, 0x80, 0x95, 0x0, 0x0, 0x0⟩]
abbrev search2 (s : St) : Bool := !noptF 29388800 20983808 8404992 0xff 0x0 4 s.ls s.pz s.ws
abbrev states2 : List St := (iw2.sublists.filter (okRoot 0xff 0x0 0x0 4)).map (fun l => ⟨0, Nat.sub 0x0 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata2 : rawMeta bank 29388800 20983808 8404992 0xff 0x0 0x0 4 [] iw2 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed2 : states2.all search2 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : rawRefute bank 29388800 4 := prove_raw metadata2 (by simp) closed2
def iw3 : List W := [
  ⟨0xe0000, 0xf00, 0x66666, 0x900, 0x66966, 0x1, 0x0, 0x1⟩,
  ⟨0x1c00000, 0xff000, 0x88888, 0x77000, 0x77888, 0x0, 0x0, 0x0⟩,
  ⟨0x421000, 0xf00f, 0x22222, 0xd00d, 0x2d22d, 0x0, 0x0, 0x0⟩,
  ⟨0x842000, 0xf0, 0xccccc, 0x30, 0xccc3c, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xf0f00, 0x11111, 0xe0e00, 0xe1e11, 0x0, 0x0, 0x0⟩]
abbrev search3 (s : St) : Bool := !noptF 30306304 21508096 8798208 0xfffff 0x20 6 s.ls s.pz s.ws
abbrev states3 : List St := (iw3.sublists.filter (okRoot 0xfffff 0x20 0x21 6)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata3 : rawMeta bank 30306304 21508096 8798208 0xfffff 0x20 0x21 6 [(29388800,5)] iw3 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma closed3 : states3.all search3 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : rawRefute bank 30306304 6 := prove_raw metadata3 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p
    exact lower2) closed3
def iw4 : List W := [
  ⟨0xf0000, 0x1ff8000, 0x18c6318c6, 0x19c8000, 0x18d9c98c6, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0x0, 0x0, 0x0⟩,
  ⟨0x210800, 0xf801f, 0x210842108, 0xb8017, 0x2108ba117, 0x40, 0x0, 0x40⟩,
  ⟨0x421000, 0x3e0003e0, 0x84210842, 0x3a0003a0, 0xba210ba2, 0x1, 0x0, 0x1⟩,
  ⟨0x842000, 0x7c00, 0x5294a5294, 0x2c00, 0x5294a2e94, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0x7c1f00000, 0x42108421, 0x781e00000, 0x783e08421, 0x0, 0x0, 0x0⟩]
abbrev search4 (s : St) : Bool := !noptF 32471040 21575680 10895360 0x7ffffffff 0x820 8 s.ls s.pz s.ws
abbrev states4 : List St := (iw4.sublists.filter (okRoot 0x7ffffffff 0x820 0x861 8)).map (fun l => ⟨0, Nat.sub 0x861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata4 : rawMeta bank 32471040 21575680 10895360 0x7ffffffff 0x820 0x861 8 [(28141568,7), (30306304,7)] iw4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part4_0 : ((states4.drop 0).take 3).all search4 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part4_3 : (states4.drop 3).all search4 = true := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma closed4 : states4.all search4 = true := by
  apply all_first states4 search4 3 part4_0
  exact part4_3
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : rawRefute bank 32471040 8 := prove_raw metadata4 (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst p; exact lower1
    · subst p; exact lower3) closed4
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma excludes : excludesLive 33554431 22658497 11 bank :=
  excludesLive_of_raw (U := 32471040) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lower4
end Pin108Case5
def keptBanks : List (List ℕ) := [Pin108Case0.bank, Pin108Case1.bank, Pin108Case2.bank, Pin108Case3.bank, Pin108Case4.bank, Pin108Case5.bank]
def inBank (ws : List ℕ) := keptBanks.contains ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma pin_ok : ∀ xs, inBank xs = true → excludesLive 33554431 22658497 11 xs := by
  intro xs h
  have mem := List.contains_iff_mem.mp h
  change xs ∈ keptBanks at mem
  simp only [keptBanks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e | e | e | e | e | e
  · subst xs; exact Pin108Case0.excludes
  · subst xs; exact Pin108Case1.excludes
  · subst xs; exact Pin108Case2.excludes
  · subst xs; exact Pin108Case3.excludes
  · subst xs; exact Pin108Case4.excludes
  · subst xs; exact Pin108Case5.excludes
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma leftover_nil : (states108.filter (fun s => !(inBank (s.ws.map W.tt)))) = [] := by decide +kernel
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower108 : SubRefute 33554431 11 :=
  prove_mixed (pin := inBank) metadata108 (ball_cons lower38 ball_nil) pin_ok (by rw [leftover_nil]; rfl)
lemma main_refute : SubRefute CELL_FULL 11 := lower108
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (22658497 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

def witness : Circuit := ⟨[⟨.or, [1, 6]⟩,
  ⟨.or, [10, 2]⟩,
  ⟨.or, [11, 8]⟩,
  ⟨.or, [4, 9]⟩,
  ⟨.or, [13, 5]⟩,
  ⟨.and, [14, 12]⟩,
  ⟨.or, [15, 0]⟩,
  ⟨.or, [10, 13]⟩,
  ⟨.and, [17, 16]⟩,
  ⟨.not, [18]⟩,
  ⟨.or, [11, 14]⟩,
  ⟨.and, [20, 19]⟩], 21⟩
lemma legal : FanInTwo witness := by simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_123967__k12

open PEqualNP.Outside.V_meta_123967__k12 in
theorem PEqualNP.Outside.V_meta_123967__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658497 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658497 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, legal, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra h
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
