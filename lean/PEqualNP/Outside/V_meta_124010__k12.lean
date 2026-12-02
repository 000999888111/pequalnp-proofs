import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124010__k12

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
def TARGET_FULL : ℕ := 24618179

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
lemma hGOAL_eq : enc (allCells.map (fun p => (24618179 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
def rb6 : List ℕ := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416]
def rb7 : List ℕ := [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416]
def rb8 : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
def rb9 : List ℕ := [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
def rb10 : List ℕ := [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
def rb11 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
def rb12 : List ℕ := [31, 992, 31744, 1015808, 1082401, 2164802, 8659208, 17318416]
def rb13 : List ℕ := [31, 992, 31744, 32505856, 1082401, 2164802, 8659208, 17318416]
def rb14 : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
def rb15 : List ℕ := [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
def rb16 : List ℕ := [992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
def rb17 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]
def rb18 : List ℕ := [31, 992, 31744, 1015808, 1082401, 4329604, 8659208, 17318416]
def rb19 : List ℕ := [31, 992, 31744, 32505856, 1082401, 4329604, 8659208, 17318416]
def rb20 : List ℕ := [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
def rb21 : List ℕ := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
def rb22 : List ℕ := [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
def rb23 : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
def rb24 : List ℕ := [31, 992, 31744, 1015808, 2164802, 4329604, 8659208, 17318416]
def rb25 : List ℕ := [31, 992, 31744, 32505856, 2164802, 4329604, 8659208, 17318416]
def rb26 : List ℕ := [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def rb27 : List ℕ := [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def rb28 : List ℕ := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def rb29 : List ℕ := [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def rb30 : List ℕ := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416]
def rb32 : List ℕ := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def rb33 : List ℕ := [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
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
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower0 : SubRefute 7399 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower1 : SubRefute 11627 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower2 : SubRefute 13741 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower3 : SubRefute 14798 5 := check_regular [] [] (by decide +kernel) ball_nil
def iw4 : List W := [
  ⟨0xf, 0xfff, 0xc30c30c3, 0xf3c, 0xc30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x3f00003f, 0x104104104, 0x3b00003b, 0x13b10413b, 0x40000, 0x0, 0x40000⟩,
  ⟨0x842, 0x3ffc0, 0x410410410, 0x2fbc0, 0x41042fbd0, 0x1000, 0x0, 0x1000⟩,
  ⟨0x1084, 0xfc0000, 0x861861861, 0x780000, 0x8617a1861, 0x40, 0x0, 0x40⟩,
  ⟨0x2108, 0xfc0000000, 0x28a28a28a, 0xd40000000, 0xd4a28a28a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower4 : SubRefute 15855 7 := check_regular [(7399,6), (11627,6), (13741,6), (14798,6)] iw4 (by decide +kernel) (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower5 : SubRefute 236775 6 := check_regular [(7399,6)] [] (by decide +kernel) (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower6 : SubRefute 372075 6 := check_regular [(11627,6)] [] (by decide +kernel) (ball_cons lower1 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower7 : SubRefute 439725 6 := check_regular [(13741,6)] [] (by decide +kernel) (ball_cons lower2 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower8 : SubRefute 473550 6 := check_regular [(14798,6)] [] (by decide +kernel) (ball_cons lower3 ball_nil)
def iw9 : List W := [
  ⟨0xf, 0xfff, 0xc30c30c30c30c3, 0xf3c, 0xc30c30c30c3f3c, 0x0, 0x0, 0x0⟩,
  ⟨0x1e0, 0xfff000, 0x30c30c30c30c30c, 0xcf3000, 0x30c30c30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30c30c30, 0x3cf000000, 0xc30c303cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xffffff000000000, 0x0, 0xffffff000000000, 0xffffff000000000, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0x3f03f00003f, 0x104104104104104, 0x3b03b00003b, 0x10413b13b10413b, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x10842, 0xfc000003ffc0, 0x410410410410410, 0xbc000002fbc0, 0x410bd041042fbd0, 0x40000, 0x0, 0x40000⟩,
  ⟨0x21084, 0x3f000000fc0000, 0x861861861861861, 0x1e000000780000, 0x85e8618617a1861, 0x1000, 0x0, 0x1000⟩,
  ⟨0x42108, 0xfc0000fc0000000, 0x28a28a28a28a28a, 0xd40000d40000000, 0xd4a28ad4a28a28a, 0x40, 0x0, 0x40⟩]
abbrev search9 (s : St) : Bool := !noptF 507375 500931 6444 0xfffffffffffffff 0x20820820 8 s.ls s.pz s.ws
abbrev states9 : List St := (iw9.sublists.filter (okRoot 0xfffffffffffffff 0x20820820 0x21861860 8)).map (fun l => ⟨0, Nat.sub 0x21861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata9 : checkNode 507375 500931 6444 0xfffffffffffffff 0x20820820 0x21861860 8 [(15855,8), (236775,7), (372075,7), (439725,7), (473550,7)] iw9 = true := by decide +kernel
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
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower10 : SubRefute 24311 6 := check_regular [(7399,6)] [] (by decide +kernel) (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower11 : SubRefute 777952 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower12 : SubRefute 688821 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower13 : SubRefute 642656 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower14 : SubRefute 710304 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw15 : List W := [
  ⟨0x17, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x41001000, 0x0, 0x41001000⟩,
  ⟨0x2e0, 0xffff0000, 0xc0c0c0c0c0c0c0c, 0xf3f30000, 0xc0c0c0cf3f30c0c, 0x0, 0x0, 0x0⟩,
  ⟨0x5c00, 0xff00000000, 0x7070707070707070, 0x8f00000000, 0x7070708f70707070, 0x40000, 0x0, 0x40000⟩,
  ⟨0xb8000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0xffff000000ff, 0x404040404040404, 0xfbfb000000fb, 0x404fbfb040404fb, 0x0, 0x0, 0x0⟩,
  ⟨0x10842, 0xff000000ffff00, 0x1010101010101010, 0xef000000efef00, 0x10ef101010efef10, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x21084, 0xff000000ff000000, 0x2121212121212121, 0xde000000de000000, 0xde212121de212121, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x84210, 0x0, 0xcacacacacacacaca, 0x0, 0xcacacacacacacaca, 0x40, 0x0, 0x40⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower15 : SubRefute 777975 7 := check_regular [(24311,7), (236775,7), (777952,6), (688821,5), (642656,5), (710304,5)] iw15 (by decide +kernel) (ball_cons lower10 (ball_cons lower5 (ball_cons lower11 (ball_cons lower12 (ball_cons lower13 (ball_cons lower14 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower16 : SubRefute 28539 6 := check_regular [(11627,6)] [] (by decide +kernel) (ball_cons lower1 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower17 : SubRefute 913248 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower18 : SubRefute 878618 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower19 : SubRefute 879424 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw20 : List W := [
  ⟨0x1b, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x41001000, 0x0, 0x41001000⟩,
  ⟨0x360, 0xff0000, 0x1c1c1c1c1c1c1c1c, 0xe30000, 0x1c1c1c1c1ce31c1c, 0x40000, 0x0, 0x40000⟩,
  ⟨0x6c00, 0xffff000000, 0x6060606060606060, 0x9f9f000000, 0x6060609f9f606060, 0x0, 0x0, 0x0⟩,
  ⟨0xd8000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0xff00ff0000ff, 0x404040404040404, 0xfb00fb0000fb, 0x404fb04fb0404fb, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x10842, 0xff000000ffff00, 0x2020202020202020, 0xdf000000dfdf00, 0x20df202020dfdf20, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0xff0000ff00000000, 0x909090909090909, 0xf60000f600000000, 0xf60909f609090909, 0x1000000, 0x0, 0x1000000⟩,
  ⟨0x84210, 0x0, 0xd2d2d2d2d2d2d2d2, 0x0, 0xd2d2d2d2d2d2d2d2, 0x40, 0x0, 0x40⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower20 : SubRefute 913275 7 := check_regular [(28539,7), (372075,7), (913248,6), (878618,5), (642656,5), (879424,5)] iw20 (by decide +kernel) (ball_cons lower16 (ball_cons lower6 (ball_cons lower17 (ball_cons lower18 (ball_cons lower13 (ball_cons lower19 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower21 : SubRefute 30653 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower22 : SubRefute 951229 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower23 : SubRefute 980896 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower24 : SubRefute 947072 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw25 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x41001000000, 0x0, 0x41001000000⟩,
  ⟨0x3a0, 0x3fe00, 0xe070381c0e07038, 0x38e00, 0xe070381c0e38e38, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xffffc0000, 0x30180c06030180c0, 0x9fcfc0000, 0x30180c09fcfd80c0, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0xe8000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1040, 0x0, 0x1040⟩,
  ⟨0x8421, 0x1ff007fc01ff, 0x201008040201008, 0x1f7007dc01f7, 0x2011f7047dc11f7, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x21084, 0x3fe0000003fe00, 0x1048241209048241, 0x37c00000037c00, 0x1077c41209077c41, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0x7fc0000ff8000000, 0x482412090482412, 0x7b40000f68000000, 0x7b42412f68482412, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x84210, 0x0, 0x69349a4d269349a4, 0x0, 0x69349a4d269349a4, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower25 : SubRefute 980925 7 := check_regular [(439725,7), (13741,6), (30653,6), (951229,6), (980896,6), (688821,5), (710304,5), (947072,5)] iw25 (by decide +kernel) (ball_cons lower7 (ball_cons lower2 (ball_cons lower21 (ball_cons lower22 (ball_cons lower23 (ball_cons lower12 (ball_cons lower14 (ball_cons lower24 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower26 : SubRefute 31710 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower27 : SubRefute 1013790 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower28 : SubRefute 1014720 5 := check_regular [] [] (by decide +kernel) ball_nil
def iw29 : List W := [
  ⟨0x1e, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x41001000000, 0x0, 0x41001000000⟩,
  ⟨0x3c0, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40040000, 0x0, 0x40040000⟩,
  ⟨0x7800, 0xff8000000, 0x381c0e070381c0e0, 0x8f8000000, 0x381c0e08fb81c0e0, 0x0, 0x0, 0x0⟩,
  ⟨0xf0000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1040, 0x0, 0x1040⟩,
  ⟨0x10842, 0x1ff00003ffff, 0x804020100804020, 0x1df00003bfdf, 0x8041df10083bfdf, 0x40000000000, 0x0, 0x40000000000⟩,
  ⟨0x21084, 0x3fe00007fc0000, 0x1048241209048241, 0x37c00006f80000, 0x1077c4120ef88241, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x42108, 0x7fc0000ff8000000, 0x28140a05028140a, 0x7d40000fa8000000, 0x7d4140afa828140a, 0x0, 0x0, 0x0⟩,
  ⟨0x84210, 0x0, 0x6532994ca6532994, 0x0, 0x6532994ca6532994, 0x41, 0x0, 0x41⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower29 : SubRefute 1014750 7 := check_regular [(473550,7), (14798,6), (31710,6), (1013790,6), (1014720,6), (878618,5), (879424,5), (947072,5)] iw29 (by decide +kernel) (ball_cons lower8 (ball_cons lower3 (ball_cons lower26 (ball_cons lower27 (ball_cons lower28 (ball_cons lower18 (ball_cons lower19 (ball_cons lower24 ball_nil))))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower30 : SubRefute 32767 7 := check_regular [(15855,8)] [] (by decide +kernel) (ball_cons lower4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower31 : SubRefute 1016831 6 := check_regular [(951229,6)] [] (by decide +kernel) (ball_cons lower22 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower32 : SubRefute 1047583 6 := check_regular [(1013790,6)] [] (by decide +kernel) (ball_cons lower27 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower33 : SubRefute 507360 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower34 : SubRefute 1048544 6 := check_regular [(507360,6), (642656,5)] [] (by decide +kernel) (ball_cons lower33 (ball_cons lower13 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower35 : SubRefute 20083 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower36 : SubRefute 169125 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw37 : List W := [
  ⟨0x1f, 0xfffff, 0x1c0701c0701c0701c0701c07, 0xfe3f8, 0x1c0701c0701c0701c07fe3f8, 0x1041040000041041000000000000040000000000000000000000, 0x0, 0x1041040000041041000000000000040000000000000000000000⟩,
  ⟨0x3e0, 0xfffff00000, 0xe0380e0380e0380e0380e038, 0xf1fc700000, 0xe0380e0380e038f1fc70e038, 0x1000000000040000000000001000000000000000000000, 0x0, 0x1000000000040000000000001000000000000000000000⟩,
  ⟨0x7c00, 0xfffff0000000000, 0x701c0701c0701c0701c0701c0, 0x8fe3f0000000000, 0x701c0701c08fe3f701c0701c0, 0x40000000001000000000000040000000000000000000, 0x0, 0x40000000001000000000000040000000000000000000⟩,
  ⟨0xf8000, 0xffffffffff000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff000000000000000, 0x7fdff7fdff802008020080200, 0x1000000000041041041000000000001041040000000, 0x0, 0x1000000000041041041000000000001041040000000⟩,
  ⟨0x8421, 0x3ff003ff00000003ff, 0x200802008020080200802008, 0x3f7003f700000003f7, 0x2008023f7023f702008023f7, 0x1040001000040000040040040000000001000000000001000000, 0x0, 0x1040001000040000040040040000000001000000000001000000⟩,
  ⟨0x10842, 0xffc0000000003ffffc00, 0x1004010040100401004010040, 0xefc0000000003bfefc00, 0x10040efc4010040103bfefc40, 0x41001000040001000001001001000000000040000000000040000, 0x0, 0x41001000040001000001001001000000000040000000000040000⟩,
  ⟨0x21084, 0x3ff0000000000ffc0000000, 0x2048120481204812048120481, 0x37e0000000000df80000000, 0x2077e2048120481df88120481, 0x40041001000040000000000040000000001001000000001000, 0x0, 0x40041001000040000000000040000000001001000000001000⟩,
  ⟨0x42108, 0xffc0000000ffc000000000000, 0x481204812048120481204812, 0xfb40000000fb4000000000000, 0xfb41204812fb4120481204812, 0x40001040041000001000000000001000000000040040000000040, 0x0, 0x40001040041000001000000000001000000000040040000000040⟩,
  ⟨0x84210, 0x0, 0xc9324c9324c9324c9324c9324, 0x0, 0xc9324c9324c9324c9324c9324, 0x40000000000000000000000041041000001041040000040000001, 0x0, 0x40000000000000000000000041041000001041040000040000001⟩]
abbrev search37 (s : St) : Bool := !noptF 1048575 500931 547644 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states37 : List St := (iw37.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249248e38e38e38e38e38e38a28a28a28a28a1861861860 9)).map (fun l => ⟨0, Nat.sub 0x9249249249248e38e38e38e38e38e38a28a28a28a28a1861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata37 : checkNode 1048575 500931 547644 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249249249248e38e38e38e38e38e38a28a28a28a28a1861861860 9 [(507375,9), (777975,8), (913275,8), (980925,8), (1014750,8), (15855,8), (32767,8), (24311,7), (28539,7), (236775,7), (372075,7), (439725,7), (473550,7), (1016831,7), (1047583,7), (1048544,7), (7399,6), (11627,6), (13741,6), (14798,6), (30653,6), (31710,6), (951229,6), (1013790,6), (777952,6), (913248,6), (980896,6), (1014720,6), (20083,5), (688821,5), (878618,5), (642656,5), (710304,5), (879424,5), (947072,5), (169125,5)] iw37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_0 : ((states37.drop 0).take 1).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_1 : ((states37.drop 1).take 1).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_2 : ((states37.drop 2).take 1).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_3 : ((states37.drop 3).take 1).all search37 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part37_4 : (states37.drop 4).all search37 = true := by decide +kernel
lemma closed37 : states37.all search37 = true := by
  apply all_first states37 search37 1 part37_0
  apply all_next states37 search37 1 1 part37_1
  apply all_next states37 search37 2 1 part37_2
  apply all_next states37 search37 3 1 part37_3
  exact part37_4
lemma lower37 : SubRefute 1048575 9 := prove_submat metadata37 (ball_cons lower9 (ball_cons lower15 (ball_cons lower20 (ball_cons lower25 (ball_cons lower29 (ball_cons lower4 (ball_cons lower30 (ball_cons lower10 (ball_cons lower16 (ball_cons lower5 (ball_cons lower6 (ball_cons lower7 (ball_cons lower8 (ball_cons lower31 (ball_cons lower32 (ball_cons lower34 (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower21 (ball_cons lower26 (ball_cons lower22 (ball_cons lower27 (ball_cons lower11 (ball_cons lower17 (ball_cons lower23 (ball_cons lower28 (ball_cons lower35 (ball_cons lower12 (ball_cons lower18 (ball_cons lower13 (ball_cons lower14 (ball_cons lower19 (ball_cons lower24 (ball_cons lower36 ball_nil)))))))))))))))))))))))))))))))))))) closed37
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower38 : SubRefute 14694414 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower39 : SubRefute 15744015 6 := check_regular [(14694414,6)] [] (by decide +kernel) (ball_cons lower38 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower40 : SubRefute 11545952 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower41 : SubRefute 13645216 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower42 : SubRefute 15744480 6 := check_regular [(11545952,6), (13645216,6)] [] (by decide +kernel) (ball_cons lower40 (ball_cons lower41 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower43 : SubRefute 7347431 6 := check_regular [(7399,6)] [] (by decide +kernel) (ball_cons lower0 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower44 : SubRefute 13645229 6 := check_regular [(13741,6), (13645216,6)] [] (by decide +kernel) (ball_cons lower2 (ball_cons lower41 ball_nil))
def iw45 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x41000001000, 0x0, 0x41000001000⟩,
  ⟨0x1e0, 0xfffc000, 0xc183060c183060c, 0xe7cc000, 0xc183060ce7cc60c, 0x40000040, 0x0, 0x40000040⟩,
  ⟨0x3c00, 0x3fff0000000, 0x3060c183060c1830, 0x27cf0000000, 0x3060c27cf60c1830, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x1, 0x0, 0x1⟩,
  ⟨0x100421, 0x1fc07f000007f, 0x408102040810204, 0x1ec07b000007b, 0x409ec27b081027b, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0x200842, 0xfe0000001fff80, 0x1020408102040810, 0xde0000001bf780, 0x10de4081021bf790, 0x40001000000, 0x0, 0x40001000000⟩,
  ⟨0x401084, 0x7f0000000fe00000, 0x2142850a142850a1, 0x5e0000000bc00000, 0x5e42850a1bc850a1, 0x1000000000, 0x0, 0x1000000000⟩,
  ⟨0x802108, 0x3f800000000, 0x4a952a54a952a54a, 0x1a800000000, 0x4a9529aca952a54a, 0x40000, 0x0, 0x40000⟩]
abbrev search45 (s : St) : Bool := !noptF 15744495 7349443 8395052 0x7fffffffffffffff 0x820820820820 8 s.ls s.pz s.ws
abbrev states45 : List St := (iw45.sublists.filter (okRoot 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 8)).map (fun l => ⟨0, Nat.sub 0x8a28a1861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata45 : checkNode 15744495 7349443 8395052 0x7fffffffffffffff 0x820820820820 0x8a28a1861860 8 [(15855,8), (15744015,7), (15744480,7), (7347431,7), (13645229,7), (14694414,6), (11545952,6), (13645216,6)] iw45 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part45_0 : ((states45.drop 0).take 3).all search45 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part45_3 : (states45.drop 3).all search45 = true := by decide +kernel
lemma closed45 : states45.all search45 = true := by
  apply all_first states45 search45 3 part45_0
  exact part45_3
lemma lower45 : SubRefute 15744495 8 := prove_submat metadata45 (ball_cons lower4 (ball_cons lower39 (ball_cons lower42 (ball_cons lower43 (ball_cons lower44 (ball_cons lower38 (ball_cons lower40 (ball_cons lower41 ball_nil)))))))) closed45
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower46 : SubRefute 19943027 5 := check_regular [] [] (by decide +kernel) ball_nil
def iw47 : List W := [
  ⟨0x17, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x0, 0x0, 0x0⟩,
  ⟨0x2e0, 0xfffc000, 0xc183060c183060c, 0xe7cc000, 0xc183060ce7cc60c, 0x0, 0x0, 0x0⟩,
  ⟨0x5c00, 0x7f0000000, 0x70e1c3870e1c3870, 0xf0000000, 0x70e1c380fe1c3870, 0x0, 0x0, 0x0⟩,
  ⟨0x1700000, 0x7ffffff800000000, 0x0, 0x7ffffff800000000, 0x7ffffff800000000, 0x1, 0x0, 0x1⟩,
  ⟨0x100421, 0x3fff000007f, 0x408102040810204, 0x3dfb000007b, 0x40813dfb081027b, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0x1fc00001fff80, 0x1020408102040810, 0x1bc00001bf780, 0x1021bc81021bf790, 0x0, 0x0, 0x0⟩,
  ⟨0x401084, 0xfe00000fe00000, 0x2142850a142850a1, 0xbc00000bc00000, 0x21bc850a1bc850a1, 0x1000, 0x0, 0x1000⟩,
  ⟨0x1004210, 0x7f00000000000000, 0x4a952a54a952a54a, 0x3500000000000000, 0x35952a54a952a54a, 0x40, 0x0, 0x40⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower47 : SubRefute 24141559 7 := check_regular [(24311,7), (7347431,7), (19943027,6)] iw47 (by decide +kernel) (ball_cons lower10 (ball_cons lower43 (ball_cons lower46 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower48 : SubRefute 27289626 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower49 : SubRefute 28339227 6 := check_regular [(27289626,6)] [] (by decide +kernel) (ball_cons lower48 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower50 : SubRefute 28340091 7 := check_regular [(28539,7), (28339227,7)] [] (by decide +kernel) (ball_cons lower16 (ball_cons lower49 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower51 : SubRefute 29389696 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower52 : SubRefute 31488990 7 := check_regular [(14798,6), (27289626,6), (29389696,6)] [] (by decide +kernel) (ball_cons lower3 (ball_cons lower48 (ball_cons lower51 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower53 : SubRefute 27290432 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower54 : SubRefute 32538592 7 := check_regular [(15744480,7), (27290432,6)] [] (by decide +kernel) (ball_cons lower42 (ball_cons lower53 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower55 : SubRefute 28340064 6 := check_regular [(11545952,6), (27290432,6)] [] (by decide +kernel) (ball_cons lower40 (ball_cons lower53 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower56 : SubRefute 30439328 6 := check_regular [(13645216,6), (29389696,6)] [] (by decide +kernel) (ball_cons lower41 (ball_cons lower51 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower57 : SubRefute 30439357 6 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower58 : SubRefute 26240825 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower59 : SubRefute 27290458 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower60 : SubRefute 29389724 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower61 : SubRefute 30409661 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower62 : SubRefute 32506879 6 := check_regular [(30409661,6)] [] (by decide +kernel) (ball_cons lower61 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower63 : SubRefute 32537631 6 := check_regular [(14694414,6)] [] (by decide +kernel) (ball_cons lower38 ball_nil)
def iw64 : List W := [
  ⟨0x1f, 0xfffff, 0x1c0701c0701c0701c0701c07, 0xfe3f8, 0x1c0701c0701c0701c07fe3f8, 0x1040000000000040000000000001040041000001000000000, 0x0, 0x1040000000000040000000000001040041000001000000000⟩,
  ⟨0x3e0, 0xfffff00000, 0xe0380e0380e0380e0380e038, 0xf1fc700000, 0xe0380e0380e038f1fc70e038, 0x1000000040001000000000000001000040000000000000, 0x0, 0x1000000040001000000000000001000040000000000000⟩,
  ⟨0x7c00, 0xfffff0000000000, 0x701c0701c0701c0701c0701c0, 0x8fe3f0000000000, 0x701c0701c08fe3f701c0701c0, 0x40000000000000001000000000000000000000000000000000000, 0x0, 0x40000000000000001000000000000000000000000000000000000⟩,
  ⟨0x1f00000, 0xffffffffff000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff000000000000000, 0x7fdff7fdff802008020080200, 0x1040000041041000000000000000000000000001040041000000, 0x0, 0x1040000041041000000000000000000000000001040041000000⟩,
  ⟨0x100421, 0x3ff003ff00000003ff, 0x200802008020080200802008, 0x3f7003f700000003f7, 0x2008023f7023f702008023f7, 0x1000001040000000000041000000001041000000000000040000, 0x0, 0x1000001040000000000041000000001041000000000000040000⟩,
  ⟨0x200842, 0xffc0000000003ffffc00, 0x1004010040100401004010040, 0xefc0000000003bfefc00, 0x10040efc4010040103bfefc40, 0x40041000001000000000040040041001000040000000000000000, 0x0, 0x40041000001000000000040040041001000040000000000000000⟩,
  ⟨0x401084, 0x3ff0000000000ffc0000000, 0x2048120481204812048120481, 0x37e0000000000df80000000, 0x2077e2048120481df88120481, 0x40000040000000001041000000041001041000000001000, 0x0, 0x40000040000000001041000000041001041000000001000⟩,
  ⟨0x802108, 0xffc000000000000, 0x84a1284a1284a1284a1284a12, 0x7b4000000000000, 0x84a1284a127b61284a1284a12, 0x1000000000001000040000000000040000000040, 0x0, 0x1000000000001000040000000000040000000040⟩,
  ⟨0x1004210, 0xffc0000000000000000000000, 0x4912449124491244912449124, 0xb6c0000000000000000000000, 0xb6d2449124491244912449124, 0x1041041041000041000000001040000000000000001000001, 0x0, 0x1041041041000041000000001040000000000000001000001⟩]
abbrev search64 (s : St) : Bool := !noptF 32538623 24126659 8411964 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states64 : List St := (iw64.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38a28a28e38e38a28a38e38a28a28a1861861860 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e38e38e38a28a28e38e38a28a38e38a28a28a1861861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata64 : checkNode 32538623 24126659 8411964 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x8e38e38e38e38e38a28a28e38e38a28a38e38a28a28a1861861860 9 [(15744495,9), (24141559,8), (28340091,8), (31488990,8), (15855,8), (32767,8), (32538592,8), (24311,7), (28539,7), (28339227,7), (28340064,7), (30439328,7), (27289626,6), (27290432,6), (29389696,6), (7347431,7), (13645229,7), (30439357,7), (19943027,6), (26240825,6), (27290458,6), (29389724,6), (15744015,7), (15744480,7), (32506879,7), (32537631,7), (7399,6), (11627,6), (13741,6), (14798,6), (14694414,6), (11545952,6), (13645216,6), (30653,6), (31710,6), (30409661,6)] iw64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part64_0 : ((states64.drop 0).take 1).all search64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part64_1 : ((states64.drop 1).take 1).all search64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part64_2 : ((states64.drop 2).take 1).all search64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part64_3 : ((states64.drop 3).take 1).all search64 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part64_4 : (states64.drop 4).all search64 = true := by decide +kernel
lemma closed64 : states64.all search64 = true := by
  apply all_first states64 search64 1 part64_0
  apply all_next states64 search64 1 1 part64_1
  apply all_next states64 search64 2 1 part64_2
  apply all_next states64 search64 3 1 part64_3
  exact part64_4
lemma lower64 : SubRefute 32538623 9 := prove_submat metadata64 (ball_cons lower45 (ball_cons lower47 (ball_cons lower50 (ball_cons lower52 (ball_cons lower4 (ball_cons lower30 (ball_cons lower54 (ball_cons lower10 (ball_cons lower16 (ball_cons lower49 (ball_cons lower55 (ball_cons lower56 (ball_cons lower48 (ball_cons lower53 (ball_cons lower51 (ball_cons lower43 (ball_cons lower44 (ball_cons lower57 (ball_cons lower46 (ball_cons lower58 (ball_cons lower59 (ball_cons lower60 (ball_cons lower39 (ball_cons lower42 (ball_cons lower62 (ball_cons lower63 (ball_cons lower0 (ball_cons lower1 (ball_cons lower2 (ball_cons lower3 (ball_cons lower38 (ball_cons lower40 (ball_cons lower41 (ball_cons lower21 (ball_cons lower26 (ball_cons lower61 ball_nil)))))))))))))))))))))))))))))))))))) closed64
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower65 : SubRefute 16236015 9 := check_regular [(507375,9), (15744495,9)] [] (by decide +kernel) (ball_cons lower9 (ball_cons lower45 ball_nil))
def iw66 : List W := [
  ⟨0x1d, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x0, 0x0, 0x0⟩,
  ⟨0x3a0, 0xff00, 0x3838383838383838, 0xc700, 0x383838383838c738, 0x0, 0x0, 0x0⟩,
  ⟨0xe8000, 0xffffff0000, 0x4040404040404040, 0xbfbfbf0000, 0x404040bfbfbf4040, 0x40, 0x0, 0x40⟩,
  ⟨0x1d00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x1, 0x0, 0x1⟩,
  ⟨0x108021, 0xff0000ff00ff, 0x808080808080808, 0xf70000f700f7, 0x808f70808f708f7, 0x0, 0x0, 0x0⟩,
  ⟨0x420084, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0xff00000000, 0x9292929292929292, 0x6d00000000, 0x9292926d92929292, 0x0, 0x0, 0x0⟩,
  ⟨0x1080210, 0xff00000000000000, 0x6464646464646464, 0x9b00000000000000, 0x9b64646464646464, 0x0, 0x0, 0x0⟩]
abbrev search66 (s : St) : Bool := !noptF 31359933 22446209 8913724 0xffffffffffffffff 0x820 8 s.ls s.pz s.ws
abbrev states66 : List St := (iw66.sublists.filter (okRoot 0xffffffffffffffff 0x820 0x8a2 8)).map (fun l => ⟨0, Nat.sub 0x8a2 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata66 : checkNode 31359933 22446209 8913724 0xffffffffffffffff 0x820 0x8a2 8 [(951229,6), (30409661,6)] iw66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_0 : ((states66.drop 0).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_3 : ((states66.drop 3).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_6 : ((states66.drop 6).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_9 : ((states66.drop 9).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_12 : ((states66.drop 12).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_15 : ((states66.drop 15).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_18 : ((states66.drop 18).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_21 : ((states66.drop 21).take 3).all search66 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part66_24 : (states66.drop 24).all search66 = true := by decide +kernel
lemma closed66 : states66.all search66 = true := by
  apply all_first states66 search66 3 part66_0
  apply all_next states66 search66 3 3 part66_3
  apply all_next states66 search66 6 3 part66_6
  apply all_next states66 search66 9 3 part66_9
  apply all_next states66 search66 12 3 part66_12
  apply all_next states66 search66 15 3 part66_15
  apply all_next states66 search66 18 3 part66_18
  apply all_next states66 search66 21 3 part66_21
  exact part66_24
lemma lower66 : SubRefute 31359933 8 := prove_submat metadata66 (ball_cons lower22 (ball_cons lower61 ball_nil)) closed66
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower67 : SubRefute 30306304 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower68 : SubRefute 31388672 6 := check_regular [(30306304,6)] [] (by decide +kernel) (ball_cons lower67 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower69 : SubRefute 30306332 6 := check_regular [(30306304,6)] [] (by decide +kernel) (ball_cons lower67 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower70 : SubRefute 31359005 5 := check_regular [] [] (by decide +kernel) ball_nil
def iw71 : List W := [
  ⟨0x1d, 0x7f, 0x70e1c3870e1c387, 0x78, 0x70e1c3870e1c3f8, 0x1, 0x0, 0x1⟩,
  ⟨0x7400, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0x1000, 0x0, 0x1000⟩,
  ⟨0xe8000, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0x1fc000fe03fff, 0x0, 0x1fc000fe03fff, 0x1fc000fe03fff, 0x40, 0x0, 0x40⟩,
  ⟨0x421004, 0xfe0007f0000000, 0x912244891224489, 0xec000760000000, 0x9ec244f61224489, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0x3f8001fc000, 0x42850a142850a142, 0x1e8000f4000, 0x428509ec284f6142, 0x0, 0x0, 0x0⟩,
  ⟨0x1084010, 0x7f00000000000000, 0x3468d1a3468d1a34, 0x4b00000000000000, 0x4b68d1a3468d1a34, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower71 : SubRefute 31388701 7 := check_regular [(31388672,7), (30306332,7), (31359005,6)] iw71 (by decide +kernel) (ball_cons lower68 (ball_cons lower69 (ball_cons lower70 ball_nil)))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower72 : SubRefute 31389600 7 := check_regular [(30439328,7), (31388672,7)] [] (by decide +kernel) (ball_cons lower56 (ball_cons lower68 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower73 : SubRefute 14071213 7 := check_regular [(439725,7), (13645216,6)] [] (by decide +kernel) (ball_cons lower7 (ball_cons lower41 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower74 : SubRefute 30307228 7 := check_regular [(30306332,7), (29389696,6)] [] (by decide +kernel) (ball_cons lower69 (ball_cons lower51 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower75 : SubRefute 14071200 6 := check_regular [(13645216,6)] [] (by decide +kernel) (ball_cons lower41 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower76 : SubRefute 30307200 6 := check_regular [(29389696,6), (30306304,6)] [] (by decide +kernel) (ball_cons lower51 (ball_cons lower67 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower77 : SubRefute 30438400 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower78 : SubRefute 27060000 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower79 : SubRefute 27060025 6 := check_regular [(27060000,6), (26240825,6)] [] (by decide +kernel) (ball_cons lower78 (ball_cons lower58 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower80 : SubRefute 22730400 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower81 : SubRefute 439712 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower82 : SubRefute 26240800 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower83 : SubRefute 27059200 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower84 : SubRefute 13728 3 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower85 : SubRefute 13644800 3 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower86 : SubRefute 26240000 3 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower87 : SubRefute 29388800 3 := check_regular [] [] (by decide +kernel) ball_nil
def iw88 : List W := [
  ⟨0x1d, 0x3ff, 0x1c0701c0701c0701c0701c07, 0x3f8, 0x1c0701c0701c0701c0701ff8, 0x1041041041041041000001040001041001040000000041040000, 0x0, 0x1041041041041041000001040001041001040000000041040000⟩,
  ⟨0x3a0, 0xffc00, 0xe0380e0380e0380e0380e038, 0xf1c00, 0xe0380e0380e0380e038f1c38, 0x1041001000000000000001000001000000001000000040001000, 0x0, 0x1041001000000000000001000001000000001000000040001000⟩,
  ⟨0x7400, 0xfffff00000, 0x300c0300c0300c0300c0300c0, 0xcff3f00000, 0x300c0300c0300c0cff3f300c0, 0x1, 0x0, 0x1⟩,
  ⟨0xe8000, 0x3fffffff0000000000, 0x4010040100401004010040100, 0x2ffbfeff0000000000, 0x40100402ffbfeff4010040100, 0x1041040040000000041001001040041040000040000001000000, 0x0, 0x1041040040000000041001001040041040000040000001000000⟩,
  ⟨0x1d00000, 0xfffffffc00000000000000000, 0x8020080200802008020080200, 0x7fdff7fc00000000000000000, 0x7fdff7fe00802008020080200, 0x40000040001041000000000041000000040000001000000000040, 0x0, 0x40000040001041000000000041000000040000001000000000040⟩,
  ⟨0x108421, 0xffc00003ff003ff003ff, 0x200802008020080200802008, 0xfdc00003f7003f7003f7, 0x2008fdc08023f7023f7023f7, 0x1000000001000000040000000001040001001000040000000000, 0x0, 0x1000000001000000040000000001040001001000040000000000⟩,
  ⟨0x421084, 0x3ff00000ffc0000000ffc00, 0x1044110441104411044110441, 0x3be00000ef80000000ef800, 0x107be10441ef84110441ef841, 0x40001040000040001040000000000000000000000000000000, 0x0, 0x40001040000040001040000000000000000000000000000000⟩,
  ⟨0x842108, 0x3ff00000ffc0000000, 0x84a1284a1284a1284a1284a12, 0x1ed000007b40000000, 0x84a12849ed84a127b61284a12, 0x40000000000040001000000000000000000000000000000000000, 0x0, 0x40000000000040001000000000000000000000000000000000000⟩,
  ⟨0x1084210, 0xffc0000000000000000000000, 0x691a4691a4691a4691a4691a4, 0x96c0000000000000000000000, 0x96da4691a4691a4691a4691a4, 0x40001040000001000000000000000001040040041001000000000, 0x0, 0x40001040000001000000000000000001040040041001000000000⟩]
abbrev search88 (s : St) : Bool := !noptF 31389629 22455425 8934204 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9 s.ls s.pz s.ws
abbrev states88 : List St := (iw88.sublists.filter (okRoot 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9259659649249248e38e38a48e38a38e38e28a28a28618a2861860 9)).map (fun l => ⟨0, Nat.sub 0x9259659649249248e38e38a48e38a38e38e28a28a28618a2861860 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata88 : checkNode 31389629 22455425 8934204 0xfffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9259659649249248e38e38a48e38a38e38e28a28a28618a2861860 9 [(31359933,9), (980925,8), (31388701,8), (31389600,8), (30439328,7), (31388672,7), (14071213,8), (30307228,8), (439725,7), (13645229,7), (30306332,7), (14071200,7), (30307200,7), (13741,6), (13645216,6), (29389696,6), (30306304,6), (30439357,7), (30653,6), (980896,6), (30438400,5), (27060025,7), (26240825,6), (29389724,6), (22730400,6), (27060000,6), (439712,5), (710304,5), (947072,5), (26240800,5), (27059200,5), (13728,4), (13644800,4), (26240000,4), (29388800,4), (169125,5)] iw88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part88_0 : ((states88.drop 0).take 1).all search88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part88_1 : ((states88.drop 1).take 1).all search88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part88_2 : ((states88.drop 2).take 1).all search88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part88_3 : ((states88.drop 3).take 1).all search88 = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma part88_4 : (states88.drop 4).all search88 = true := by decide +kernel
lemma closed88 : states88.all search88 = true := by
  apply all_first states88 search88 1 part88_0
  apply all_next states88 search88 1 1 part88_1
  apply all_next states88 search88 2 1 part88_2
  apply all_next states88 search88 3 1 part88_3
  exact part88_4
lemma lower88 : SubRefute 31389629 9 := prove_submat metadata88 (ball_cons lower66 (ball_cons lower25 (ball_cons lower71 (ball_cons lower72 (ball_cons lower56 (ball_cons lower68 (ball_cons lower73 (ball_cons lower74 (ball_cons lower7 (ball_cons lower44 (ball_cons lower69 (ball_cons lower75 (ball_cons lower76 (ball_cons lower2 (ball_cons lower41 (ball_cons lower51 (ball_cons lower67 (ball_cons lower57 (ball_cons lower21 (ball_cons lower23 (ball_cons lower77 (ball_cons lower79 (ball_cons lower58 (ball_cons lower60 (ball_cons lower80 (ball_cons lower78 (ball_cons lower81 (ball_cons lower14 (ball_cons lower24 (ball_cons lower82 (ball_cons lower83 (ball_cons lower84 (ball_cons lower85 (ball_cons lower86 (ball_cons lower87 (ball_cons lower36 ball_nil)))))))))))))))))))))))))))))))))))) closed88
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower89 : SubRefute 33522687 8 := check_regular [(31359933,9)] [] (by decide +kernel) (ball_cons lower66 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower90 : SubRefute 15153166 6 := check_regular [(14694414,6)] [] (by decide +kernel) (ball_cons lower38 ball_nil)
def iw91 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c6318c63, 0x39c, 0xc6318c6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xffc00, 0x318c6318c6318c, 0x9cc00, 0x318c6318c9cd8c, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xfffff00000, 0x0, 0xfffff00000, 0xfffff00000, 0x1, 0x0, 0x1⟩,
  ⟨0xf00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0x0, 0x0, 0x0⟩,
  ⟨0x108401, 0x1f0001f07c1f, 0x0, 0x1f0001f07c1f, 0x1f0001f07c1f, 0x40, 0x0, 0x40⟩,
  ⟨0x210802, 0x3e0003e0003e0, 0x10842108421084, 0x3600036000360, 0x13642136421364, 0x0, 0x0, 0x0⟩,
  ⟨0x421004, 0x7c0007c0000000, 0x25294a5294a529, 0x58000580000000, 0x59294d9294a529, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xf8000f8000, 0x4a5294a5294a52, 0x6800068000, 0x4a526ca526ca52, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower91 : SubRefute 16235535 7 := check_regular [(15744015,7), (15153166,7)] iw91 (by decide +kernel) (ball_cons lower39 (ball_cons lower90 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower92 : SubRefute 28141568 5 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower93 : SubRefute 28141594 6 := check_regular [(27289626,6), (28141568,6)] [] (by decide +kernel) (ball_cons lower48 (ball_cons lower92 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower94 : SubRefute 33553439 8 := check_regular [(16235535,8), (28141594,7)] [] (by decide +kernel) (ball_cons lower91 (ball_cons lower93 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower95 : SubRefute 11906400 6 := check_regular [(11545952,6)] [] (by decide +kernel) (ball_cons lower40 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower96 : SubRefute 236768 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower97 : SubRefute 473536 4 := check_regular [] [] (by decide +kernel) ball_nil
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower98 : SubRefute 15153152 4 := check_regular [] [] (by decide +kernel) ball_nil
def iw99 : List W := [
  ⟨0x1e0, 0x3ff, 0xc6318c6318c63, 0x39c, 0xc6318c6318f9c, 0x1000000000, 0x0, 0x1000000000⟩,
  ⟨0x3c00, 0xffc00, 0x318c6318c6318c, 0x9cc00, 0x318c6318c9cd8c, 0x0, 0x0, 0x0⟩,
  ⟨0x78000, 0xfffff00000, 0x0, 0xfffff00000, 0xfffff00000, 0x1, 0x0, 0x1⟩,
  ⟨0xf00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0x41040000, 0x0, 0x41040000⟩,
  ⟨0x108420, 0x1f0001f07c00, 0x4210842108421, 0x1e0001e07800, 0x43e0843e0f821, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x210840, 0x3e0003e00001f, 0x10842108421084, 0x360003600001b, 0x1364213642109b, 0x1000, 0x0, 0x1000⟩,
  ⟨0x421080, 0x7c0007c00003e0, 0x21084210842108, 0x5c0005c00002e0, 0x5d0845d08422e8, 0x40, 0x0, 0x40⟩,
  ⟨0x842100, 0xf8000f8000, 0x4a5294a5294a52, 0x6800068000, 0x4a526ca526ca52, 0x1000000, 0x0, 0x1000000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower99 : SubRefute 16236000 7 := check_regular [(15744480,7), (11906400,7), (14071200,7), (507360,6), (236768,5), (473536,5), (15153152,5)] iw99 (by decide +kernel) (ball_cons lower42 (ball_cons lower95 (ball_cons lower75 (ball_cons lower33 (ball_cons lower96 (ball_cons lower97 (ball_cons lower98 ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower100 : SubRefute 28142400 6 := check_regular [(27290432,6), (28141568,6)] [] (by decide +kernel) (ball_cons lower53 (ball_cons lower92 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower101 : SubRefute 33554400 8 := check_regular [(16236000,8), (28142400,7)] [] (by decide +kernel) (ball_cons lower99 (ball_cons lower100 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower102 : SubRefute 24895223 8 := check_regular [(777975,8), (24141559,8)] [] (by decide +kernel) (ball_cons lower15 (ball_cons lower47 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower103 : SubRefute 29224827 8 := check_regular [(913275,8), (28339227,7)] [] (by decide +kernel) (ball_cons lower20 (ball_cons lower49 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower104 : SubRefute 32472030 8 := check_regular [(1014750,8), (31488990,8)] [] (by decide +kernel) (ball_cons lower29 (ball_cons lower52 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower105 : SubRefute 29223936 6 := check_regular [(28141568,6)] [] (by decide +kernel) (ball_cons lower92 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower106 : SubRefute 29223963 7 := check_regular [(28339227,7), (29223936,7)] [] (by decide +kernel) (ball_cons lower49 (ball_cons lower105 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower107 : SubRefute 32471070 7 := check_regular [(15153166,7), (28141594,7)] [] (by decide +kernel) (ball_cons lower90 (ball_cons lower93 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower108 : SubRefute 29224800 7 := check_regular [(28340064,7), (29223936,7)] [] (by decide +kernel) (ball_cons lower55 (ball_cons lower105 ball_nil))
def iw109 : List W := [
  ⟨0x1f, 0x3fffff, 0x380700e01c0380700e01c0380700e01c03807, 0x3fc7f8, 0x380700e01c0380700e01c0380700e01ffc7f8, 0x40041040000000000000000000001000000000000000, 0x0, 0x40041040000000000000000000001000000000000000⟩,
  ⟨0x3e0, 0xfffffc00000, 0x1c0380700e01c0380700e01c0380700e01c038, 0xf8ff1c00000, 0x1c0380700e01c0380700e01c038f8ff1c1c038, 0x41000000000000001041040000000000000000040000000000000, 0x0, 0x41000000000000001041040000000000000000040000000000000⟩,
  ⟨0x7c00, 0x3fffff00000000000, 0xe01c0380700e01c0380700e01c0380700e01c0, 0x31fe3f00000000000, 0xe01c0380700e01c03807031fe3f380700e01c0, 0x1001000000000, 0x0, 0x1001000000000⟩,
  ⟨0xf8000, 0x3ffffffffffc0000000000000000, 0x100200400801002004008010020040080100200, 0x2ffdffbff7fc0000000000000000, 0x100200400802ffdffbff7fd0020040080100200, 0x41041000041000000000001041000000000000000040040000040, 0x0, 0x41041000041000000000001041000000000000000040040000040⟩,
  ⟨0x1f00000, 0x3ffffffffffc000000000000000000000000000, 0x200400801002004008010020040080100200400, 0x1ffbff7feffc000000000000000000000000000, 0x1ffbff7feffe004008010020040080100200400, 0x41000001000000000000000041041000000000040001000001, 0x0, 0x41000001000000000000000041041000000000040001000001⟩,
  ⟨0x108421, 0x1ffc00000001ffc007ff000000007ff, 0x4008010020040080100200400801002004008, 0x1fdc00000001fdc007f7000000007f7, 0x4008011fdc04008011fdc047f7010020047f7, 0x40000000001000001000040000040000000000000000000, 0x0, 0x40000000001000001000040000040000000000000000000⟩,
  ⟨0x210842, 0xffe00000000ffe00000000001fffff800, 0x20040080100200400801002004008010020040, 0xf7e00000000f7e00000000001effdf800, 0x20040f7e10020040f7e10020040081effdf840, 0x41000040000040000000001000000000000001000040000, 0x0, 0x41000040000040000000001000000000000001000040000⟩,
  ⟨0x421084, 0x7ff000000007ff00000000000ffe00000000, 0x40881102204408811022044088110220440881, 0x77e0000000077e00000000000efc00000000, 0x40f7e10220440f7e10220440881efc20440881, 0x40040000000001000001000040000040001000000000000000000, 0x0, 0x40040000000001000001000040000040001000000000000000000⟩,
  ⟨0x842108, 0x3ff800000003ff80000000000000, 0x20941282504a0941282504a0941282504a09412, 0x1f6800000001f680000000000000, 0x209412825049f6c12825049f6c1282504a09412, 0x1000000000000000000001000001000040000000000000000, 0x0, 0x1000000000000000000001000001000040000000000000000⟩,
  ⟨0x1084210, 0x3ff800000000000000000000000000000000000, 0x192324648c9192324648c9192324648c9192324, 0x26d800000000000000000000000000000000000, 0x26db24648c9192324648c9192324648c9192324, 0x1000001000000040000040000000000000000000040041001000, 0x0, 0x1000001000000040000040000000000000000000040041001000⟩]
abbrev search109 (s : St) : Bool := !noptF 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 11 s.ls s.pz s.ws
abbrev states109 : List St := (iw109.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e38e38e38e38a28a28a28e28a2861861 11)).map (fun l => ⟨0, Nat.sub 0x9249248e38e38e38e38e38e38e38e38e38a28a28a28e28a2861861 (sumC l), l⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma metadata109 : checkNode 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 0x9249248e38e38e38e38e38e38e38e38e38a28a28a28e28a2861861 11 [(1048575,10), (32538623,10), (16236015,10), (31389629,10), (507375,9), (15744495,9), (31359933,9), (15855,8), (33522687,9), (33553439,9), (33554400,9), (24895223,9), (29224827,9), (32472030,9), (777975,8), (913275,8), (980925,8), (1014750,8), (24141559,8), (28340091,8), (31488990,8), (16235535,8), (29223963,8), (31388701,8), (32471070,8), (16236000,8), (29224800,8), (31389600,8), (32767,8), (32538592,8), (14071213,8), (30307228,8), (24311,7), (28539,7), (15744015,7), (28339227,7)] iw109 = true := by decide +kernel
def root109_5 : List St := (states109.drop 5).take 1
def kids109_5 := (root109_5).flatMap (kidsL 33554431 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root109_31 : List St := (states109.drop 31).take 1
def kids109_31 := (root109_31).flatMap (kidsL 33554431 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root109_34 : List St := (states109.drop 34).take 1
def kids109_34 := (root109_34).flatMap (kidsL 33554431 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
def root109_35 : List St := (states109.drop 35).take 1
def kids109_35 := (root109_35).flatMap (kidsL 33554431 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10)
abbrev smallSearch109 (s : St) := !noptF 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 s.ls s.pz s.ws
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children109_5 : kids109_5.all smallSearch109 = true := by
  apply all_first kids109_5 smallSearch109 2 (by decide +kernel)
  iterate 25 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part109_5 : (root109_5).all search109 = true :=
  expand_refute 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root109_5) (by decide +kernel) children109_5

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children109_31 : kids109_31.all smallSearch109 = true := by
  apply all_first kids109_31 smallSearch109 2 (by decide +kernel)
  iterate 24 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part109_31 : (root109_31).all search109 = true :=
  expand_refute 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root109_31) (by decide +kernel) children109_31

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children109_34 : kids109_34.all smallSearch109 = true := by
  apply all_first kids109_34 smallSearch109 2 (by decide +kernel)
  iterate 19 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part109_34 : (root109_34).all search109 = true :=
  expand_refute 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root109_34) (by decide +kernel) children109_34

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma children109_35 : kids109_35.all smallSearch109 = true := by
  apply all_first kids109_35 smallSearch109 2 (by decide +kernel)
  iterate 37 apply nextChunk 2 (by decide +kernel)
  exact (by decide +kernel)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma part109_35 : (root109_35).all search109 = true :=
  expand_refute 33554431 24618179 8936252 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 (root109_35) (by decide +kernel) children109_35

set_option maxRecDepth 180000 in
lemma hb0 : rawRefute rb0 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb1 : rawRefute rb0 28141568 6 := inferred_bank [(25190400,4)] [] (ball_cons hb0 ball_nil)
def hw2 : List W := [
  ⟨0x1a, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x6800, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0xd0000, 0xfff000, 0x410410410, 0xbef000, 0x410bef410, 0x0, 0x0, 0x0⟩,
  ⟨0x210802, 0x3f03f03f, 0x104104104, 0x3b03b03b, 0x13b13b13b, 0x0, 0x0, 0x0⟩,
  ⟨0x842008, 0xfc0fc0, 0x861861861, 0x780780, 0x8617a17a1, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb2 : rawRefute rb0 28141594 8 := inferred_bank [(28141568,7)] hw2 (ball_cons hb1 ball_nil)
set_option maxRecDepth 180000 in
lemma hb3 : rawRefute rb1 25952256 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb4 : rawRefute rb1 743446 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb5 : rawRefute rb1 1013790 6 := inferred_bank [(743446,5)] [] (ball_cons hb4 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb6 : rawRefute rb1 32440350 6 := inferred_bank [(25952256,4)] [] (ball_cons hb3 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb7 : rawRefute rb1 32471040 6 := inferred_bank [(25952256,4)] [] (ball_cons hb3 ball_nil)
set_option maxRecDepth 180000 in
lemma hb8 : rawRefute rb1 32440320 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb9 : rawRefute rb1 28114970 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb10 : rawRefute rb1 30277660 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb11 : rawRefute rb1 25952280 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb12 : rawRefute rb1 28114944 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb13 : rawRefute rb1 30277632 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb14 : rawRefute rb1 23812118 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb15 : rawRefute rb1 25976856 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb16 : rawRefute rb1 946204 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb17 : rawRefute rb1 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb18 : rawRefute rb1 25976832 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb19 : rawRefute rb1 31488030 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb20 : rawRefute rb1 10823690 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb21 : rawRefute rb1 12988428 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb22 : rawRefute rb1 473102 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb23 : rawRefute rb1 337930 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb24 : rawRefute rb1 10823680 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb25 : rawRefute rb1 12988416 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb26 : rawRefute rb1 25190424 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb27 : rawRefute rb1 27289600 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb28 : rawRefute rb1 983070 3 := empty_bank
def hw29 : List W := [
  ⟨0x1e, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x1040041001000000001040000000000041001001001040000001, 0x0, 0x1040041001000000001040000000000041001001001040000001⟩,
  ⟨0x7800, 0xff00, 0x3838383838383838, 0xc700, 0x383838383838c738, 0x40000000000000000000000000000000041040040041001000001, 0x0, 0x40000000000000000000000000000000041040040041001000001⟩,
  ⟨0x1e00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x40000000040040000000001041000000000000000000000000040, 0x0, 0x40000000040040000000001041000000000000000000000000040⟩,
  ⟨0x210802, 0xff0000ff00ff, 0x808080808080808, 0xf70000f700f7, 0x808f70808f708f7, 0x1001040000001000001041000040000040041040000000040001, 0x0, 0x1001040000001000001041000040000040041040000000040001⟩,
  ⟨0x421004, 0xff0000ff000000, 0x1111111111111111, 0xee0000ee000000, 0x11ee1111ee111111, 0x41001040000040001040040040040001040001040000001001, 0x0, 0x41001040000040001040040040040001040001040000001001⟩,
  ⟨0x842008, 0xff0000ff00, 0x8282828282828282, 0x7d00007d00, 0x8282827d82827d82, 0x1001000000000000000000000000, 0x0, 0x1001000000000000000000000000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb29 : rawRefute rb1 32471070 9 := by
  apply check_bank [(25952256,4), (1013790,7), (28141594,7), (30306332,7), (32440350,7), (32471040,7), (32440320,6), (28114970,6), (28141568,6), (30277660,6), (30306304,6), (25952280,5), (28114944,5), (30277632,5), (15153166,7), (27289626,6), (23812118,6), (25976856,5), (743446,5), (878618,5), (946204,5), (25190400,4), (25976832,4), (14694414,6), (31488030,6), (10823690,5), (12988428,5), (473102,5), (15153152,5), (337930,4), (10823680,4), (12988416,4), (25190424,4), (27289600,4), (29388800,4), (983070,4)] hw29 (by decide +kernel)
  exact (ball_cons hb3 (ball_cons hb5 (ball_cons (from_global lower93) (ball_cons (from_global lower69) (ball_cons hb6 (ball_cons hb7 (ball_cons hb8 (ball_cons hb9 (ball_cons (from_global lower92) (ball_cons hb10 (ball_cons (from_global lower67) (ball_cons hb11 (ball_cons hb12 (ball_cons hb13 (ball_cons (from_global lower90) (ball_cons (from_global lower48) (ball_cons hb14 (ball_cons hb15 (ball_cons hb4 (ball_cons (from_global lower18) (ball_cons hb16 (ball_cons hb17 (ball_cons hb18 (ball_cons (from_global lower38) (ball_cons hb19 (ball_cons hb20 (ball_cons hb21 (ball_cons hb22 (ball_cons (from_global lower98) (ball_cons hb23 (ball_cons hb24 (ball_cons hb25 (ball_cons hb26 (ball_cons hb27 (ball_cons (from_global lower87) (ball_cons hb28 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb30 : rawRefute rb2 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb31 : rawRefute rb2 27289626 6 := inferred_bank [(25190400,4)] [] (ball_cons hb30 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb32 : rawRefute rb2 28141594 7 := inferred_bank [(27289626,7)] [] (ball_cons hb31 ball_nil)
set_option maxRecDepth 180000 in
lemma hb33 : rawRefute rb2 10250 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb34 : rawRefute rb2 12595200 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb35 : rawRefute rb2 14694414 6 := inferred_bank [(10250,4), (12595200,4)] [] (ball_cons hb33 (ball_cons hb34 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb36 : rawRefute rb2 15153166 7 := inferred_bank [(14694414,7)] [] (ball_cons hb35 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb37 : rawRefute rb2 1013790 6 := inferred_bank [(10250,4)] [] (ball_cons hb33 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb38 : rawRefute rb32 31488030 6 := inferred_bank [(14694414,7)] [] (ball_cons (from_bank hb35) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb39 : rawRefute rb2 32471040 6 := inferred_bank [(25190400,4)] [] (ball_cons hb30 ball_nil)
set_option maxRecDepth 180000 in
lemma hb40 : rawRefute rb2 25190424 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb41 : rawRefute rb2 10823690 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb42 : rawRefute rb2 12988428 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb43 : rawRefute rb2 32440320 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb44 : rawRefute rb2 337930 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb45 : rawRefute rb2 10496010 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb46 : rawRefute rb2 10823680 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb47 : rawRefute rb2 12595212 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb48 : rawRefute rb2 12988416 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb49 : rawRefute rb2 28114944 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb50 : rawRefute rb2 30277632 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb51 : rawRefute rb2 25976856 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb52 : rawRefute rb32 29388828 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb53 : rawRefute rb2 10496000 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb54 : rawRefute rb2 25952256 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb55 : rawRefute rb32 26650 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb56 : rawRefute rb2 25976832 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb57 : rawRefute rb2 27289600 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb58 : rawRefute rb2 32440350 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb59 : rawRefute rb2 473102 4 := empty_bank
def hw60 : List W := [
  ⟨0x1e, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x40001041001041000000041040040001000040041040000000000, 0x0, 0x40001041001041000000041040040001000040041040000000000⟩,
  ⟨0xf0000, 0xffffff0000, 0x4040404040404040, 0xbfbfbf0000, 0x404040bfbfbf4040, 0x1040040041041000000001001000000041000001000040001, 0x0, 0x1040040041041000000001001000000041000001000040001⟩,
  ⟨0x1e00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x1000000040000040040000000000040000000000000001000000, 0x0, 0x1000000040000040040000000000040000000000000001000000⟩,
  ⟨0x210802, 0xff0000ff00ff, 0x808080808080808, 0xf70000f700f7, 0x808f70808f708f7, 0x1001001040001001040041000000040041040000040000000, 0x0, 0x1001001040001001040041000000040041040000040000000⟩,
  ⟨0x421004, 0xff0000ff000000, 0x1111111111111111, 0xee0000ee000000, 0x11ee1111ee111111, 0x41041001040041001000041040001041001000000000041, 0x0, 0x41041001040041001000041040001041001000000000041⟩,
  ⟨0x842008, 0xff0000ff00, 0x8282828282828282, 0x7d00007d00, 0x8282827d82827d82, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb60 : rawRefute rb2 32471070 9 := by
  apply check_bank [(27289626,7), (28141594,8), (15153166,8), (14694414,7), (1013790,7), (30306332,7), (31488030,7), (32471040,7), (28141568,6), (30306304,6), (25190424,5), (25190400,4), (10823690,6), (12988428,6), (32440320,6), (337930,5), (10496010,5), (10823680,5), (12595212,5), (12988416,5), (28114944,5), (30277632,5), (25976856,5), (878618,5), (29388828,5), (10250,4), (10496000,4), (12595200,4), (25952256,4), (26650,4), (25976832,4), (27289600,4), (29388800,4), (32440350,6), (473102,5), (15153152,5)] hw60 (by decide +kernel)
  exact (ball_cons hb31 (ball_cons hb32 (ball_cons hb36 (ball_cons hb35 (ball_cons hb37 (ball_cons (from_global lower69) (ball_cons (from_bank hb38) (ball_cons hb39 (ball_cons (from_global lower92) (ball_cons (from_global lower67) (ball_cons hb40 (ball_cons hb30 (ball_cons hb41 (ball_cons hb42 (ball_cons hb43 (ball_cons hb44 (ball_cons hb45 (ball_cons hb46 (ball_cons hb47 (ball_cons hb48 (ball_cons hb49 (ball_cons hb50 (ball_cons hb51 (ball_cons (from_global lower18) (ball_cons (from_bank hb52) (ball_cons hb33 (ball_cons hb53 (ball_cons hb34 (ball_cons hb54 (ball_cons (from_bank hb55) (ball_cons hb56 (ball_cons hb57 (ball_cons (from_global lower87) (ball_cons hb58 (ball_cons hb59 (ball_cons (from_global lower98) ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb61 : rawRefute rb3 165 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb62 : rawRefute rb3 12672 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb63 : rawRefute rb3 13741 6 := inferred_bank [(165,4), (12672,4)] [] (ball_cons hb61 (ball_cons hb62 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb64 : rawRefute rb3 439725 7 := inferred_bank [(13741,7)] [] (ball_cons hb63 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb65 : rawRefute rb3 30653 6 := inferred_bank [(13741,7)] [] (ball_cons hb63 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb66 : rawRefute rb3 951229 6 := inferred_bank [(165,4)] [] (ball_cons hb61 ball_nil)
def hw67 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x0, 0x0, 0x0⟩,
  ⟨0x7400, 0xffffc0000, 0x30180c06030180c0, 0x9fcfc0000, 0x30180c09fcfd80c0, 0x40000, 0x0, 0x40000⟩,
  ⟨0xe8000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1001, 0x0, 0x1001⟩,
  ⟨0x8421, 0x1ff007fc01ff, 0x201008040201008, 0x1f7007dc01f7, 0x2011f7047dc11f7, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3fe0000003fe00, 0x1048241209048241, 0x37c00000037c00, 0x1077c41209077c41, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0x7fc0000ff8000000, 0x482412090482412, 0x7b40000f68000000, 0x7b42412f68482412, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb67 : rawRefute rb3 980925 8 := by
  apply check_bank [(13741,7), (439725,8), (30653,7), (951229,7)] hw67 (by decide +kernel)
  exact (ball_cons hb63 (ball_cons hb64 (ball_cons hb65 (ball_cons hb66 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb68 : rawRefute rb3 13645229 7 := inferred_bank [(13741,7)] [] (ball_cons hb63 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb69 : rawRefute rb3 26240825 6 := inferred_bank [(25190400,4)] [] (ball_cons (from_bank hb17) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb70 : rawRefute rb3 29389724 6 := inferred_bank [(29389696,6)] [] (ball_cons (from_global lower51) ball_nil)
def hw71 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x1040000000, 0x0, 0x1040000000⟩,
  ⟨0x7400, 0xffffc0000, 0x30180c06030180c0, 0x9fcfc0000, 0x30180c09fcfd80c0, 0x0, 0x0, 0x0⟩,
  ⟨0x1d00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1001, 0x0, 0x1001⟩,
  ⟨0x100421, 0x1ff007fc01ff, 0x201008040201008, 0x1f7007dc01f7, 0x2011f7047dc11f7, 0x1001000000, 0x0, 0x1001000000⟩,
  ⟨0x401084, 0x3fe0000003fe00, 0x1048241209048241, 0x37c00000037c00, 0x1077c41209077c41, 0x40000, 0x0, 0x40000⟩,
  ⟨0x802108, 0xff8000000, 0x44a25128944a2512, 0x768000000, 0x44a251276c4a2512, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb71 : rawRefute rb3 30439357 8 := by
  apply check_bank [(13741,7), (13645229,8), (30653,7), (26240825,7), (29389724,7), (30439328,7), (29389696,6)] hw71 (by decide +kernel)
  exact (ball_cons hb63 (ball_cons hb68 (ball_cons hb65 (ball_cons hb69 (ball_cons hb70 (ball_cons (from_global lower56) (ball_cons (from_global lower51) ball_nil)))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb72 : rawRefute rb3 14071213 8 := inferred_bank [(13741,7)] [] (ball_cons hb63 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb73 : rawRefute rb3 27060025 7 := inferred_bank [(26240825,7)] [] (ball_cons hb69 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb74 : rawRefute rb3 27034425 6 := inferred_bank [(25952256,4)] [] (ball_cons (from_bank hb54) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb75 : rawRefute rb3 5412005 6 := inferred_bank [(165,4)] [] (ball_cons hb61 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb76 : rawRefute rb3 22730421 6 := empty_bank
set_option maxRecDepth 180000 in
lemma hb77 : rawRefute rb3 169125 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb78 : rawRefute rb3 405900 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb79 : rawRefute rb3 5248165 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb80 : rawRefute rb3 5406885 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb81 : rawRefute rb3 5412000 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb82 : rawRefute rb3 31358976 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb83 : rawRefute rb3 710325 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb84 : rawRefute rb3 947100 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb85 : rawRefute rb9 22042293 5 := empty_bank
def hw86 : List W := [
  ⟨0x1d, 0x3ff, 0x1c0701c0701c0701c0701c07, 0x3f8, 0x1c0701c0701c0701c0701ff8, 0x1000041041000000001001000041040000000001000000000000, 0x0, 0x1000041041000000001001000041040000000001000000000000⟩,
  ⟨0x7400, 0xfffff00000, 0x300c0300c0300c0300c0300c0, 0xcff3f00000, 0x300c0300c0300c0cff3f300c0, 0x40040000000000000000000040040000000000001000, 0x0, 0x40040000000000000000000040040000000000001000⟩,
  ⟨0xe8000, 0x3fffffff0000000000, 0x4010040100401004010040100, 0x2ffbfeff0000000000, 0x40100402ffbfeff4010040100, 0x40000001000001000000000000041001001001040000040000040, 0x0, 0x40000001000001000000000000041001001001040000040000040⟩,
  ⟨0x1d00000, 0xfffffffc00000000000000000, 0x8020080200802008020080200, 0x7fdff7fc00000000000000000, 0x7fdff7fe00802008020080200, 0x1041000000000041000000000000000000041040000001000001, 0x0, 0x1041000000000041000000000000000000041040000001000001⟩,
  ⟨0x108421, 0xffc00003ff003ff003ff, 0x200802008020080200802008, 0xfdc00003f7003f7003f7, 0x2008fdc08023f7023f7023f7, 0x40040000000040000040000040041000000000040000000000, 0x0, 0x40040000000040000040000040041000000000040000000000⟩,
  ⟨0x421084, 0x3ff00000ffc0000000ffc00, 0x1044110441104411044110441, 0x3be00000ef80000000ef800, 0x107be10441ef84110441ef841, 0x41000000001000000000, 0x0, 0x41000000001000000000⟩,
  ⟨0x842108, 0x3ff00000ffc0000000, 0x84a1284a1284a1284a1284a12, 0x1ed000007b40000000, 0x84a12849ed84a127b61284a12, 0x40001000001041001040000040000000000000000000000000000, 0x0, 0x40001000001041001040000040000000000000000000000000000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb86 : rawRefute rb3 31389629 10 := by
  apply check_bank [(980925,9), (30439357,9), (31359933,9), (14071213,9), (439725,8), (13645229,8), (27060025,8), (30307228,8), (31389600,8), (13741,7), (30653,7), (951229,7), (26240825,7), (27034425,7), (29389724,7), (30307200,7), (30439328,7), (29389696,6), (31388701,8), (5412005,7), (14071200,7), (30306332,7), (31388672,7), (22730421,7), (169125,6), (405900,6), (5248165,6), (5406885,6), (5412000,6), (31358976,6), (13645216,6), (30306304,6), (710325,6), (947100,6), (980896,6), (22042293,6)] hw86 (by decide +kernel)
  exact (ball_cons hb67 (ball_cons hb71 (ball_cons (from_global lower66) (ball_cons hb72 (ball_cons hb64 (ball_cons hb68 (ball_cons hb73 (ball_cons (from_global lower74) (ball_cons (from_global lower72) (ball_cons hb63 (ball_cons hb65 (ball_cons hb66 (ball_cons hb69 (ball_cons hb74 (ball_cons hb70 (ball_cons (from_global lower76) (ball_cons (from_global lower56) (ball_cons (from_global lower51) (ball_cons (from_global lower71) (ball_cons hb75 (ball_cons (from_global lower75) (ball_cons (from_global lower69) (ball_cons (from_global lower68) (ball_cons hb76 (ball_cons hb77 (ball_cons hb78 (ball_cons hb79 (ball_cons hb80 (ball_cons hb81 (ball_cons hb82 (ball_cons (from_global lower41) (ball_cons (from_global lower67) (ball_cons hb83 (ball_cons hb84 (ball_cons (from_global lower23) (ball_cons (from_bank hb85) ball_nil))))))))))))))))))))))))))))))))))))
def hw87 : List W := [
  ⟨0x3e0, 0xffffc0000, 0x70381c0e07038, 0xe3f1c0000, 0x7038e3f1c7038, 0x0, 0x0, 0x0⟩,
  ⟨0x7c00, 0x3ffff000000000, 0x381c0e070381c0, 0x7e3f000000000, 0x7e3fe070381c0, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x1ff0000001ff, 0x1008040201008, 0x1f70000001f7, 0x11f70402011f7, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0x7fffe00, 0x8040201008040, 0x6ff7e00, 0x8040206ff7e40, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xff8000000, 0x1028140a050281, 0xbf0000000, 0x10281bf2050281, 0x1000, 0x0, 0x1000⟩,
  ⟨0x2108, 0x3fe00000000000, 0x2412090482412, 0x3da00000000000, 0x3da12090482412, 0x40, 0x0, 0x40⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb87 : rawRefute rb4 32767 8 := inferred_bank [(15855,8), (24311,7), (28539,7)] hw87 (ball_cons (from_global lower4) (ball_cons (from_global lower10) (ball_cons (from_global lower16) ball_nil)))
set_option maxRecDepth 180000 in
lemma hb88 : rawRefute rb4 165 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb89 : rawRefute rb4 951229 6 := inferred_bank [(165,4)] [] (ball_cons hb88 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb90 : rawRefute rb4 1016831 7 := inferred_bank [(951229,7)] [] (ball_cons hb89 ball_nil)
set_option maxRecDepth 180000 in
lemma hb91 : rawRefute rb4 10250 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb92 : rawRefute rb4 1013790 6 := inferred_bank [(10250,4)] [] (ball_cons hb91 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb93 : rawRefute rb4 1047583 7 := inferred_bank [(1013790,7)] [] (ball_cons hb92 ball_nil)
set_option maxRecDepth 180000 in
lemma hb94 : rawRefute rb4 229607 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb95 : rawRefute rb4 371723 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb96 : rawRefute rb4 754423 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb97 : rawRefute rb4 912411 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb98 : rawRefute rb4 231 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb99 : rawRefute rb4 11275 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb100 : rawRefute rb4 164005 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb101 : rawRefute rb4 337930 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb102 : rawRefute rb4 759 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb103 : rawRefute rb4 27675 4 := empty_bank
def hw104 : List W := [
  ⟨0x3e0, 0xfffff00000, 0xe0380e0380e0380e0380e038, 0xf1fc700000, 0xe0380e0380e038f1fc70e038, 0x40001001001001000001000000000000001000000000001000000, 0x0, 0x40001001001001000001000000000000001000000000001000000⟩,
  ⟨0x7c00, 0xfffff0000000000, 0x701c0701c0701c0701c0701c0, 0x8fe3f0000000000, 0x701c0701c08fe3f701c0701c0, 0x1000040040040040000040000000000000040000000000040000, 0x0, 0x1000040040040040000040000000000000040000000000040000⟩,
  ⟨0xf8000, 0xffffffffff000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff000000000000000, 0x7fdff7fdff802008020080200, 0x41040001040001040001041040000000001040000000001001, 0x0, 0x41040001040001040001041040000000001040000000001001⟩,
  ⟨0x8421, 0x3ff003ff00000003ff, 0x200802008020080200802008, 0x3f7003f700000003f7, 0x2008023f7023f702008023f7, 0x40000001000000001000001000001000001000001000000000000, 0x0, 0x40000001000000001000001000001000001000001000000000000⟩,
  ⟨0x10842, 0xffc0000000003ffffc00, 0x1004010040100401004010040, 0xefc0000000003bfefc00, 0x10040efc4010040103bfefc40, 0x1000000040000000040000040000040000040000040000000000, 0x0, 0x1000000040000000040000040000040000040000040000000000⟩,
  ⟨0x21084, 0x3ff0000000000ffc0000000, 0x2048120481204812048120481, 0x37e0000000000df80000000, 0x2077e2048120481df88120481, 0x40041001001001000001000001000001000001000001000000000, 0x0, 0x40041001001001000001000001000001000001000001000000000⟩,
  ⟨0x42108, 0xffc0000000ffc000000000000, 0x481204812048120481204812, 0xfb40000000fb4000000000000, 0xfb41204812fb4120481204812, 0x1040040040040040000040000040000040000040000040000000, 0x0, 0x1040040040040040000040000040000040000040000040000000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb104 : rawRefute rb4 1048575 10 := by
  apply check_bank [(32767,9), (507375,9), (15855,8), (1016831,8), (1047583,8), (777975,8), (913275,8), (980925,8), (1014750,8), (24311,7), (28539,7), (951229,7), (1013790,7), (236775,7), (372075,7), (439725,7), (473550,7), (7399,6), (11627,6), (13741,6), (14798,6), (229607,6), (371723,6), (30653,6), (31710,6), (754423,6), (912411,6), (231,5), (11275,5), (164005,5), (337930,5), (759,5), (27675,5), (20083,5), (688821,5), (878618,5)] hw104 (by decide +kernel)
  exact (ball_cons hb87 (ball_cons (from_global lower9) (ball_cons (from_global lower4) (ball_cons hb90 (ball_cons hb93 (ball_cons (from_global lower15) (ball_cons (from_global lower20) (ball_cons (from_global lower25) (ball_cons (from_global lower29) (ball_cons (from_global lower10) (ball_cons (from_global lower16) (ball_cons hb89 (ball_cons hb92 (ball_cons (from_global lower5) (ball_cons (from_global lower6) (ball_cons (from_global lower7) (ball_cons (from_global lower8) (ball_cons (from_global lower0) (ball_cons (from_global lower1) (ball_cons (from_global lower2) (ball_cons (from_global lower3) (ball_cons hb94 (ball_cons hb95 (ball_cons (from_global lower21) (ball_cons (from_global lower26) (ball_cons hb96 (ball_cons hb97 (ball_cons hb98 (ball_cons hb99 (ball_cons hb100 (ball_cons hb101 (ball_cons hb102 (ball_cons hb103 (ball_cons (from_global lower35) (ball_cons (from_global lower12) (ball_cons (from_global lower18) ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb105 : rawRefute rb6 10496000 3 := empty_bank
def hw106 : List W := [
  ⟨0x6800, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0xd0000, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x1, 0x0, 0x1⟩,
  ⟨0x210800, 0xf0f0, 0x11111, 0xe0e0, 0x1e1e1, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xf0000, 0x66666, 0x90000, 0x96666, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb106 : rawRefute rb6 28141568 7 := inferred_bank [(10496000,4)] hw106 (ball_cons hb105 ball_nil)
set_option maxRecDepth 180000 in
lemma hb107 : rawRefute rb7 337930 4 := empty_bank
def hw108 : List W := [
  ⟨0xe, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0x7fe0, 0x108421084, 0x6f60, 0x108426f64, 0x1, 0x0, 0x1⟩,
  ⟨0x3800, 0xf8000, 0x6318c6318, 0x38000, 0x63183e318, 0x0, 0x0, 0x0⟩,
  ⟨0x10842, 0x1f003ff, 0x210842108, 0x17002f7, 0x2117422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x21084, 0x3e007c00, 0x46318c631, 0x1c003800, 0x45d18ba31, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb108 : rawRefute rb7 473550 8 := inferred_bank [(337930,5)] hw108 (ball_cons hb107 ball_nil)
set_option maxRecDepth 180000 in
lemma hb109 : rawRefute rb8 10250 3 := empty_bank
def hw110 : List W := [
  ⟨0xe, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1c0, 0x7fe0, 0x21084, 0x6f60, 0x26f64, 0x1, 0x0, 0x1⟩,
  ⟨0x842, 0x3ff, 0x42108, 0x2f7, 0x422f7, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0x7c00, 0x8c631, 0x3800, 0x8ba31, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb110 : rawRefute rb8 14798 7 := inferred_bank [(10250,4)] hw110 (ball_cons hb109 ball_nil)
set_option maxRecDepth 180000 in
lemma hb111 : rawRefute rb9 12672 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb112 : rawRefute rb9 13741 6 := inferred_bank [(12672,4)] [] (ball_cons hb111 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb113 : rawRefute rb9 30653 7 := inferred_bank [(13741,7)] [] (ball_cons hb112 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb114 : rawRefute rb9 29389696 6 := inferred_bank [(12672,4)] [] (ball_cons hb111 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb115 : rawRefute rb9 29389724 7 := inferred_bank [(29389696,7)] [] (ball_cons hb114 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb116 : rawRefute rb9 30439328 7 := inferred_bank [(29389696,7)] [] (ball_cons hb114 ball_nil)
set_option maxRecDepth 180000 in
lemma hb117 : rawRefute rb9 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb118 : rawRefute rb9 26240825 6 := inferred_bank [(25190400,4)] [] (ball_cons hb117 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb119 : rawRefute rb9 30409661 6 := inferred_bank [(165,4)] [] (ball_cons (from_bank hb61) ball_nil)
set_option maxRecDepth 180000 in
lemma hb120 : rawRefute rb9 29596 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb121 : rawRefute rb9 12684 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb122 : rawRefute rb9 29568 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb123 : rawRefute rb9 30438400 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb124 : rawRefute rb9 5285 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb125 : rawRefute rb9 5243045 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb126 : rawRefute rb9 5248160 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb127 : rawRefute rb9 13644800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb128 : rawRefute rb9 26240000 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb129 : rawRefute rb9 29388800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb130 : rawRefute rb9 30624 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb131 : rawRefute rb11 12595596 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb132 : rawRefute rb33 13631917 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb133 : rawRefute rb9 5280 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb134 : rawRefute rb9 12595200 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb135 : rawRefute rb33 429 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb136 : rawRefute rb9 12595584 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb137 : rawRefute rb9 25191168 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb138 : rawRefute rb9 30438429 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb139 : rawRefute rb9 22197 4 := empty_bank
def hw140 : List W := [
  ⟨0x1d, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x1041001041001000041041040001001040040000041000000, 0x0, 0x1041001041001000041041040001001040040000041000000⟩,
  ⟨0x7400, 0xffffc0000, 0x30180c06030180c0, 0x9fcfc0000, 0x30180c09fcfd80c0, 0x40000040040000000001000000000000040000000000, 0x0, 0x40000040040000000001000000000000040000000000⟩,
  ⟨0x1d00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x40000001040001040000040000000040001041001000000000041, 0x0, 0x40000001040001040000040000000040001041001000000000041⟩,
  ⟨0x100421, 0x1ff007fc01ff, 0x201008040201008, 0x1f7007dc01f7, 0x2011f7047dc11f7, 0x1040001040000001001000000000001041001000040040000, 0x0, 0x1040001040000001001000000000001041001000040040000⟩,
  ⟨0x401084, 0x3fe0000003fe00, 0x1048241209048241, 0x37c00000037c00, 0x1077c41209077c41, 0x1000001000001000000040000000000000000001000000000, 0x0, 0x1000001000001000000040000000000000000001000000000⟩,
  ⟨0x1004210, 0x7fc0000000000000, 0x29148a45229148a4, 0x56c0000000000000, 0x56d48a45229148a4, 0x41040041040041000001041040041001040000000001001, 0x0, 0x41040041040041000001041040041001040000000001001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb140 : rawRefute rb9 30439357 9 := by
  apply check_bank [(13741,7), (30653,8), (13645229,8), (29389724,8), (30439328,8), (29389696,7), (26240825,7), (30409661,7), (29596,6), (13645216,6), (12684,5), (29568,5), (12672,4), (5248165,6), (30438400,6), (5285,5), (5243045,5), (5248160,5), (13644800,5), (26240000,5), (29388800,5), (30624,5), (12595596,5), (13631917,5), (26240800,5), (165,4), (5280,4), (12595200,4), (25190400,4), (429,4), (13728,4), (12595584,4), (25191168,4), (22042293,6), (30438429,6), (22197,5)] hw140 (by decide +kernel)
  exact (ball_cons hb112 (ball_cons hb113 (ball_cons (from_bank hb68) (ball_cons hb115 (ball_cons hb116 (ball_cons hb114 (ball_cons hb118 (ball_cons hb119 (ball_cons hb120 (ball_cons (from_global lower41) (ball_cons hb121 (ball_cons hb122 (ball_cons hb111 (ball_cons (from_bank hb79) (ball_cons hb123 (ball_cons hb124 (ball_cons hb125 (ball_cons hb126 (ball_cons hb127 (ball_cons hb128 (ball_cons hb129 (ball_cons hb130 (ball_cons (from_bank hb131) (ball_cons (from_bank hb132) (ball_cons (from_global lower82) (ball_cons (from_bank hb61) (ball_cons hb133 (ball_cons hb134 (ball_cons hb117 (ball_cons (from_bank hb135) (ball_cons (from_global lower84) (ball_cons hb136 (ball_cons hb137 (ball_cons hb85 (ball_cons hb138 (ball_cons hb139 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb141 : rawRefute rb10 10250 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb142 : rawRefute rb10 14798 6 := inferred_bank [(10250,4)] [] (ball_cons hb141 ball_nil)
def hw143 : List W := [
  ⟨0x1e0, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x3f00003f, 0x104104104, 0x3b00003b, 0x13b10413b, 0x1, 0x0, 0x1⟩,
  ⟨0x842, 0x3ffc0, 0x410410410, 0x2fbc0, 0x41042fbd0, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xfc0000, 0x861861861, 0x780000, 0x8617a1861, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb143 : rawRefute rb10 15855 8 := inferred_bank [(14798,7)] hw143 (ball_cons hb142 ball_nil)
set_option maxRecDepth 180000 in
lemma hb144 : rawRefute rb11 10250 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb145 : rawRefute rb11 10560 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb146 : rawRefute rb11 14798 6 := inferred_bank [(10250,4), (10560,4)] [] (ball_cons hb144 (ball_cons hb145 ball_nil))
set_option maxRecDepth 180000 in
lemma hb147 : rawRefute rb11 10496000 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb148 : rawRefute rb11 14694414 6 := inferred_bank [(10250,4), (10496000,4)] [] (ball_cons hb144 (ball_cons hb147 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb149 : rawRefute rb11 31710 7 := inferred_bank [(14798,7)] [] (ball_cons hb146 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb150 : rawRefute rb11 31488030 7 := inferred_bank [(14694414,7)] [] (ball_cons hb148 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb151 : rawRefute rb11 27290432 6 := inferred_bank [(10560,4), (10496000,4)] [] (ball_cons hb145 (ball_cons hb147 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb152 : rawRefute rb11 31488960 7 := inferred_bank [(27290432,7)] [] (ball_cons hb151 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb153 : rawRefute rb11 27289626 6 := inferred_bank [(10250,4), (10496000,4)] [] (ball_cons hb144 (ball_cons hb147 ball_nil))
set_option maxRecDepth 180000 in
lemma hb154 : rawRefute rb11 12672 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb155 : rawRefute rb11 29389696 6 := inferred_bank [(12672,4), (12595200,4)] [] (ball_cons hb154 (ball_cons (from_bank hb134) ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb156 : rawRefute rb11 14694862 6 := inferred_bank [(14798,7)] [] (ball_cons hb146 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb157 : rawRefute rb11 27290458 6 := inferred_bank [(27289626,7)] [] (ball_cons hb153 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb158 : rawRefute rb11 29389724 6 := inferred_bank [(29389696,7)] [] (ball_cons hb155 ball_nil)
set_option maxRecDepth 180000 in
lemma hb159 : rawRefute rb11 30750 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb160 : rawRefute rb11 31680 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb161 : rawRefute rb11 31488000 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb162 : rawRefute rb11 14350 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb163 : rawRefute rb11 14784 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb164 : rawRefute rb11 26650 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb165 : rawRefute rb11 27456 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb166 : rawRefute rb11 29568 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb167 : rawRefute rb11 14694400 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb168 : rawRefute rb11 27289600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb169 : rawRefute rb11 27482 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb170 : rawRefute rb11 29596 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb171 : rawRefute rb11 14694848 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb172 : rawRefute rb11 29388828 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb173 : rawRefute rb11 10570 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb174 : rawRefute rb11 12684 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb175 : rawRefute rb11 10496010 3 := empty_bank
def hw176 : List W := [
  ⟨0x1e, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x40000041041040041041040040041000000041001000000, 0x0, 0x40000041041040041041040040041000000041001000000⟩,
  ⟨0x3c0, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40001000000041040001041040001001040040000000040040040, 0x0, 0x40001000000041040001041040001001040040000000040040040⟩,
  ⟨0x7800, 0xff8000000, 0x381c0e070381c0e0, 0x8f8000000, 0x381c0e08fb81c0e0, 0x0, 0x0, 0x0⟩,
  ⟨0x1e00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x1040001040000001041000001041041001040000000000001001, 0x0, 0x1040001040000001041000001041041001040000000000001001⟩,
  ⟨0x200842, 0x1ff00003ffff, 0x804020100804020, 0x1df00003bfdf, 0x8041df10083bfdf, 0x1001001001041001000040001000000000001000040000000000, 0x0, 0x1001001001041001000040001000000000001000040000000000⟩,
  ⟨0x401084, 0x3fe00007fc0000, 0x1048241209048241, 0x37c00006f80000, 0x1077c4120ef88241, 0x40040000040040040041001000041000000000040001040000000, 0x0, 0x40040000040040040041001000041000000000040001040000000⟩,
  ⟨0x1004210, 0x7fc0000000000000, 0x25128944a2512894, 0x5ac0000000000000, 0x5ad28944a2512894, 0x41040040001001041041000040000041000000001000000000041, 0x0, 0x41040040001001041041000040000041000000001000000000041⟩]
def hd176 := bankData rb11 31488990 9 [(14798,7), (14694414,7), (31710,8), (31488030,8), (31488960,8), (27289626,7), (27290432,7), (29389696,7), (14694862,7), (27290458,7), (29389724,7), (30750,6), (31680,6), (31488000,6), (14350,5), (14784,5), (26650,5), (27456,5), (29568,5), (14694400,5), (27289600,5), (29388800,5), (10250,4), (10560,4), (12672,4), (10496000,4), (12595200,4), (25190400,4), (12595596,5), (27482,5), (29596,5), (14694848,5), (29388828,5), (10570,4), (12684,4), (10496010,4)] hw176
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb176 : rawRefute rb11 31488990 9 := by
  refine bank_parts hd176 ?_ ?_
  · exact (ball_cons hb146 (ball_cons hb148 (ball_cons hb149 (ball_cons hb150 (ball_cons hb152 (ball_cons hb153 (ball_cons hb151 (ball_cons hb155 (ball_cons hb156 (ball_cons hb157 (ball_cons hb158 (ball_cons hb159 (ball_cons hb160 (ball_cons hb161 (ball_cons hb162 (ball_cons hb163 (ball_cons hb164 (ball_cons hb165 (ball_cons hb166 (ball_cons hb167 (ball_cons hb168 (ball_cons (from_bank hb129) (ball_cons hb144 (ball_cons hb145 (ball_cons hb154 (ball_cons hb147 (ball_cons (from_bank hb134) (ball_cons (from_bank hb117) (ball_cons hb131 (ball_cons hb169 (ball_cons hb170 (ball_cons hb171 (ball_cons hb172 (ball_cons hb173 (ball_cons hb174 (ball_cons hb175 ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd176) (bankSearch hd176) 1 (by decide +kernel)
    apply all_next (bankStates hd176) (bankSearch hd176) 1 1 (by decide +kernel)
    apply all_next (bankStates hd176) (bankSearch hd176) 2 1 (by decide +kernel)
    apply all_next (bankStates hd176) (bankSearch hd176) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb177 : rawRefute rb12 12595200 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb178 : rawRefute rb12 13645216 6 := inferred_bank [(12595200,4)] [] (ball_cons hb177 ball_nil)
def hw179 : List W := [
  ⟨0xd, 0x3f, 0xc30c30c3, 0x3c, 0xc30c30fc, 0x1, 0x0, 0x1⟩,
  ⟨0x1a0, 0xfc0, 0x30c30c30c, 0xcc0, 0x30c30cccc, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xfff000, 0x410410410, 0xbef000, 0x410bef410, 0x0, 0x0, 0x0⟩,
  ⟨0x100421, 0x3f03f03f, 0x104104104, 0x3b03b03b, 0x13b13b13b, 0x0, 0x0, 0x0⟩,
  ⟨0x802108, 0xfc0000, 0xaaaaaaaaa, 0x540000, 0xaaa56aaaa, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb179 : rawRefute rb12 13645229 8 := inferred_bank [(13645216,7)] hw179 (ball_cons hb178 ball_nil)
set_option maxRecDepth 180000 in
lemma hb180 : rawRefute rb13 164005 4 := empty_bank
def hw181 : List W := [
  ⟨0xd, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1a0, 0x3e0, 0x318c6318c, 0x260, 0x318c6326c, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xffc00, 0x421084210, 0x7bc00, 0x42107be10, 0x1, 0x0, 0x1⟩,
  ⟨0x8421, 0x1f07c1f, 0x108421084, 0x1b06c1b, 0x109b26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x42108, 0x7c00f8000, 0x294a5294a, 0x5400a8000, 0x554aaa94a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb181 : rawRefute rb13 439725 8 := inferred_bank [(164005,5)] hw181 (ball_cons hb180 ball_nil)
set_option maxRecDepth 180000 in
lemma hb182 : rawRefute rb14 5280 3 := empty_bank
def hw183 : List W := [
  ⟨0x1a0, 0xf, 0x33333, 0xc, 0x3333c, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0xff000, 0x88888, 0x77000, 0x77888, 0x1, 0x0, 0x1⟩,
  ⟨0x100420, 0xf0f0, 0x11111, 0xe0e0, 0x1e1e1, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0xf00, 0xaaaaa, 0x500, 0xaa5aa, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb183 : rawRefute rb14 13645216 7 := inferred_bank [(5280,4)] hw183 (ball_cons hb182 ball_nil)
set_option maxRecDepth 180000 in
lemma hb184 : rawRefute rb15 165 3 := empty_bank
def hw185 : List W := [
  ⟨0xd, 0x1f, 0x18c63, 0x1c, 0x18c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x3400, 0xffc00, 0x84210, 0x7bc00, 0x7be10, 0x1, 0x0, 0x1⟩,
  ⟨0x421, 0x7c1f, 0x21084, 0x6c1b, 0x26c9b, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xf8000, 0x5294a, 0xa8000, 0xaa94a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb185 : rawRefute rb15 13741 7 := inferred_bank [(165,4)] hw185 (ball_cons hb184 ball_nil)
set_option maxRecDepth 180000 in
lemma hb186 : rawRefute rb16 165 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb187 : rawRefute rb16 13741 6 := inferred_bank [(165,4)] [] (ball_cons hb186 ball_nil)
def hw188 : List W := [
  ⟨0x1e0, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x3f00003f, 0x104104104, 0x3b00003b, 0x13b10413b, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0x3ffc0, 0x410410410, 0x2fbc0, 0x41042fbd0, 0x1, 0x0, 0x1⟩,
  ⟨0x2108, 0xfc0000000, 0x28a28a28a, 0xd40000000, 0xd4a28a28a, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb188 : rawRefute rb16 15855 8 := inferred_bank [(13741,7)] hw188 (ball_cons hb187 ball_nil)
set_option maxRecDepth 180000 in
lemma hb189 : rawRefute rb17 165 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb190 : rawRefute rb17 5280 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb191 : rawRefute rb17 13741 6 := inferred_bank [(165,4), (5280,4)] [] (ball_cons hb189 (ball_cons hb190 ball_nil))
set_option maxRecDepth 180000 in
lemma hb192 : rawRefute rb17 5248160 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb193 : rawRefute rb17 13645216 6 := inferred_bank [(5248160,5)] [] (ball_cons hb192 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb194 : rawRefute rb17 13645229 7 := inferred_bank [(13741,7), (13645216,7)] [] (ball_cons hb191 (ball_cons hb193 ball_nil))
set_option maxRecDepth 180000 in
lemma hb195 : rawRefute rb17 5243045 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb196 : rawRefute rb17 15729135 6 := inferred_bank [(5243045,5)] [] (ball_cons hb195 ball_nil)
set_option maxRecDepth 180000 in
lemma hb197 : rawRefute rb17 7340263 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb198 : rawRefute rb17 13631917 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb199 : rawRefute rb17 495 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb200 : rawRefute rb17 231 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb201 : rawRefute rb17 429 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb202 : rawRefute rb17 13728 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb203 : rawRefute rb17 13644800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb204 : rawRefute rb17 12672 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb205 : rawRefute rb17 12595200 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb206 : rawRefute rb17 14694862 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb207 : rawRefute rb17 5248165 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb208 : rawRefute rb17 12595596 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb209 : rawRefute rb17 7347424 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb210 : rawRefute rb17 13644813 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb211 : rawRefute rb17 5285 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb212 : rawRefute rb17 12684 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb213 : rawRefute rb17 12595212 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb214 : rawRefute rb17 12595584 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb215 : rawRefute rb17 15840 4 := empty_bank
def hw216 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x41000000041000000041040041000001000000000040000040000, 0x0, 0x41000000041000000041040041000001000000000040000040000⟩,
  ⟨0x1e0, 0xfffc000, 0xc183060c183060c, 0xe7cc000, 0xc183060ce7cc60c, 0x40001000000000040000040000000001000000001000000000, 0x0, 0x40001000000000040000040000000001000000001000000000⟩,
  ⟨0x3c00, 0x3fff0000000, 0x3060c183060c1830, 0x27cf0000000, 0x3060c27cf60c1830, 0x1000041040040041000000040000000, 0x0, 0x1000041040040041000000040000000⟩,
  ⟨0xf00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x40001040000040000001041001041040000000041000000001040, 0x0, 0x40001040000040000001041001041040000000041000000001040⟩,
  ⟨0x100421, 0x1fc07f000007f, 0x408102040810204, 0x1ec07b000007b, 0x409ec27b081027b, 0x1041000000001001041000000000000001000040000000000000, 0x0, 0x1041000000001001041000000000000001000040000000000000⟩,
  ⟨0x200842, 0xfe0000001fff80, 0x1020408102040810, 0xde0000001bf780, 0x10de4081021bf790, 0x1041041000001040041041041040001040040000000000041001, 0x0, 0x1041041000001040041041041040001040040000000000041001⟩,
  ⟨0x802108, 0x3f800000000, 0x4a952a54a952a54a, 0x1a800000000, 0x4a9529aca952a54a, 0x40040000040000041000001001040001001000001000000, 0x0, 0x40040000040000041000001001040001001000001000000⟩]
def hd216 := bankData rb17 15744495 9 [(13645229,8), (15855,8), (13741,7), (13645216,7), (7347431,7), (15729135,7), (15744015,7), (15744480,7), (7399,6), (14798,6), (7340263,6), (13631917,6), (14694414,6), (5243045,5), (5248160,5), (495,6), (231,5), (429,5), (13728,5), (13644800,5), (165,4), (5280,4), (12672,4), (12595200,4), (14694862,6), (5248165,5), (12595596,5), (11627,6), (11545952,6), (7347424,5), (13644813,5), (5285,4), (12684,4), (12595212,4), (12595584,4), (15840,5)] hw216
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb216 : rawRefute rb17 15744495 9 := by
  refine bank_parts hd216 ?_ ?_
  · exact (ball_cons hb194 (ball_cons (from_global lower4) (ball_cons hb191 (ball_cons hb193 (ball_cons (from_global lower43) (ball_cons hb196 (ball_cons (from_global lower39) (ball_cons (from_global lower42) (ball_cons (from_global lower0) (ball_cons (from_global lower3) (ball_cons hb197 (ball_cons hb198 (ball_cons (from_global lower38) (ball_cons hb195 (ball_cons hb192 (ball_cons hb199 (ball_cons hb200 (ball_cons hb201 (ball_cons hb202 (ball_cons hb203 (ball_cons hb189 (ball_cons hb190 (ball_cons hb204 (ball_cons hb205 (ball_cons hb206 (ball_cons hb207 (ball_cons hb208 (ball_cons (from_global lower1) (ball_cons (from_global lower40) (ball_cons hb209 (ball_cons hb210 (ball_cons hb211 (ball_cons hb212 (ball_cons hb213 (ball_cons hb214 (ball_cons hb215 ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd216) (bankSearch hd216) 1 (by decide +kernel)
    apply all_next (bankStates hd216) (bankSearch hd216) 1 1 (by decide +kernel)
    apply all_next (bankStates hd216) (bankSearch hd216) 2 1 (by decide +kernel)
    apply all_next (bankStates hd216) (bankSearch hd216) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb217 : rawRefute rb18 10496000 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb218 : rawRefute rb18 28141568 6 := inferred_bank [(10496000,4)] [] (ball_cons hb217 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb219 : rawRefute rb18 28141594 7 := inferred_bank [(28141568,7)] [] (ball_cons hb218 ball_nil)
set_option maxRecDepth 180000 in
lemma hb220 : rawRefute rb18 28114944 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb221 : rawRefute rb18 28114970 5 := empty_bank
def hw222 : List W := [
  ⟨0x1e, 0x1f, 0x1ce739ce7, 0x18, 0x1ce739cf8, 0x1, 0x0, 0x1⟩,
  ⟨0xf0000, 0xfffe0, 0x210842108, 0xbdee0, 0x2108bdee8, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x3e007c00, 0x42108421, 0x3c007800, 0x7c10f821, 0x41, 0x0, 0x41⟩,
  ⟨0x840008, 0xf8000, 0x4a5294a52, 0x68000, 0x4a526ca52, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x7c0000000, 0x318c6318c, 0x4c0000000, 0x4d8c6318c, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb222 : rawRefute rb18 32440350 7 := inferred_bank [(28114944,5), (28114970,6)] hw222 (ball_cons hb220 (ball_cons hb221 ball_nil))
set_option maxRecDepth 180000 in
lemma hb223 : rawRefute rb18 30277632 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb224 : rawRefute rb18 30306304 6 := inferred_bank [(30277632,5)] [] (ball_cons hb223 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb225 : rawRefute rb18 30306332 7 := inferred_bank [(30306304,7)] [] (ball_cons hb224 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb226 : rawRefute rb19 31488030 6 := inferred_bank [(14694414,6)] [] (ball_cons (from_global lower38) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb227 : rawRefute rb18 32471040 6 := inferred_bank [(28141568,7)] [] (ball_cons hb218 ball_nil)
set_option maxRecDepth 180000 in
lemma hb228 : rawRefute rb18 10823680 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb229 : rawRefute rb18 337930 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb230 : rawRefute rb18 1013790 6 := inferred_bank [(337930,5)] [] (ball_cons hb229 ball_nil)
set_option maxRecDepth 180000 in
lemma hb231 : rawRefute rb18 30750 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb232 : rawRefute rb18 12988428 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb233 : rawRefute rb18 25976856 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb234 : rawRefute rb18 473102 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb235 : rawRefute rb18 878618 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb236 : rawRefute rb18 30277660 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb237 : rawRefute rb18 23812118 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb238 : rawRefute rb18 14350 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb239 : rawRefute rb18 26650 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb240 : rawRefute rb18 12595212 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb241 : rawRefute rb18 12988416 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb242 : rawRefute rb18 25190424 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb243 : rawRefute rb18 25952280 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb244 : rawRefute rb18 25976832 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb245 : rawRefute rb18 10823690 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb246 : rawRefute rb18 32440320 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb247 : rawRefute rb18 23789590 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb248 : rawRefute rb18 10250 3 := empty_bank
def hw249 : List W := [
  ⟨0x1e, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x41001040001000000000000000000041040000040001000001, 0x0, 0x41001040001000000000000000000041040000040001000001⟩,
  ⟨0x7800, 0xff00, 0x3838383838383838, 0xc700, 0x383838383838c738, 0x1001001001000000000001000000000001001000000000001000, 0x0, 0x1001001001000000000001000000000001001000000000001000⟩,
  ⟨0xf0000, 0xffffff0000, 0x4040404040404040, 0xbfbfbf0000, 0x404040bfbfbf4040, 0x40000000000040040041000000000040040000041001000000000, 0x0, 0x40000000000040040041000000000040040000041001000000000⟩,
  ⟨0x421004, 0xff0000ff000000, 0x1111111111111111, 0xee0000ee000000, 0x11ee1111ee111111, 0x40000040041040001040000040040000041041040000000000041, 0x0, 0x40000040041040001040000040040000041041040000000000041⟩,
  ⟨0x842008, 0xff0000ff00, 0x8282828282828282, 0x7d00007d00, 0x8282827d82827d82, 0x1000000000000000000040000000000000000000000000000000, 0x0, 0x1000000000000000000040000000000000000000000000000000⟩,
  ⟨0x1084010, 0xff00000000000000, 0x6464646464646464, 0x9b00000000000000, 0x9b64646464646464, 0x40040040000001041001000001001000040040001000040000000, 0x0, 0x40040040000001041001000001001000040040001000040000000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb249 : rawRefute rb18 32471070 9 := by
  apply check_bank [(28141568,7), (28141594,8), (32440350,8), (30306332,8), (30306304,7), (15153166,7), (31488030,7), (32471040,7), (14694414,6), (27289626,6), (28114970,6), (10823680,5), (28114944,5), (10496000,4), (1013790,7), (30750,6), (12988428,6), (25976856,6), (473102,6), (878618,6), (30277660,6), (23812118,6), (14350,5), (26650,5), (337930,5), (12595212,5), (12988416,5), (25190424,5), (25952280,5), (25976832,5), (30277632,5), (10823690,5), (32440320,5), (15153152,5), (23789590,5), (10250,4)] hw249 (by decide +kernel)
  exact (ball_cons hb218 (ball_cons hb219 (ball_cons hb222 (ball_cons hb225 (ball_cons hb224 (ball_cons (from_global lower90) (ball_cons (from_bank hb226) (ball_cons hb227 (ball_cons (from_global lower38) (ball_cons (from_global lower48) (ball_cons hb221 (ball_cons hb228 (ball_cons hb220 (ball_cons hb217 (ball_cons hb230 (ball_cons hb231 (ball_cons hb232 (ball_cons hb233 (ball_cons hb234 (ball_cons hb235 (ball_cons hb236 (ball_cons hb237 (ball_cons hb238 (ball_cons hb239 (ball_cons hb229 (ball_cons hb240 (ball_cons hb241 (ball_cons hb242 (ball_cons hb243 (ball_cons hb244 (ball_cons hb223 (ball_cons hb245 (ball_cons hb246 (ball_cons (from_global lower98) (ball_cons hb247 (ball_cons hb248 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb250 : rawRefute rb19 10823680 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb251 : rawRefute rb19 28141568 6 := inferred_bank [(10823680,5)] [] (ball_cons hb250 ball_nil)
set_option maxRecDepth 180000 in
lemma hb252 : rawRefute rb19 337930 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb253 : rawRefute rb19 10823690 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb254 : rawRefute rb19 473102 5 := empty_bank
def hw255 : List W := [
  ⟨0xe, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x40000, 0x0, 0x40000⟩,
  ⟨0x3800, 0x3e0, 0x318c6318c, 0x260, 0x318c6326c, 0x0, 0x0, 0x0⟩,
  ⟨0xe00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x1001, 0x0, 0x1001⟩,
  ⟨0x421004, 0x7c00f8000, 0x25294a529, 0x5800b0000, 0x5929b2529, 0x40041, 0x0, 0x40041⟩,
  ⟨0x842008, 0x1f003e0, 0x4a5294a52, 0xd001a0, 0x4a4d949b2, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb255 : rawRefute rb19 15153166 7 := by
  apply check_bank [(337930,5), (10823690,6), (473102,6), (10823680,5)] hw255 (by decide +kernel)
  exact (ball_cons hb252 (ball_cons hb253 (ball_cons hb254 (ball_cons hb250 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb256 : rawRefute rb19 28141594 7 := inferred_bank [(28141568,7)] [] (ball_cons hb251 ball_nil)
set_option maxRecDepth 180000 in
lemma hb257 : rawRefute rb19 28114944 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb258 : rawRefute rb19 28114970 5 := empty_bank
def hw259 : List W := [
  ⟨0x1e, 0x1f, 0x1ce739ce7, 0x18, 0x1ce739cf8, 0x1, 0x0, 0x1⟩,
  ⟨0x1e00000, 0x7fff00000, 0x421084210, 0x3def00000, 0x3def84210, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x3e007c00, 0x42108421, 0x3c007800, 0x7c10f821, 0x41, 0x0, 0x41⟩,
  ⟨0x840008, 0xf8000, 0x4a5294a52, 0x68000, 0x4a526ca52, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x7c0000000, 0x318c6318c, 0x4c0000000, 0x4d8c6318c, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb259 : rawRefute rb19 32440350 7 := inferred_bank [(28114944,5), (28114970,6)] hw259 (ball_cons hb257 (ball_cons hb258 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb260 : rawRefute rb19 32471040 6 := inferred_bank [(28141568,7)] [] (ball_cons hb251 ball_nil)
set_option maxRecDepth 180000 in
lemma hb261 : rawRefute rb19 878618 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb262 : rawRefute rb19 30277660 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb263 : rawRefute rb19 25952280 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb264 : rawRefute rb19 30277632 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb265 : rawRefute rb19 32440320 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb266 : rawRefute rb19 15138830 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb267 : rawRefute rb19 10496000 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb268 : rawRefute rb19 25952256 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb269 : rawRefute rb19 25976856 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb270 : rawRefute rb19 23812118 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb271 : rawRefute rb19 10496010 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb272 : rawRefute rb19 14694400 3 := empty_bank
def hw273 : List W := [
  ⟨0x1e, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x41000000041001001040000040000000001040000000040000001, 0x0, 0x41000000041001001040000040000000001040000000040000001⟩,
  ⟨0x7800, 0xff00, 0x3838383838383838, 0xc700, 0x383838383838c738, 0x40000041041000001000000001000040000000040000, 0x0, 0x40000041041000001000000001000040000000040000⟩,
  ⟨0x1e00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x40000000041000000040000001001040001000000, 0x0, 0x40000000041000000040000001001040001000000⟩,
  ⟨0x421004, 0xff0000ff000000, 0x1111111111111111, 0xee0000ee000000, 0x11ee1111ee111111, 0x40040041040000001040000040000001041041001000001001, 0x0, 0x40040041040000001040000040000001041041001000001001⟩,
  ⟨0x842008, 0xff0000ff00, 0x8282828282828282, 0x7d00007d00, 0x8282827d82827d82, 0x1000000000000000000000000000000000000000000000000, 0x0, 0x1000000000000000000000000000000000000000000000000⟩,
  ⟨0x1084010, 0xff00000000000000, 0x6464646464646464, 0x9b00000000000000, 0x9b64646464646464, 0x41040001001041040000001000001000000041000041000000040, 0x0, 0x41040001001041040000001000001000000041000041000000040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb273 : rawRefute rb19 32471070 9 := by
  apply check_bank [(28141568,7), (15153166,8), (28141594,8), (32440350,8), (1013790,7), (32471040,7), (10823690,6), (473102,6), (878618,6), (28114970,6), (337930,5), (10823680,5), (28114944,5), (30306332,7), (31488030,7), (30750,6), (14694414,6), (27289626,6), (30277660,6), (30306304,6), (14350,5), (26650,5), (25952280,5), (30277632,5), (32440320,5), (15138830,5), (15153152,5), (10250,4), (10496000,4), (25952256,4), (12988428,5), (25976856,5), (23812118,5), (10496010,4), (12988416,4), (14694400,4)] hw273 (by decide +kernel)
  exact (ball_cons hb251 (ball_cons hb255 (ball_cons hb256 (ball_cons hb259 (ball_cons (from_bank hb230) (ball_cons hb260 (ball_cons hb253 (ball_cons hb254 (ball_cons hb261 (ball_cons hb258 (ball_cons hb252 (ball_cons hb250 (ball_cons hb257 (ball_cons (from_global lower69) (ball_cons hb226 (ball_cons (from_bank hb231) (ball_cons (from_global lower38) (ball_cons (from_global lower48) (ball_cons hb262 (ball_cons (from_global lower67) (ball_cons (from_bank hb238) (ball_cons (from_bank hb239) (ball_cons hb263 (ball_cons hb264 (ball_cons hb265 (ball_cons hb266 (ball_cons (from_global lower98) (ball_cons (from_bank hb248) (ball_cons hb267 (ball_cons hb268 (ball_cons (from_bank hb21) (ball_cons hb269 (ball_cons hb270 (ball_cons hb271 (ball_cons (from_bank hb25) (ball_cons hb272 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb274 : rawRefute rb20 3168 3 := empty_bank
def hw275 : List W := [
  ⟨0xb, 0xff, 0x11111, 0xee, 0x111ee, 0x1, 0x0, 0x1⟩,
  ⟨0x160, 0xf00, 0x66666, 0x900, 0x66966, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0xf00f, 0x22222, 0xd00d, 0x2d22d, 0x0, 0x0, 0x0⟩,
  ⟨0x2108, 0xf0000, 0x55555, 0xa0000, 0xa5555, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb275 : rawRefute rb20 11627 7 := inferred_bank [(3168,4)] hw275 (ball_cons hb274 ball_nil)
set_option maxRecDepth 180000 in
lemma hb276 : rawRefute rb21 3168 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb277 : rawRefute rb21 11545952 6 := inferred_bank [(3168,4)] [] (ball_cons hb276 ball_nil)
def hw278 : List W := [
  ⟨0x6c00, 0x3ffc0, 0x618618618, 0x279c0, 0x6186279d8, 0x0, 0x0, 0x0⟩,
  ⟨0x1b00000, 0xffffc0000, 0x820820820, 0x7df7c0000, 0x7df7e0820, 0x0, 0x0, 0x0⟩,
  ⟨0x100420, 0xfc0fc0, 0x41041041, 0xf80f80, 0x41f81f81, 0x0, 0x0, 0x0⟩,
  ⟨0x802100, 0x3f000, 0x8a28a28a2, 0x1d000, 0x8a289d8a2, 0x0, 0x0, 0x0⟩,
  ⟨0x1004200, 0xfc0000000, 0x514514514, 0xac0000000, 0xad4514514, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb278 : rawRefute rb21 28340064 8 := inferred_bank [(11545952,7)] hw278 (ball_cons hb277 ball_nil)
set_option maxRecDepth 180000 in
lemma hb279 : rawRefute rb22 231 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb280 : rawRefute rb22 7399 6 := inferred_bank [(231,5)] [] (ball_cons hb279 ball_nil)
set_option maxRecDepth 180000 in
lemma hb281 : rawRefute rb22 10250 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb282 : rawRefute rb22 11627 6 := inferred_bank [(10250,4)] [] (ball_cons hb281 ball_nil)
def hw283 : List W := [
  ⟨0x1e0, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x421, 0x3f00003f, 0x104104104, 0x3b00003b, 0x13b10413b, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xfc0000, 0x861861861, 0x780000, 0x8617a1861, 0x40, 0x0, 0x40⟩,
  ⟨0x2108, 0xfc0000000, 0x28a28a28a, 0xd40000000, 0xd4a28a28a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb283 : rawRefute rb22 15855 8 := inferred_bank [(7399,7), (11627,7)] hw283 (ball_cons hb280 (ball_cons hb282 ball_nil))
set_option maxRecDepth 180000 in
lemma hb284 : rawRefute rb23 3148896 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb285 : rawRefute rb23 11545952 6 := inferred_bank [(3148896,5)] [] (ball_cons hb284 ball_nil)
set_option maxRecDepth 180000 in
lemma hb286 : rawRefute rb23 372064 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb287 : rawRefute rb23 11906048 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb288 : rawRefute rb23 101472 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb289 : rawRefute rb23 338240 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb290 : rawRefute rb23 10823680 4 := empty_bank
def hw291 : List W := [
  ⟨0x160, 0xf, 0x33333333, 0xc, 0x3333333c, 0x40001000, 0x0, 0x40001000⟩,
  ⟨0x2c00, 0xff0, 0x44444444, 0xbb0, 0x44444bb4, 0x0, 0x0, 0x0⟩,
  ⟨0x58000, 0xfff000, 0x0, 0xfff000, 0xfff000, 0x1, 0x0, 0x1⟩,
  ⟨0xb00000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0x1040040, 0x0, 0x1040040⟩,
  ⟨0x108420, 0xf00f0f0, 0x11111111, 0xe00e0e0, 0x1e11e1e1, 0x41000000, 0x0, 0x41000000⟩,
  ⟨0x842100, 0xf00f00, 0xaaaaaaaa, 0x500500, 0xaa5aa5aa, 0x40000, 0x0, 0x40000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb291 : rawRefute rb23 11906400 7 := by
  apply check_bank [(11545952,7), (372064,6), (11906048,6), (101472,5), (338240,5), (10823680,5)] hw291 (by decide +kernel)
  exact (ball_cons hb285 (ball_cons hb286 (ball_cons hb287 (ball_cons hb288 (ball_cons hb289 (ball_cons hb290 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb292 : rawRefute rb23 28340064 7 := inferred_bank [(11545952,7)] [] (ball_cons hb285 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb293 : rawRefute rb23 20565600 6 := inferred_bank [(101472,5), (3148896,5)] [] (ball_cons hb288 (ball_cons hb284 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb294 : rawRefute rb23 913248 6 := inferred_bank [(101472,5)] [] (ball_cons hb288 ball_nil)
set_option maxRecDepth 180000 in
lemma hb295 : rawRefute rb23 28115776 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb296 : rawRefute rb23 29197152 6 := inferred_bank [(28115776,5)] [] (ball_cons hb295 ball_nil)
set_option maxRecDepth 180000 in
lemma hb297 : rawRefute rb23 642656 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb298 : rawRefute rb23 879424 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb299 : rawRefute rb23 19943008 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb300 : rawRefute rb23 28512 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb301 : rawRefute rb23 11616 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb302 : rawRefute rb23 20064 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb303 : rawRefute rb23 27456 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb304 : rawRefute rb23 11545600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb305 : rawRefute rb23 3168 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb306 : rawRefute rb23 10560 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb307 : rawRefute rb23 3247200 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb308 : rawRefute rb23 10824000 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb309 : rawRefute rb23 10496320 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb310 : rawRefute rb23 28339200 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb311 : rawRefute rb23 27289600 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb312 : rawRefute rb23 28114944 3 := empty_bank
def hw313 : List W := [
  ⟨0x360, 0x7f, 0x70e1c3870e1c387, 0x78, 0x70e1c3870e1c3f8, 0x41040000001000040000001000001000040000040000000000, 0x0, 0x41040000001000040000001000001000040000040000000000⟩,
  ⟨0x6c00, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0x40000040000000000000000000000000000000001000000000, 0x0, 0x40000040000000000000000000000000000000001000000000⟩,
  ⟨0xd8000, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0x40001041000001041041041040040000041000000000000001040, 0x0, 0x40001041000001041041041040040000041000000000000001040⟩,
  ⟨0x1b00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x41001041040001040000001041000040000000, 0x0, 0x41001041040001040000001041000040000000⟩,
  ⟨0x108420, 0x1fc000fe03f80, 0x102040810204081, 0x1f8000fc03f00, 0x103f8081fc07f01, 0x41001041001040001000001001001040001000000001000000, 0x0, 0x41001041001040001000001001001040001000000001000000⟩,
  ⟨0x842100, 0x3f8001fc000, 0x42850a142850a142, 0x1e8000f4000, 0x428509ec284f6142, 0x40001000040000040040001000040000000040000, 0x0, 0x40001000040000040040001000040000000040000⟩,
  ⟨0x1084200, 0x7f00000000000000, 0x3468d1a3468d1a34, 0x4b00000000000000, 0x4b68d1a3468d1a34, 0x1001041041040001001041040000040001000000001001, 0x0, 0x1001041041040001001041040000040001000000001001⟩]
def hd313 := bankData rb23 29224800 9 [(11906400,8), (28340064,8), (11545952,7), (20565600,7), (28142400,7), (913248,7), (29197152,7), (29223936,7), (372064,6), (642656,6), (879424,6), (11906048,6), (19943008,6), (27290432,6), (28141568,6), (101472,5), (338240,5), (3148896,5), (10823680,5), (28512,6), (11616,5), (20064,5), (27456,5), (11545600,5), (3168,4), (10560,4), (10496000,4), (3247200,5), (10824000,5), (28115776,5), (10496320,4), (28339200,5), (27289600,4), (28114944,4), (27060000,6), (26240800,5)] hw313
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb313 : rawRefute rb23 29224800 9 := by
  refine bank_parts hd313 ?_ ?_
  · exact (ball_cons hb291 (ball_cons hb292 (ball_cons hb285 (ball_cons hb293 (ball_cons (from_global lower100) (ball_cons hb294 (ball_cons hb296 (ball_cons (from_global lower105) (ball_cons hb286 (ball_cons hb297 (ball_cons hb298 (ball_cons hb287 (ball_cons hb299 (ball_cons (from_global lower53) (ball_cons (from_global lower92) (ball_cons hb288 (ball_cons hb289 (ball_cons hb284 (ball_cons hb290 (ball_cons hb300 (ball_cons hb301 (ball_cons hb302 (ball_cons hb303 (ball_cons hb304 (ball_cons hb305 (ball_cons hb306 (ball_cons (from_bank hb267) (ball_cons hb307 (ball_cons hb308 (ball_cons hb295 (ball_cons hb309 (ball_cons hb310 (ball_cons hb311 (ball_cons hb312 (ball_cons (from_global lower78) (ball_cons (from_global lower82) ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd313) (bankSearch hd313) 1 (by decide +kernel)
    apply all_next (bankStates hd313) (bankSearch hd313) 1 1 (by decide +kernel)
    apply all_next (bankStates hd313) (bankSearch hd313) 2 1 (by decide +kernel)
    apply all_next (bankStates hd313) (bankSearch hd313) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb314 : rawRefute rb24 3148896 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb315 : rawRefute rb24 11545952 6 := inferred_bank [(3148896,5)] [] (ball_cons hb314 ball_nil)
set_option maxRecDepth 180000 in
lemma hb316 : rawRefute rb24 19943008 5 := empty_bank
def hw317 : List W := [
  ⟨0x13, 0x3ff, 0x42108421, 0x3de, 0x421087de, 0x41, 0x0, 0x41⟩,
  ⟨0x260, 0x7c00, 0x18c6318c6, 0x6400, 0x18c6364c6, 0x0, 0x0, 0x0⟩,
  ⟨0x4c00, 0xf8000, 0x6318c6318, 0x38000, 0x63183e318, 0x0, 0x0, 0x0⟩,
  ⟨0x200842, 0x3e007fe0, 0x210842108, 0x2e005ee0, 0x22e845ee8, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x7c0000000, 0x56b5ad6b5, 0x280000000, 0x2ab5ad6b5, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb317 : rawRefute rb24 19943027 7 := inferred_bank [(3148896,5), (19943008,6)] hw317 (ball_cons hb314 (ball_cons hb316 ball_nil))
set_option maxRecDepth 180000 in
lemma hb318 : rawRefute rb24 11545600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb319 : rawRefute rb24 28339200 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb320 : rawRefute rb24 26240025 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb321 : rawRefute rb24 26240000 4 := empty_bank
def hw322 : List W := [
  ⟨0x1b, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x40041, 0x0, 0x40041⟩,
  ⟨0x6c00, 0xffc00, 0x318c6318c, 0x9cc00, 0x318c9cd8c, 0x0, 0x0, 0x0⟩,
  ⟨0x200802, 0x3e0003e0, 0x108421084, 0x36000360, 0x136421364, 0x41000, 0x0, 0x41000⟩,
  ⟨0x802008, 0xf8000, 0x46318c631, 0x70000, 0x463174631, 0x0, 0x0, 0x0⟩,
  ⟨0x1004010, 0x7c0000000, 0x294a5294a, 0x540000000, 0x554a5294a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb322 : rawRefute rb24 28339227 7 := by
  apply check_bank [(11545600,5), (28339200,6), (26240025,6), (26240000,5)] hw322 (by decide +kernel)
  exact (ball_cons hb318 (ball_cons hb319 (ball_cons hb320 (ball_cons hb321 ball_nil))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb323 : rawRefute rb24 28340064 7 := inferred_bank [(11545952,7)] [] (ball_cons hb315 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb324 : rawRefute rb24 11545963 6 := inferred_bank [(11545952,7)] [] (ball_cons hb315 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb325 : rawRefute rb24 26240825 6 := inferred_bank [(26240000,5)] [] (ball_cons hb321 ball_nil)
set_option maxRecDepth 180000 in
lemma hb326 : rawRefute rb24 26240800 5 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb327 : rawRefute rb24 27290458 6 := inferred_bank [(27289626,6)] [] (ball_cons (from_global lower48) ball_nil)
set_option maxRecDepth 180000 in
lemma hb328 : rawRefute rb24 25191192 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb329 : rawRefute rb24 20083 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb330 : rawRefute rb24 3171 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb331 : rawRefute rb24 20064 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb332 : rawRefute rb24 25191168 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb333 : rawRefute rb29 3148899 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb334 : rawRefute rb29 11545611 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb335 : rawRefute rb24 19942419 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb336 : rawRefute rb24 3168 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb337 : rawRefute rb24 10496000 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb338 : rawRefute rb24 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb339 : rawRefute rb24 27675 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb340 : rawRefute rb24 28512 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb341 : rawRefute rb24 28312443 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb342 : rawRefute rb24 11275 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb343 : rawRefute rb24 11616 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb344 : rawRefute rb24 10496010 3 := empty_bank
def hw345 : List W := [
  ⟨0x1b, 0xffff, 0x303030303030303, 0xfcfc, 0x30303030303fcfc, 0x1000040041040000040040040000000001041040041000040001, 0x0, 0x1000040041040000040040040000000001041040041000040001⟩,
  ⟨0x360, 0xff0000, 0x1c1c1c1c1c1c1c1c, 0xe30000, 0x1c1c1c1c1ce31c1c, 0x40040001041001040001000001000000001040001001000001000, 0x0, 0x40040001041001040001000001000000001040001001000001000⟩,
  ⟨0x6c00, 0xffff000000, 0x6060606060606060, 0x9f9f000000, 0x6060609f9f606060, 0x1000000000000000000000000000000000000000000000000, 0x0, 0x1000000000000000000000000000000000000000000000000⟩,
  ⟨0x200842, 0xff000000ffff00, 0x2020202020202020, 0xdf000000dfdf00, 0x20df202020dfdf20, 0x40000000041000000000040001000041000040000000, 0x0, 0x40000000041000000000040001000041000040000000⟩,
  ⟨0x802108, 0xff00000000, 0x8989898989898989, 0x7600000000, 0x8989897689898989, 0x41001000041000040000000001000040000000040, 0x0, 0x41001000041000040000000001000040000000040⟩,
  ⟨0x1004210, 0xff00000000000000, 0x5252525252525252, 0xad00000000000000, 0xad52525252525252, 0x41040000001040041000001000001000000041000000001000001, 0x0, 0x41040000001040041000001000001000000041000000001000001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb345 : rawRefute rb24 28340091 9 := by
  apply check_bank [(11545952,7), (19943027,8), (28339227,8), (28340064,8), (11545963,7), (26240825,7), (28339200,6), (19943008,6), (26240025,6), (26240800,6), (3148896,5), (11545600,5), (26240000,5), (28539,7), (27290458,7), (25191192,6), (11627,6), (20083,6), (27289626,6), (27290432,6), (3171,5), (20064,5), (25190424,5), (25191168,5), (3148899,5), (11545611,5), (19942419,5), (3168,4), (10496000,4), (25190400,4), (27675,5), (28512,5), (28312443,5), (11275,4), (11616,4), (10496010,4)] hw345 (by decide +kernel)
  exact (ball_cons hb315 (ball_cons hb317 (ball_cons hb322 (ball_cons hb323 (ball_cons hb324 (ball_cons hb325 (ball_cons hb319 (ball_cons hb316 (ball_cons hb320 (ball_cons hb326 (ball_cons hb314 (ball_cons hb318 (ball_cons hb321 (ball_cons (from_global lower16) (ball_cons hb327 (ball_cons hb328 (ball_cons (from_global lower1) (ball_cons hb329 (ball_cons (from_global lower48) (ball_cons (from_global lower53) (ball_cons hb330 (ball_cons hb331 (ball_cons (from_bank hb242) (ball_cons hb332 (ball_cons (from_bank hb333) (ball_cons (from_bank hb334) (ball_cons hb335 (ball_cons hb336 (ball_cons hb337 (ball_cons hb338 (ball_cons hb339 (ball_cons hb340 (ball_cons hb341 (ball_cons hb342 (ball_cons hb343 (ball_cons hb344 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb346 : rawRefute rb25 164005 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb347 : rawRefute rb25 426413 5 := empty_bank
def hw348 : List W := [
  ⟨0xd, 0x1f, 0xc6318c63, 0x1c, 0xc6318c7c, 0x0, 0x0, 0x0⟩,
  ⟨0x1a0, 0x3e0, 0x318c6318c, 0x260, 0x318c6326c, 0x0, 0x0, 0x0⟩,
  ⟨0xd00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0x41, 0x0, 0x41⟩,
  ⟨0x420084, 0x7c00f83e0, 0x42108421, 0x7800f03c0, 0x7821f07c1, 0x0, 0x0, 0x0⟩,
  ⟨0x840108, 0x1f00000, 0x6b5ad6b5a, 0x500000, 0x6b45d6b5a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb348 : rawRefute rb25 14057901 7 := inferred_bank [(164005,5), (426413,6)] hw348 (ball_cons hb346 (ball_cons hb347 ball_nil))
set_option maxRecDepth 180000 in
lemma hb349 : rawRefute rb25 27033600 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb350 : rawRefute rb25 27033625 5 := empty_bank
def hw351 : List W := [
  ⟨0x1d, 0x1f, 0x1ce739ce7, 0x18, 0x1ce739cf8, 0x1, 0x0, 0x1⟩,
  ⟨0x1d00000, 0x7fff00000, 0x421084210, 0x3def00000, 0x3def84210, 0x0, 0x0, 0x0⟩,
  ⟨0x420004, 0x3e007c00, 0x42108421, 0x3c007800, 0x7c10f821, 0x41, 0x0, 0x41⟩,
  ⟨0x840008, 0xf8000, 0x4a5294a52, 0x68000, 0x4a526ca52, 0x0, 0x0, 0x0⟩,
  ⟨0x1080010, 0x7c0000000, 0x318c6318c, 0x4c0000000, 0x4d8c6318c, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb351 : rawRefute rb25 31359005 7 := inferred_bank [(27033600,5), (27033625,6)] hw351 (ball_cons hb349 (ball_cons hb350 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb352 : rawRefute rb25 951229 6 := inferred_bank [(164005,5)] [] (ball_cons hb346 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb353 : rawRefute rb25 22708917 6 := inferred_bank [(164005,5)] [] (ball_cons hb346 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb354 : rawRefute rb25 27034425 6 := inferred_bank [(27033600,5)] [] (ball_cons hb349 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb355 : rawRefute rb25 31359904 6 := inferred_bank [(27033600,5)] [] (ball_cons hb349 ball_nil)
set_option maxRecDepth 180000 in
lemma hb356 : rawRefute rb25 688821 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb357 : rawRefute rb25 27034400 5 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb358 : rawRefute rb25 30278556 6 := inferred_bank [(30277632,5)] [] (ball_cons (from_bank hb264) ball_nil)
set_option maxRecDepth 180000 in
lemma hb359 : rawRefute rb25 5243045 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb360 : rawRefute rb25 30409661 6 := inferred_bank [(5243045,5)] [] (ball_cons hb359 ball_nil)
set_option maxRecDepth 180000 in
lemma hb361 : rawRefute rb25 957 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb362 : rawRefute rb25 25953048 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb363 : rawRefute rb25 13631917 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb364 : rawRefute rb25 22020789 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb365 : rawRefute rb25 30278528 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb366 : rawRefute rb25 429 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb367 : rawRefute rb25 693 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb368 : rawRefute rb25 25953024 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb369 : rawRefute rb25 5406885 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb370 : rawRefute rb25 31358976 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb371 : rawRefute rb25 14057485 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb372 : rawRefute rb25 165 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb373 : rawRefute rb25 950301 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb374 : rawRefute rb25 9732393 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb375 : rawRefute rb25 820025 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb376 : rawRefute rb25 14057888 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb377 : rawRefute rb25 22708245 3 := empty_bank
def hw378 : List W := [
  ⟨0x1d, 0xff, 0x707070707070707, 0xf8, 0x7070707070707f8, 0x1000001000040041000000040000000000040040000040000000, 0x0, 0x1000001000040041000000040000000000040040000040000000⟩,
  ⟨0x3a0, 0xff00, 0x3838383838383838, 0xc700, 0x383838383838c738, 0x40000041001040040040000001000000000040001000000000040, 0x0, 0x40000041001040040040000001000000000040001000000000040⟩,
  ⟨0x1d00000, 0xffffff0000000000, 0x8080808080808080, 0x7f7f7f0000000000, 0x7f7f7f8080808080, 0x40040040000000000041000000001000001000041000001000, 0x0, 0x40040040000000000041000000001000001000041000001000⟩,
  ⟨0x420084, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0x41001000000001040000000000040000040041000001000000, 0x0, 0x41001000000001040000000000040000040041000001000000⟩,
  ⟨0x840108, 0xff00000000, 0x9292929292929292, 0x6d00000000, 0x9292926d92929292, 0x40000000040001000001040000040000000001000040000040000, 0x0, 0x40000000040001000001040000040000000001000040000040000⟩,
  ⟨0x1080210, 0xff00000000000000, 0x6464646464646464, 0x9b00000000000000, 0x9b64646464646464, 0x1001000041001000001001000001000000001000001000000001, 0x0, 0x1001000041001000001001000001000000001000001000000001⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb378 : rawRefute rb25 31359933 9 := by
  apply check_bank [(14057901,8), (31359005,8), (951229,7), (22708917,7), (27034425,7), (31359904,7), (426413,6), (688821,6), (27033625,6), (27034400,6), (164005,5), (27033600,5), (30278556,7), (30409661,7), (957,6), (25953048,6), (13631917,6), (22020789,6), (30277660,6), (30278528,6), (429,5), (693,5), (5243045,5), (25952280,5), (25953024,5), (30277632,5), (5406885,5), (31358976,5), (14057485,5), (165,4), (25952256,4), (950301,4), (9732393,4), (820025,4), (14057888,4), (22708245,4)] hw378 (by decide +kernel)
  exact (ball_cons hb348 (ball_cons hb351 (ball_cons hb352 (ball_cons hb353 (ball_cons hb354 (ball_cons hb355 (ball_cons hb347 (ball_cons hb356 (ball_cons hb350 (ball_cons hb357 (ball_cons hb346 (ball_cons hb349 (ball_cons hb358 (ball_cons hb360 (ball_cons hb361 (ball_cons hb362 (ball_cons hb363 (ball_cons hb364 (ball_cons (from_bank hb262) (ball_cons hb365 (ball_cons hb366 (ball_cons hb367 (ball_cons hb359 (ball_cons (from_bank hb263) (ball_cons hb368 (ball_cons (from_bank hb264) (ball_cons hb369 (ball_cons hb370 (ball_cons hb371 (ball_cons hb372 (ball_cons (from_bank hb268) (ball_cons hb373 (ball_cons hb374 (ball_cons hb375 (ball_cons hb376 (ball_cons hb377 ball_nil))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 180000 in
lemma hb379 : rawRefute rb26 11275 4 := empty_bank
def hw380 : List W := [
  ⟨0xf, 0x3ff, 0xc6318c63, 0x39c, 0xc6318f9c, 0x0, 0x0, 0x0⟩,
  ⟨0xf00000, 0x7fff00000, 0x421084210, 0x3def00000, 0x3def84210, 0x1, 0x0, 0x1⟩,
  ⟨0x200802, 0x3e0003e0, 0x108421084, 0x36000360, 0x136421364, 0x0, 0x0, 0x0⟩,
  ⟨0x401004, 0x7c0000000, 0x25294a529, 0x580000000, 0x59294a529, 0x1, 0x0, 0x1⟩,
  ⟨0x802008, 0xf8000, 0x4a5294a52, 0x68000, 0x4a526ca52, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb380 : rawRefute rb26 15744015 8 := inferred_bank [(11275,5)] hw380 (ball_cons hb379 ball_nil)
set_option maxRecDepth 180000 in
lemma hb381 : rawRefute rb27 165 3 := empty_bank
def hw382 : List W := [
  ⟨0x7, 0xff, 0x11111, 0xee, 0x111ee, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xf0000, 0xccccc, 0x30000, 0x3cccc, 0x1, 0x0, 0x1⟩,
  ⟨0x842, 0xff0, 0x44444, 0xbb0, 0x44bb4, 0x1, 0x0, 0x1⟩,
  ⟨0x1084, 0xf000, 0x99999, 0x6000, 0x96999, 0x0, 0x0, 0x0⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb382 : rawRefute rb27 7399 7 := inferred_bank [(165,4)] hw382 (ball_cons hb381 ball_nil)
set_option maxRecDepth 180000 in
lemma hb383 : rawRefute rb28 165 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb384 : rawRefute rb28 7399 6 := inferred_bank [(165,4)] [] (ball_cons hb383 ball_nil)
set_option maxRecDepth 180000 in
lemma hb385 : rawRefute rb28 3171 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb386 : rawRefute rb28 11627 6 := inferred_bank [(3171,5)] [] (ball_cons hb385 ball_nil)
def hw387 : List W := [
  ⟨0x1e0, 0xfff000, 0x30c30c30c, 0xcf3000, 0x30ccf330c, 0x0, 0x0, 0x0⟩,
  ⟨0x3c00, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0x0, 0x0, 0x0⟩,
  ⟨0x842, 0x3ffc0, 0x410410410, 0x2fbc0, 0x41042fbd0, 0x0, 0x0, 0x0⟩,
  ⟨0x1084, 0xfc0000, 0x861861861, 0x780000, 0x8617a1861, 0x40, 0x0, 0x40⟩,
  ⟨0x2108, 0xfc0000000, 0x28a28a28a, 0xd40000000, 0xd4a28a28a, 0x1, 0x0, 0x1⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb387 : rawRefute rb28 15855 8 := inferred_bank [(7399,7), (11627,7)] hw387 (ball_cons hb384 (ball_cons hb386 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb388 : rawRefute rb29 7399 6 := inferred_bank [(3171,5)] [] (ball_cons (from_bank hb330) ball_nil)
set_option maxRecDepth 180000 in
lemma hb389 : rawRefute rb29 7340263 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb390 : rawRefute rb29 7347424 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb391 : rawRefute rb29 3148896 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb392 : rawRefute rb29 5248160 4 := empty_bank
def hw393 : List W := [
  ⟨0x7, 0xff, 0x11111111, 0xee, 0x111111ee, 0x40041000, 0x0, 0x40041000⟩,
  ⟨0xe0, 0xff00, 0x22222222, 0xdd00, 0x2222dd22, 0x0, 0x0, 0x0⟩,
  ⟨0x1c00, 0xf0000, 0xcccccccc, 0x30000, 0xccc3cccc, 0x1000040, 0x0, 0x1000040⟩,
  ⟨0x700000, 0xfff00000, 0x0, 0xfff00000, 0xfff00000, 0x1, 0x0, 0x1⟩,
  ⟨0x200842, 0xf000ff0, 0x44444444, 0xb000bb0, 0x4b444bb4, 0x41000000, 0x0, 0x41000000⟩,
  ⟨0x401084, 0xf000f000, 0x99999999, 0x60006000, 0x69996999, 0x40000, 0x0, 0x40000⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb393 : rawRefute rb29 7347431 7 := by
  apply check_bank [(7399,7), (7340263,6), (7347424,6), (3148896,5), (5243045,5), (5248160,5)] hw393 (by decide +kernel)
  exact (ball_cons hb388 (ball_cons hb389 (ball_cons hb390 (ball_cons hb391 (ball_cons (from_bank hb359) (ball_cons hb392 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb394 : rawRefute rb29 11545963 6 := inferred_bank [(3171,5), (3148896,5)] [] (ball_cons (from_bank hb330) (ball_cons hb391 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb395 : rawRefute rb29 15729135 6 := inferred_bank [(5243045,5)] [] (ball_cons (from_bank hb359) ball_nil)
set_option maxRecDepth 180000 in
lemma hb396 : rawRefute rb29 495 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb397 : rawRefute rb29 231 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb398 : rawRefute rb29 7392 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb399 : rawRefute rb29 5280 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb400 : rawRefute rb29 5248165 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb401 : rawRefute rb29 13644813 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb402 : rawRefute rb29 5285 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb403 : rawRefute rb29 15375 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb404 : rawRefute rb29 15840 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb405 : rawRefute rb29 15744000 4 := empty_bank
def hw406 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x41000000000000041001000001001001001040000040000000000, 0x0, 0x41000000000000041001000001001001001040000040000000000⟩,
  ⟨0x1e0, 0xfffc000, 0xc183060c183060c, 0xe7cc000, 0xc183060ce7cc60c, 0x40040041040000000000000000000000000000000001000000000, 0x0, 0x40040041040000000000000000000000000000000001000000000⟩,
  ⟨0x3c00, 0x3fff0000000, 0x3060c183060c1830, 0x27cf0000000, 0x3060c27cf60c1830, 0x40041040040000040001000000040000000, 0x0, 0x40041040040000040001000000040000000⟩,
  ⟨0xf00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x1041000001000041041041040000040000000041000000001040, 0x0, 0x1041000001000041041041040000040000000041000000001040⟩,
  ⟨0x200842, 0xfe0000001fff80, 0x1020408102040810, 0xde0000001bf780, 0x10de4081021bf790, 0x1040000040040040040001040001040000040000001000000, 0x0, 0x1040000040040040040001040001040000040000001000000⟩,
  ⟨0x401084, 0x7f0000000fe00000, 0x2142850a142850a1, 0x5e0000000bc00000, 0x5e42850a1bc850a1, 0x1000001001000000000001040001000001000000040000, 0x0, 0x1000001001000000000001040001000001000000040000⟩,
  ⟨0x802108, 0x3f800000000, 0x4a952a54a952a54a, 0x1a800000000, 0x4a9529aca952a54a, 0x1000000041041041001001041040000041000000000001001, 0x0, 0x1000000041041041001001041040000041000000000001001⟩]
def hd406 := bankData rb29 15744495 9 [(7347431,8), (15855,8), (7399,7), (11545963,7), (13645229,7), (15729135,7), (15744015,7), (15744480,7), (11627,6), (13741,6), (7340263,6), (7347424,6), (11545952,6), (13631917,6), (13645216,6), (3171,5), (3148896,5), (5243045,5), (5248160,5), (495,6), (231,5), (429,5), (7392,5), (165,4), (3168,4), (5280,4), (3148899,5), (5248165,5), (14798,6), (14694414,6), (11545611,5), (13644813,5), (5285,4), (15375,5), (15840,5), (15744000,5)] hw406
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb406 : rawRefute rb29 15744495 9 := by
  refine bank_parts hd406 ?_ ?_
  · exact (ball_cons hb393 (ball_cons (from_global lower4) (ball_cons hb388 (ball_cons hb394 (ball_cons (from_global lower44) (ball_cons hb395 (ball_cons (from_global lower39) (ball_cons (from_global lower42) (ball_cons (from_global lower1) (ball_cons (from_global lower2) (ball_cons hb389 (ball_cons hb390 (ball_cons (from_global lower40) (ball_cons (from_bank hb363) (ball_cons (from_global lower41) (ball_cons (from_bank hb330) (ball_cons hb391 (ball_cons (from_bank hb359) (ball_cons hb392 (ball_cons hb396 (ball_cons hb397 (ball_cons (from_bank hb366) (ball_cons hb398 (ball_cons (from_bank hb372) (ball_cons (from_bank hb336) (ball_cons hb399 (ball_cons hb333 (ball_cons hb400 (ball_cons (from_global lower3) (ball_cons (from_global lower38) (ball_cons hb334 (ball_cons hb401 (ball_cons hb402 (ball_cons hb403 (ball_cons hb404 (ball_cons hb405 ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd406) (bankSearch hd406) 1 (by decide +kernel)
    apply all_next (bankStates hd406) (bankSearch hd406) 1 1 (by decide +kernel)
    apply all_next (bankStates hd406) (bankSearch hd406) 2 1 (by decide +kernel)
    apply all_next (bankStates hd406) (bankSearch hd406) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb407 : rawRefute rb30 14070784 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb408 : rawRefute rb30 27059200 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb409 : rawRefute rb30 13644800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb410 : rawRefute rb30 26240000 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb411 : rawRefute rb30 27033600 4 := empty_bank
def hw412 : List W := [
  ⟨0x7400, 0xff, 0x33333333, 0xcc, 0x333333cc, 0x40000000, 0x0, 0x40000000⟩,
  ⟨0xe8000, 0xfff00, 0x44444444, 0xbbb00, 0x444bbb44, 0x1040000, 0x0, 0x1040000⟩,
  ⟨0x108400, 0xf00f0f, 0x0, 0xf00f0f, 0xf00f0f, 0x1, 0x0, 0x1⟩,
  ⟨0x421000, 0xf00f000, 0x11111111, 0xe00e000, 0x1e11e111, 0x41001000, 0x0, 0x41001000⟩,
  ⟨0x842000, 0xf00f0, 0x88888888, 0x70070, 0x88878878, 0x0, 0x0, 0x0⟩,
  ⟨0x1084000, 0xf0000000, 0x66666666, 0x90000000, 0x96666666, 0x40040, 0x0, 0x40040⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb412 : rawRefute rb30 31388672 7 := by
  apply check_bank [(30306304,7), (14070784,6), (27059200,6), (13644800,5), (26240000,5), (27033600,5)] hw412 (by decide +kernel)
  exact (ball_cons (from_bank hb224) (ball_cons hb407 (ball_cons hb408 (ball_cons hb409 (ball_cons hb410 (ball_cons hb411 ball_nil))))))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb413 : rawRefute rb30 30307200 7 := inferred_bank [(30306304,7)] [] (ball_cons (from_bank hb224) ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb414 : rawRefute rb30 31359904 6 := inferred_bank [(27033600,5), (30277632,5)] [] (ball_cons hb411 (ball_cons (from_bank hb223) ball_nil))
set_option maxRecDepth 180000 in
lemma hb415 : rawRefute rb30 22042272 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb416 : rawRefute rb30 22730400 6 := inferred_bank [(22042272,5)] [] (ball_cons hb415 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb417 : rawRefute rb30 27060000 6 := inferred_bank [(26240000,5)] [] (ball_cons hb410 ball_nil)
set_option maxRecDepth 180000 in
lemma hb418 : rawRefute rb30 26240800 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb419 : rawRefute rb30 27034400 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb420 : rawRefute rb30 30278528 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb421 : rawRefute rb30 25977600 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb422 : rawRefute rb30 25953024 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb423 : rawRefute rb30 12595200 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb424 : rawRefute rb30 25952256 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb425 : rawRefute rb30 31358976 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb426 : rawRefute rb30 12988800 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb427 : rawRefute rb30 5248160 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb428 : rawRefute rb30 12595584 3 := empty_bank
def hw429 : List W := [
  ⟨0x3a0, 0x7f, 0x70e1c3870e1c387, 0x78, 0x70e1c3870e1c3f8, 0x1001041041040001001041040001000040000000001001, 0x0, 0x1001041041040001001041040001000040000000001001⟩,
  ⟨0x7400, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0x1001000001000001040001000040000000001000000, 0x0, 0x1001000001000001040001000040000000001000000⟩,
  ⟨0xe8000, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0x41001040040041000040000001040040001001000000040000, 0x0, 0x41001040040041000040000001040040001001000000040000⟩,
  ⟨0x108420, 0x1fc000fe03f80, 0x102040810204081, 0x1f8000fc03f00, 0x103f8081fc07f01, 0x40041000001041041041041000001040000000000000001040, 0x0, 0x40041000001041041041041000001040000000000000001040⟩,
  ⟨0x421080, 0xfe0007f000007f, 0x810204081020408, 0xee000770000077, 0x8ee204771020477, 0x1040041040040041000001041000040000000000, 0x0, 0x1040041040040041000001041000040000000000⟩,
  ⟨0x842100, 0x3f8001fc000, 0x42850a142850a142, 0x1e8000f4000, 0x428509ec284f6142, 0x1000040000000000000000000000000000000001000000000, 0x0, 0x1000040000000000000000000000000000000001000000000⟩,
  ⟨0x1084200, 0x7f00000000000000, 0x3468d1a3468d1a34, 0x4b00000000000000, 0x4b68d1a3468d1a34, 0x40041040000000001000001000000040000000041000040000000, 0x0, 0x40041040000000001000001000000040000000041000040000000⟩]
def hd429 := bankData rb30 31389600 9 [(31388672,8), (30307200,8), (30306304,7), (30439328,7), (31359904,7), (14071200,7), (22730400,7), (27060000,7), (13645216,6), (14070784,6), (26240800,6), (27034400,6), (27059200,6), (29389696,6), (30278528,6), (13644800,5), (26240000,5), (27033600,5), (30277632,5), (25977600,6), (12988416,5), (25191168,5), (25953024,5), (25976832,5), (12595200,4), (25190400,4), (25952256,4), (30438400,5), (31358976,5), (22042272,5), (29388800,4), (12988800,5), (5248160,4), (12595584,4), (980896,6), (439712,5)] hw429
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb429 : rawRefute rb30 31389600 9 := by
  refine bank_parts hd429 ?_ ?_
  · exact (ball_cons hb412 (ball_cons hb413 (ball_cons (from_bank hb224) (ball_cons (from_global lower56) (ball_cons hb414 (ball_cons (from_global lower75) (ball_cons hb416 (ball_cons hb417 (ball_cons (from_global lower41) (ball_cons hb407 (ball_cons hb418 (ball_cons hb419 (ball_cons hb408 (ball_cons (from_global lower51) (ball_cons hb420 (ball_cons hb409 (ball_cons hb410 (ball_cons hb411 (ball_cons (from_bank hb223) (ball_cons hb421 (ball_cons (from_bank hb241) (ball_cons (from_bank hb332) (ball_cons hb422 (ball_cons (from_bank hb244) (ball_cons hb423 (ball_cons (from_bank hb338) (ball_cons hb424 (ball_cons (from_global lower77) (ball_cons hb425 (ball_cons hb415 (ball_cons (from_global lower87) (ball_cons hb426 (ball_cons hb427 (ball_cons hb428 (ball_cons (from_global lower23) (ball_cons (from_global lower81) ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd429) (bankSearch hd429) 1 (by decide +kernel)
    apply all_next (bankStates hd429) (bankSearch hd429) 1 1 (by decide +kernel)
    apply all_next (bankStates hd429) (bankSearch hd429) 2 1 (by decide +kernel)
    apply all_next (bankStates hd429) (bankSearch hd429) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb430 : rawRefute rb32 12672 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb431 : rawRefute rb32 14798 6 := inferred_bank [(10250,4), (12672,4)] [] (ball_cons (from_bank hb33) (ball_cons hb430 ball_nil))
set_option maxRecDepth 180000 in
lemma hb432 : rawRefute rb32 25190400 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb433 : rawRefute rb32 27289626 6 := inferred_bank [(10250,4), (25190400,4)] [] (ball_cons (from_bank hb33) (ball_cons hb432 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb434 : rawRefute rb32 14694862 7 := inferred_bank [(14798,7)] [] (ball_cons hb431 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb435 : rawRefute rb32 27290458 7 := inferred_bank [(27289626,7)] [] (ball_cons hb433 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb436 : rawRefute rb32 29389696 6 := inferred_bank [(12672,4), (25190400,4)] [] (ball_cons hb430 (ball_cons hb432 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb437 : rawRefute rb32 29389724 7 := inferred_bank [(29389696,7)] [] (ball_cons hb436 ball_nil)
set_option maxRecDepth 180000 in
lemma hb438 : rawRefute rb32 10560 3 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb439 : rawRefute rb32 27290432 6 := inferred_bank [(10560,4), (25190400,4)] [] (ball_cons hb438 (ball_cons hb432 ball_nil))
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb440 : rawRefute rb32 31710 6 := inferred_bank [(14798,7)] [] (ball_cons hb431 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb441 : rawRefute rb32 31488960 6 := inferred_bank [(27290432,7)] [] (ball_cons hb439 ball_nil)
set_option maxRecDepth 180000 in
lemma hb442 : rawRefute rb32 10496330 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb443 : rawRefute rb32 12595596 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb444 : rawRefute rb32 25191192 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb445 : rawRefute rb32 10570 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb446 : rawRefute rb32 12684 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb447 : rawRefute rb32 10496320 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb448 : rawRefute rb32 12595584 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb449 : rawRefute rb32 25190424 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb450 : rawRefute rb32 25191168 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb451 : rawRefute rb32 31680 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb452 : rawRefute rb32 27482 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb453 : rawRefute rb32 29596 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb454 : rawRefute rb32 14694848 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb455 : rawRefute rb32 14350 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb456 : rawRefute rb32 14784 3 := empty_bank
def hw457 : List W := [
  ⟨0x1e, 0x1ff, 0x1c0e070381c0e07, 0x1f8, 0x1c0e070381c0ff8, 0x1000040001041041040040040040000000001000041000000000, 0x0, 0x1000040001041041040040040040000000001000041000000000⟩,
  ⟨0x3c0, 0x7fffe00, 0x6030180c0603018, 0x79fce00, 0x6030180c79fce18, 0x40041000000041040001001001001000000000040000040000040, 0x0, 0x40041000000041040001001001001000000000040000040000040⟩,
  ⟨0x1e00000, 0x7ffffff000000000, 0x4020100804020100, 0x3fdfeff000000000, 0x3fdfeff804020100, 0x41040001041000001041000000000041000000001000000000001, 0x0, 0x41040001041000001041000000000041000000001000000000001⟩,
  ⟨0x200842, 0x1ff00003ffff, 0x804020100804020, 0x1df00003bfdf, 0x8041df10083bfdf, 0x1001000041001000041041000040041000000040001000000, 0x0, 0x1001000041001000041041000040041000000040001000000⟩,
  ⟨0x401084, 0x3fe00007fc0000, 0x1048241209048241, 0x37c00006f80000, 0x1077c4120ef88241, 0x40000000040040040041041000041001040040000001000040040, 0x0, 0x40000000040040040041041000041001040040000001000040040⟩,
  ⟨0x802108, 0xff8000000, 0x42a150a8542a150a, 0x7a8000000, 0x42a150a7ac2a150a, 0x0, 0x0, 0x0⟩,
  ⟨0x1004210, 0x7fc0000000000000, 0x25128944a2512894, 0x5ac0000000000000, 0x5ad28944a2512894, 0x1040040000001041041000041041041001040000000040001001, 0x0, 0x1040040000001041041000041041041001040000000040001001⟩]
def hd457 := bankData rb32 31488990 9 [(14798,7), (27289626,7), (14694862,8), (27290458,8), (29389724,8), (14694414,7), (27290432,7), (29389696,7), (31710,7), (31488030,7), (31488960,7), (10496330,6), (12595596,6), (25191192,6), (10570,5), (12684,5), (10496010,5), (10496320,5), (12595212,5), (12595584,5), (25190424,5), (25191168,5), (10250,4), (10560,4), (12672,4), (10496000,4), (12595200,4), (25190400,4), (31680,5), (27482,5), (29596,5), (14694848,5), (29388828,5), (14350,4), (14784,4), (26650,4)] hw457
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb457 : rawRefute rb32 31488990 9 := by
  refine bank_parts hd457 ?_ ?_
  · exact (ball_cons hb431 (ball_cons hb433 (ball_cons hb434 (ball_cons hb435 (ball_cons hb437 (ball_cons (from_bank hb35) (ball_cons hb439 (ball_cons hb436 (ball_cons hb440 (ball_cons hb38 (ball_cons hb441 (ball_cons hb442 (ball_cons hb443 (ball_cons hb444 (ball_cons hb445 (ball_cons hb446 (ball_cons (from_bank hb45) (ball_cons hb447 (ball_cons (from_bank hb47) (ball_cons hb448 (ball_cons hb449 (ball_cons hb450 (ball_cons (from_bank hb33) (ball_cons hb438 (ball_cons hb430 (ball_cons (from_bank hb53) (ball_cons (from_bank hb34) (ball_cons hb432 (ball_cons hb451 (ball_cons hb452 (ball_cons hb453 (ball_cons hb454 (ball_cons hb52 (ball_cons hb455 (ball_cons hb456 (ball_cons hb55 ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd457) (bankSearch hd457) 1 (by decide +kernel)
    apply all_next (bankStates hd457) (bankSearch hd457) 1 1 (by decide +kernel)
    apply all_next (bankStates hd457) (bankSearch hd457) 2 1 (by decide +kernel)
    apply all_next (bankStates hd457) (bankSearch hd457) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 180000 in
lemma hb458 : rawRefute rb33 231 4 := empty_bank
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb459 : rawRefute rb33 7399 6 := inferred_bank [(231,5)] [] (ball_cons hb458 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb460 : rawRefute rb33 7347431 7 := inferred_bank [(7399,7)] [] (ball_cons hb459 ball_nil)
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb461 : rawRefute rb33 11545963 6 := inferred_bank [(11627,6)] [] (ball_cons (from_global lower1) ball_nil)
set_option maxRecDepth 180000 in
lemma hb462 : rawRefute rb33 7340263 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb463 : rawRefute rb33 3148899 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb464 : rawRefute rb33 3171 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb465 : rawRefute rb33 12684 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb466 : rawRefute rb33 3148896 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb467 : rawRefute rb33 3168 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb468 : rawRefute rb33 10560 3 := empty_bank
set_option maxRecDepth 180000 in
lemma hb469 : rawRefute rb33 15729135 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb470 : rawRefute rb33 495 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb471 : rawRefute rb33 15840 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb472 : rawRefute rb33 14694862 5 := empty_bank
set_option maxRecDepth 180000 in
lemma hb473 : rawRefute rb33 7347424 4 := empty_bank
set_option maxRecDepth 180000 in
lemma hb474 : rawRefute rb33 7392 3 := empty_bank
def hw475 : List W := [
  ⟨0xf, 0x3fff, 0x3060c183060c183, 0x3e7c, 0x3060c183060fe7c, 0x40001000040000041041001001000000000041000000040000000, 0x0, 0x40001000040000041041001001000000000041000000040000000⟩,
  ⟨0x3c00, 0x3fff0000000, 0x3060c183060c1830, 0x27cf0000000, 0x3060c27cf60c1830, 0x1040000001040000000040040000000001000040000000000000, 0x0, 0x1040000001040000000040040000000001000040000000000000⟩,
  ⟨0xf00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0x41000000041000041041040000041040001000001040001040001, 0x0, 0x41000000041000041041040000041040001000001040001040001⟩,
  ⟨0x100421, 0x1fc07f000007f, 0x408102040810204, 0x1ec07b000007b, 0x409ec27b081027b, 0x41000000041000000000040000000000001000000000000, 0x0, 0x41000000041000000000040000000000001000000000000⟩,
  ⟨0x200842, 0xfe0000001fff80, 0x1020408102040810, 0xde0000001bf780, 0x10de4081021bf790, 0x1040000000000040040041040041001000040000000001001000, 0x0, 0x1040000000000040040041040041001000040000000001001000⟩,
  ⟨0x401084, 0x7f0000000fe00000, 0x2142850a142850a1, 0x5e0000000bc00000, 0x5e42850a1bc850a1, 0x1001000001000040040001000041000000000, 0x0, 0x1001000001000040040001000041000000000⟩,
  ⟨0x802108, 0x3f800000000, 0x4a952a54a952a54a, 0x1a800000000, 0x4a9529aca952a54a, 0x40001000000000000041041041001041041000040000000040040, 0x0, 0x40001000000000000041041041001041041000040000000040040⟩]
def hd475 := bankData rb33 15744495 9 [(15855,8), (7347431,8), (13645229,8), (7399,7), (13741,7), (15744480,7), (11545963,7), (11627,6), (14798,6), (7340263,6), (11545952,6), (13645216,6), (231,5), (3148899,6), (5248165,6), (3171,5), (5285,5), (12684,5), (3148896,5), (5243045,5), (5248160,5), (165,4), (3168,4), (5280,4), (10560,4), (12672,4), (15744015,7), (15729135,6), (495,5), (15840,5), (14694414,6), (14694862,6), (7347424,5), (13631917,5), (429,4), (7392,4)] hw475
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma hb475 : rawRefute rb33 15744495 9 := by
  refine bank_parts hd475 ?_ ?_
  · exact (ball_cons (from_global lower4) (ball_cons hb460 (ball_cons (from_bank hb68) (ball_cons hb459 (ball_cons (from_bank hb63) (ball_cons (from_global lower42) (ball_cons hb461 (ball_cons (from_global lower1) (ball_cons (from_global lower3) (ball_cons hb462 (ball_cons (from_global lower40) (ball_cons (from_global lower41) (ball_cons hb458 (ball_cons hb463 (ball_cons (from_bank hb79) (ball_cons hb464 (ball_cons (from_bank hb124) (ball_cons hb465 (ball_cons hb466 (ball_cons (from_bank hb125) (ball_cons (from_bank hb126) (ball_cons (from_bank hb61) (ball_cons hb467 (ball_cons (from_bank hb133) (ball_cons hb468 (ball_cons (from_bank hb62) (ball_cons (from_global lower39) (ball_cons hb469 (ball_cons hb470 (ball_cons hb471 (ball_cons (from_global lower38) (ball_cons hb472 (ball_cons hb473 (ball_cons hb132 (ball_cons hb135 (ball_cons hb474 ball_nil))))))))))))))))))))))))))))))))))))
  ·
    apply all_first (bankStates hd475) (bankSearch hd475) 1 (by decide +kernel)
    apply all_next (bankStates hd475) (bankSearch hd475) 1 1 (by decide +kernel)
    apply all_next (bankStates hd475) (bankSearch hd475) 2 1 (by decide +kernel)
    apply all_next (bankStates hd475) (bankSearch hd475) 3 1 (by decide +kernel)
    exact (by decide +kernel)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp0 : excludesLive 33554431 24618179 11 rb0 :=
  excludesLive_of_raw (U := 28141594) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb2
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp1 : excludesLive 33554431 24618179 11 rb1 :=
  excludesLive_of_raw (U := 32471070) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb29
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp2 : excludesLive 33554431 24618179 11 rb2 :=
  excludesLive_of_raw (U := 32471070) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb60
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp3 : excludesLive 33554431 24618179 11 rb3 :=
  excludesLive_of_raw (U := 31389629) (B := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb86
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp4 : excludesLive 33554431 24618179 11 rb4 :=
  excludesLive_of_raw (U := 1048575) (B := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb104
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp6 : excludesLive 33554431 24618179 11 rb6 :=
  excludesLive_of_raw (U := 28141568) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb106
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp7 : excludesLive 33554431 24618179 11 rb7 :=
  excludesLive_of_raw (U := 473550) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb108
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp8 : excludesLive 33554431 24618179 11 rb8 :=
  excludesLive_of_raw (U := 14798) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb110
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp9 : excludesLive 33554431 24618179 11 rb9 :=
  excludesLive_of_raw (U := 30439357) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb140
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp10 : excludesLive 33554431 24618179 11 rb10 :=
  excludesLive_of_raw (U := 15855) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb143
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp11 : excludesLive 33554431 24618179 11 rb11 :=
  excludesLive_of_raw (U := 31488990) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb176
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp12 : excludesLive 33554431 24618179 11 rb12 :=
  excludesLive_of_raw (U := 13645229) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb179
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp13 : excludesLive 33554431 24618179 11 rb13 :=
  excludesLive_of_raw (U := 439725) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb181
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp14 : excludesLive 33554431 24618179 11 rb14 :=
  excludesLive_of_raw (U := 13645216) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb183
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp15 : excludesLive 33554431 24618179 11 rb15 :=
  excludesLive_of_raw (U := 13741) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb185
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp16 : excludesLive 33554431 24618179 11 rb16 :=
  excludesLive_of_raw (U := 15855) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb188
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp17 : excludesLive 33554431 24618179 11 rb17 :=
  excludesLive_of_raw (U := 15744495) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb216
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp18 : excludesLive 33554431 24618179 11 rb18 :=
  excludesLive_of_raw (U := 32471070) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb249
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp19 : excludesLive 33554431 24618179 11 rb19 :=
  excludesLive_of_raw (U := 32471070) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb273
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp20 : excludesLive 33554431 24618179 11 rb20 :=
  excludesLive_of_raw (U := 11627) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb275
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp21 : excludesLive 33554431 24618179 11 rb21 :=
  excludesLive_of_raw (U := 28340064) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb278
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp22 : excludesLive 33554431 24618179 11 rb22 :=
  excludesLive_of_raw (U := 15855) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb283
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp23 : excludesLive 33554431 24618179 11 rb23 :=
  excludesLive_of_raw (U := 29224800) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb313
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp24 : excludesLive 33554431 24618179 11 rb24 :=
  excludesLive_of_raw (U := 28340091) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp25 : excludesLive 33554431 24618179 11 rb25 :=
  excludesLive_of_raw (U := 31359933) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb378
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp26 : excludesLive 33554431 24618179 11 rb26 :=
  excludesLive_of_raw (U := 15744015) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb380
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp27 : excludesLive 33554431 24618179 11 rb27 :=
  excludesLive_of_raw (U := 7399) (B := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb382
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp28 : excludesLive 33554431 24618179 11 rb28 :=
  excludesLive_of_raw (U := 15855) (B := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb387
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp29 : excludesLive 33554431 24618179 11 rb29 :=
  excludesLive_of_raw (U := 15744495) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb406
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp30 : excludesLive 33554431 24618179 11 rb30 :=
  excludesLive_of_raw (U := 31389600) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb429
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp32 : excludesLive 33554431 24618179 11 rb32 :=
  excludesLive_of_raw (U := 31488990) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb457
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
lemma hp33 : excludesLive 33554431 24618179 11 rb33 :=
  excludesLive_of_raw (U := 15744495) (B := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hb475
def markedBanks : List (List ℕ) := [rb0, rb1, rb2, rb3, rb4, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16, rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, rb27, rb28, rb29, rb30, rb32, rb33]
def marked (xs : List ℕ) : Bool := markedBanks.contains xs
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma pin_sound : ∀ xs, marked xs = true → excludesLive 33554431 24618179 11 xs := by
  intro xs hit
  have belongs := List.contains_iff_mem.mp hit
  change xs ∈ markedBanks at belongs
  simp only [markedBanks, List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn
  · subst xs; exact hp0
  · subst xs; exact hp1
  · subst xs; exact hp2
  · subst xs; exact hp3
  · subst xs; exact hp4
  · subst xs; exact hp6
  · subst xs; exact hp7
  · subst xs; exact hp8
  · subst xs; exact hp9
  · subst xs; exact hp10
  · subst xs; exact hp11
  · subst xs; exact hp12
  · subst xs; exact hp13
  · subst xs; exact hp14
  · subst xs; exact hp15
  · subst xs; exact hp16
  · subst xs; exact hp17
  · subst xs; exact hp18
  · subst xs; exact hp19
  · subst xs; exact hp20
  · subst xs; exact hp21
  · subst xs; exact hp22
  · subst xs; exact hp23
  · subst xs; exact hp24
  · subst xs; exact hp25
  · subst xs; exact hp26
  · subst xs; exact hp27
  · subst xs; exact hp28
  · subst xs; exact hp29
  · subst xs; exact hp30
  · subst xs; exact hp32
  · subst xs; exact hp33
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma left_list : (states109.filter (fun s => !(marked (s.ws.map W.tt)))) = root109_5 ++ root109_31 ++ root109_34 ++ root109_35 := by rfl
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma left_search : (states109.filter (fun s => !(marked (s.ws.map W.tt)))).all search109 = true := by
  rw [left_list]
  simp only [List.all_append, part109_5, part109_31, part109_34, part109_35, Bool.and_true]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
lemma lower109 : SubRefute 33554431 11 := prove_mixed (pin := marked) metadata109 (ball_cons lower37 (ball_cons lower64 (ball_cons lower65 (ball_cons lower88 (ball_cons lower9 (ball_cons lower45 (ball_cons lower66 (ball_cons lower4 (ball_cons lower89 (ball_cons lower94 (ball_cons lower101 (ball_cons lower102 (ball_cons lower103 (ball_cons lower104 (ball_cons lower15 (ball_cons lower20 (ball_cons lower25 (ball_cons lower29 (ball_cons lower47 (ball_cons lower50 (ball_cons lower52 (ball_cons lower91 (ball_cons lower106 (ball_cons lower71 (ball_cons lower107 (ball_cons lower99 (ball_cons lower108 (ball_cons lower72 (ball_cons lower30 (ball_cons lower54 (ball_cons lower73 (ball_cons lower74 (ball_cons lower10 (ball_cons lower16 (ball_cons lower39 (ball_cons lower49 ball_nil)))))))))))))))))))))))))))))))))))) pin_sound left_search
lemma main_refute : SubRefute CELL_FULL 11 := lower109
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (24618179 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩,
  ⟨.or, [5, 8]⟩,
  ⟨.or, [11, 4]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [8, 6]⟩,
  ⟨.and, [14, 10]⟩,
  ⟨.or, [15, 1]⟩,
  ⟨.not, [16]⟩,
  ⟨.and, [17, 12]⟩,
  ⟨.or, [3, 16]⟩,
  ⟨.and, [19, 13]⟩,
  ⟨.or, [20, 18]⟩], 21⟩
lemma legal : FanInTwo witness := by simp [FanInTwo, witness]
end PEqualNP.Outside.V_meta_124010__k12

open PEqualNP.Outside.V_meta_124010__k12 in
theorem PEqualNP.Outside.V_meta_124010__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618179 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618179 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨witness, legal, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra h
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
