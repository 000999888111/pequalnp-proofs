import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125449__k14_aux
theorem engine_credit_Doraneko80_V_meta_124854__k14_Apache2 : True := trivial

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

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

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
def TARGET_FULL : ℕ := 15804829316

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
lemma hGOAL_eq : enc (allCells.map (fun p => (15804829316 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem ballMono (A : List ℕ) (F : List (ℕ × ℕ × ℕ))
    (hF : ∀ q ∈ F, SubRefuteFrom q.1 (inpA q.2.2) (q.2.1 - 1))
    (hA : F.all (fun q => A.all (fun x => (inpA q.2.2).contains x)) = true) :
    ∀ p ∈ F.map (fun q => (q.1, q.2.1)), SubRefuteFrom p.1 A (p.2 - 1) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact subRefuteFrom_mono (List.all_eq_true.mp hA q hq) (hF q hq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1 : RootFree 390 (inpA 386) 3 [] := prove_rootFreeS (target := 132) (ngoal := 258) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s2 : SubRefuteFrom 390 (inpA 386) 3 := subRefuteFrom_of_rootFree q1
lemma t3 : SubRefuteFrom 390 (inpA 902) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t4 : SubRefuteFrom 780 (inpA 902) 3 := transportA [(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t5 : SubRefuteFrom 49164 (inpA 902) 3 := transportA [(14,15),(8,14),(7,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6 : RootFree 58254 (inpA 902) 6 [] := prove_rootFreeS (target := 33412) (ngoal := 24842) (m60 := 1048575) (guard := 133152) (binit := 141474) (lanes := [(390,4),(780,4),(49164,4)]) (by decide +kernel) (bc t3 (bc t4 (bc t5 ball_nil))) (by decide +kernel)
lemma s7 : SubRefuteFrom 58254 (inpA 902) 6 := subRefuteFrom_of_rootFree q6
lemma t8 : SubRefuteFrom 58254 (inpA 910) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t9 : SubRefuteFrom 3670926 (inpA 910) 6 := transportA [(19,21),(15,19),(14,20),(13,21),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t10 : SubRefuteFrom 390 (inpA 910) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t11 : SubRefuteFrom 780 (inpA 910) 3 := transportA [(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t12 : SubRefuteFrom 49164 (inpA 910) 3 := transportA [(14,15),(8,14),(7,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t13 : SubRefuteFrom 1572870 (inpA 910) 3 := transportA [(8,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q14 : RootFree 3728270 (inpA 910) 8 [] := prove_rootFreeS (target := 557700) (ngoal := 3170570) (m60 := 34359738367) (guard := 34905131040) (binit := 39268272225) (lanes := [(58254,7),(3670926,7),(390,4),(780,4),(49164,4),(1572870,4)]) (by decide +kernel) (bc t8 (bc t9 (bc t10 (bc t11 (bc t12 (bc t13 ball_nil)))))) (by decide +kernel)
lemma s15 : SubRefuteFrom 3728270 (inpA 910) 8 := subRefuteFrom_of_rootFree q14
lemma t16 : SubRefuteFrom 3728270 (inpA 1006) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
lemma t17 : SubRefuteFrom 58254 (inpA 998) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q18 : RootFree 16106189775 (inpA 998) 8 [] := prove_rootFreeS (target := 15032418948) (ngoal := 1073770827) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 33) (lanes := [(58254,7)]) (by decide +kernel) (bc t17 ball_nil) (by decide +kernel)
lemma s19 : SubRefuteFrom 16106189775 (inpA 998) 8 := subRefuteFrom_of_rootFree q18
lemma t20 : SubRefuteFrom 16106189775 (inpA 1006) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
lemma t21 : SubRefuteFrom 16110060495 (inpA 1006) 8 := transportA [(31,33),(19,21),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
lemma t22 : SubRefuteFrom 49164 (inpA 972) 3 := transportA [(14,15),(8,14),(7,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t23 : SubRefuteFrom 1572870 (inpA 972) 3 := transportA [(8,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q24 : RootFree 3993615 (inpA 972) 6 [] := prove_rootFreeS (target := 557060) (ngoal := 3436555) (m60 := 134217727) (guard := 2080) (binit := 2210) (lanes := [(49164,4),(1572870,4)]) (by decide +kernel) (bc t22 (bc t23 ball_nil)) (by decide +kernel)
lemma s25 : SubRefuteFrom 3993615 (inpA 972) 6 := subRefuteFrom_of_rootFree q24
lemma t26 : SubRefuteFrom 3993615 (inpA 1004) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma t27 : SubRefuteFrom 1572870 (inpA 424) 3 := transportA [(8,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q28 : RootFree 6444023814 (inpA 424) 4 [] := prove_rootFreeS (target := 6442975236) (ngoal := 1048578) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(1572870,4)]) (by decide +kernel) (bc t27 ball_nil) (by decide +kernel)
lemma s29 : SubRefuteFrom 6444023814 (inpA 424) 4 := subRefuteFrom_of_rootFree q28
lemma t30 : SubRefuteFrom 6444023814 (inpA 1004) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
lemma t31 : SubRefuteFrom 12884951052 (inpA 1004) 4 := transportA [(31,33),(19,20),(15,20),(14,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q32 : RootFree 16110120975 (inpA 1004) 8 [] := prove_rootFreeS (target := 15032942596) (ngoal := 1077178379) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 145633) (lanes := [(3993615,7),(6444023814,5),(12884951052,5)]) (by decide +kernel) (bc t26 (bc t30 (bc t31 ball_nil))) (by decide +kernel)
lemma s33 : SubRefuteFrom 16110120975 (inpA 1004) 8 := subRefuteFrom_of_rootFree q32
lemma t34 : SubRefuteFrom 16110120975 (inpA 1006) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35 : RootFree 16110121935 (inpA 1006) 10 [] := prove_rootFreeS (target := 15032943236) (ngoal := 1077178699) (m60 := 0xffffffffffffffffffffffff) (guard := 8521760) (binit := 8788065) (lanes := [(3728270,9),(16106189775,9),(16110060495,9),(16110120975,9)]) (by decide +kernel) (bc t16 (bc t20 (bc t21 (bc t34 ball_nil)))) (by decide +kernel)
lemma s36 : SubRefuteFrom 16110121935 (inpA 1006) 10 := subRefuteFrom_of_rootFree q35
lemma t37 : SubRefuteFrom 16110121935 (inpA 4094) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma t38 : SubRefuteFrom 32220241950 (inpA 1966) 8 := transportA [(30,34),(18,22),(12,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t39 : SubRefuteFrom 58254 (inpA 1966) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t40 : SubRefuteFrom 116508 (inpA 1966) 6 := transportA [(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t41 : SubRefuteFrom 3670926 (inpA 1966) 6 := transportA [(19,21),(15,19),(14,20),(13,21),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t42 : SubRefuteFrom 5768598 (inpA 1966) 6 := transportA [(19,22),(15,19),(14,20),(13,22),(9,10),(7,10),(3,4),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t43 : SubRefuteFrom 390 (inpA 1442) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t44 : SubRefuteFrom 1300 (inpA 1442) 3 := transportA [(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q45 : RootFree 23622321558 (inpA 1442) 5 [] := prove_rootFreeS (target := 6442452100) (ngoal := 17179869458) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(390,4),(1300,4)]) (by decide +kernel) (bc t43 (bc t44 ball_nil)) (by decide +kernel)
lemma s46 : SubRefuteFrom 23622321558 (inpA 1442) 5 := subRefuteFrom_of_rootFree q45
lemma t47 : SubRefuteFrom 23622321558 (inpA 1966) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma t48 : SubRefuteFrom 30064772892 (inpA 1966) 5 := transportA [(31,33),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma t49 : SubRefuteFrom 390 (inpA 422) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q50 : RootFree 6442475910 (inpA 422) 5 [] := prove_rootFreeS (target := 6442451076) (ngoal := 24834) (m60 := 65535) (guard := 32) (binit := 33) (lanes := [(390,4)]) (by decide +kernel) (bc t49 ball_nil) (by decide +kernel)
lemma s51 : SubRefuteFrom 6442475910 (inpA 422) 5 := subRefuteFrom_of_rootFree q50
lemma t52 : SubRefuteFrom 6442475910 (inpA 1966) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
lemma t53 : SubRefuteFrom 12888048396 (inpA 1966) 5 := transportA [(31,33),(20,21),(14,20),(13,21),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q54 : RootFree 32220243870 (inpA 1966) 10 [] := prove_rootFreeS (target := 15032944260) (ngoal := 17187299610) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x249249238e38e1) (lanes := [(32220241950,9),(58254,7),(116508,7),(3670926,7),(5768598,7),(23622321558,6),(30064772892,6),(6442475910,6),(12888048396,6)]) (by decide +kernel) (bc t38 (bc t39 (bc t40 (bc t41 (bc t42 (bc t47 (bc t48 (bc t52 (bc t53 ball_nil))))))))) (by decide +kernel)
lemma s55 : SubRefuteFrom 32220243870 (inpA 1966) 10 := subRefuteFrom_of_rootFree q54
lemma t56 : SubRefuteFrom 32220243870 (inpA 4094) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma t57 : SubRefuteFrom 10119590 (inpA 2478) 8 := transportA [(21,23),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q58 : RootFree 40812308902 (inpA 2478) 9 [] := prove_rootFreeS (target := 6443108484) (ngoal := 34369200418) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(10119590,9)]) (by decide +kernel) (bc t57 ball_nil) (by decide +kernel)
lemma s59 : SubRefuteFrom 40812308902 (inpA 2478) 9 := subRefuteFrom_of_rootFree q58
lemma t60 : SubRefuteFrom 40812308902 (inpA 4094) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q61 : RootFree 68719476735 (inpA 4094) 13 [] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 133152) (binit := 145570) (lanes := [(16110121935,11),(32220243870,11),(40812308902,10)]) (by decide +kernel) (bc t37 (bc t56 (bc t60 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q62 : RootFree 255590415 (inpA 913) 6 [] := prove_rootFreeS (target := 235405316) (ngoal := 20185099) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s63 : SubRefuteFrom 255590415 (inpA 913) 6 := subRefuteFrom_of_rootFree q62
lemma t64 : SubRefuteFrom 255590415 (inpA 2993) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t65 : SubRefuteFrom 664535079 (inpA 2993) 6 := transportA [(27,29),(21,23),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t66 : SubRefuteFrom 16110059535 (inpA 2993) 6 := transportA [(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q67 : RootFree 44722028544 (inpA 2608) 3 [] := prove_rootFreeS (target := 9261023232) (ngoal := 35461005312) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s68 : SubRefuteFrom 44722028544 (inpA 2608) 3 := subRefuteFrom_of_rootFree q67
lemma t69 : SubRefuteFrom 44722028544 (inpA 2737) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70 : RootFree 46903590955 (inpA 2737) 6 [] := prove_rootFreeS (target := 11442585600) (ngoal := 35461005355) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 34) (lanes := [(44722028544,4)]) (by decide +kernel) (bc t69 ball_nil) (by decide +kernel)
lemma s71 : SubRefuteFrom 46903590955 (inpA 2737) 6 := subRefuteFrom_of_rootFree q70
lemma t72 : SubRefuteFrom 46903590955 (inpA 2993) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma t73 : SubRefuteFrom 221511693 (inpA 2865) 3 := transportA [(33,35),(30,33),(29,35),(27,35),(26,35),(23,33),(21,33),(20,33),(3,30),(2,29),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t74 : SubRefuteFrom 13962051597 (inpA 2865) 3 := transportA [(32,35),(30,33),(29,33),(27,32),(24,30),(23,29),(21,29),(20,29),(3,27),(2,24),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t75 : SubRefuteFrom 40358903808 (inpA 2865) 3 := transportA [(32,33),(26,27),(20,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t76 : SubRefuteFrom 44722028544 (inpA 2865) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q77 : RootFree 49085153325 (inpA 2865) 6 [] := prove_rootFreeS (target := 13623099396) (ngoal := 35462053929) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054370) (lanes := [(221511693,4),(13962051597,4),(40358903808,4),(44722028544,4)]) (by decide +kernel) (bc t73 (bc t74 (bc t75 (bc t76 ball_nil)))) (by decide +kernel)
lemma s78 : SubRefuteFrom 49085153325 (inpA 2865) 6 := subRefuteFrom_of_rootFree q77
lemma t79 : SubRefuteFrom 49085153325 (inpA 2993) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s78
lemma t80 : SubRefuteFrom 40358903808 (inpA 2993) 3 := transportA [(32,33),(26,27),(20,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t81 : SubRefuteFrom 44722028544 (inpA 2993) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q82 : RootFree 51266715695 (inpA 2993) 9 [] := prove_rootFreeS (target := 15804661764) (ngoal := 35462053931) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x259628a28a2) (lanes := [(255590415,7),(664535079,7),(16110059535,7),(46903590955,7),(49085153325,7),(40358903808,4),(44722028544,4)]) (by decide +kernel) (bc t64 (bc t65 (bc t66 (bc t72 (bc t79 (bc t80 (bc t81 ball_nil))))))) (by decide +kernel)
lemma s83 : SubRefuteFrom 51266715695 (inpA 2993) 9 := subRefuteFrom_of_rootFree q82
lemma t84 : SubRefuteFrom 51266715695 (inpA 2997) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s83
lemma t85 : SubRefuteFrom 255651840 (inpA 2996) 6 := transportA [(26,27),(20,21),(14,15),(3,14),(2,15),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t86 : SubRefuteFrom 664694784 (inpA 2996) 6 := transportA [(27,29),(26,29),(21,23),(20,23),(14,17),(3,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87 : RootFree 46182346752 (inpA 2724) 6 [] := prove_rootFreeS (target := 10738106368) (ngoal := 35444240384) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s88 : SubRefuteFrom 46182346752 (inpA 2724) 6 := subRefuteFrom_of_rootFree q87
lemma t89 : SubRefuteFrom 46182346752 (inpA 2996) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s88
lemma t90 : SubRefuteFrom 630607872 (inpA 2868) 3 := transportA [(30,33),(29,35),(27,29),(26,35),(23,33),(21,23),(20,33),(17,30),(14,27),(12,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t91 : SubRefuteFrom 13962104832 (inpA 2868) 3 := transportA [(32,35),(30,32),(29,32),(27,33),(24,30),(23,29),(20,29),(15,27),(14,24),(12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
lemma t92 : SubRefuteFrom 44722028544 (inpA 2868) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93 : RootFree 49085337600 (inpA 2868) 6 [] := prove_rootFreeS (target := 13623263232) (ngoal := 35462074368) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 141474) (lanes := [(630607872,4),(13962104832,4),(44722028544,4)]) (by decide +kernel) (bc t90 (bc t91 (bc t92 ball_nil))) (by decide +kernel)
lemma s94 : SubRefuteFrom 49085337600 (inpA 2868) 6 := subRefuteFrom_of_rootFree q93
lemma t95 : SubRefuteFrom 49085337600 (inpA 2996) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s94
lemma t96 : SubRefuteFrom 44722028544 (inpA 2996) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q97 : RootFree 51266908160 (inpA 2996) 9 [] := prove_rootFreeS (target := 15804825600) (ngoal := 35462082560) (m60 := 0xfffffffffffffffffffffffff) (guard := 545392672) (binit := 629811362) (lanes := [(255651840,7),(664694784,7),(46182346752,7),(49085337600,7),(44722028544,4)]) (by decide +kernel) (bc t85 (bc t86 (bc t89 (bc t95 (bc t96 ball_nil))))) (by decide +kernel)
lemma s98 : SubRefuteFrom 51266908160 (inpA 2996) 9 := subRefuteFrom_of_rootFree q97
lemma t99 : SubRefuteFrom 51266908160 (inpA 2997) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q100 : RootFree 3993615 (inpA 901) 6 [] := prove_rootFreeS (target := 557060) (ngoal := 3436555) (m60 := 134217727) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s101 : SubRefuteFrom 3993615 (inpA 901) 6 := subRefuteFrom_of_rootFree q100
lemma t102 : SubRefuteFrom 3993615 (inpA 917) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
lemma t103 : SubRefuteFrom 255590415 (inpA 917) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t104 : SubRefuteFrom 255651840 (inpA 917) 6 := transportA [(26,27),(20,21),(14,15),(3,14),(2,15),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q105 : RootFree 255651855 (inpA 917) 8 [] := prove_rootFreeS (target := 235438084) (ngoal := 20213771) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(3993615,7),(255590415,7),(255651840,7)]) (by decide +kernel) (bc t102 (bc t103 (bc t104 ball_nil))) (by decide +kernel)
lemma s106 : SubRefuteFrom 255651855 (inpA 917) 8 := subRefuteFrom_of_rootFree q105
lemma t107 : SubRefuteFrom 255651855 (inpA 2997) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
lemma t108 : SubRefuteFrom 664694823 (inpA 2997) 8 := transportA [(27,29),(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
lemma t109 : SubRefuteFrom 16110120975 (inpA 2997) 8 := transportA [(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
lemma t110 : SubRefuteFrom 49085337600 (inpA 2869) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q111 : RootFree 49085337645 (inpA 2869) 6 [] := prove_rootFreeS (target := 13623263236) (ngoal := 35462074409) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(49085337600,7)]) (by decide +kernel) (bc t110 ball_nil) (by decide +kernel)
lemma s112 : SubRefuteFrom 49085337645 (inpA 2869) 6 := subRefuteFrom_of_rootFree q111
lemma t113 : SubRefuteFrom 49085337645 (inpA 2997) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma t114 : SubRefuteFrom 44722028544 (inpA 2740) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q115 : RootFree 46903767040 (inpA 2740) 7 [] := prove_rootFreeS (target := 11442749440) (ngoal := 35461017600) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 35) (lanes := [(44722028544,4)]) (by decide +kernel) (bc t114 ball_nil) (by decide +kernel)
lemma s116 : SubRefuteFrom 46903767040 (inpA 2740) 7 := subRefuteFrom_of_rootFree q115
lemma t117 : SubRefuteFrom 46903767040 (inpA 2997) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma t118 : SubRefuteFrom 255651840 (inpA 2997) 6 := transportA [(26,27),(20,21),(14,15),(3,14),(2,15),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t119 : SubRefuteFrom 664694784 (inpA 2997) 6 := transportA [(27,29),(26,29),(21,23),(20,23),(14,17),(3,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
abbrev L120 : List (ℕ × ℕ) := [(51266715695,10),(51266908160,10),(255651855,9),(664694823,9),(16110120975,9),(49085337645,7),(46903767040,8),(255651840,7),(664694784,7)]
abbrev I120 : List W := mkInpwA 51266908207 15804825604 L120 (inpA 2997)
abbrev f120 (k : ℕ) (s : St) : Bool := !noptF 51266908207 15804825604 35462082603 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev r120 : List St := (I120.sublists.filter (fun l => reqIn 51266908207 [] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x249239228a2861 11 l)).map (fun l => ⟨0, Nat.sub 0x249239228a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : checkNodeS 51266908207 15804825604 35462082603 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x249239228a2861 11 L120 = true := by decide +kernel
def o120k : List St := (r120).flatMap (kidsL 51266908207 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120s_0 : ((o120k).take 15).all (f120 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120s_1 : ((o120k).drop 15).all (f120 10) = true := by decide +kernel
lemma o120s : (o120k).all (f120 10) = true := all_first (o120k) (f120 10) 15 o120s_0 o120s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : (r120).all (f120 11) = true := expand_refute 51266908207 15804825604 35462082603 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 8 (r120) (by decide +kernel) o120s
lemma q120 : RootFree 51266908207 (inpA 2997) 11 [] := prove_rootFreeS c120 (bc t84 (bc t99 (bc t107 (bc t108 (bc t109 (bc t113 (bc t117 (bc t118 (bc t119 ball_nil))))))))) o120
lemma s121 : SubRefuteFrom 51266908207 (inpA 2997) 11 := subRefuteFrom_of_rootFree q120
lemma t122 : SubRefuteFrom 51266908207 (inpA 4023) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q123 : RootFree 68719476735 (inpA 4023) 13 [63] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(51266908207,12)]) (by decide +kernel) (bc t122 ball_nil) (by decide +kernel)
lemma t124 : SubRefuteFrom 16110120975 (inpA 2985) 8 := transportA [(32,33),(31,33),(27,32),(26,31),(25,33),(24,30),(15,19),(14,21),(13,20),(12,18),(3,20),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q125 : RootFree 41886314535 (inpA 2473) 8 [] := prove_rootFreeS (target := 6443106308) (ngoal := 35443208227) (m60 := 0x7fffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s126 : SubRefuteFrom 41886314535 (inpA 2473) 8 := subRefuteFrom_of_rootFree q125
lemma t127 : SubRefuteFrom 41886314535 (inpA 2985) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q128 : RootFree 46182346752 (inpA 2728) 7 [] := prove_rootFreeS (target := 10738106368) (ngoal := 35444240384) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s129 : SubRefuteFrom 46182346752 (inpA 2728) 7 := subRefuteFrom_of_rootFree q128
lemma t130 : SubRefuteFrom 46182346752 (inpA 2985) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s129
lemma t131 : SubRefuteFrom 48318566445 (inpA 2985) 7 := transportA [(31,32),(21,23),(19,23),(18,23),(14,23),(13,14),(5,21),(3,19),(2,18),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s129
lemma t132 : SubRefuteFrom 3993615 (inpA 2985) 6 := transportA [(15,19),(14,20),(13,21),(12,18),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q133 : RootFree 44023582761 (inpA 2593) 4 [] := prove_rootFreeS (target := 8590098432) (ngoal := 35433484329) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s134 : SubRefuteFrom 44023582761 (inpA 2593) 4 := subRefuteFrom_of_rootFree q133
lemma t135 : SubRefuteFrom 44023582761 (inpA 2721) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136 : RootFree 46171074603 (inpA 2721) 6 [] := prove_rootFreeS (target := 10737582080) (ngoal := 35433492523) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(44023582761,5)]) (by decide +kernel) (bc t135 ball_nil) (by decide +kernel)
lemma s137 : SubRefuteFrom 46171074603 (inpA 2721) 6 := subRefuteFrom_of_rootFree q136
lemma t138 : SubRefuteFrom 46171074603 (inpA 2985) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma t139 : SubRefuteFrom 48330362880 (inpA 2985) 6 := transportA [(31,32),(21,23),(20,21),(18,20),(14,18),(13,14),(5,23),(3,21),(1,20),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q140 : RootFree 50478379055 (inpA 2985) 10 [] := prove_rootFreeS (target := 15033073668) (ngoal := 35445305387) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238e38a2861) (lanes := [(16110120975,9),(41886314535,9),(46182346752,8),(48318566445,8),(3993615,7),(46171074603,7),(48330362880,7)]) (by decide +kernel) (bc t124 (bc t127 (bc t130 (bc t131 (bc t132 (bc t138 (bc t139 ball_nil))))))) (by decide +kernel)
lemma s141 : SubRefuteFrom 50478379055 (inpA 2985) 10 := subRefuteFrom_of_rootFree q140
lemma t142 : SubRefuteFrom 50478379055 (inpA 4011) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q143 : RootFree 67662512127 (inpA 4011) 12 [] := prove_rootFreeS (target := 15033077380) (ngoal := 52629434747) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(50478379055,11)]) (by decide +kernel) (bc t142 ball_nil) (by decide +kernel)
lemma s144 : SubRefuteFrom 67662512127 (inpA 4011) 12 := subRefuteFrom_of_rootFree q143
lemma t145 : SubRefuteFrom 67662512127 (inpA 4027) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q146 : RootFree 68719476735 (inpA 4027) 13 [16515072, 63] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67662512127,13)]) (by decide +kernel) (bc t145 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q147 : RootFree 7516193223 (inpA 387) 4 [] := prove_rootFreeS (target := 6442451076) (ngoal := 1073742147) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s148 : SubRefuteFrom 7516193223 (inpA 387) 4 := subRefuteFrom_of_rootFree q147
lemma t149 : SubRefuteFrom 7516193223 (inpA 391) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
lemma t150 : SubRefuteFrom 7516221447 (inpA 391) 4 := transportA [(33,35),(32,35),(31,33),(17,31),(15,32),(14,17),(13,15),(12,30),(5,13),(3,14),(2,5),(1,3),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t151 : SubRefuteFrom 7516221888 (inpA 391) 4 := transportA [(32,35),(31,33),(17,32),(15,31),(14,17),(13,15),(12,30),(8,14),(7,13),(6,12),(5,14),(3,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q152 : RootFree 7516221895 (inpA 391) 6 [] := prove_rootFreeS (target := 6442451076) (ngoal := 1073770819) (m60 := 4294967295) (guard := 133152) (binit := 137313) (lanes := [(7516193223,5),(7516221447,5),(7516221888,5)]) (by decide +kernel) (bc t149 (bc t150 (bc t151 ball_nil))) (by decide +kernel)
lemma s153 : SubRefuteFrom 7516221895 (inpA 391) 6 := subRefuteFrom_of_rootFree q152
lemma t154 : SubRefuteFrom 7516221895 (inpA 903) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t155 : SubRefuteFrom 7516221447 (inpA 901) 4 := transportA [(33,35),(32,35),(31,33),(17,31),(15,32),(14,17),(13,15),(12,30),(5,13),(3,14),(2,5),(1,3),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t156 : SubRefuteFrom 11811205131 (inpA 901) 4 := transportA [(31,35),(17,31),(15,33),(13,17),(12,30),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t157 : SubRefuteFrom 13958696973 (inpA 901) 4 := transportA [(32,33),(31,32),(14,15),(8,14),(7,15),(6,12),(3,14),(2,15),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q158 : RootFree 16106188815 (inpA 901) 6 [] := prove_rootFreeS (target := 15032418308) (ngoal := 1073770507) (m60 := 34359738367) (guard := 133152) (binit := 137313) (lanes := [(7516221447,5),(11811205131,5),(13958696973,5)]) (by decide +kernel) (bc t155 (bc t156 (bc t157 ball_nil))) (by decide +kernel)
lemma s159 : SubRefuteFrom 16106188815 (inpA 901) 6 := subRefuteFrom_of_rootFree q158
lemma t160 : SubRefuteFrom 16106188815 (inpA 903) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma t161 : SubRefuteFrom 7516221888 (inpA 903) 4 := transportA [(32,35),(31,33),(17,32),(15,31),(14,17),(13,15),(12,30),(8,14),(7,13),(6,12),(5,14),(3,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t162 : SubRefuteFrom 11811205131 (inpA 903) 4 := transportA [(31,35),(17,31),(15,33),(13,17),(12,30),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t163 : SubRefuteFrom 13958644557 (inpA 903) 4 := transportA [(32,33),(31,32),(7,9),(3,8),(2,9),(1,8),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
lemma t164 : SubRefuteFrom 13958696973 (inpA 903) 4 := transportA [(32,33),(31,32),(14,15),(8,14),(7,15),(6,12),(3,14),(2,15),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q165 : RootFree 16106189775 (inpA 903) 8 [] := prove_rootFreeS (target := 15032418948) (ngoal := 1073770827) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177486945) (lanes := [(7516221895,7),(16106188815,7),(7516221888,5),(11811205131,5),(13958644557,5),(13958696973,5)]) (by decide +kernel) (bc t154 (bc t160 (bc t161 (bc t162 (bc t163 (bc t164 ball_nil)))))) (by decide +kernel)
lemma s166 : SubRefuteFrom 16106189775 (inpA 903) 8 := subRefuteFrom_of_rootFree q165
lemma t167 : SubRefuteFrom 16106189775 (inpA 2959) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
lemma t168 : SubRefuteFrom 7516193223 (inpA 2435) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q169 : RootFree 41875933671 (inpA 2435) 6 [] := prove_rootFreeS (target := 6442453124) (ngoal := 35433480547) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(7516193223,5)]) (by decide +kernel) (bc t168 ball_nil) (by decide +kernel)
lemma s170 : SubRefuteFrom 41875933671 (inpA 2435) 6 := subRefuteFrom_of_rootFree q169
lemma t171 : SubRefuteFrom 41875933671 (inpA 2439) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q172 : RootFree 41876090919 (inpA 2437) 6 [] := prove_rootFreeS (target := 6442582020) (ngoal := 35433508899) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s173 : SubRefuteFrom 41876090919 (inpA 2437) 6 := subRefuteFrom_of_rootFree q172
lemma t174 : SubRefuteFrom 41876090919 (inpA 2439) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s173
lemma t175 : SubRefuteFrom 38654707968 (inpA 2434) 3 := transportA [(11,35),(7,11),(2,32),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q176 : RootFree 40802191744 (inpA 2434) 4 [] := prove_rootFreeS (target := 6442453120) (ngoal := 34359738624) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(38654707968,4)]) (by decide +kernel) (bc t175 ball_nil) (by decide +kernel)
lemma s177 : SubRefuteFrom 40802191744 (inpA 2434) 4 := subRefuteFrom_of_rootFree q176
lemma t178 : SubRefuteFrom 40802191744 (inpA 2438) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t179 : SubRefuteFrom 36507361280 (inpA 2438) 3 := transportA [(17,31),(13,35),(8,13),(7,17),(2,31),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t180 : SubRefuteFrom 38654853120 (inpA 2438) 3 := transportA [(17,32),(14,35),(8,14),(7,17),(2,32),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q181 : RootFree 40802347392 (inpA 2438) 6 [] := prove_rootFreeS (target := 6442584192) (ngoal := 34359763200) (m60 := 1048575) (guard := 133152) (binit := 141473) (lanes := [(40802191744,5),(36507361280,4),(38654853120,4)]) (by decide +kernel) (bc t178 (bc t179 (bc t180 ball_nil))) (by decide +kernel)
lemma s182 : SubRefuteFrom 40802347392 (inpA 2438) 6 := subRefuteFrom_of_rootFree q181
lemma t183 : SubRefuteFrom 40802347392 (inpA 2439) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q184 : RootFree 41876093415 (inpA 2439) 8 [] := prove_rootFreeS (target := 6442584196) (ngoal := 35433509219) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(41875933671,7),(41876090919,7),(40802347392,7)]) (by decide +kernel) (bc t171 (bc t174 (bc t183 ball_nil))) (by decide +kernel)
lemma s185 : SubRefuteFrom 41876093415 (inpA 2439) 8 := subRefuteFrom_of_rootFree q184
lemma t186 : SubRefuteFrom 41876093415 (inpA 2959) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t187 : SubRefuteFrom 11814088715 (inpA 2701) 6 := transportA [(32,33),(19,21),(18,19),(15,18),(14,15),(8,21),(7,19),(6,18),(3,15),(2,15),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t188 : SubRefuteFrom 46171074603 (inpA 2701) 6 := transportA [(17,31),(15,33),(13,35),(12,30),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma t189 : SubRefuteFrom 46182346752 (inpA 2701) 6 := transportA [(32,33),(31,33),(17,23),(15,19),(13,21),(12,18),(11,17),(8,13),(7,15),(6,12),(5,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t190 : SubRefuteFrom 11814043659 (inpA 2701) 4 := transportA [(33,35),(31,35),(21,33),(19,31),(18,30),(17,33),(15,31),(12,30),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q191 : RootFree 46182346795 (inpA 2701) 8 [] := prove_rootFreeS (target := 10738106368) (ngoal := 35444240427) (m60 := 0x7fffffffffffff) (guard := 8521760) (binit := 9312353) (lanes := [(11814088715,7),(46171074603,7),(46182346752,7),(11814043659,5)]) (by decide +kernel) (bc t187 (bc t188 (bc t189 (bc t190 ball_nil)))) (by decide +kernel)
lemma s192 : SubRefuteFrom 46182346795 (inpA 2701) 8 := subRefuteFrom_of_rootFree q191
lemma t193 : SubRefuteFrom 46182346795 (inpA 2959) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s192
lemma t194 : SubRefuteFrom 48330181485 (inpA 2959) 8 := transportA [(31,32),(19,20),(11,17),(9,15),(8,13),(6,12),(5,23),(3,21),(2,20),(1,20),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s192
lemma t195 : SubRefuteFrom 16110120960 (inpA 2959) 6 := transportA [(32,33),(31,32),(20,21),(19,21),(15,19),(14,21),(13,20),(12,18),(3,13),(2,15),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma t196 : SubRefuteFrom 48330181440 (inpA 2959) 6 := transportA [(32,35),(31,35),(23,32),(21,33),(20,35),(18,30),(17,32),(15,33),(13,35),(12,30),(11,20),(9,21),(8,23),(6,18),(5,20),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma t197 : SubRefuteFrom 40802347392 (inpA 2959) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q198 : RootFree 50478382063 (inpA 2959) 11 [] := prove_rootFreeS (target := 15033076356) (ngoal := 35445305707) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x249248a28a2) (lanes := [(16106189775,9),(41876093415,9),(46182346795,9),(48330181485,9),(16110120960,7),(48330181440,7),(40802347392,7)]) (by decide +kernel) (bc t167 (bc t186 (bc t193 (bc t194 (bc t195 (bc t196 (bc t197 ball_nil))))))) (by decide +kernel)
lemma s199 : SubRefuteFrom 50478382063 (inpA 2959) 11 := subRefuteFrom_of_rootFree q198
lemma t200 : SubRefuteFrom 50478382063 (inpA 3983) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q201 : RootFree 67662512127 (inpA 3983) 12 [] := prove_rootFreeS (target := 15033077380) (ngoal := 52629434747) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(50478382063,12)]) (by decide +kernel) (bc t200 ball_nil) (by decide +kernel)
lemma s202 : SubRefuteFrom 67662512127 (inpA 3983) 12 := subRefuteFrom_of_rootFree q201
lemma t203 : SubRefuteFrom 67662512127 (inpA 3999) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q204 : RootFree 68719476735 (inpA 3999) 13 [258048, 16515072, 63] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67662512127,13)]) (by decide +kernel) (bc t203 ball_nil) (by decide +kernel)
lemma t205 : SubRefuteFrom 119304192 (inpA 1422) 4 := transportA [(26,35),(25,33),(24,30),(20,26),(19,25),(18,24),(17,26),(15,25),(14,24),(13,24),(12,24),(5,14),(3,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q206 : RootFree 392000960 (inpA 1422) 7 [] := prove_rootFreeS (target := 101188736) (ngoal := 290812224) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 34) (lanes := [(119304192,5)]) (by decide +kernel) (bc t205 ball_nil) (by decide +kernel)
lemma s207 : SubRefuteFrom 392000960 (inpA 1422) 7 := subRefuteFrom_of_rootFree q206
lemma t208 : SubRefuteFrom 392000960 (inpA 1423) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s207
lemma t209 : SubRefuteFrom 117469639 (inpA 1423) 6 := transportA [(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t210 : SubRefuteFrom 119304199 (inpA 1423) 6 := transportA [(26,32),(25,31),(24,30),(8,20),(7,19),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t211 : SubRefuteFrom 385877463 (inpA 1423) 6 := transportA [(28,35),(26,32),(25,31),(24,30),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q212 : RootFree 392000983 (inpA 1423) 9 [] := prove_rootFreeS (target := 101188740) (ngoal := 290812243) (m60 := 0xfffffffffffffffffffff) (guard := 8521760) (binit := 9054369) (lanes := [(392000960,8),(117469639,7),(119304199,7),(385877463,7)]) (by decide +kernel) (bc t208 (bc t209 (bc t210 (bc t211 ball_nil)))) (by decide +kernel)
lemma s213 : SubRefuteFrom 392000983 (inpA 1423) 9 := subRefuteFrom_of_rootFree q212
lemma t214 : SubRefuteFrom 392000983 (inpA 3471) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
lemma t215 : SubRefuteFrom 903306613 (inpA 3471) 9 := transportA [(25,29),(19,23),(17,23),(16,22),(14,20),(13,23),(12,18),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
lemma t216 : SubRefuteFrom 654473703 (inpA 3471) 8 := transportA [(29,33),(26,32),(25,31),(24,30),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
lemma t217 : SubRefuteFrom 664537575 (inpA 3471) 8 := transportA [(31,33),(29,33),(26,32),(25,31),(24,30),(19,23),(15,19),(14,20),(13,23),(12,18),(9,11),(7,11),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
lemma t218 : SubRefuteFrom 664694784 (inpA 2446) 6 := transportA [(32,33),(31,32),(29,33),(26,32),(25,31),(24,30),(19,23),(18,23),(17,18),(15,19),(14,23),(13,20),(12,18),(3,13),(2,17),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma t219 : SubRefuteFrom 117469632 (inpA 2446) 4 := transportA [(26,35),(25,33),(24,30),(17,26),(15,25),(14,17),(13,15),(12,24),(8,14),(7,13),(6,12),(5,14),(3,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t220 : SubRefuteFrom 119304192 (inpA 2446) 4 := transportA [(26,35),(25,33),(24,30),(20,26),(19,25),(18,24),(17,26),(15,25),(14,24),(13,24),(12,24),(5,14),(3,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t221 : SubRefuteFrom 596520960 (inpA 2446) 4 := transportA [(29,32),(25,31),(24,30),(8,23),(7,19),(6,18),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
lemma t222 : SubRefuteFrom 630458688 (inpA 2446) 4 := transportA [(33,35),(29,35),(26,33),(24,30),(23,26),(20,29),(18,24),(17,26),(15,29),(12,24),(11,20),(8,23),(6,18),(5,20),(3,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
lemma t223 : SubRefuteFrom 630607872 (inpA 2446) 4 := transportA [(29,35),(26,33),(24,30),(23,29),(18,23),(17,26),(15,29),(14,18),(12,24),(5,20),(3,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q224 : RootFree 664697280 (inpA 2446) 8 [] := prove_rootFreeS (target := 638191744) (ngoal := 26505536) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177487073) (lanes := [(664694784,7),(117469632,5),(119304192,5),(596520960,5),(630458688,5),(630607872,5)]) (by decide +kernel) (bc t218 (bc t219 (bc t220 (bc t221 (bc t222 (bc t223 ball_nil)))))) (by decide +kernel)
lemma s225 : SubRefuteFrom 664697280 (inpA 2446) 8 := subRefuteFrom_of_rootFree q224
lemma t226 : SubRefuteFrom 664697280 (inpA 3471) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s225
lemma t227 : SubRefuteFrom 119304199 (inpA 3471) 6 := transportA [(26,32),(25,31),(24,30),(8,20),(7,19),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t228 : SubRefuteFrom 596520995 (inpA 3471) 6 := transportA [(29,32),(25,31),(24,30),(19,23),(18,19),(17,18),(14,17),(8,23),(7,19),(6,18),(5,17),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t229 : SubRefuteFrom 630607909 (inpA 3471) 6 := transportA [(29,32),(26,31),(24,30),(20,23),(17,18),(14,23),(13,20),(12,18),(8,14),(7,17),(6,12),(5,14),(2,17),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
lemma t230 : SubRefuteFrom 654471207 (inpA 3471) 6 := transportA [(29,33),(26,32),(25,31),(24,30),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma t231 : SubRefuteFrom 664535079 (inpA 3471) 6 := transportA [(31,33),(29,33),(26,32),(25,31),(24,30),(19,23),(15,19),(14,20),(13,23),(12,18),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma t232 : SubRefuteFrom 664694784 (inpA 3471) 6 := transportA [(32,33),(31,32),(29,33),(26,32),(25,31),(24,30),(19,23),(18,23),(17,18),(15,19),(14,23),(13,20),(12,18),(3,13),(2,17),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q233 : RootFree 937393655 (inpA 3471) 11 [] := prove_rootFreeS (target := 638192772) (ngoal := 299200883) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x249249249228a2861) (lanes := [(392000983,10),(903306613,10),(654473703,9),(664537575,9),(664697280,9),(119304199,7),(596520995,7),(630607909,7),(654471207,7),(664535079,7),(664694784,7)]) (by decide +kernel) (bc t214 (bc t215 (bc t216 (bc t217 (bc t226 (bc t227 (bc t228 (bc t229 (bc t230 (bc t231 (bc t232 ball_nil))))))))))) (by decide +kernel)
lemma s234 : SubRefuteFrom 937393655 (inpA 3471) 11 := subRefuteFrom_of_rootFree q233
lemma t235 : SubRefuteFrom 937393655 (inpA 3983) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q236 : RootFree 1073741823 (inpA 3983) 12 [] := prove_rootFreeS (target := 772443780) (ngoal := 301298043) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(937393655,12)]) (by decide +kernel) (bc t235 ball_nil) (by decide +kernel)
lemma s237 : SubRefuteFrom 1073741823 (inpA 3983) 12 := subRefuteFrom_of_rootFree q236
lemma t238 : SubRefuteFrom 1073741823 (inpA 4015) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q239 : RootFree 68719476735 (inpA 4015) 13 [67645734912, 258048, 16515072, 63] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1073741823,13)]) (by decide +kernel) (bc t238 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q240 : RootFree 528349151 (inpA 1947) 10 [] := prove_rootFreeS (target := 235439748) (ngoal := 292909403) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q241 : RootFree 2929344 (inpA 654) 4 [] := prove_rootFreeS (target := 557696) (ngoal := 2371648) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s242 : SubRefuteFrom 2929344 (inpA 654) 4 := subRefuteFrom_of_rootFree q241
lemma t243 : SubRefuteFrom 2929344 (inpA 1678) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q244 : RootFree 5059776 (inpA 1166) 3 [] := prove_rootFreeS (target := 525440) (ngoal := 4534336) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s245 : SubRefuteFrom 5059776 (inpA 1166) 3 := subRefuteFrom_of_rootFree q244
lemma t246 : SubRefuteFrom 5059776 (inpA 1678) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t247 : SubRefuteFrom 6657600 (inpA 1678) 3 := transportA [(19,21),(16,22),(15,21),(13,21),(12,18),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q248 : RootFree 7190208 (inpA 1678) 6 [] := prove_rootFreeS (target := 558720) (ngoal := 6631488) (m60 := 34359738367) (guard := 133152) (binit := 141473) (lanes := [(2929344,5),(5059776,4),(6657600,4)]) (by decide +kernel) (bc t243 (bc t246 (bc t247 ball_nil))) (by decide +kernel)
lemma s249 : SubRefuteFrom 7190208 (inpA 1678) 6 := subRefuteFrom_of_rootFree q248
lemma t250 : SubRefuteFrom 7190208 (inpA 1935) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q251 : RootFree 8255455 (inpA 1935) 8 [] := prove_rootFreeS (target := 558724) (ngoal := 7696731) (m60 := 0xfffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(7190208,7)]) (by decide +kernel) (bc t250 ball_nil) (by decide +kernel)
lemma s252 : SubRefuteFrom 8255455 (inpA 1935) 8 := subRefuteFrom_of_rootFree q251
lemma t253 : SubRefuteFrom 8255455 (inpA 1951) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q254 : RootFree 62415 (inpA 903) 5 [] := prove_rootFreeS (target := 33412) (ngoal := 29003) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s255 : SubRefuteFrom 62415 (inpA 903) 5 := subRefuteFrom_of_rootFree q254
lemma t256 : SubRefuteFrom 62415 (inpA 919) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s255
lemma t257 : SubRefuteFrom 117440967 (inpA 919) 4 := transportA [(21,26),(19,25),(18,24),(15,26),(13,26),(12,26),(9,26),(8,15),(7,25),(6,24),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t258 : SubRefuteFrom 218157069 (inpA 919) 4 := transportA [(21,27),(19,26),(18,24),(13,14),(9,27),(7,26),(6,24),(3,9),(2,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t259 : SubRefuteFrom 117469632 (inpA 919) 3 := transportA [(22,26),(19,25),(18,24),(14,16),(10,26),(8,10),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t260 : SubRefuteFrom 184594443 (inpA 919) 3 := transportA [(25,27),(22,25),(19,27),(18,24),(16,27),(15,16),(13,25),(12,24),(10,25),(7,27),(6,24),(3,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q261 : RootFree 251720655 (inpA 919) 7 [] := prove_rootFreeS (target := 234914436) (ngoal := 16806219) (m60 := 0x7fffffffffffffff) (guard := 545392672) (binit := 596519073) (lanes := [(62415,6),(117440967,5),(218157069,5),(117469632,4),(184594443,4)]) (by decide +kernel) (bc t256 (bc t257 (bc t258 (bc t259 (bc t260 ball_nil))))) (by decide +kernel)
lemma s262 : SubRefuteFrom 251720655 (inpA 919) 7 := subRefuteFrom_of_rootFree q261
lemma t263 : SubRefuteFrom 251720655 (inpA 1951) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t264 : SubRefuteFrom 7190208 (inpA 1951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t265 : SubRefuteFrom 255590415 (inpA 1951) 6 := transportA [(26,27),(25,26),(24,25),(22,24),(21,24),(20,24),(16,27),(15,26),(13,25),(12,24),(10,27),(9,26),(7,25),(6,24),(3,10),(2,9),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t266 : SubRefuteFrom 255651840 (inpA 1951) 6 := transportA [(26,27),(25,26),(24,27),(22,25),(20,25),(16,24),(14,24),(10,26),(9,27),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t267 : SubRefuteFrom 117440967 (inpA 1427) 4 := transportA [(21,26),(19,25),(18,24),(15,26),(13,26),(12,26),(9,26),(8,15),(7,25),(6,24),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t268 : SubRefuteFrom 318768339 (inpA 1427) 3 := transportA [(22,28),(19,25),(18,24),(4,16),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q269 : RootFree 385877463 (inpA 1427) 6 [] := prove_rootFreeS (target := 100664452) (ngoal := 285213011) (m60 := 34359738367) (guard := 2080) (binit := 2209) (lanes := [(117440967,5),(318768339,4)]) (by decide +kernel) (bc t267 (bc t268 ball_nil)) (by decide +kernel)
lemma s270 : SubRefuteFrom 385877463 (inpA 1427) 6 := subRefuteFrom_of_rootFree q269
lemma t271 : SubRefuteFrom 385877463 (inpA 1951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t272 : SubRefuteFrom 486541149 (inpA 1951) 6 := transportA [(25,27),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t273 : SubRefuteFrom 184594443 (inpA 663) 3 := transportA [(25,27),(22,25),(19,27),(18,24),(16,27),(15,16),(13,25),(12,24),(10,25),(7,27),(6,24),(3,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q274 : RootFree 184595147 (inpA 663) 4 [] := prove_rootFreeS (target := 167805568) (ngoal := 16789579) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(184594443,4)]) (by decide +kernel) (bc t273 ball_nil) (by decide +kernel)
lemma s275 : SubRefuteFrom 184595147 (inpA 663) 4 := subRefuteFrom_of_rootFree q274
lemma t276 : SubRefuteFrom 184595147 (inpA 1687) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t277 : SubRefuteFrom 45771 (inpA 1687) 3 := transportA [(19,22),(18,19),(15,22),(13,18),(12,19),(10,19),(9,19),(7,9),(3,18),(1,16),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t278 : SubRefuteFrom 184594443 (inpA 1687) 3 := transportA [(25,27),(22,25),(19,27),(18,24),(16,27),(15,16),(13,25),(12,24),(10,25),(7,27),(6,24),(3,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t279 : SubRefuteFrom 318768339 (inpA 1687) 3 := transportA [(22,28),(19,25),(18,24),(4,16),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t280 : SubRefuteFrom 318846144 (inpA 1687) 3 := transportA [(22,28),(19,25),(18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t281 : SubRefuteFrom 419432025 (inpA 1687) 3 := transportA [(22,28),(19,27),(18,24),(13,16),(12,16),(9,16),(7,9),(4,13),(3,12),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q282 : RootFree 453097179 (inpA 1687) 6 [] := prove_rootFreeS (target := 167806592) (ngoal := 285290587) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 37086701729) (lanes := [(184595147,5),(45771,4),(184594443,4),(318768339,4),(318846144,4),(419432025,4)]) (by decide +kernel) (bc t276 (bc t277 (bc t278 (bc t279 (bc t280 (bc t281 ball_nil)))))) (by decide +kernel)
lemma s283 : SubRefuteFrom 453097179 (inpA 1687) 6 := subRefuteFrom_of_rootFree q282
lemma t284 : SubRefuteFrom 453097179 (inpA 1951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t285 : SubRefuteFrom 460064475 (inpA 1951) 6 := transportA [(25,27),(19,21),(16,22),(15,19),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t286 : SubRefuteFrom 2929344 (inpA 1951) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t287 : SubRefuteFrom 187478016 (inpA 1951) 4 := transportA [(9,27),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q288 : RootFree 392000960 (inpA 1438) 5 [] := prove_rootFreeS (target := 101188736) (ngoal := 290812224) (m60 := 0x7fffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s289 : SubRefuteFrom 392000960 (inpA 1438) 5 := subRefuteFrom_of_rootFree q288
lemma t290 : SubRefuteFrom 392000960 (inpA 1951) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s289
lemma t291 : SubRefuteFrom 494262080 (inpA 1951) 5 := transportA [(25,27),(19,21),(16,22),(15,21),(14,20),(13,21),(12,18),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q292 : RootFree 528349151 (inpA 1951) 10 [258048] := prove_rootFreeS (target := 235439748) (ngoal := 292909403) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x249259638e38e38e38a1) (lanes := [(8255455,9),(251720655,8),(7190208,7),(255590415,7),(255651840,7),(385877463,7),(486541149,7),(453097179,7),(460064475,7),(2929344,5),(187478016,5),(392000960,6),(494262080,6)]) (by decide +kernel) (bc t253 (bc t263 (bc t264 (bc t265 (bc t266 (bc t271 (bc t272 (bc t284 (bc t285 (bc t286 (bc t287 (bc t290 (bc t291 ball_nil))))))))))))) (by decide +kernel)
lemma q293 : RootFree 528349151 (inpA 1951) 10 [] := rootFree_split 258048 (by decide +kernel) q240 q292
lemma s294 : SubRefuteFrom 528349151 (inpA 1951) 10 := subRefuteFrom_of_rootFree q293
lemma t295 : SubRefuteFrom 528349151 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s294
lemma t296 : SubRefuteFrom 654473703 (inpA 3511) 7 := transportA [(27,29),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t297 : SubRefuteFrom 117440967 (inpA 2483) 4 := transportA [(21,26),(19,25),(18,24),(15,26),(13,26),(12,26),(9,26),(8,15),(7,25),(6,24),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t298 : SubRefuteFrom 7516193223 (inpA 2483) 4 := transportA [(21,32),(19,31),(18,30),(15,32),(13,32),(12,32),(9,32),(8,15),(7,31),(6,30),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t299 : SubRefuteFrom 40349206848 (inpA 2483) 4 := transportA [(21,35),(19,32),(18,30),(15,29),(13,26),(12,24),(11,29),(9,29),(8,26),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t300 : SubRefuteFrom 38168168675 (inpA 2483) 4 := transportA [(30,35),(29,30),(27,29),(25,29),(15,31),(13,35),(12,30),(9,11),(7,11),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t301 : SubRefuteFrom 38168166435 (inpA 2483) 3 := transportA [(22,35),(19,31),(18,30),(16,29),(13,25),(12,24),(10,29),(7,25),(6,24),(5,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q302 : RootFree 42530245095 (inpA 2483) 7 [] := prove_rootFreeS (target := 7079987332) (ngoal := 35450257763) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 596256930) (lanes := [(117440967,5),(7516193223,5),(40349206848,5),(38168168675,5),(38168166435,4)]) (by decide +kernel) (bc t297 (bc t298 (bc t299 (bc t300 (bc t301 ball_nil))))) (by decide +kernel)
lemma s303 : SubRefuteFrom 42530245095 (inpA 2483) 7 := subRefuteFrom_of_rootFree q302
lemma t304 : SubRefuteFrom 42530245095 (inpA 3511) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t305 : SubRefuteFrom 42530402343 (inpA 3511) 7 := transportA [(32,35),(31,32),(30,35),(29,31),(27,29),(26,29),(17,30),(15,17),(9,32),(8,35),(7,31),(6,30),(5,14),(3,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t306 : SubRefuteFrom 42530404800 (inpA 3511) 7 := transportA [(26,29),(14,17),(11,32),(8,35),(7,31),(6,30),(5,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t307 : SubRefuteFrom 385877463 (inpA 3511) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t308 : SubRefuteFrom 889195893 (inpA 3511) 6 := transportA [(25,29),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t309 : SubRefuteFrom 24696063447 (inpA 3511) 6 := transportA [(28,34),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t310 : SubRefuteFrom 41875933671 (inpA 3511) 6 := transportA [(28,35),(26,32),(25,31),(24,30),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t311 : SubRefuteFrom 41876093376 (inpA 3511) 6 := transportA [(28,35),(26,32),(25,31),(24,30),(17,32),(13,17),(12,13),(11,12),(10,32),(8,35),(7,31),(6,30),(4,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t312 : SubRefuteFrom 54761045184 (inpA 3511) 6 := transportA [(34,35),(22,34),(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t313 : SubRefuteFrom 57797512512 (inpA 3511) 6 := transportA [(32,34),(30,32),(29,35),(25,29),(11,30),(7,11),(4,34),(2,32),(1,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t314 : SubRefuteFrom 38168309760 (inpA 3511) 4 := transportA [(25,29),(24,25),(21,35),(19,31),(18,30),(17,24),(15,17),(9,29),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t315 : SubRefuteFrom 822086769 (inpA 3219) 3 := transportA [(28,29),(22,28),(19,29),(18,24),(12,16),(11,16),(7,11),(5,13),(4,12),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q316 : RootFree 855641331 (inpA 3219) 4 [] := prove_rootFreeS (target := 570428544) (ngoal := 285212787) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(822086769,4)]) (by decide +kernel) (bc t315 ball_nil) (by decide +kernel)
lemma s317 : SubRefuteFrom 855641331 (inpA 3219) 4 := subRefuteFrom_of_rootFree q316
lemma t318 : SubRefuteFrom 855641331 (inpA 3511) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q319 : RootFree 59978776055 (inpA 3511) 10 [] := prove_rootFreeS (target := 7080119428) (ngoal := 52898656627) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x259638e38e38e38a28a2) (lanes := [(654473703,8),(42530245095,8),(42530402343,8),(42530404800,8),(385877463,7),(889195893,7),(24696063447,7),(41875933671,7),(41876093376,7),(54761045184,7),(57797512512,7),(38168309760,5),(855641331,5)]) (by decide +kernel) (bc t296 (bc t304 (bc t305 (bc t306 (bc t307 (bc t308 (bc t309 (bc t310 (bc t311 (bc t312 (bc t313 (bc t314 (bc t318 ball_nil))))))))))))) (by decide +kernel)
lemma s320 : SubRefuteFrom 59978776055 (inpA 3511) 10 := subRefuteFrom_of_rootFree q319
lemma t321 : SubRefuteFrom 59978776055 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s320
lemma t322 : SubRefuteFrom 16106189775 (inpA 1959) 7 := transportA [(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q323 : RootFree 33286125535 (inpA 1959) 8 [] := prove_rootFreeS (target := 15032419972) (ngoal := 18253705563) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(16106189775,8)]) (by decide +kernel) (bc t322 ball_nil) (by decide +kernel)
lemma s324 : SubRefuteFrom 33286125535 (inpA 1959) 8 := subRefuteFrom_of_rootFree q323
lemma t325 : SubRefuteFrom 33286125535 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s324
lemma t326 : SubRefuteFrom 16106189775 (inpA 2983) 7 := transportA [(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t327 : SubRefuteFrom 41875933671 (inpA 2983) 6 := transportA [(28,35),(26,32),(25,31),(24,30),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t328 : SubRefuteFrom 41876093376 (inpA 2983) 6 := transportA [(28,35),(26,32),(25,31),(24,30),(17,32),(13,17),(12,13),(11,12),(10,32),(8,35),(7,31),(6,30),(4,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t329 : SubRefuteFrom 48318385005 (inpA 2983) 6 := transportA [(32,33),(28,35),(26,32),(25,33),(24,30),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t330 : SubRefuteFrom 48318566445 (inpA 2983) 6 := transportA [(32,33),(28,35),(26,32),(25,33),(24,30),(14,15),(10,17),(8,14),(7,15),(6,12),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t331 : SubRefuteFrom 62415 (inpA 2983) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s255
lemma t332 : SubRefuteFrom 37581109440 (inpA 2983) 4 := transportA [(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t333 : SubRefuteFrom 45771 (inpA 2983) 3 := transportA [(19,22),(18,19),(15,22),(13,18),(12,19),(10,19),(9,19),(7,9),(3,18),(1,16),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t334 : SubRefuteFrom 7516221888 (inpA 2983) 3 := transportA [(22,32),(19,31),(18,30),(14,16),(10,32),(8,10),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t335 : SubRefuteFrom 44023417449 (inpA 2983) 3 := transportA [(22,35),(19,33),(18,30),(13,16),(12,13),(11,16),(10,11),(9,13),(7,9),(5,12),(3,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t336 : SubRefuteFrom 44023582761 (inpA 2983) 3 := transportA [(22,35),(19,33),(18,30),(16,17),(13,15),(10,17),(7,15),(6,12),(5,10),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q337 : RootFree 50466061295 (inpA 2983) 9 [] := prove_rootFreeS (target := 15032552068) (ngoal := 35433509227) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x259659648e28a28a1) (lanes := [(16106189775,8),(41875933671,7),(41876093376,7),(48318385005,7),(48318566445,7),(62415,6),(37581109440,5),(45771,4),(7516221888,4),(44023417449,4),(44023582761,4)]) (by decide +kernel) (bc t326 (bc t327 (bc t328 (bc t329 (bc t330 (bc t331 (bc t332 (bc t333 (bc t334 (bc t335 (bc t336 ball_nil))))))))))) (by decide +kernel)
lemma s338 : SubRefuteFrom 50466061295 (inpA 2983) 9 := subRefuteFrom_of_rootFree q337
lemma t339 : SubRefuteFrom 50466061295 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s338
lemma t340 : SubRefuteFrom 42540625920 (inpA 3004) 7 := transportA [(32,35),(30,35),(29,32),(27,29),(26,29),(25,26),(23,30),(19,23),(18,23),(17,18),(15,19),(14,23),(13,20),(12,18),(9,31),(8,35),(7,32),(6,30),(3,13),(2,17),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t341 : SubRefuteFrom 46903767040 (inpA 3004) 7 := transportA [(32,33),(31,33),(26,27),(25,27),(17,23),(15,19),(13,21),(12,18),(11,17),(8,13),(7,15),(6,12),(5,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t342 : SubRefuteFrom 255651840 (inpA 3004) 6 := transportA [(26,27),(25,26),(24,27),(22,25),(20,25),(16,24),(14,24),(10,26),(9,27),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t343 : SubRefuteFrom 16110120960 (inpA 3004) 6 := transportA [(32,33),(31,32),(30,33),(22,31),(20,31),(16,30),(14,30),(10,32),(9,33),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t344 : SubRefuteFrom 40349356032 (inpA 2876) 4 := transportA [(26,29),(24,29),(21,35),(19,32),(18,30),(17,26),(15,17),(14,24),(13,14),(9,29),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t345 : SubRefuteFrom 630607872 (inpA 2876) 3 := transportA [(26,29),(24,26),(22,24),(20,26),(19,29),(17,29),(16,20),(14,24),(13,23),(12,18),(10,26),(7,29),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t346 : SubRefuteFrom 13962104832 (inpA 2876) 3 := transportA [(32,33),(30,32),(22,30),(20,32),(19,33),(16,20),(15,33),(14,30),(13,21),(12,18),(10,32),(7,33),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t347 : SubRefuteFrom 44722028544 (inpA 2876) 3 := transportA [(27,30),(24,29),(23,27),(22,35),(21,24),(19,33),(18,30),(16,23),(13,21),(12,18),(10,29),(7,27),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q348 : RootFree 49085337600 (inpA 2876) 6 [] := prove_rootFreeS (target := 13623263232) (ngoal := 35462074368) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 9054369) (lanes := [(40349356032,5),(630607872,4),(13962104832,4),(44722028544,4)]) (by decide +kernel) (bc t344 (bc t345 (bc t346 (bc t347 ball_nil)))) (by decide +kernel)
lemma s349 : SubRefuteFrom 49085337600 (inpA 2876) 6 := subRefuteFrom_of_rootFree q348
lemma t350 : SubRefuteFrom 49085337600 (inpA 3004) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t351 : SubRefuteFrom 38168309760 (inpA 3004) 4 := transportA [(25,29),(24,25),(21,35),(19,31),(18,30),(17,24),(15,17),(9,29),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t352 : SubRefuteFrom 40349356032 (inpA 3004) 4 := transportA [(26,29),(24,29),(21,35),(19,32),(18,30),(17,26),(15,17),(14,24),(13,14),(9,29),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t353 : SubRefuteFrom 44722196480 (inpA 3004) 4 := transportA [(33,35),(30,33),(29,30),(25,29),(23,30),(18,23),(17,18),(15,33),(13,35),(12,30),(9,15),(7,17),(6,12),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t354 : SubRefuteFrom 44722028544 (inpA 3004) 3 := transportA [(27,30),(24,29),(23,27),(22,35),(21,24),(19,33),(18,30),(16,23),(13,21),(12,18),(10,29),(7,27),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q355 : RootFree 51266908160 (inpA 3004) 9 [] := prove_rootFreeS (target := 15804825600) (ngoal := 35462082560) (m60 := 0xfffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x259249228a2861) (lanes := [(42540625920,8),(46903767040,8),(255651840,7),(16110120960,7),(49085337600,7),(38168309760,5),(40349356032,5),(44722196480,5),(44722028544,4)]) (by decide +kernel) (bc t340 (bc t341 (bc t342 (bc t343 (bc t350 (bc t351 (bc t352 (bc t353 (bc t354 ball_nil))))))))) (by decide +kernel)
lemma s356 : SubRefuteFrom 51266908160 (inpA 3004) 9 := subRefuteFrom_of_rootFree q355
lemma t357 : SubRefuteFrom 51266908160 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s356
lemma t358 : SubRefuteFrom 46182349504 (inpA 3758) 7 := transportA [(32,33),(31,33),(26,29),(25,26),(24,26),(23,29),(21,26),(19,25),(18,24),(17,19),(15,23),(13,19),(12,21),(11,17),(9,18),(8,13),(7,15),(6,12),(5,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t359 : SubRefuteFrom 7190208 (inpA 3758) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t360 : SubRefuteFrom 13581504 (inpA 3758) 6 := transportA [(21,23),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t361 : SubRefuteFrom 46182346752 (inpA 3758) 6 := transportA [(31,33),(28,35),(26,31),(25,33),(24,30),(17,23),(15,19),(13,21),(12,18),(10,17),(8,13),(7,15),(6,12),(4,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t362 : SubRefuteFrom 54761045184 (inpA 3758) 6 := transportA [(34,35),(22,34),(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t363 : SubRefuteFrom 61218463296 (inpA 3758) 6 := transportA [(34,35),(33,35),(28,34),(27,33),(25,35),(24,30),(23,35),(21,22),(18,21),(17,23),(16,34),(15,33),(13,35),(12,30),(11,18),(7,11),(4,22),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t364 : SubRefuteFrom 9320640 (inpA 3758) 4 := transportA [(21,23),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t365 : SubRefuteFrom 11814088704 (inpA 3758) 4 := transportA [(9,33),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t366 : SubRefuteFrom 37581109440 (inpA 3758) 4 := transportA [(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t367 : SubRefuteFrom 44034333248 (inpA 3758) 4 := transportA [(33,35),(27,33),(25,35),(24,30),(23,35),(18,21),(17,23),(15,33),(13,35),(12,30),(11,18),(7,11),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t368 : SubRefuteFrom 20401173696 (inpA 3758) 3 := transportA [(22,34),(19,31),(18,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t369 : SubRefuteFrom 44034165312 (inpA 3758) 3 := transportA [(23,30),(22,35),(21,30),(19,33),(18,30),(16,23),(13,21),(12,18),(10,11),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q370 : RootFree 63366479552 (inpA 3758) 9 [] := prove_rootFreeS (target := 10738110080) (ngoal := 52628369472) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820) (binit := 0x9659249248a28a28a1) (lanes := [(46182349504,8),(7190208,7),(13581504,7),(46182346752,7),(54761045184,7),(61218463296,7),(9320640,5),(11814088704,5),(37581109440,5),(44034333248,5),(20401173696,4),(44034165312,4)]) (by decide +kernel) (bc t358 (bc t359 (bc t360 (bc t361 (bc t362 (bc t363 (bc t364 (bc t365 (bc t366 (bc t367 (bc t368 (bc t369 ball_nil)))))))))))) (by decide +kernel)
lemma s371 : SubRefuteFrom 63366479552 (inpA 3758) 9 := subRefuteFrom_of_rootFree q370
lemma t372 : SubRefuteFrom 63366479552 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s371
lemma t373 : SubRefuteFrom 49073359725 (inpA 3891) 7 := transportA [(31,33),(25,27),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t374 : SubRefuteFrom 486541149 (inpA 3891) 6 := transportA [(25,27),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t375 : SubRefuteFrom 889195893 (inpA 3891) 6 := transportA [(25,29),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t376 : SubRefuteFrom 31138514781 (inpA 3891) 6 := transportA [(32,33),(28,34),(26,32),(25,33),(24,30),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t377 : SubRefuteFrom 48318385005 (inpA 3891) 6 := transportA [(32,33),(28,35),(26,32),(25,33),(24,30),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t378 : SubRefuteFrom 57797512512 (inpA 3891) 6 := transportA [(32,34),(30,32),(29,35),(25,29),(11,30),(7,11),(4,34),(2,32),(1,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t379 : SubRefuteFrom 62159588985 (inpA 3891) 6 := transportA [(30,35),(29,30),(25,29),(16,34),(15,33),(13,35),(12,30),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t380 : SubRefuteFrom 620759397 (inpA 3891) 4 := transportA [(26,29),(24,26),(21,24),(19,29),(18,26),(12,24),(11,15),(9,29),(8,13),(7,26),(6,24),(5,12),(2,9),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t381 : SubRefuteFrom 40349206848 (inpA 3891) 4 := transportA [(21,35),(19,32),(18,30),(15,29),(13,26),(12,24),(11,29),(9,29),(8,26),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t382 : SubRefuteFrom 44711280681 (inpA 3891) 3 := transportA [(22,35),(19,33),(18,30),(16,29),(13,27),(12,24),(10,29),(7,27),(6,24),(5,10),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q383 : RootFree 66521665405 (inpA 3891) 9 [] := prove_rootFreeS (target := 13623102980) (ngoal := 52898562425) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9649228a28a28a1) (lanes := [(49073359725,8),(486541149,7),(889195893,7),(31138514781,7),(48318385005,7),(57797512512,7),(62159588985,7),(620759397,5),(40349206848,5),(44711280681,4)]) (by decide +kernel) (bc t373 (bc t374 (bc t375 (bc t376 (bc t377 (bc t378 (bc t379 (bc t380 (bc t381 (bc t382 ball_nil)))))))))) (by decide +kernel)
lemma s384 : SubRefuteFrom 66521665405 (inpA 3891) 9 := subRefuteFrom_of_rootFree q383
lemma t385 : SubRefuteFrom 66521665405 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s384
lemma t386 : SubRefuteFrom 54761045184 (inpA 3767) 6 := transportA [(34,35),(22,34),(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t387 : SubRefuteFrom 46892494891 (inpA 2743) 6 := transportA [(31,32),(25,26),(21,23),(20,23),(18,23),(14,23),(13,23),(5,21),(3,20),(1,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t388 : SubRefuteFrom 37581109440 (inpA 2743) 4 := transportA [(21,35),(19,31),(18,30),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t389 : SubRefuteFrom 184595147 (inpA 2743) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t390 : SubRefuteFrom 44711283305 (inpA 2743) 4 := transportA [(30,35),(29,30),(25,29),(15,33),(13,35),(12,30),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q391 : RootFree 46892497643 (inpA 2743) 7 [] := prove_rootFreeS (target := 11442227840) (ngoal := 35450269803) (m60 := 0xfffffffffffffffffffffffff) (guard := 8521760) (binit := 9054368) (lanes := [(46892494891,7),(37581109440,5),(184595147,5),(44711283305,5)]) (by decide +kernel) (bc t387 (bc t388 (bc t389 (bc t390 ball_nil)))) (by decide +kernel)
lemma s392 : SubRefuteFrom 46892497643 (inpA 2743) 7 := subRefuteFrom_of_rootFree q391
lemma t393 : SubRefuteFrom 46892497643 (inpA 3767) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s392
lemma t394 : SubRefuteFrom 453097179 (inpA 3767) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t395 : SubRefuteFrom 46171077355 (inpA 3767) 6 := transportA [(31,32),(27,29),(26,29),(24,29),(23,29),(21,29),(20,29),(18,29),(14,29),(13,29),(11,27),(9,26),(7,24),(6,23),(5,21),(3,20),(1,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t396 : SubRefuteFrom 46892494891 (inpA 3767) 6 := transportA [(31,32),(25,26),(21,23),(20,23),(18,23),(14,23),(13,23),(5,21),(3,20),(1,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t397 : SubRefuteFrom 62159588985 (inpA 3767) 6 := transportA [(30,35),(29,30),(25,29),(16,34),(15,33),(13,35),(12,30),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t398 : SubRefuteFrom 38168309760 (inpA 3767) 4 := transportA [(25,29),(24,25),(21,35),(19,31),(18,30),(17,24),(15,17),(9,29),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t399 : SubRefuteFrom 587345955 (inpA 3767) 3 := transportA [(25,29),(22,25),(19,29),(18,24),(17,29),(16,29),(13,25),(12,24),(10,25),(7,29),(6,24),(5,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t400 : SubRefuteFrom 44711280681 (inpA 3767) 3 := transportA [(22,35),(19,33),(18,30),(16,29),(13,27),(12,24),(10,29),(7,27),(6,24),(5,10),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q401 : RootFree 64340868859 (inpA 3767) 9 [] := prove_rootFreeS (target := 11442228864) (ngoal := 52898639995) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x259648a28a2862) (lanes := [(54761045184,7),(46892497643,8),(453097179,7),(46171077355,7),(46892494891,7),(62159588985,7),(38168309760,5),(587345955,4),(44711280681,4)]) (by decide +kernel) (bc t386 (bc t393 (bc t394 (bc t395 (bc t396 (bc t397 (bc t398 (bc t399 (bc t400 ball_nil))))))))) (by decide +kernel)
lemma s402 : SubRefuteFrom 64340868859 (inpA 3767) 9 := subRefuteFrom_of_rootFree q401
lemma t403 : SubRefuteFrom 64340868859 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s402
lemma t404 : SubRefuteFrom 46182173419 (inpA 2747) 6 := transportA [(31,33),(28,35),(27,31),(25,33),(24,30),(19,21),(16,23),(15,19),(13,21),(12,18),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t405 : SubRefuteFrom 46903590955 (inpA 2747) 6 := transportA [(30,33),(29,30),(28,35),(27,31),(25,33),(24,30),(23,29),(21,25),(19,27),(18,24),(16,23),(15,19),(13,21),(12,18),(10,29),(9,25),(7,27),(6,24),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t406 : SubRefuteFrom 187433675 (inpA 2747) 4 := transportA [(25,27),(19,21),(15,19),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t407 : SubRefuteFrom 38168168675 (inpA 2747) 4 := transportA [(30,35),(29,30),(27,29),(25,29),(15,31),(13,35),(12,30),(9,11),(7,11),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t408 : SubRefuteFrom 44722031168 (inpA 2747) 4 := transportA [(30,35),(29,30),(25,29),(18,23),(15,33),(13,35),(12,30),(11,18),(7,11),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q409 : RootFree 46903593707 (inpA 2747) 7 [] := prove_rootFreeS (target := 11442588288) (ngoal := 35461005419) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 579479584) (lanes := [(46182173419,7),(46903590955,7),(187433675,5),(38168168675,5),(44722031168,5)]) (by decide +kernel) (bc t404 (bc t405 (bc t406 (bc t407 (bc t408 ball_nil))))) (by decide +kernel)
lemma s410 : SubRefuteFrom 46903593707 (inpA 2747) 7 := subRefuteFrom_of_rootFree q409
lemma t411 : SubRefuteFrom 46903593707 (inpA 3771) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s410
lemma t412 : SubRefuteFrom 460064475 (inpA 3771) 6 := transportA [(25,27),(19,21),(16,22),(15,19),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t413 : SubRefuteFrom 869010675 (inpA 3771) 6 := transportA [(27,29),(25,29),(22,23),(19,23),(16,22),(15,19),(13,23),(12,18),(9,11),(7,11),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t414 : SubRefuteFrom 28998108891 (inpA 3771) 6 := transportA [(31,33),(28,34),(27,31),(25,33),(24,30),(19,21),(16,22),(15,19),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t415 : SubRefuteFrom 46182173419 (inpA 3771) 6 := transportA [(31,33),(28,35),(27,31),(25,33),(24,30),(19,21),(16,23),(15,19),(13,21),(12,18),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t416 : SubRefuteFrom 46903590955 (inpA 3771) 6 := transportA [(30,33),(29,30),(28,35),(27,31),(25,33),(24,30),(23,29),(21,25),(19,27),(18,24),(16,23),(15,19),(13,21),(12,18),(10,29),(9,25),(7,27),(6,24),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t417 : SubRefuteFrom 55616474355 (inpA 3771) 6 := transportA [(30,35),(29,30),(27,29),(25,29),(16,34),(15,31),(13,35),(12,30),(9,11),(7,11),(3,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t418 : SubRefuteFrom 62159588985 (inpA 3771) 6 := transportA [(30,35),(29,30),(25,29),(16,34),(15,33),(13,35),(12,30),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t419 : SubRefuteFrom 62174531136 (inpA 3771) 6 := transportA [(30,35),(29,30),(25,29),(18,23),(16,34),(15,33),(13,35),(12,30),(11,18),(7,11),(4,22),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t420 : SubRefuteFrom 596377635 (inpA 3771) 3 := transportA [(25,29),(24,25),(23,24),(22,23),(16,29),(13,25),(12,24),(10,29),(7,25),(6,24),(5,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t421 : SubRefuteFrom 834931776 (inpA 3771) 3 := transportA [(23,24),(22,28),(19,29),(18,24),(16,22),(13,23),(12,18),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t422 : SubRefuteFrom 26843547225 (inpA 3771) 3 := transportA [(22,34),(19,33),(18,30),(13,16),(12,16),(9,16),(7,9),(4,13),(3,12),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t423 : SubRefuteFrom 26850100800 (inpA 3771) 3 := transportA [(33,34),(22,34),(21,30),(19,33),(18,30),(16,22),(13,21),(12,18),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t424 : SubRefuteFrom 44711280681 (inpA 3771) 3 := transportA [(22,35),(19,33),(18,30),(16,29),(13,27),(12,24),(10,29),(7,27),(6,24),(5,10),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t425 : SubRefuteFrom 44722028544 (inpA 3771) 3 := transportA [(27,30),(24,29),(23,27),(22,35),(21,24),(19,33),(18,30),(16,23),(13,21),(12,18),(10,29),(7,27),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q426 : RootFree 64356093691 (inpA 3771) 9 [] := prove_rootFreeS (target := 11442589312) (ngoal := 52913504379) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820820) (binit := 0x259659659628a28a28a28a1) (lanes := [(46903593707,8),(460064475,7),(869010675,7),(28998108891,7),(46182173419,7),(46903590955,7),(55616474355,7),(62159588985,7),(62174531136,7),(596377635,4),(834931776,4),(26843547225,4),(26850100800,4),(44711280681,4),(44722028544,4)]) (by decide +kernel) (bc t411 (bc t412 (bc t413 (bc t414 (bc t415 (bc t416 (bc t417 (bc t418 (bc t419 (bc t420 (bc t421 (bc t422 (bc t423 (bc t424 (bc t425 ball_nil))))))))))))))) (by decide +kernel)
lemma s427 : SubRefuteFrom 64356093691 (inpA 3771) 9 := subRefuteFrom_of_rootFree q426
lemma t428 : SubRefuteFrom 64356093691 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s427
lemma t429 : SubRefuteFrom 57797512512 (inpA 3902) 6 := transportA [(32,34),(30,32),(29,35),(25,29),(11,30),(7,11),(4,34),(2,32),(1,35),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
lemma t430 : SubRefuteFrom 49085337600 (inpA 2878) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t431 : SubRefuteFrom 44034333248 (inpA 2878) 4 := transportA [(33,35),(27,33),(25,35),(24,30),(23,35),(18,21),(17,23),(15,33),(13,35),(12,30),(11,18),(7,11),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q432 : RootFree 49085340480 (inpA 2878) 7 [] := prove_rootFreeS (target := 13623265792) (ngoal := 35462074688) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2208) (lanes := [(49085337600,7),(44034333248,5)]) (by decide +kernel) (bc t430 (bc t431 ball_nil)) (by decide +kernel)
lemma s433 : SubRefuteFrom 49085340480 (inpA 2878) 7 := subRefuteFrom_of_rootFree q432
lemma t434 : SubRefuteFrom 49085340480 (inpA 3902) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s433
lemma t435 : SubRefuteFrom 49085156160 (inpA 3902) 6 := transportA [(11,17),(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t436 : SubRefuteFrom 49085337600 (inpA 3902) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t437 : SubRefuteFrom 61218463296 (inpA 3902) 6 := transportA [(34,35),(33,35),(28,34),(27,33),(25,35),(24,30),(23,35),(21,22),(18,21),(17,23),(16,34),(15,33),(13,35),(12,30),(11,18),(7,11),(4,22),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t438 : SubRefuteFrom 62174531136 (inpA 3902) 6 := transportA [(30,35),(29,30),(25,29),(18,23),(16,34),(15,33),(13,35),(12,30),(11,18),(7,11),(4,22),(3,21),(1,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t439 : SubRefuteFrom 221564928 (inpA 3902) 3 := transportA [(26,27),(24,26),(22,24),(20,26),(19,27),(16,20),(15,27),(14,24),(13,21),(12,18),(10,26),(7,27),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t440 : SubRefuteFrom 13962104832 (inpA 3902) 3 := transportA [(32,33),(30,32),(22,30),(20,32),(19,33),(16,20),(15,33),(14,30),(13,21),(12,18),(10,32),(7,33),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t441 : SubRefuteFrom 44034330624 (inpA 3902) 3 := transportA [(23,30),(22,35),(21,30),(19,33),(18,30),(17,18),(16,23),(15,18),(13,21),(12,18),(10,17),(7,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q442 : RootFree 66537905984 (inpA 3902) 9 [] := prove_rootFreeS (target := 13623266816) (ngoal := 52914639168) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x259658a28a2862) (lanes := [(57797512512,7),(49085340480,8),(49085156160,7),(49085337600,7),(61218463296,7),(62174531136,7),(221564928,4),(13962104832,4),(44034330624,4)]) (by decide +kernel) (bc t429 (bc t434 (bc t435 (bc t436 (bc t437 (bc t438 (bc t439 (bc t440 (bc t441 ball_nil))))))))) (by decide +kernel)
lemma s443 : SubRefuteFrom 66537905984 (inpA 3902) 9 := subRefuteFrom_of_rootFree q442
lemma t444 : SubRefuteFrom 66537905984 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s443
lemma t445 : SubRefuteFrom 251720655 (inpA 927) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t446 : SubRefuteFrom 255591375 (inpA 927) 7 := transportA [(25,27),(19,21),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q447 : RootFree 255652815 (inpA 927) 8 [] := prove_rootFreeS (target := 235438724) (ngoal := 20214091) (m60 := 0xffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(251720655,8),(255591375,8)]) (by decide +kernel) (bc t445 (bc t446 ball_nil)) (by decide +kernel)
lemma s448 : SubRefuteFrom 255652815 (inpA 927) 8 := subRefuteFrom_of_rootFree q447
lemma t449 : SubRefuteFrom 255652815 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q450 : RootFree 528349120 (inpA 1950) 7 [] := prove_rootFreeS (target := 235439744) (ngoal := 292909376) (m60 := 0xffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s451 : SubRefuteFrom 528349120 (inpA 1950) 7 := subRefuteFrom_of_rootFree q450
lemma t452 : SubRefuteFrom 528349120 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s451
lemma t453 : SubRefuteFrom 654473703 (inpA 2967) 7 := transportA [(27,29),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q454 : RootFree 788724719 (inpA 2967) 8 [] := prove_rootFreeS (target := 771918468) (ngoal := 16806251) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(654473703,8)]) (by decide +kernel) (bc t453 ball_nil) (by decide +kernel)
lemma s455 : SubRefuteFrom 788724719 (inpA 2967) 8 := subRefuteFrom_of_rootFree q454
lemma t456 : SubRefuteFrom 788724719 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s455
lemma t457 : SubRefuteFrom 42530245095 (inpA 2491) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t458 : SubRefuteFrom 40358903808 (inpA 2491) 3 := transportA [(26,30),(24,29),(23,26),(22,35),(20,24),(19,32),(18,30),(16,23),(13,20),(12,18),(10,29),(7,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q459 : RootFree 42540468711 (inpA 2491) 8 [] := prove_rootFreeS (target := 7080511620) (ngoal := 35459957091) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2336) (lanes := [(42530245095,8),(40358903808,4)]) (by decide +kernel) (bc t457 (bc t458 ball_nil)) (by decide +kernel)
lemma s460 : SubRefuteFrom 42540468711 (inpA 2491) 8 := subRefuteFrom_of_rootFree q459
lemma t461 : SubRefuteFrom 42540468711 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s460
lemma t462 : SubRefuteFrom 42540628416 (inpA 4031) 8 := transportA [(26,29),(20,23),(14,17),(11,32),(8,35),(7,31),(6,30),(5,14),(2,17),(1,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s460
lemma t463 : SubRefuteFrom 46903767040 (inpA 2749) 7 := transportA [(32,33),(31,33),(26,27),(25,27),(17,23),(15,19),(13,21),(12,18),(11,17),(8,13),(7,15),(6,12),(5,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t464 : SubRefuteFrom 46182346752 (inpA 2733) 6 := transportA [(31,33),(28,35),(26,31),(25,33),(24,30),(17,23),(15,19),(13,21),(12,18),(10,17),(8,13),(7,15),(6,12),(4,23),(2,19),(1,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q465 : RootFree 46182346795 (inpA 2733) 6 [] := prove_rootFreeS (target := 10738106368) (ngoal := 35444240427) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 31) (lanes := [(46182346752,7)]) (by decide +kernel) (bc t464 ball_nil) (by decide +kernel)
lemma s466 : SubRefuteFrom 46182346795 (inpA 2733) 6 := subRefuteFrom_of_rootFree q465
lemma t467 : SubRefuteFrom 46182346795 (inpA 2749) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s466
lemma t468 : SubRefuteFrom 46892494891 (inpA 2749) 6 := transportA [(31,32),(25,26),(21,23),(20,23),(18,23),(14,23),(13,23),(5,21),(3,20),(1,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t469 : SubRefuteFrom 184594443 (inpA 2749) 3 := transportA [(25,27),(22,25),(19,27),(18,24),(16,27),(15,16),(13,25),(12,24),(10,25),(7,27),(6,24),(3,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t470 : SubRefuteFrom 187432971 (inpA 2749) 3 := transportA [(25,27),(24,25),(22,24),(21,24),(16,27),(13,25),(12,24),(10,27),(7,25),(6,24),(3,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t471 : SubRefuteFrom 587345955 (inpA 2749) 3 := transportA [(25,29),(22,25),(19,29),(18,24),(17,29),(16,29),(13,25),(12,24),(10,25),(7,29),(6,24),(5,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t472 : SubRefuteFrom 38168166435 (inpA 2749) 3 := transportA [(22,35),(19,31),(18,30),(16,29),(13,25),(12,24),(10,29),(7,25),(6,24),(5,10),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
lemma t473 : SubRefuteFrom 44711280681 (inpA 2749) 3 := transportA [(22,35),(19,33),(18,30),(16,29),(13,27),(12,24),(10,29),(7,27),(6,24),(5,10),(3,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q474 : RootFree 46903767083 (inpA 2749) 8 [] := prove_rootFreeS (target := 11442749440) (ngoal := 35461017643) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x924924921860) (lanes := [(46903767040,8),(46182346795,7),(46892494891,7),(184594443,4),(187432971,4),(587345955,4),(38168166435,4),(44711280681,4)]) (by decide +kernel) (bc t463 (bc t467 (bc t468 (bc t469 (bc t470 (bc t471 (bc t472 (bc t473 ball_nil)))))))) (by decide +kernel)
lemma s475 : SubRefuteFrom 46903767083 (inpA 2749) 8 := subRefuteFrom_of_rootFree q474
lemma t476 : SubRefuteFrom 46903767083 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s475
abbrev L477 : List (ℕ × ℕ) := [(528349151,11),(59978776055,11),(33286125535,9),(50466061295,10),(51266908160,10),(63366479552,10),(66521665405,10),(64340868859,10),(64356093691,10),(66537905984,10),(255652815,9),(528349120,8),(788724719,9),(42540468711,9),(42540628416,9),(46903767083,9)]
abbrev I477 : List W := mkInpwA 68719476735 15804829316 L477 (inpA 4031)
abbrev f477 (k : ℕ) (s : St) : Bool := !noptF 68719476735 15804829316 52914647419 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 k s.ls s.pz s.ws
abbrev r477 : List St := (I477.sublists.filter (fun l => reqIn 68719476735 [1056964608, 67645734912, 258048, 16515072, 63] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 0x9249249648e38e38e38e48a2 13 l)).map (fun l => ⟨0, Nat.sub 0x9249249648e38e38e38e48a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c477 : checkNodeS 68719476735 15804829316 52914647419 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 0x9249249648e38e38e38e48a2 13 L477 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o477_0 : ((r477).take 1).all (f477 13) = true := by decide +kernel
def o477_1k : List St := ((r477).drop 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o477_1s_0 : ((o477_1k).take 4).all (f477 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o477_1s_1 : (((o477_1k).drop 4).take 5).all (f477 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o477_1s_2 : ((o477_1k).drop 9).all (f477 12) = true := by decide +kernel
lemma o477_1s : (o477_1k).all (f477 12) = true := all_first (o477_1k) (f477 12) 4 o477_1s_0 (all_next (o477_1k) (f477 12) 4 5 o477_1s_1 o477_1s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o477_1 : ((r477).drop 1).all (f477 13) = true := expand_refute 68719476735 15804829316 52914647419 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820 10 ((r477).drop 1) (by decide +kernel) o477_1s
lemma o477 : (r477).all (f477 13) = true := all_first (r477) (f477 13) 1 o477_0 o477_1
lemma q477 : RootFree 68719476735 (inpA 4031) 13 [1056964608, 67645734912, 258048, 16515072, 63] := prove_rootFreeS c477 (bc t295 (bc t321 (bc t325 (bc t339 (bc t357 (bc t372 (bc t385 (bc t403 (bc t428 (bc t444 (bc t449 (bc t452 (bc t456 (bc t461 (bc t462 (bc t476 ball_nil)))))))))))))))) o477
lemma q478 : RootFree 68719476735 (inpA 4031) 13 [67645734912, 258048, 16515072, 63] := rootFree_split 1056964608 (by decide +kernel) q239 q477
lemma q479 : RootFree 68719476735 (inpA 4031) 13 [258048, 16515072, 63] := rootFree_split 67645734912 (by decide +kernel) q204 q478
lemma q480 : RootFree 68719476735 (inpA 4031) 13 [16515072, 63] := rootFree_split 258048 (by decide +kernel) q146 q479
lemma q481 : RootFree 68719476735 (inpA 4031) 13 [63] := rootFree_split 16515072 (by decide +kernel) q123 q480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q482 : RootFree 469763840 (inpA 1296) 4 [] := prove_rootFreeS (target := 201328128) (ngoal := 268435712) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s483 : SubRefuteFrom 469763840 (inpA 1296) 4 := subRefuteFrom_of_rootFree q482
lemma t484 : SubRefuteFrom 469763840 (inpA 3376) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t485 : SubRefuteFrom 30064772864 (inpA 3376) 4 := transportA [(28,34),(27,33),(26,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t486 : SubRefuteFrom 47244643072 (inpA 3376) 4 := transportA [(28,35),(27,33),(26,32),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q487 : RootFree 65431146240 (inpA 3376) 7 [] := prove_rootFreeS (target := 13623102976) (ngoal := 51808043264) (m60 := 4294967295) (guard := 133152) (binit := 141474) (lanes := [(469763840,5),(30064772864,5),(47244643072,5)]) (by decide +kernel) (bc t484 (bc t485 (bc t486 ball_nil))) (by decide +kernel)
lemma s488 : SubRefuteFrom 65431146240 (inpA 3376) 7 := subRefuteFrom_of_rootFree q487
lemma t489 : SubRefuteFrom 65431146240 (inpA 3377) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s488
lemma t490 : SubRefuteFrom 469763840 (inpA 1297) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q491 : RootFree 780 (inpA 257) 3 [] := prove_rootFreeS (target := 516) (ngoal := 264) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s492 : SubRefuteFrom 780 (inpA 257) 3 := subRefuteFrom_of_rootFree q491
lemma t493 : SubRefuteFrom 780 (inpA 1297) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q494 : RootFree 469763868 (inpA 1297) 6 [] := prove_rootFreeS (target := 201328132) (ngoal := 268435736) (m60 := 1048575) (guard := 2080) (binit := 2209) (lanes := [(469763840,5),(780,4)]) (by decide +kernel) (bc t490 (bc t493 ball_nil)) (by decide +kernel)
lemma s495 : SubRefuteFrom 469763868 (inpA 1297) 6 := subRefuteFrom_of_rootFree q494
lemma t496 : SubRefuteFrom 469763868 (inpA 3377) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s495
lemma t497 : SubRefuteFrom 30064772892 (inpA 3377) 6 := transportA [(28,34),(27,33),(26,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s495
lemma t498 : SubRefuteFrom 47244643116 (inpA 3377) 6 := transportA [(28,35),(27,33),(26,32),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q499 : RootFree 65431146300 (inpA 3377) 9 [] := prove_rootFreeS (target := 13623102980) (ngoal := 51808043320) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 9054369) (lanes := [(65431146240,8),(469763868,7),(30064772892,7),(47244643116,7)]) (by decide +kernel) (bc t489 (bc t496 (bc t497 (bc t498 ball_nil)))) (by decide +kernel)
lemma s500 : SubRefuteFrom 65431146300 (inpA 3377) 9 := subRefuteFrom_of_rootFree q499
lemma t501 : SubRefuteFrom 65431146300 (inpA 3509) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q502 : RootFree 67612438462 (inpA 3509) 11 [] := prove_rootFreeS (target := 15804305028) (ngoal := 51808133434) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(65431146300,10)]) (by decide +kernel) (bc t501 ball_nil) (by decide +kernel)
lemma s503 : SubRefuteFrom 67612438462 (inpA 3509) 11 := subRefuteFrom_of_rootFree q502
lemma t504 : SubRefuteFrom 67612438462 (inpA 3517) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q505 : RootFree 67628691390 (inpA 3517) 12 [] := prove_rootFreeS (target := 15804829316) (ngoal := 51823862074) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67612438462,12)]) (by decide +kernel) (bc t504 ball_nil) (by decide +kernel)
lemma t506 : SubRefuteFrom 170434560 (inpA 397) 4 := transportA [(27,28),(26,27),(25,28),(21,26),(19,27),(15,27),(13,21),(10,15),(9,27),(8,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t507 : SubRefuteFrom 201375756 (inpA 397) 4 := transportA [(26,27),(15,28),(14,15),(10,15),(9,27),(8,9),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q508 : RootFree 204472332 (inpA 265) 3 [] := prove_rootFreeS (target := 201326596) (ngoal := 3145736) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s509 : SubRefuteFrom 204472332 (inpA 265) 3 := subRefuteFrom_of_rootFree q508
lemma t510 : SubRefuteFrom 204472332 (inpA 397) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q511 : RootFree 238608398 (inpA 397) 8 [] := prove_rootFreeS (target := 235438084) (ngoal := 3170314) (m60 := 68719476735) (guard := 133152) (binit := 149731) (lanes := [(170434560,5),(201375756,5),(204472332,4)]) (by decide +kernel) (bc t506 (bc t507 (bc t510 ball_nil))) (by decide +kernel)
lemma s512 : SubRefuteFrom 238608398 (inpA 397) 8 := subRefuteFrom_of_rootFree q511
lemma t513 : SubRefuteFrom 238608398 (inpA 2477) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q514 : RootFree 50176122926 (inpA 2477) 10 [] := prove_rootFreeS (target := 15804825604) (ngoal := 34371297322) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(238608398,9)]) (by decide +kernel) (bc t513 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q515 : RootFree 49164 (inpA 260) 3 [] := prove_rootFreeS (target := 32772) (ngoal := 16392) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s516 : SubRefuteFrom 49164 (inpA 260) 3 := subRefuteFrom_of_rootFree q515
lemma t517 : SubRefuteFrom 49164 (inpA 396) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q518 : RootFree 3727374 (inpA 396) 7 [] := prove_rootFreeS (target := 557060) (ngoal := 3170314) (m60 := 262143) (guard := 32) (binit := 35) (lanes := [(49164,4)]) (by decide +kernel) (bc t517 ball_nil) (by decide +kernel)
lemma s519 : SubRefuteFrom 3727374 (inpA 396) 7 := subRefuteFrom_of_rootFree q518
lemma t520 : SubRefuteFrom 3727374 (inpA 2476) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q521 : RootFree 49404370990 (inpA 2476) 9 [] := prove_rootFreeS (target := 15033073668) (ngoal := 34371297322) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 33) (lanes := [(3727374,8)]) (by decide +kernel) (bc t520 ball_nil) (by decide +kernel)
lemma t522 : SubRefuteFrom 3727374 (inpA 2469) 7 := transportA [(13,14),(3,21),(2,19),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q523 : RootFree 49404370990 (inpA 2469) 9 [63] := prove_rootFreeS (target := 15033073668) (ngoal := 34371297322) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 33) (lanes := [(3727374,8)]) (by decide +kernel) (bc t522 ball_nil) (by decide +kernel)
lemma t524 : SubRefuteFrom 2662400 (inpA 2220) 3 := transportA [(13,21),(8,13),(7,19),(2,15),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q525 : RootFree 45108338688 (inpA 2220) 5 [] := prove_rootFreeS (target := 10738106368) (ngoal := 34370232320) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(2662400,4)]) (by decide +kernel) (bc t524 ball_nil) (by decide +kernel)
lemma s526 : SubRefuteFrom 45108338688 (inpA 2220) 5 := subRefuteFrom_of_rootFree q525
lemma t527 : SubRefuteFrom 45108338688 (inpA 2221) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q528 : RootFree 45097328682 (inpA 2213) 4 [] := prove_rootFreeS (target := 10737582080) (ngoal := 34359746602) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s529 : SubRefuteFrom 45097328682 (inpA 2213) 4 := subRefuteFrom_of_rootFree q528
lemma t530 : SubRefuteFrom 45097328682 (inpA 2221) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q531 : RootFree 45108338730 (inpA 2221) 6 [] := prove_rootFreeS (target := 10738106368) (ngoal := 34370232362) (m60 := 34359738367) (guard := 2080) (binit := 2144) (lanes := [(45108338688,6),(45097328682,5)]) (by decide +kernel) (bc t527 (bc t530 ball_nil)) (by decide +kernel)
lemma s532 : SubRefuteFrom 45108338730 (inpA 2221) 6 := subRefuteFrom_of_rootFree q531
lemma t533 : SubRefuteFrom 45108338730 (inpA 2477) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s532
lemma t534 : SubRefuteFrom 47256354860 (inpA 2477) 6 := transportA [(31,32),(19,20),(13,14),(5,23),(3,21),(2,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s532
lemma t535 : SubRefuteFrom 49164 (inpA 389) 3 := transportA [(14,15),(8,14),(7,15),(2,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q536 : RootFree 57358 (inpA 389) 4 [] := prove_rootFreeS (target := 32772) (ngoal := 24586) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(49164,4)]) (by decide +kernel) (bc t535 ball_nil) (by decide +kernel)
lemma s537 : SubRefuteFrom 57358 (inpA 389) 4 := subRefuteFrom_of_rootFree q536
lemma t538 : SubRefuteFrom 57358 (inpA 2477) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t539 : SubRefuteFrom 3727360 (inpA 2477) 4 := transportA [(19,20),(13,14),(3,21),(2,19),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t540 : SubRefuteFrom 10740080640 (inpA 2477) 4 := transportA [(33,35),(32,33),(31,33),(21,32),(15,31),(13,31),(11,19),(8,13),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t541 : SubRefuteFrom 12884951052 (inpA 2477) 4 := transportA [(33,35),(32,33),(31,33),(15,31),(14,32),(11,32),(8,14),(7,32),(3,8),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q542 : RootFree 180268 (inpA 2309) 3 [] := prove_rootFreeS (target := 163844) (ngoal := 16424) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s543 : SubRefuteFrom 180268 (inpA 2309) 3 := subRefuteFrom_of_rootFree q542
lemma t544 : SubRefuteFrom 180268 (inpA 2477) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s543
lemma t545 : SubRefuteFrom 11182080 (inpA 2477) 3 := transportA [(21,23),(19,21),(14,19),(13,19),(5,23),(3,21),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s543
abbrev L546 : List (ℕ × ℕ) := [(45108338730,7),(47256354860,7),(57358,5),(3727360,5),(10740080640,5),(12884951052,5),(180268,4),(11182080,4)]
abbrev I546 : List W := mkInpwA 49404370990 15033073668 L546 (inpA 2477)
abbrev f546 (k : ℕ) (s : St) : Bool := !noptF 49404370990 15033073668 34371297322 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r546 : List St := (I546.sublists.filter (fun l => reqIn 49404370990 [16515072, 63] l && okRoot 0x7fffffffffffffff 0x820820820820 0x9659249248a2 9 l)).map (fun l => ⟨0, Nat.sub 0x9659249248a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c546 : checkNodeS 49404370990 15033073668 34371297322 0x7fffffffffffffff 0x820820820820 0x9659249248a2 9 L546 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o546_0 : ((r546).take 1).all (f546 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o546_1 : (((r546).drop 1).take 1).all (f546 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o546_2 : ((r546).drop 2).all (f546 9) = true := by decide +kernel
lemma o546 : (r546).all (f546 9) = true := all_first (r546) (f546 9) 1 o546_0 (all_next (r546) (f546 9) 1 1 o546_1 o546_2)
lemma q546 : RootFree 49404370990 (inpA 2477) 9 [16515072, 63] := prove_rootFreeS c546 (bc t533 (bc t534 (bc t538 (bc t539 (bc t540 (bc t541 (bc t544 (bc t545 ball_nil)))))))) o546
lemma q547 : RootFree 49404370990 (inpA 2477) 9 [63] := rootFree_split 16515072 (by decide +kernel) q523 q546
lemma q548 : RootFree 49404370990 (inpA 2477) 9 [] := rootFree_split 63 (by decide +kernel) q521 q547
lemma s549 : SubRefuteFrom 49404370990 (inpA 2477) 9 := subRefuteFrom_of_rootFree q548
lemma t550 : SubRefuteFrom 49404370990 (inpA 2493) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q551 : RootFree 50176122926 (inpA 2493) 10 [1056964608] := prove_rootFreeS (target := 15804825604) (ngoal := 34371297322) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(49404370990,10)]) (by decide +kernel) (bc t550 ball_nil) (by decide +kernel)
lemma q552 : RootFree 50176122926 (inpA 2493) 10 [] := rootFree_split 1056964608 (by decide +kernel) q514 q551
lemma s553 : SubRefuteFrom 50176122926 (inpA 2493) 10 := subRefuteFrom_of_rootFree q552
lemma t554 : SubRefuteFrom 50176122926 (inpA 3519) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q555 : RootFree 67628691390 (inpA 3519) 12 [4032] := prove_rootFreeS (target := 15804829316) (ngoal := 51823862074) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(50176122926,11)]) (by decide +kernel) (bc t554 ball_nil) (by decide +kernel)
lemma q556 : RootFree 67628691390 (inpA 3519) 12 [] := rootFree_split 4032 (by decide +kernel) q505 q555
lemma t557 : SubRefuteFrom 9054336 (inpA 397) 4 := transportA [(27,28),(26,27),(23,28),(19,27),(17,26),(13,17),(10,17),(9,11),(8,23),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t558 : SubRefuteFrom 2340 (inpA 397) 3 := transportA [(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q559 : RootFree 10119590 (inpA 397) 7 [] := prove_rootFreeS (target := 657540) (ngoal := 9462050) (m60 := 34359738367) (guard := 2080) (binit := 2274) (lanes := [(9054336,5),(2340,4)]) (by decide +kernel) (bc t557 (bc t558 ball_nil)) (by decide +kernel)
lemma s560 : SubRefuteFrom 10119590 (inpA 397) 7 := subRefuteFrom_of_rootFree q559
lemma t561 : SubRefuteFrom 10119590 (inpA 429) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s560
lemma t562 : SubRefuteFrom 2340 (inpA 417) 3 := transportA [(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
lemma t563 : SubRefuteFrom 38654707968 (inpA 417) 3 := transportA [(32,35),(11,32),(9,11),(3,35),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q564 : RootFree 40802191782 (inpA 417) 6 [] := prove_rootFreeS (target := 6442453124) (ngoal := 34359738658) (m60 := 1048575) (guard := 2080) (binit := 2210) (lanes := [(2340,4),(38654707968,4)]) (by decide +kernel) (bc t562 (bc t563 ball_nil)) (by decide +kernel)
lemma s565 : SubRefuteFrom 40802191782 (inpA 417) 6 := subRefuteFrom_of_rootFree q564
lemma t566 : SubRefuteFrom 40802191782 (inpA 429) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s565
lemma t567 : SubRefuteFrom 40802347392 (inpA 429) 6 := transportA [(28,35),(27,32),(26,31),(14,35),(13,14),(11,35),(10,17),(9,11),(8,35),(7,32),(4,14),(3,8),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s495
lemma t568 : SubRefuteFrom 2340 (inpA 265) 3 := transportA [(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q569 : RootFree 9439524 (inpA 265) 4 [] := prove_rootFreeS (target := 2052) (ngoal := 9437472) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(2340,4)]) (by decide +kernel) (bc t568 ball_nil) (by decide +kernel)
lemma s570 : SubRefuteFrom 9439524 (inpA 265) 4 := subRefuteFrom_of_rootFree q569
lemma t571 : SubRefuteFrom 9439524 (inpA 429) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s570
lemma t572 : SubRefuteFrom 36507363456 (inpA 429) 4 := transportA [(31,35),(28,31),(27,35),(26,31),(17,26),(13,17),(10,17),(9,11),(8,35),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t573 : SubRefuteFrom 38654707968 (inpA 289) 3 := transportA [(32,35),(11,32),(9,11),(3,35),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q574 : RootFree 38654708004 (inpA 289) 4 [] := prove_rootFreeS (target := 4294969348) (ngoal := 34359738656) (m60 := 511) (guard := 32) (binit := 32) (lanes := [(38654707968,4)]) (by decide +kernel) (bc t573 ball_nil) (by decide +kernel)
lemma s575 : SubRefuteFrom 38654708004 (inpA 289) 4 := subRefuteFrom_of_rootFree q574
lemma t576 : SubRefuteFrom 38654708004 (inpA 429) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q577 : RootFree 40812308902 (inpA 429) 9 [] := prove_rootFreeS (target := 6443108484) (ngoal := 34369200418) (m60 := 0xffffffffffffff) (guard := 34905131040) (binit := 39268264097) (lanes := [(10119590,8),(40802191782,7),(40802347392,7),(9439524,5),(36507363456,5),(38654708004,5)]) (by decide +kernel) (bc t561 (bc t566 (bc t567 (bc t571 (bc t572 (bc t576 ball_nil)))))) (by decide +kernel)
lemma s578 : SubRefuteFrom 40812308902 (inpA 429) 9 := subRefuteFrom_of_rootFree q577
lemma t579 : SubRefuteFrom 40812308902 (inpA 445) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q580 : RootFree 41449843110 (inpA 445) 10 [] := prove_rootFreeS (target := 7080642692) (ngoal := 34369200418) (m60 := 0xffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(40812308902,10)]) (by decide +kernel) (bc t579 ball_nil) (by decide +kernel)
lemma t581 : SubRefuteFrom 40802344998 (inpA 429) 6 := transportA [(31,35),(15,31),(14,35),(13,35),(9,32),(8,14),(7,17),(5,35),(3,35),(2,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t582 : SubRefuteFrom 40812306432 (inpA 429) 6 := transportA [(32,35),(31,35),(20,35),(19,23),(17,23),(15,32),(13,20),(9,31),(8,13),(7,19),(3,35),(2,17),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t583 : SubRefuteFrom 147492 (inpA 429) 3 := transportA [(14,17),(8,14),(7,17),(2,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t584 : SubRefuteFrom 9052160 (inpA 429) 3 := transportA [(13,23),(8,13),(7,19),(2,17),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t585 : SubRefuteFrom 36507361280 (inpA 429) 3 := transportA [(13,35),(8,13),(7,31),(2,17),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t586 : SubRefuteFrom 38654853120 (inpA 429) 3 := transportA [(14,35),(8,14),(7,32),(2,17),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q587 : RootFree 40812306470 (inpA 429) 8 [] := prove_rootFreeS (target := 6443106308) (ngoal := 34369200162) (m60 := 34359738367) (guard := 34905131040) (binit := 39268272225) (lanes := [(40802344998,7),(40812306432,7),(147492,4),(9052160,4),(36507361280,4),(38654853120,4)]) (by decide +kernel) (bc t581 (bc t582 (bc t583 (bc t584 (bc t585 (bc t586 ball_nil)))))) (by decide +kernel)
lemma s588 : SubRefuteFrom 40812306470 (inpA 429) 8 := subRefuteFrom_of_rootFree q587
lemma t589 : SubRefuteFrom 40812306470 (inpA 445) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s588
lemma t590 : SubRefuteFrom 40802344998 (inpA 437) 6 := transportA [(31,35),(15,31),(14,35),(13,35),(9,32),(8,14),(7,17),(5,35),(3,35),(2,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
lemma t591 : SubRefuteFrom 604127268 (inpA 437) 4 := transportA [(32,35),(31,35),(29,35),(26,32),(17,31),(14,26),(11,26),(8,14),(7,26),(5,8),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t592 : SubRefuteFrom 37077786624 (inpA 437) 4 := transportA [(31,32),(29,32),(25,31),(17,25),(13,25),(11,31),(8,13),(7,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q593 : RootFree 41439879206 (inpA 437) 7 [] := prove_rootFreeS (target := 7080116228) (ngoal := 34359762978) (m60 := 34359738367) (guard := 133152) (binit := 141472) (lanes := [(40802344998,7),(604127268,5),(37077786624,5)]) (by decide +kernel) (bc t590 (bc t591 (bc t592 ball_nil))) (by decide +kernel)
lemma s594 : SubRefuteFrom 41439879206 (inpA 437) 7 := subRefuteFrom_of_rootFree q593
lemma t595 : SubRefuteFrom 41439879206 (inpA 445) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s594
lemma t596 : SubRefuteFrom 41449840640 (inpA 445) 7 := transportA [(31,32),(25,26),(19,20),(13,14),(5,23),(2,19),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s594
lemma t597 : SubRefuteFrom 579477504 (inpA 445) 4 := transportA [(31,35),(29,35),(25,32),(23,31),(17,25),(13,25),(11,19),(8,13),(7,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t598 : SubRefuteFrom 604127268 (inpA 445) 4 := transportA [(32,35),(31,35),(29,35),(26,32),(17,31),(14,26),(11,26),(8,14),(7,26),(5,8),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q599 : RootFree 41449840678 (inpA 445) 9 [] := prove_rootFreeS (target := 7080640516) (ngoal := 34369200162) (m60 := 0xffffffffffffff) (guard := 545392672) (binit := 613554272) (lanes := [(40812306470,9),(41439879206,8),(41449840640,8),(579477504,5),(604127268,5)]) (by decide +kernel) (bc t589 (bc t595 (bc t596 (bc t597 (bc t598 ball_nil))))) (by decide +kernel)
lemma s600 : SubRefuteFrom 41449840678 (inpA 445) 9 := subRefuteFrom_of_rootFree q599
lemma t601 : SubRefuteFrom 41449840678 (inpA 447) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q602 : RootFree 41449843110 (inpA 447) 10 [4032] := prove_rootFreeS (target := 7080642692) (ngoal := 34369200418) (m60 := 0xffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(41449840678,10)]) (by decide +kernel) (bc t601 ball_nil) (by decide +kernel)
lemma q603 : RootFree 41449843110 (inpA 447) 10 [] := rootFree_split 4032 (by decide +kernel) q580 q602
lemma s604 : SubRefuteFrom 41449843110 (inpA 447) 10 := subRefuteFrom_of_rootFree q603
lemma t605 : SubRefuteFrom 41449843110 (inpA 1983) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q606 : RootFree 67628691390 (inpA 1983) 12 [8726282760] := prove_rootFreeS (target := 15804829316) (ngoal := 51823862074) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(41449843110,11)]) (by decide +kernel) (bc t605 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q607 : RootFree 15036055566 (inpA 905) 4 [] := prove_rootFreeS (target := 15032909828) (ngoal := 3145738) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s608 : SubRefuteFrom 15036055566 (inpA 905) 4 := subRefuteFrom_of_rootFree q607
lemma t609 : SubRefuteFrom 15036055566 (inpA 907) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q610 : RootFree 15036056462 (inpA 907) 6 [] := prove_rootFreeS (target := 15032910468) (ngoal := 3145994) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(15036055566,5)]) (by decide +kernel) (bc t609 ball_nil) (by decide +kernel)
lemma s611 : SubRefuteFrom 15036056462 (inpA 907) 6 := subRefuteFrom_of_rootFree q610
lemma t612 : SubRefuteFrom 15036056462 (inpA 1931) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s611
lemma t613 : SubRefuteFrom 23622321536 (inpA 1931) 4 := transportA [(34,35),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t614 : SubRefuteFrom 30064772864 (inpA 1931) 4 := transportA [(34,35),(31,33),(10,11),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t615 : SubRefuteFrom 15036055566 (inpA 1931) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
lemma t616 : SubRefuteFrom 23628087318 (inpA 1931) 4 := transportA [(34,35),(32,33),(31,34),(20,31),(19,22),(17,19),(15,31),(13,22),(5,22),(4,5),(3,34),(2,3),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q617 : RootFree 32220120990 (inpA 1931) 8 [] := prove_rootFreeS (target := 15032911492) (ngoal := 17187209498) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 596523233) (lanes := [(15036056462,7),(23622321536,5),(30064772864,5),(15036055566,5),(23628087318,5)]) (by decide +kernel) (bc t612 (bc t613 (bc t614 (bc t615 (bc t616 ball_nil))))) (by decide +kernel)
lemma s618 : SubRefuteFrom 32220120990 (inpA 1931) 8 := subRefuteFrom_of_rootFree q617
lemma t619 : SubRefuteFrom 32220120990 (inpA 3995) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
lemma t620 : SubRefuteFrom 49404185518 (inpA 3995) 8 := transportA [(34,35),(22,23),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q621 : RootFree 67628437438 (inpA 3995) 10 [] := prove_rootFreeS (target := 15804665476) (ngoal := 51823771962) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(32220120990,9),(49404185518,9)]) (by decide +kernel) (bc t619 (bc t620 ball_nil)) (by decide +kernel)
lemma t622 : SubRefuteFrom 47256177452 (inpA 2475) 6 := transportA [(31,32),(19,20),(11,17),(9,15),(8,13),(5,23),(3,21),(2,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s532
lemma t623 : SubRefuteFrom 780 (inpA 395) 3 := transportA [(7,9),(2,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q624 : RootFree 3670926 (inpA 395) 5 [] := prove_rootFreeS (target := 524932) (ngoal := 3145994) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(780,4)]) (by decide +kernel) (bc t623 ball_nil) (by decide +kernel)
lemma s625 : SubRefuteFrom 3670926 (inpA 395) 5 := subRefuteFrom_of_rootFree q624
lemma t626 : SubRefuteFrom 3670926 (inpA 2475) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s625
lemma t627 : SubRefuteFrom 12884902668 (inpA 2475) 4 := transportA [(33,35),(32,33),(31,33),(11,32),(9,31),(7,32),(3,11),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q628 : RootFree 49404182574 (inpA 2473) 5 [] := prove_rootFreeS (target := 15032909828) (ngoal := 34371272746) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s629 : SubRefuteFrom 49404182574 (inpA 2473) 5 := subRefuteFrom_of_rootFree q628
lemma t630 : SubRefuteFrom 49404182574 (inpA 2475) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s629
lemma t631 : SubRefuteFrom 47256177408 (inpA 2475) 4 := transportA [(31,32),(17,23),(15,21),(13,20),(11,23),(9,21),(8,20),(5,23),(3,21),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q632 : RootFree 49404185518 (inpA 2475) 8 [] := prove_rootFreeS (target := 15032912516) (ngoal := 34371273002) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 596261025) (lanes := [(47256177452,7),(3670926,6),(12884902668,5),(49404182574,6),(47256177408,5)]) (by decide +kernel) (bc t622 (bc t626 (bc t627 (bc t630 (bc t631 ball_nil))))) (by decide +kernel)
lemma s633 : SubRefuteFrom 49404185518 (inpA 2475) 8 := subRefuteFrom_of_rootFree q632
lemma t634 : SubRefuteFrom 49404185518 (inpA 3515) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s633
lemma t635 : SubRefuteFrom 469763868 (inpA 1331) 5 := transportA [(28,35),(27,33),(26,31),(17,23),(15,21),(13,19),(10,23),(9,21),(8,19),(4,17),(3,15),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t636 : SubRefuteFrom 30064772892 (inpA 1331) 5 := transportA [(34,35),(31,32),(17,23),(15,21),(13,19),(10,23),(9,21),(8,19),(4,17),(3,15),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q637 : RootFree 30534534940 (inpA 1331) 6 [] := prove_rootFreeS (target := 13086230020) (ngoal := 17448304920) (m60 := 34359738367) (guard := 2080) (binit := 2080) (lanes := [(469763868,6),(30064772892,6)]) (by decide +kernel) (bc t635 (bc t636 ball_nil)) (by decide +kernel)
lemma s638 : SubRefuteFrom 30534534940 (inpA 1331) 6 := subRefuteFrom_of_rootFree q637
lemma t639 : SubRefuteFrom 30534534940 (inpA 3379) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q640 : RootFree 30534534912 (inpA 1330) 4 [] := prove_rootFreeS (target := 13086230016) (ngoal := 17448304896) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s641 : SubRefuteFrom 30534534912 (inpA 1330) 4 := subRefuteFrom_of_rootFree q640
lemma t642 : SubRefuteFrom 30534534912 (inpA 3378) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q643 : RootFree 65431146240 (inpA 3378) 6 [] := prove_rootFreeS (target := 13623102976) (ngoal := 51808043264) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(30534534912,5)]) (by decide +kernel) (bc t642 ball_nil) (by decide +kernel)
lemma s644 : SubRefuteFrom 65431146240 (inpA 3378) 6 := subRefuteFrom_of_rootFree q643
lemma t645 : SubRefuteFrom 65431146240 (inpA 3379) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s644
lemma t646 : SubRefuteFrom 30064772892 (inpA 3379) 5 := transportA [(34,35),(31,32),(17,23),(15,21),(13,19),(10,23),(9,21),(8,19),(4,17),(3,15),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t647 : SubRefuteFrom 47244643116 (inpA 3379) 5 := transportA [(31,32),(17,23),(15,21),(13,19),(11,23),(9,21),(8,19),(5,17),(3,15),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t648 : SubRefuteFrom 201327372 (inpA 3379) 4 := transportA [(32,35),(31,35),(27,35),(26,32),(11,26),(9,31),(7,26),(3,11),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t649 : SubRefuteFrom 30534534912 (inpA 3379) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q650 : RootFree 65431146300 (inpA 3379) 8 [] := prove_rootFreeS (target := 13623102980) (ngoal := 51808043320) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177220705) (lanes := [(30534534940,7),(65431146240,7),(30064772892,6),(47244643116,6),(201327372,5),(30534534912,5)]) (by decide +kernel) (bc t639 (bc t645 (bc t646 (bc t647 (bc t648 (bc t649 ball_nil)))))) (by decide +kernel)
lemma s651 : SubRefuteFrom 65431146300 (inpA 3379) 8 := subRefuteFrom_of_rootFree q650
lemma t652 : SubRefuteFrom 65431146300 (inpA 3515) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q653 : RootFree 67628437438 (inpA 3515) 10 [67645734912] := prove_rootFreeS (target := 15804665476) (ngoal := 51823771962) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(49404185518,9),(65431146300,9)]) (by decide +kernel) (bc t634 (bc t652 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q654 : RootFree 55834578176 (inpA 3362) 3 [] := prove_rootFreeS (target := 4294970368) (ngoal := 51539607808) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s655 : SubRefuteFrom 55834578176 (inpA 3362) 3 := subRefuteFrom_of_rootFree q654
lemma t656 : SubRefuteFrom 55834578176 (inpA 3378) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q657 : RootFree 56706993408 (inpA 3378) 5 [] := prove_rootFreeS (target := 4898950144) (ngoal := 51808043264) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(55834578176,4)]) (by decide +kernel) (bc t656 ball_nil) (by decide +kernel)
lemma s658 : SubRefuteFrom 56706993408 (inpA 3378) 5 := subRefuteFrom_of_rootFree q657
lemma t659 : SubRefuteFrom 56706993408 (inpA 3890) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t660 : SubRefuteFrom 21810382080 (inpA 1842) 3 := transportA [(34,35),(28,35),(26,32),(11,32),(10,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q661 : RootFree 30534534912 (inpA 1842) 4 [] := prove_rootFreeS (target := 13086230016) (ngoal := 17448304896) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(21810382080,4)]) (by decide +kernel) (bc t660 ball_nil) (by decide +kernel)
lemma s662 : SubRefuteFrom 30534534912 (inpA 1842) 4 := subRefuteFrom_of_rootFree q661
lemma t663 : SubRefuteFrom 30534534912 (inpA 3890) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q664 : RootFree 65431146240 (inpA 3890) 6 [] := prove_rootFreeS (target := 13623102976) (ngoal := 51808043264) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(56706993408,6),(30534534912,5)]) (by decide +kernel) (bc t659 (bc t663 ball_nil)) (by decide +kernel)
lemma s665 : SubRefuteFrom 65431146240 (inpA 3890) 6 := subRefuteFrom_of_rootFree q664
lemma t666 : SubRefuteFrom 65431146240 (inpA 3898) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q667 : RootFree 477103872 (inpA 1818) 4 [] := prove_rootFreeS (target := 201328128) (ngoal := 275775744) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s668 : SubRefuteFrom 477103872 (inpA 1818) 4 := subRefuteFrom_of_rootFree q667
lemma t669 : SubRefuteFrom 477103872 (inpA 3898) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t670 : SubRefuteFrom 886050048 (inpA 3898) 4 := transportA [(27,29),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t671 : SubRefuteFrom 47256177408 (inpA 3898) 4 := transportA [(28,35),(27,33),(26,32),(22,23),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q672 : RootFree 61083746304 (inpA 3640) 3 [] := prove_rootFreeS (target := 9261023232) (ngoal := 51822723072) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s673 : SubRefuteFrom 61083746304 (inpA 3640) 3 := subRefuteFrom_of_rootFree q672
lemma t674 : SubRefuteFrom 61083746304 (inpA 3898) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q675 : RootFree 65446874880 (inpA 3898) 7 [] := prove_rootFreeS (target := 13623102976) (ngoal := 51823771904) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 596256928) (lanes := [(65431146240,7),(477103872,5),(886050048,5),(47256177408,5),(61083746304,4)]) (by decide +kernel) (bc t666 (bc t669 (bc t670 (bc t671 (bc t674 ball_nil))))) (by decide +kernel)
lemma s676 : SubRefuteFrom 65446874880 (inpA 3898) 7 := subRefuteFrom_of_rootFree q675
lemma t677 : SubRefuteFrom 65446874880 (inpA 4026) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s676
lemma t678 : SubRefuteFrom 58888031616 (inpA 4026) 6 := transportA [(31,33),(25,27),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t679 : SubRefuteFrom 886050048 (inpA 3482) 4 := transportA [(27,29),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q680 : RootFree 920128896 (inpA 3482) 5 [] := prove_rootFreeS (target := 638061696) (ngoal := 282067200) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(886050048,5)]) (by decide +kernel) (bc t679 ball_nil) (by decide +kernel)
lemma s681 : SubRefuteFrom 920128896 (inpA 3482) 5 := subRefuteFrom_of_rootFree q680
lemma t682 : SubRefuteFrom 920128896 (inpA 4026) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
lemma t683 : SubRefuteFrom 32220120960 (inpA 4026) 5 := transportA [(33,34),(29,33),(28,34),(26,32),(25,31),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
lemma t684 : SubRefuteFrom 49404185472 (inpA 4026) 5 := transportA [(33,35),(29,33),(28,35),(26,32),(25,31),(22,23),(21,22),(10,11),(9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q685 : RootFree 67628437376 (inpA 4026) 8 [] := prove_rootFreeS (target := 15804665472) (ngoal := 51823771904) (m60 := 0xffffffffffffffffffffffff) (guard := 545392672) (binit := 579479648) (lanes := [(65446874880,8),(58888031616,7),(920128896,6),(32220120960,6),(49404185472,6)]) (by decide +kernel) (bc t677 (bc t678 (bc t682 (bc t683 (bc t684 ball_nil))))) (by decide +kernel)
lemma s686 : SubRefuteFrom 67628437376 (inpA 4026) 8 := subRefuteFrom_of_rootFree q685
lemma t687 : SubRefuteFrom 67628437376 (inpA 4027) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s686
lemma t688 : SubRefuteFrom 1573254 (inpA 2443) 3 := transportA [(32,34),(20,35),(19,34),(11,19),(10,32),(8,10),(7,32),(2,11),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q689 : RootFree 9963942 (inpA 2443) 5 [] := prove_rootFreeS (target := 526468) (ngoal := 9437474) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(1573254,4)]) (by decide +kernel) (bc t688 ball_nil) (by decide +kernel)
lemma s690 : SubRefuteFrom 9963942 (inpA 2443) 5 := subRefuteFrom_of_rootFree q689
lemma t691 : SubRefuteFrom 9963942 (inpA 2459) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q692 : RootFree 647498150 (inpA 2459) 6 [] := prove_rootFreeS (target := 638060676) (ngoal := 9437474) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(9963942,6)]) (by decide +kernel) (bc t691 ball_nil) (by decide +kernel)
lemma s693 : SubRefuteFrom 647498150 (inpA 2459) 6 := subRefuteFrom_of_rootFree q692
lemma t694 : SubRefuteFrom 647498150 (inpA 4027) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t695 : SubRefuteFrom 872418612 (inpA 3355) 5 := transportA [(5,35),(4,34),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t696 : SubRefuteFrom 886050048 (inpA 3355) 4 := transportA [(27,29),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t697 : SubRefuteFrom 886046772 (inpA 3355) 3 := transportA [(34,35),(33,34),(27,35),(26,35),(21,34),(20,34),(5,33),(4,27),(2,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q698 : RootFree 886050100 (inpA 3355) 6 [] := prove_rootFreeS (target := 603982852) (ngoal := 282067248) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(872418612,6),(886050048,5),(886046772,4)]) (by decide +kernel) (bc t695 (bc t696 (bc t697 ball_nil))) (by decide +kernel)
lemma s699 : SubRefuteFrom 886050100 (inpA 3355) 6 := subRefuteFrom_of_rootFree q698
lemma t700 : SubRefuteFrom 886050100 (inpA 4027) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t701 : SubRefuteFrom 47256177452 (inpA 4027) 6 := transportA [(33,35),(29,33),(28,35),(26,32),(22,23),(21,22),(10,11),(9,10),(4,5),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t702 : SubRefuteFrom 47982840620 (inpA 4027) 6 := transportA [(29,33),(11,32),(9,26),(5,34),(3,28),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t703 : SubRefuteFrom 56720624896 (inpA 4027) 6 := transportA [(5,35),(4,34),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t704 : SubRefuteFrom 5768598 (inpA 4027) 5 := transportA [(22,23),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t705 : SubRefuteFrom 369100182 (inpA 4027) 5 := transportA [(34,35),(32,35),(29,35),(25,35),(11,34),(7,34),(4,32),(2,29),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t706 : SubRefuteFrom 40802191782 (inpA 4027) 5 := transportA [(34,35),(31,34),(29,31),(28,35),(26,32),(11,29),(10,11),(7,29),(5,28),(2,26),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t707 : SubRefuteFrom 32220120960 (inpA 4027) 5 := transportA [(33,34),(29,33),(28,34),(26,32),(25,31),(21,23),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
lemma t708 : SubRefuteFrom 41449685030 (inpA 4027) 5 := transportA [(32,35),(29,32),(28,29),(25,26),(23,35),(22,23),(20,29),(19,29),(11,31),(10,19),(8,25),(7,25),(5,10),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
lemma t709 : SubRefuteFrom 49404185472 (inpA 4027) 5 := transportA [(33,35),(29,33),(28,35),(26,32),(25,31),(22,23),(21,22),(10,11),(9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
lemma t710 : SubRefuteFrom 374865942 (inpA 4027) 4 := transportA [(26,27),(25,27),(21,28),(20,21),(19,21),(10,19),(9,25),(4,10),(2,9),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
abbrev L711 : List (ℕ × ℕ) := [(67628437376,9),(647498150,7),(886050100,7),(47256177452,7),(47982840620,7),(56720624896,7),(5768598,6),(369100182,6),(40802191782,6),(32220120960,6),(41449685030,6),(49404185472,6),(374865942,5)]
abbrev I711 : List W := mkInpwA 67628437438 15804665476 L711 (inpA 4027)
abbrev f711 (k : ℕ) (s : St) : Bool := !noptF 67628437438 15804665476 51823771962 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev r711 : List St := (I711.sublists.filter (fun l => reqIn 67628437438 [8726282760, 67645734912] l && okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x259249249248e38e38e1 10 l)).map (fun l => ⟨0, Nat.sub 0x259249249248e38e38e1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c711 : checkNodeS 67628437438 15804665476 51823771962 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x259249249248e38e38e1 10 L711 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o711_0 : ((r711).take 15).all (f711 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o711_1 : ((r711).drop 15).all (f711 10) = true := by decide +kernel
lemma o711 : (r711).all (f711 10) = true := all_first (r711) (f711 10) 15 o711_0 o711_1
lemma q711 : RootFree 67628437438 (inpA 4027) 10 [8726282760, 67645734912] := prove_rootFreeS c711 (bc t687 (bc t694 (bc t700 (bc t701 (bc t702 (bc t703 (bc t704 (bc t705 (bc t706 (bc t707 (bc t708 (bc t709 (bc t710 ball_nil))))))))))))) o711
lemma q712 : RootFree 67628437438 (inpA 4027) 10 [67645734912] := rootFree_split 8726282760 (by decide +kernel) q653 q711
lemma q713 : RootFree 67628437438 (inpA 4027) 10 [] := rootFree_split 67645734912 (by decide +kernel) q621 q712
lemma s714 : SubRefuteFrom 67628437438 (inpA 4027) 10 := subRefuteFrom_of_rootFree q713
lemma t715 : SubRefuteFrom 67628437438 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s714
lemma t716 : SubRefuteFrom 40802344998 (inpA 2988) 5 := transportA [(21,35),(20,32),(19,31),(13,32),(9,17),(8,14),(7,32),(3,5),(2,17),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s625
lemma t717 : SubRefuteFrom 1597446 (inpA 2988) 4 := transportA [(19,20),(15,19),(14,20),(13,14),(3,13),(2,19),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t718 : SubRefuteFrom 3194892 (inpA 2988) 4 := transportA [(20,21),(13,20),(2,15),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t719 : SubRefuteFrom 9584676 (inpA 2988) 4 := transportA [(17,23),(15,17),(13,20),(5,23),(3,5),(2,17),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t720 : SubRefuteFrom 6444023814 (inpA 2988) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
lemma t721 : SubRefuteFrom 12884951052 (inpA 2988) 4 := transportA [(31,33),(19,20),(15,20),(14,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q722 : RootFree 49404370990 (inpA 2988) 8 [] := prove_rootFreeS (target := 15033073668) (ngoal := 34371297322) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177487074) (lanes := [(40802344998,6),(1597446,5),(3194892,5),(9584676,5),(6444023814,5),(12884951052,5)]) (by decide +kernel) (bc t716 (bc t717 (bc t718 (bc t719 (bc t720 (bc t721 ball_nil)))))) (by decide +kernel)
lemma s723 : SubRefuteFrom 49404370990 (inpA 2988) 8 := subRefuteFrom_of_rootFree q722
lemma t724 : SubRefuteFrom 49404370990 (inpA 4028) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s723
lemma t725 : SubRefuteFrom 604127268 (inpA 3892) 4 := transportA [(31,32),(29,32),(26,31),(19,20),(17,20),(14,19),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
lemma t726 : SubRefuteFrom 12884951052 (inpA 3892) 4 := transportA [(31,33),(19,20),(15,20),(14,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
lemma t727 : SubRefuteFrom 61069066296 (inpA 3892) 3 := transportA [(29,34),(22,35),(19,29),(18,33),(16,34),(13,28),(12,27),(10,33),(7,27),(5,10),(4,7),(3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q728 : RootFree 65431388220 (inpA 3892) 7 [] := prove_rootFreeS (target := 13623263236) (ngoal := 51808124984) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 145570) (lanes := [(604127268,5),(12884951052,5),(61069066296,4)]) (by decide +kernel) (bc t725 (bc t726 (bc t727 ball_nil))) (by decide +kernel)
lemma s729 : SubRefuteFrom 65431388220 (inpA 3892) 7 := subRefuteFrom_of_rootFree q728
lemma t730 : SubRefuteFrom 65431388220 (inpA 4028) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s729
lemma t731 : SubRefuteFrom 7987230 (inpA 4028) 6 := transportA [(18,22),(12,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma t732 : SubRefuteFrom 14377014 (inpA 4028) 6 := transportA [(21,23),(18,22),(15,17),(12,16),(3,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q733 : RootFree 67628687422 (inpA 4028) 10 [] := prove_rootFreeS (target := 15804825604) (ngoal := 51823861818) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 8521760) (binit := 9320609) (lanes := [(49404370990,9),(65431388220,8),(7987230,7),(14377014,7)]) (by decide +kernel) (bc t724 (bc t730 (bc t731 (bc t732 ball_nil)))) (by decide +kernel)
lemma t734 : SubRefuteFrom 58888249398 (inpA 3005) 7 := transportA [(34,35),(32,34),(31,34),(29,32),(28,35),(27,29),(26,29),(24,28),(17,31),(16,34),(15,17),(12,16),(9,32),(8,35),(7,31),(6,34),(5,14),(4,16),(3,14),(2,17),(1,13),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t735 : SubRefuteFrom 58902405120 (inpA 3005) 7 := transportA [(34,35),(31,34),(29,31),(28,35),(27,29),(26,29),(25,26),(24,28),(23,32),(22,34),(19,23),(17,23),(15,19),(14,23),(13,20),(12,22),(9,31),(8,35),(7,32),(6,34),(3,13),(2,17),(1,14),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t736 : SubRefuteFrom 63265546240 (inpA 3005) 7 := transportA [(33,34),(32,33),(31,33),(30,34),(27,28),(26,27),(25,27),(24,28),(17,23),(16,19),(15,21),(13,22),(11,17),(8,13),(7,15),(6,16),(5,23),(2,19),(1,21),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t737 : SubRefuteFrom 65431388220 (inpA 3005) 7 := transportA [(33,34),(31,33),(30,34),(27,28),(25,27),(24,28),(14,16),(11,17),(8,14),(7,15),(6,16),(3,4),(1,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s303
lemma t738 : SubRefuteFrom 511303680 (inpA 3005) 6 := transportA [(27,28),(25,27),(22,25),(20,25),(18,22),(16,28),(14,28),(12,16),(10,26),(9,27),(7,25),(6,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t739 : SubRefuteFrom 920125494 (inpA 3005) 6 := transportA [(26,29),(23,28),(22,23),(21,26),(20,26),(18,22),(16,29),(15,25),(13,28),(12,26),(10,29),(9,26),(7,25),(6,28),(5,10),(4,9),(2,7),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t740 : SubRefuteFrom 32212377630 (inpA 3005) 6 := transportA [(33,34),(32,33),(31,34),(22,32),(21,31),(19,33),(18,34),(16,34),(15,33),(14,31),(13,32),(12,31),(10,31),(9,32),(7,33),(6,34),(4,10),(3,9),(2,7),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t741 : SubRefuteFrom 32220119070 (inpA 3005) 6 := transportA [(33,34),(32,34),(31,34),(22,33),(21,33),(20,33),(18,22),(16,32),(15,31),(13,34),(12,33),(10,33),(9,32),(7,31),(6,34),(4,10),(3,9),(2,7),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t742 : SubRefuteFrom 32220241920 (inpA 3005) 6 := transportA [(33,34),(31,33),(22,31),(20,31),(18,22),(16,34),(14,34),(12,16),(10,32),(9,33),(7,31),(6,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t743 : SubRefuteFrom 63265308730 (inpA 3005) 6 := transportA [(34,35),(33,35),(29,33),(28,35),(27,31),(25,33),(24,34),(23,29),(22,25),(21,27),(19,28),(16,23),(15,19),(13,21),(12,22),(10,29),(9,25),(7,27),(6,28),(4,5),(1,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t744 : SubRefuteFrom 65446871100 (inpA 3005) 6 := transportA [(33,35),(32,35),(29,35),(28,35),(27,32),(26,29),(25,33),(24,34),(23,29),(22,26),(21,27),(20,28),(16,21),(15,22),(13,20),(12,23),(10,29),(9,26),(7,27),(6,28),(5,21),(4,23),(3,20),(2,22),(1,21),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s283
lemma t745 : SubRefuteFrom 54526156800 (inpA 3005) 4 := transportA [(31,34),(25,29),(21,35),(19,31),(18,34),(17,25),(16,28),(15,17),(12,16),(9,29),(7,25),(6,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
lemma t746 : SubRefuteFrom 56707203072 (inpA 3005) 4 := transportA [(32,34),(21,35),(19,32),(18,34),(17,29),(16,26),(15,17),(14,28),(13,14),(12,16),(9,29),(7,26),(6,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q747 : RootFree 67628687422 (inpA 3005) 10 [63] := prove_rootFreeS (target := 15804825604) (ngoal := 51823861818) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x259638e38e38e38a28a2) (lanes := [(58888249398,8),(58902405120,8),(63265546240,8),(65431388220,8),(511303680,7),(920125494,7),(32212377630,7),(32220119070,7),(32220241920,7),(63265308730,7),(65446871100,7),(54526156800,5),(56707203072,5)]) (by decide +kernel) (bc t734 (bc t735 (bc t736 (bc t737 (bc t738 (bc t739 (bc t740 (bc t741 (bc t742 (bc t743 (bc t744 (bc t745 (bc t746 ball_nil))))))))))))) (by decide +kernel)
lemma t748 : SubRefuteFrom 234938382 (inpA 909) 4 := transportA [(31,33),(27,33),(26,32),(25,31),(19,21),(15,21),(14,20),(13,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
lemma t749 : SubRefuteFrom 238551054 (inpA 909) 4 := transportA [(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
lemma t750 : SubRefuteFrom 238608384 (inpA 909) 4 := transportA [(32,33),(27,33),(26,32),(25,31),(20,21),(14,15),(3,14),(2,15),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q751 : RootFree 238608398 (inpA 909) 7 [] := prove_rootFreeS (target := 235438084) (ngoal := 3170314) (m60 := 68719476735) (guard := 133152) (binit := 141474) (lanes := [(234938382,5),(238551054,5),(238608384,5)]) (by decide +kernel) (bc t748 (bc t749 (bc t750 ball_nil))) (by decide +kernel)
lemma s752 : SubRefuteFrom 238608398 (inpA 909) 7 := subRefuteFrom_of_rootFree q751
lemma t753 : SubRefuteFrom 238608398 (inpA 2989) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s752
lemma t754 : SubRefuteFrom 647651366 (inpA 2989) 7 := transportA [(27,29),(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q755 : RootFree 50176122926 (inpA 2989) 9 [] := prove_rootFreeS (target := 15804825604) (ngoal := 34371297322) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(238608398,8),(647651366,8)]) (by decide +kernel) (bc t753 (bc t754 ball_nil)) (by decide +kernel)
lemma t756 : SubRefuteFrom 45108338730 (inpA 2989) 6 := transportA [(33,35),(29,33),(28,35),(26,31),(21,22),(19,20),(15,17),(11,15),(10,17),(8,13),(5,21),(4,23),(3,4),(2,19),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t757 : SubRefuteFrom 47256354860 (inpA 2989) 6 := transportA [(33,35),(29,33),(28,35),(26,32),(22,23),(21,22),(15,17),(11,15),(10,17),(8,14),(4,5),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t758 : SubRefuteFrom 40802344998 (inpA 2989) 5 := transportA [(23,35),(20,32),(19,31),(17,31),(14,35),(13,32),(11,31),(8,35),(7,32),(5,13),(2,17),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t759 : SubRefuteFrom 40812306432 (inpA 2989) 5 := transportA [(32,35),(20,23),(14,17),(11,32),(8,35),(7,31),(5,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t760 : SubRefuteFrom 45108338688 (inpA 2989) 5 := transportA [(33,34),(31,32),(29,33),(28,35),(26,31),(23,29),(21,28),(19,26),(15,17),(11,15),(10,17),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t761 : SubRefuteFrom 47244820524 (inpA 2989) 5 := transportA [(34,35),(33,34),(29,33),(28,35),(26,32),(17,29),(15,28),(14,26),(11,15),(10,17),(8,14),(5,11),(3,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t762 : SubRefuteFrom 40812150822 (inpA 2989) 4 := transportA [(28,35),(27,32),(26,31),(22,23),(21,35),(20,21),(19,21),(10,19),(9,31),(5,10),(2,9),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t763 : SubRefuteFrom 180268 (inpA 2989) 3 := transportA [(17,35),(15,34),(14,32),(11,17),(10,15),(8,14),(5,11),(3,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t764 : SubRefuteFrom 11182080 (inpA 2989) 3 := transportA [(23,35),(21,34),(19,32),(11,17),(10,15),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q765 : RootFree 49404370990 (inpA 2989) 8 [] := prove_rootFreeS (target := 15033073668) (ngoal := 34371297322) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820820) (binit := 0x249238a28a2861) (lanes := [(45108338730,7),(47256354860,7),(40802344998,6),(40812306432,6),(45108338688,6),(47244820524,6),(40812150822,5),(180268,4),(11182080,4)]) (by decide +kernel) (bc t756 (bc t757 (bc t758 (bc t759 (bc t760 (bc t761 (bc t762 (bc t763 (bc t764 ball_nil))))))))) (by decide +kernel)
lemma s766 : SubRefuteFrom 49404370990 (inpA 2989) 8 := subRefuteFrom_of_rootFree q765
lemma t767 : SubRefuteFrom 49404370990 (inpA 3005) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q768 : RootFree 50176122926 (inpA 3005) 9 [1056964608] := prove_rootFreeS (target := 15804825604) (ngoal := 34371297322) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(49404370990,9)]) (by decide +kernel) (bc t767 ball_nil) (by decide +kernel)
lemma q769 : RootFree 50176122926 (inpA 3005) 9 [] := rootFree_split 1056964608 (by decide +kernel) q755 q768
lemma s770 : SubRefuteFrom 50176122926 (inpA 3005) 9 := subRefuteFrom_of_rootFree q769
lemma t771 : SubRefuteFrom 50176122926 (inpA 4029) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q772 : RootFree 67628687422 (inpA 4029) 10 [17452565520, 63] := prove_rootFreeS (target := 15804825604) (ngoal := 51823861818) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(50176122926,10)]) (by decide +kernel) (bc t771 ball_nil) (by decide +kernel)
lemma q773 : RootFree 67628687422 (inpA 4029) 10 [63] := rootFree_split 17452565520 (by decide +kernel) q747 q772
lemma q774 : RootFree 67628687422 (inpA 4029) 10 [] := rootFree_split 63 (by decide +kernel) q733 q773
lemma s775 : SubRefuteFrom 67628687422 (inpA 4029) 10 := subRefuteFrom_of_rootFree q774
lemma t776 : SubRefuteFrom 67628687422 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s775
lemma t777 : SubRefuteFrom 65446874940 (inpA 3895) 9 := transportA [(29,33),(23,30),(22,24),(21,22),(20,22),(11,32),(9,26),(6,20),(5,34),(3,28),(2,10),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q778 : RootFree 65447120700 (inpA 3895) 10 [] := prove_rootFreeS (target := 13623266820) (ngoal := 51823853880) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(65446874940,10)]) (by decide +kernel) (bc t777 ball_nil) (by decide +kernel)
lemma t779 : SubRefuteFrom 47244643116 (inpA 2855) 5 := transportA [(34,35),(33,34),(32,33),(29,33),(28,35),(26,32),(11,29),(10,11),(9,29),(5,28),(3,26),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t780 : SubRefuteFrom 47244820524 (inpA 2855) 5 := transportA [(34,35),(33,34),(29,33),(28,35),(26,32),(17,29),(15,28),(14,26),(11,15),(10,17),(8,14),(5,11),(3,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t781 : SubRefuteFrom 47244823296 (inpA 2855) 4 := transportA [(34,35),(32,35),(28,35),(27,33),(26,32),(17,28),(15,27),(14,26),(11,32),(10,32),(9,33),(8,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t782 : SubRefuteFrom 49932 (inpA 2855) 3 := transportA [(34,35),(15,35),(14,34),(11,15),(10,32),(9,32),(8,11),(3,11),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t783 : SubRefuteFrom 149796 (inpA 2855) 3 := transportA [(34,35),(32,35),(17,35),(14,34),(11,17),(10,11),(8,32),(5,32),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q784 : RootFree 47244823340 (inpA 2855) 6 [] := prove_rootFreeS (target := 12885068292) (ngoal := 34359755048) (m60 := 34359738367) (guard := 545392672) (binit := 579475488) (lanes := [(47244643116,6),(47244820524,6),(47244823296,5),(49932,4),(149796,4)]) (by decide +kernel) (bc t779 (bc t780 (bc t781 (bc t782 (bc t783 ball_nil))))) (by decide +kernel)
lemma s785 : SubRefuteFrom 47244823340 (inpA 2855) 6 := subRefuteFrom_of_rootFree q784
lemma t786 : SubRefuteFrom 47244823340 (inpA 3879) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t787 : SubRefuteFrom 64424759040 (inpA 3879) 6 := transportA [(34,35),(33,35),(29,34),(26,33),(25,35),(23,32),(20,34),(19,32),(17,20),(16,19),(15,17),(11,17),(10,32),(9,35),(8,35),(7,11),(5,14),(2,32),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t788 : SubRefuteFrom 116508 (inpA 3879) 5 := transportA [(19,20),(16,23),(15,20),(14,19),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t789 : SubRefuteFrom 216372 (inpA 3879) 5 := transportA [(20,23),(19,23),(17,23),(16,20),(14,19),(10,11),(7,11),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t790 : SubRefuteFrom 30064772892 (inpA 3879) 5 := transportA [(33,35),(32,33),(29,33),(28,34),(26,32),(11,29),(9,29),(4,28),(3,26),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t791 : SubRefuteFrom 47244643116 (inpA 3879) 5 := transportA [(34,35),(33,34),(32,33),(29,33),(28,35),(26,32),(11,29),(10,11),(9,29),(5,28),(3,26),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t792 : SubRefuteFrom 47244820524 (inpA 3879) 5 := transportA [(34,35),(33,34),(29,33),(28,35),(26,32),(17,29),(15,28),(14,26),(11,15),(10,17),(8,14),(5,11),(3,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t793 : SubRefuteFrom 55834791168 (inpA 3879) 5 := transportA [(34,35),(32,35),(23,34),(20,32),(19,35),(17,35),(16,34),(14,32),(11,35),(10,35),(7,11),(5,34),(2,32),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t794 : SubRefuteFrom 47244823296 (inpA 3879) 4 := transportA [(34,35),(32,35),(28,35),(27,33),(26,32),(17,28),(15,27),(14,26),(11,32),(10,32),(9,33),(8,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t795 : SubRefuteFrom 149796 (inpA 3879) 3 := transportA [(34,35),(32,35),(17,35),(14,34),(11,17),(10,11),(8,32),(5,32),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t796 : SubRefuteFrom 180268 (inpA 3879) 3 := transportA [(17,35),(15,34),(14,32),(11,17),(10,15),(8,14),(5,11),(3,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t797 : SubRefuteFrom 38654708004 (inpA 3879) 3 := transportA [(11,32),(5,34),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t798 : SubRefuteFrom 38654853156 (inpA 3879) 3 := transportA [(32,34),(17,34),(14,32),(11,32),(10,14),(8,14),(5,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t799 : SubRefuteFrom 55834578176 (inpA 3879) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t800 : SubRefuteFrom 60129771576 (inpA 3879) 3 := transportA [(17,29),(16,28),(15,27),(5,23),(4,22),(3,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q801 : RootFree 64424759100 (inpA 3879) 8 [] := prove_rootFreeS (target := 12885069316) (ngoal := 51539689784) (m60 := 0xffffffffffffffff) (guard := 0x20820820820820820820820) (binit := 0x249249249238a28a28a2861) (lanes := [(47244823340,7),(64424759040,7),(116508,6),(216372,6),(30064772892,6),(47244643116,6),(47244820524,6),(55834791168,6),(47244823296,5),(149796,4),(180268,4),(38654708004,4),(38654853156,4),(55834578176,4),(60129771576,4)]) (by decide +kernel) (bc t786 (bc t787 (bc t788 (bc t789 (bc t790 (bc t791 (bc t792 (bc t793 (bc t794 (bc t795 (bc t796 (bc t797 (bc t798 (bc t799 (bc t800 ball_nil))))))))))))))) (by decide +kernel)
lemma s802 : SubRefuteFrom 64424759100 (inpA 3879) 8 := subRefuteFrom_of_rootFree q801
lemma t803 : SubRefuteFrom 64424759100 (inpA 3895) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s802
lemma t804 : SubRefuteFrom 47982840620 (inpA 3895) 6 := transportA [(29,33),(11,32),(9,26),(5,34),(3,28),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t805 : SubRefuteFrom 47983018028 (inpA 3895) 6 := transportA [(32,34),(29,33),(26,28),(17,34),(15,28),(14,32),(11,32),(10,14),(9,26),(8,14),(5,10),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t806 : SubRefuteFrom 65431146240 (inpA 3895) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t807 : SubRefuteFrom 469763868 (inpA 3895) 5 := transportA [(32,34),(29,35),(27,35),(11,34),(9,34),(4,32),(3,29),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t808 : SubRefuteFrom 872418612 (inpA 3895) 5 := transportA [(5,35),(4,34),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t809 : SubRefuteFrom 469876764 (inpA 3895) 4 := transportA [(26,28),(21,28),(20,22),(16,22),(15,21),(14,20),(10,14),(9,26),(8,14),(4,10),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t810 : SubRefuteFrom 738377772 (inpA 3895) 4 := transportA [(33,34),(32,33),(29,34),(28,32),(26,32),(17,33),(15,32),(14,28),(10,14),(9,26),(8,14),(5,10),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t811 : SubRefuteFrom 30534534912 (inpA 3895) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t812 : SubRefuteFrom 56707203072 (inpA 3895) 4 := transportA [(32,35),(29,32),(28,35),(27,29),(26,32),(22,34),(21,28),(20,26),(17,32),(16,26),(10,32),(9,26),(8,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q813 : RootFree 65431392060 (inpA 3895) 9 [] := prove_rootFreeS (target := 13623266820) (ngoal := 51808125240) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9249248e38a28a0) (lanes := [(64424759100,9),(47982840620,7),(47983018028,7),(65431146240,7),(469763868,6),(872418612,6),(469876764,5),(738377772,5),(30534534912,5),(56707203072,5)]) (by decide +kernel) (bc t803 (bc t804 (bc t805 (bc t806 (bc t807 (bc t808 (bc t809 (bc t810 (bc t811 (bc t812 ball_nil)))))))))) (by decide +kernel)
lemma s814 : SubRefuteFrom 65431392060 (inpA 3895) 9 := subRefuteFrom_of_rootFree q813
lemma t815 : SubRefuteFrom 65431392060 (inpA 3903) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q816 : RootFree 65447120700 (inpA 3903) 10 [16515072] := prove_rootFreeS (target := 13623266820) (ngoal := 51823853880) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(65431392060,10)]) (by decide +kernel) (bc t815 ball_nil) (by decide +kernel)
lemma q817 : RootFree 65447120700 (inpA 3903) 10 [] := rootFree_split 16515072 (by decide +kernel) q778 q816
lemma s818 : SubRefuteFrom 65447120700 (inpA 3903) 10 := subRefuteFrom_of_rootFree q817
lemma t819 : SubRefuteFrom 65447120700 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s818
lemma t820 : SubRefuteFrom 390 (inpA 1295) 3 := transportA [(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t821 : SubRefuteFrom 1572870 (inpA 1295) 3 := transportA [(8,20),(7,19),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q822 : RootFree 5858710 (inpA 1295) 6 [] := prove_rootFreeS (target := 525444) (ngoal := 5333266) (m60 := 4294967295) (guard := 2080) (binit := 2210) (lanes := [(390,4),(1572870,4)]) (by decide +kernel) (bc t820 (bc t821 ball_nil)) (by decide +kernel)
lemma s823 : SubRefuteFrom 5858710 (inpA 1295) 6 := subRefuteFrom_of_rootFree q822
lemma t824 : SubRefuteFrom 5858710 (inpA 1807) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s823
lemma t825 : SubRefuteFrom 58254 (inpA 1807) 5 := transportA [(19,21),(15,21),(14,20),(13,19),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s625
lemma t826 : SubRefuteFrom 390 (inpA 1291) 3 := transportA [(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t827 : SubRefuteFrom 1572870 (inpA 1291) 3 := transportA [(8,20),(7,19),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q828 : RootFree 5768598 (inpA 1291) 5 [] := prove_rootFreeS (target := 525444) (ngoal := 5243154) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(390,4),(1572870,4)]) (by decide +kernel) (bc t826 (bc t827 ball_nil)) (by decide +kernel)
lemma s829 : SubRefuteFrom 5768598 (inpA 1291) 5 := subRefuteFrom_of_rootFree q828
lemma t830 : SubRefuteFrom 5768598 (inpA 1807) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s829
lemma t831 : SubRefuteFrom 2663040 (inpA 1807) 4 := transportA [(31,35),(21,35),(19,32),(15,31),(13,15),(11,15),(9,21),(8,21),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t832 : SubRefuteFrom 3670030 (inpA 1807) 4 := transportA [(19,21),(15,19),(14,20),(13,21),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t833 : SubRefuteFrom 6922240 (inpA 1807) 4 := transportA [(21,22),(15,19),(14,21),(13,22),(3,13),(2,15),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q834 : RootFree 7989150 (inpA 1807) 8 [] := prove_rootFreeS (target := 558724) (ngoal := 7430426) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 38177482913) (lanes := [(5858710,7),(58254,6),(5768598,6),(2663040,5),(3670030,5),(6922240,5)]) (by decide +kernel) (bc t824 (bc t825 (bc t830 (bc t831 (bc t832 (bc t833 ball_nil)))))) (by decide +kernel)
lemma s835 : SubRefuteFrom 7989150 (inpA 1807) 8 := subRefuteFrom_of_rootFree q834
lemma t836 : SubRefuteFrom 7989150 (inpA 1823) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s835
lemma t837 : SubRefuteFrom 102236166 (inpA 793) 4 := transportA [(31,32),(26,35),(25,32),(20,31),(19,20),(11,20),(8,20),(7,26),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q838 : RootFree 238551054 (inpA 793) 5 [] := prove_rootFreeS (target := 235405316) (ngoal := 3145738) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(102236166,5)]) (by decide +kernel) (bc t837 ball_nil) (by decide +kernel)
lemma s839 : SubRefuteFrom 238551054 (inpA 793) 5 := subRefuteFrom_of_rootFree q838
lemma t840 : SubRefuteFrom 238551054 (inpA 1823) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s839
lemma t841 : SubRefuteFrom 238608384 (inpA 1823) 5 := transportA [(26,27),(20,21),(14,15),(3,14),(2,15),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s839
lemma t842 : SubRefuteFrom 369100182 (inpA 1823) 5 := transportA [(31,33),(28,35),(26,33),(25,31),(17,23),(15,19),(13,21),(10,23),(8,21),(7,19),(4,17),(2,15),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t843 : SubRefuteFrom 102236166 (inpA 1305) 4 := transportA [(31,32),(26,35),(25,32),(20,31),(19,20),(11,20),(8,20),(7,26),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q844 : RootFree 374865942 (inpA 1305) 5 [] := prove_rootFreeS (target := 101187588) (ngoal := 273678354) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(102236166,5)]) (by decide +kernel) (bc t843 ball_nil) (by decide +kernel)
lemma s845 : SubRefuteFrom 374865942 (inpA 1305) 5 := subRefuteFrom_of_rootFree q844
lemma t846 : SubRefuteFrom 374865942 (inpA 1823) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
lemma t847 : SubRefuteFrom 443129856 (inpA 1823) 5 := transportA [(26,27),(20,21),(4,16),(2,15),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q848 : RootFree 511305630 (inpA 1823) 9 [] := prove_rootFreeS (target := 235439748) (ngoal := 275865882) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177487072) (lanes := [(7989150,9),(238551054,6),(238608384,6),(369100182,6),(374865942,6),(443129856,6)]) (by decide +kernel) (bc t836 (bc t840 (bc t841 (bc t842 (bc t846 (bc t847 ball_nil)))))) (by decide +kernel)
lemma t849 : SubRefuteFrom 7989150 (inpA 1439) 8 := transportA [(16,22),(15,19),(14,20),(13,21),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s835
lemma t850 : SubRefuteFrom 234938382 (inpA 1439) 5 := transportA [(25,27),(19,21),(15,21),(14,20),(13,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s839
lemma t851 : SubRefuteFrom 238608384 (inpA 1439) 5 := transportA [(26,27),(25,27),(20,21),(19,20),(15,20),(14,19),(13,21),(3,20),(2,19),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s839
lemma t852 : SubRefuteFrom 443129856 (inpA 1439) 5 := transportA [(26,27),(25,27),(20,21),(16,22),(15,19),(13,21),(4,22),(2,19),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
lemma t853 : SubRefuteFrom 469763868 (inpA 1439) 5 := transportA [(28,35),(27,33),(26,31),(17,23),(15,21),(13,19),(10,23),(9,21),(8,19),(4,17),(3,15),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t854 : SubRefuteFrom 469876764 (inpA 1439) 5 := transportA [(25,27),(19,20),(16,22),(15,20),(14,19),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q855 : RootFree 511305630 (inpA 1439) 9 [2181570690] := prove_rootFreeS (target := 235439748) (ngoal := 275865882) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177487072) (lanes := [(7989150,9),(234938382,6),(238608384,6),(443129856,6),(469763868,6),(469876764,6)]) (by decide +kernel) (bc t849 (bc t850 (bc t851 (bc t852 (bc t853 (bc t854 ball_nil)))))) (by decide +kernel)
lemma t856 : SubRefuteFrom 374865942 (inpA 1949) 4 := transportA [(26,27),(25,27),(21,28),(20,21),(19,21),(10,19),(9,25),(4,10),(2,9),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t857 : SubRefuteFrom 443129856 (inpA 1949) 4 := transportA [(25,26),(21,28),(19,20),(16,19),(15,25),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t858 : SubRefuteFrom 469876764 (inpA 1949) 4 := transportA [(26,28),(21,28),(20,22),(16,22),(15,21),(14,20),(10,14),(9,26),(8,14),(4,10),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q859 : RootFree 511303710 (inpA 1949) 7 [] := prove_rootFreeS (target := 235438084) (ngoal := 275865626) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 141474) (lanes := [(374865942,5),(443129856,5),(469876764,5)]) (by decide +kernel) (bc t856 (bc t857 (bc t858 ball_nil))) (by decide +kernel)
lemma s860 : SubRefuteFrom 511303710 (inpA 1949) 7 := subRefuteFrom_of_rootFree q859
lemma t861 : SubRefuteFrom 511303710 (inpA 1951) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s860
lemma t862 : SubRefuteFrom 234939278 (inpA 1951) 6 := transportA [(27,29),(25,27),(19,23),(15,23),(14,20),(13,19),(9,11),(7,9),(3,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t863 : SubRefuteFrom 238551950 (inpA 1951) 6 := transportA [(27,29),(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t864 : SubRefuteFrom 369190294 (inpA 1951) 6 := transportA [(25,29),(22,23),(20,22),(16,23),(14,22),(13,20),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t865 : SubRefuteFrom 477103900 (inpA 1951) 6 := transportA [(27,29),(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t866 : SubRefuteFrom 116508 (inpA 1951) 5 := transportA [(19,20),(16,23),(15,20),(14,19),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t867 : SubRefuteFrom 3670926 (inpA 1951) 5 := transportA [(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t868 : SubRefuteFrom 5768598 (inpA 1951) 5 := transportA [(22,23),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t869 : SubRefuteFrom 443129856 (inpA 1951) 4 := transportA [(25,26),(21,28),(19,20),(16,19),(15,25),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t870 : SubRefuteFrom 436314138 (inpA 1951) 3 := transportA [(29,35),(25,35),(22,23),(21,22),(16,34),(15,33),(13,29),(4,23),(3,22),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t871 : SubRefuteFrom 443023386 (inpA 1951) 3 := transportA [(33,34),(29,35),(27,35),(25,35),(23,29),(22,33),(21,23),(19,34),(4,33),(3,29),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q872 : RootFree 511305630 (inpA 1951) 9 [8726282760, 2181570690] := prove_rootFreeS (target := 235439748) (ngoal := 275865882) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x259648e38e28a28a1) (lanes := [(511303710,8),(234939278,7),(238551950,7),(369190294,7),(477103900,7),(116508,6),(3670926,6),(5768598,6),(443129856,5),(436314138,4),(443023386,4)]) (by decide +kernel) (bc t861 (bc t862 (bc t863 (bc t864 (bc t865 (bc t866 (bc t867 (bc t868 (bc t869 (bc t870 (bc t871 ball_nil))))))))))) (by decide +kernel)
lemma q873 : RootFree 511305630 (inpA 1951) 9 [2181570690] := rootFree_split 8726282760 (by decide +kernel) q855 q872
lemma q874 : RootFree 511305630 (inpA 1951) 9 [] := rootFree_split 2181570690 (by decide +kernel) q848 q873
lemma s875 : SubRefuteFrom 511305630 (inpA 1951) 9 := subRefuteFrom_of_rootFree q874
lemma t876 : SubRefuteFrom 511305630 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s875
lemma t877 : SubRefuteFrom 920350134 (inpA 4031) 9 := transportA [(27,29),(21,23),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s875
lemma t878 : SubRefuteFrom 32220243870 (inpA 4031) 9 := transportA [(28,34),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s875
lemma t879 : SubRefuteFrom 40802347392 (inpA 3374) 5 := transportA [(33,35),(32,33),(31,35),(21,35),(19,32),(17,32),(15,31),(14,23),(13,35),(11,21),(8,19),(7,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t880 : SubRefuteFrom 9054336 (inpA 3374) 4 := transportA [(23,35),(19,32),(17,31),(13,23),(11,17),(8,23),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma t881 : SubRefuteFrom 13312000 (inpA 3374) 4 := transportA [(22,23),(19,22),(15,19),(14,23),(13,22),(3,13),(2,17),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t882 : SubRefuteFrom 53687296000 (inpA 3374) 4 := transportA [(34,35),(31,34),(15,31),(14,35),(13,34),(3,13),(2,17),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
lemma t883 : SubRefuteFrom 23622411648 (inpA 3374) 4 := transportA [(34,35),(32,33),(31,32),(16,17),(14,15),(10,16),(8,13),(7,14),(5,16),(3,13),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s529
lemma t884 : SubRefuteFrom 23628088704 (inpA 3374) 4 := transportA [(33,34),(31,32),(21,22),(20,34),(19,20),(10,20),(8,32),(7,8),(3,20),(2,32),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q885 : RootFree 57996438912 (inpA 3374) 8 [] := prove_rootFreeS (target := 6443109504) (ngoal := 51553329408) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177487074) (lanes := [(40802347392,6),(9054336,5),(13312000,5),(53687296000,5),(23622411648,5),(23628088704,5)]) (by decide +kernel) (bc t879 (bc t880 (bc t881 (bc t882 (bc t883 (bc t884 ball_nil)))))) (by decide +kernel)
lemma s886 : SubRefuteFrom 57996438912 (inpA 3374) 8 := subRefuteFrom_of_rootFree q885
lemma t887 : SubRefuteFrom 57996438912 (inpA 3390) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s886
lemma t888 : SubRefuteFrom 374867328 (inpA 3354) 4 := transportA [(31,32),(28,33),(26,32),(25,31),(21,22),(20,28),(19,20),(10,20),(8,26),(7,8),(3,20),(2,26),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q889 : RootFree 920128896 (inpA 3354) 6 [] := prove_rootFreeS (target := 638061696) (ngoal := 282067200) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(374867328,5)]) (by decide +kernel) (bc t888 ball_nil) (by decide +kernel)
lemma s890 : SubRefuteFrom 920128896 (inpA 3354) 6 := subRefuteFrom_of_rootFree q889
lemma t891 : SubRefuteFrom 920128896 (inpA 3390) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s890
lemma t892 : SubRefuteFrom 647651328 (inpA 3390) 5 := transportA [(27,29),(26,29),(21,23),(20,23),(14,17),(3,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s839
lemma t893 : SubRefuteFrom 852172800 (inpA 3390) 5 := transportA [(26,29),(20,23),(16,17),(4,16),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
lemma t894 : SubRefuteFrom 54526156800 (inpA 3390) 5 := transportA [(31,35),(29,31),(26,29),(22,34),(20,35),(19,31),(16,17),(4,16),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q895 : RootFree 58902408576 (inpA 3390) 9 [] := prove_rootFreeS (target := 7080643712) (ngoal := 51821764864) (m60 := 0xfffffffffffffffffffffffff) (guard := 545392672) (binit := 596523168) (lanes := [(57996438912,9),(920128896,7),(647651328,6),(852172800,6),(54526156800,6)]) (by decide +kernel) (bc t887 (bc t891 (bc t892 (bc t893 (bc t894 ball_nil))))) (by decide +kernel)
lemma t896 : SubRefuteFrom 56706993408 (inpA 3130) 6 := transportA [(31,34),(28,34),(26,28),(17,29),(14,34),(13,28),(10,29),(8,35),(7,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q897 : RootFree 56720624896 (inpA 3130) 7 [] := prove_rootFreeS (target := 4898950144) (ngoal := 51821674752) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(56706993408,7)]) (by decide +kernel) (bc t896 ball_nil) (by decide +kernel)
lemma s898 : SubRefuteFrom 56720624896 (inpA 3130) 7 := subRefuteFrom_of_rootFree q897
lemma t899 : SubRefuteFrom 56720624896 (inpA 3262) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s898
lemma t900 : SubRefuteFrom 55834791168 (inpA 3262) 6 := transportA [(34,35),(16,35),(15,34),(14,34),(13,16),(11,32),(10,14),(9,11),(8,35),(7,17),(3,8),(2,32),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q901 : RootFree 58902408576 (inpA 3262) 9 [2181570690] := prove_rootFreeS (target := 7080643712) (ngoal := 51821764864) (m60 := 0xfffffffffffffffffffffffff) (guard := 2080) (binit := 2209) (lanes := [(56720624896,8),(55834791168,7)]) (by decide +kernel) (bc t899 (bc t900 ball_nil)) (by decide +kernel)
lemma t902 : SubRefuteFrom 41449840640 (inpA 3516) 6 := transportA [(32,35),(26,29),(20,23),(14,17),(11,32),(8,35),(7,31),(5,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q903 : RootFree 57996435456 (inpA 3500) 5 [] := prove_rootFreeS (target := 6443106304) (ngoal := 51553329152) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s904 : SubRefuteFrom 57996435456 (inpA 3500) 5 := subRefuteFrom_of_rootFree q903
lemma t905 : SubRefuteFrom 57996435456 (inpA 3516) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s904
lemma t906 : SubRefuteFrom 852172800 (inpA 3516) 4 := transportA [(27,29),(25,26),(23,28),(21,28),(20,25),(19,20),(17,19),(16,25),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t907 : SubRefuteFrom 56707203072 (inpA 3516) 4 := transportA [(32,35),(29,32),(28,35),(27,29),(26,32),(22,34),(21,28),(20,26),(17,32),(16,26),(10,32),(9,26),(8,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t908 : SubRefuteFrom 374956032 (inpA 3516) 3 := transportA [(33,35),(29,35),(27,34),(26,35),(25,34),(22,27),(20,33),(19,29),(16,27),(14,23),(13,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t909 : SubRefuteFrom 56720621568 (inpA 3516) 3 := transportA [(32,33),(26,27),(20,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q910 : RootFree 58902405120 (inpA 3516) 7 [] := prove_rootFreeS (target := 7080640512) (ngoal := 51821764608) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38177220704) (lanes := [(41449840640,7),(57996435456,6),(852172800,5),(56707203072,5),(374956032,4),(56720621568,4)]) (by decide +kernel) (bc t902 (bc t905 (bc t906 (bc t907 (bc t908 (bc t909 ball_nil)))))) (by decide +kernel)
lemma s911 : SubRefuteFrom 58902405120 (inpA 3516) 7 := subRefuteFrom_of_rootFree q910
lemma t912 : SubRefuteFrom 58902405120 (inpA 3518) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s911
lemma t913 : SubRefuteFrom 41439881600 (inpA 3518) 6 := transportA [(33,34),(31,34),(27,33),(26,31),(25,33),(17,28),(14,27),(13,17),(10,17),(9,29),(8,35),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t914 : SubRefuteFrom 56720624896 (inpA 3518) 6 := transportA [(5,35),(4,34),(2,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t915 : SubRefuteFrom 40812306432 (inpA 3518) 5 := transportA [(32,35),(20,23),(14,17),(11,32),(8,35),(7,31),(5,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t916 : SubRefuteFrom 55834791168 (inpA 3518) 5 := transportA [(34,35),(32,35),(23,34),(20,32),(19,35),(17,35),(16,34),(14,32),(11,35),(10,35),(7,11),(5,34),(2,32),(1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t917 : SubRefuteFrom 56706993408 (inpA 3518) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t918 : SubRefuteFrom 852172800 (inpA 3518) 4 := transportA [(27,29),(25,26),(23,28),(21,28),(20,25),(19,20),(17,19),(16,25),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t919 : SubRefuteFrom 23991420288 (inpA 3518) 4 := transportA [(31,33),(25,27),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t920 : SubRefuteFrom 54526156800 (inpA 3518) 4 := transportA [(31,34),(29,35),(28,35),(27,29),(26,31),(22,34),(21,28),(20,25),(17,31),(16,25),(10,31),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s668
lemma t921 : SubRefuteFrom 36516274176 (inpA 2222) 3 := transportA [(32,34),(31,34),(23,32),(19,31),(17,19),(11,31),(10,19),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q922 : RootFree 36516276352 (inpA 2222) 4 [] := prove_rootFreeS (target := 2148141184) (ngoal := 34368135168) (m60 := 32767) (guard := 32) (binit := 32) (lanes := [(36516274176,4)]) (by decide +kernel) (bc t921 ball_nil) (by decide +kernel)
lemma s923 : SubRefuteFrom 36516276352 (inpA 2222) 4 := subRefuteFrom_of_rootFree q922
lemma t924 : SubRefuteFrom 36516276352 (inpA 3518) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s923
lemma t925 : SubRefuteFrom 56720621568 (inpA 3518) 3 := transportA [(32,33),(26,27),(20,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
abbrev L926 : List (ℕ × ℕ) := [(58902405120,8),(41439881600,7),(56720624896,7),(40812306432,6),(55834791168,6),(56706993408,6),(852172800,5),(23991420288,5),(54526156800,5),(36516276352,5),(56720621568,4)]
abbrev I926 : List W := mkInpwA 58902408576 7080643712 L926 (inpA 3518)
abbrev f926 (k : ℕ) (s : St) : Bool := !noptF 58902408576 7080643712 51821764864 0xfffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev r926 : List St := (I926.sublists.filter (fun l => reqIn 58902408576 [4363141380, 2181570690] l && okRoot 0xfffffffffffffffffffffffff 0x20820820820820820 0x259249248e38e28a1 9 l)).map (fun l => ⟨0, Nat.sub 0x259249248e38e28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c926 : checkNodeS 58902408576 7080643712 51821764864 0xfffffffffffffffffffffffff 0x20820820820820820 0x259249248e38e28a1 9 L926 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o926_0 : ((r926).take 8).all (f926 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o926_1 : (((r926).drop 8).take 6).all (f926 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o926_2 : ((r926).drop 14).all (f926 9) = true := by decide +kernel
lemma o926 : (r926).all (f926 9) = true := all_first (r926) (f926 9) 8 o926_0 (all_next (r926) (f926 9) 8 6 o926_1 o926_2)
lemma q926 : RootFree 58902408576 (inpA 3518) 9 [4363141380, 2181570690] := prove_rootFreeS c926 (bc t912 (bc t913 (bc t914 (bc t915 (bc t916 (bc t917 (bc t918 (bc t919 (bc t920 (bc t924 (bc t925 ball_nil))))))))))) o926
lemma q927 : RootFree 58902408576 (inpA 3518) 9 [2181570690] := rootFree_split 4363141380 (by decide +kernel) q901 q926
lemma q928 : RootFree 58902408576 (inpA 3518) 9 [] := rootFree_split 2181570690 (by decide +kernel) q895 q927
lemma s929 : SubRefuteFrom 58902408576 (inpA 3518) 9 := subRefuteFrom_of_rootFree q928
lemma t930 : SubRefuteFrom 58902408576 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s929
lemma t931 : SubRefuteFrom 65431392060 (inpA 4031) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s814
lemma t932 : SubRefuteFrom 49404370990 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s766
lemma t933 : SubRefuteFrom 64424759100 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s802
lemma t934 : SubRefuteFrom 158118 (inpA 2471) 5 := transportA [(19,23),(17,23),(14,20),(13,19),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t935 : SubRefuteFrom 40802191782 (inpA 2471) 5 := transportA [(34,35),(31,34),(29,31),(28,35),(26,32),(11,29),(10,11),(7,29),(5,28),(2,26),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t936 : SubRefuteFrom 40802344998 (inpA 2471) 5 := transportA [(23,35),(20,32),(19,31),(17,31),(14,35),(13,32),(11,31),(8,35),(7,32),(5,13),(2,17),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t937 : SubRefuteFrom 40802347392 (inpA 2471) 5 := transportA [(34,35),(31,34),(29,32),(28,35),(26,31),(17,29),(14,28),(13,26),(11,31),(10,32),(8,35),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t938 : SubRefuteFrom 149796 (inpA 2471) 3 := transportA [(34,35),(32,35),(17,35),(14,34),(11,17),(10,11),(8,32),(5,32),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t939 : SubRefuteFrom 38654708004 (inpA 2471) 3 := transportA [(11,32),(5,34),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t940 : SubRefuteFrom 38654853156 (inpA 2471) 3 := transportA [(32,34),(17,34),(14,32),(11,32),(10,14),(8,14),(5,10),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
lemma t941 : SubRefuteFrom 38654855424 (inpA 2471) 3 := transportA [(34,35),(17,34),(14,17),(11,17),(10,11),(8,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q942 : RootFree 40802347430 (inpA 2471) 7 [] := prove_rootFreeS (target := 6442584196) (ngoal := 34359763234) (m60 := 68719476735) (guard := 0x820820820820) (binit := 0x8e38e3861861) (lanes := [(158118,6),(40802191782,6),(40802344998,6),(40802347392,6),(149796,4),(38654708004,4),(38654853156,4),(38654855424,4)]) (by decide +kernel) (bc t934 (bc t935 (bc t936 (bc t937 (bc t938 (bc t939 (bc t940 (bc t941 ball_nil)))))))) (by decide +kernel)
lemma s943 : SubRefuteFrom 40802347430 (inpA 2471) 7 := subRefuteFrom_of_rootFree q942
lemma t944 : SubRefuteFrom 40802347430 (inpA 2487) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s943
lemma t945 : SubRefuteFrom 637692326 (inpA 2487) 6 := transportA [(25,29),(19,23),(17,23),(14,20),(13,19),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t946 : SubRefuteFrom 41439725990 (inpA 2487) 6 := transportA [(33,34),(31,34),(29,31),(27,33),(26,28),(25,33),(11,32),(9,26),(7,28),(5,27),(2,10),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t947 : SubRefuteFrom 41439879206 (inpA 2487) 6 := transportA [(26,29),(25,26),(23,35),(20,32),(19,31),(17,31),(14,35),(13,32),(11,31),(8,35),(7,32),(5,13),(2,17),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t948 : SubRefuteFrom 41439881600 (inpA 2487) 6 := transportA [(33,34),(31,34),(27,33),(26,31),(25,33),(17,28),(14,27),(13,17),(10,17),(9,29),(8,35),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q949 : RootFree 41439881638 (inpA 2487) 8 [] := prove_rootFreeS (target := 7080118404) (ngoal := 34359763234) (m60 := 0x3fffffffffffff) (guard := 545392672) (binit := 562436192) (lanes := [(40802347430,8),(637692326,7),(41439725990,7),(41439879206,7),(41439881600,7)]) (by decide +kernel) (bc t944 (bc t945 (bc t946 (bc t947 (bc t948 ball_nil))))) (by decide +kernel)
lemma s950 : SubRefuteFrom 41439881638 (inpA 2487) 8 := subRefuteFrom_of_rootFree q949
lemma t951 : SubRefuteFrom 41439881638 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s950
lemma t952 : SubRefuteFrom 40802347430 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s943
lemma t953 : SubRefuteFrom 58254 (inpA 1975) 5 := transportA [(19,23),(15,23),(14,20),(13,19),(9,11),(7,9),(3,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t954 : SubRefuteFrom 116508 (inpA 1975) 5 := transportA [(19,20),(16,23),(15,20),(14,19),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t955 : SubRefuteFrom 369100182 (inpA 1975) 5 := transportA [(34,35),(32,35),(29,35),(25,35),(11,34),(7,34),(4,32),(2,29),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t956 : SubRefuteFrom 469763868 (inpA 1975) 5 := transportA [(32,34),(29,35),(27,35),(11,34),(9,34),(4,32),(3,29),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t957 : SubRefuteFrom 23622321558 (inpA 1975) 5 := transportA [(31,35),(29,31),(28,34),(26,32),(11,29),(7,29),(4,28),(2,26),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t958 : SubRefuteFrom 30064772892 (inpA 1975) 5 := transportA [(33,35),(32,33),(29,33),(28,34),(26,32),(11,29),(9,29),(4,28),(3,26),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q959 : RootFree 15267324814 (inpA 951) 6 [] := prove_rootFreeS (target := 15267299972) (ngoal := 24842) (m60 := 0x3ffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s960 : SubRefuteFrom 15267324814 (inpA 951) 6 := subRefuteFrom_of_rootFree q959
lemma t961 : SubRefuteFrom 15267324814 (inpA 1975) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s960
lemma t962 : SubRefuteFrom 23991420288 (inpA 1975) 4 := transportA [(31,33),(25,27),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
lemma t963 : SubRefuteFrom 30534534912 (inpA 1975) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q964 : RootFree 15267267470 (inpA 947) 4 [] := prove_rootFreeS (target := 15267267204) (ngoal := 266) (m60 := 134217727) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s965 : SubRefuteFrom 15267267470 (inpA 947) 4 := subRefuteFrom_of_rootFree q964
lemma t966 : SubRefuteFrom 15267267470 (inpA 1975) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q967 : RootFree 15267323918 (inpA 949) 4 [] := prove_rootFreeS (target := 15267299332) (ngoal := 24586) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s968 : SubRefuteFrom 15267323918 (inpA 949) 4 := subRefuteFrom_of_rootFree q967
lemma t969 : SubRefuteFrom 15267323918 (inpA 1975) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q970 : RootFree 30534647836 (inpA 1845) 4 [] := prove_rootFreeS (target := 13086261252) (ngoal := 17448386584) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s971 : SubRefuteFrom 30534647836 (inpA 1845) 4 := subRefuteFrom_of_rootFree q970
lemma t972 : SubRefuteFrom 30534647836 (inpA 1975) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q973 : RootFree 32715696030 (inpA 1975) 8 [] := prove_rootFreeS (target := 15267300996) (ngoal := 17448395034) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820) (binit := 0x8e38e38e18a28a28a2) (lanes := [(58254,6),(116508,6),(369100182,6),(469763868,6),(23622321558,6),(30064772892,6),(15267324814,7),(23991420288,5),(30534534912,5),(15267267470,5),(15267323918,5),(30534647836,5)]) (by decide +kernel) (bc t953 (bc t954 (bc t955 (bc t956 (bc t957 (bc t958 (bc t961 (bc t962 (bc t963 (bc t966 (bc t969 (bc t972 ball_nil)))))))))))) (by decide +kernel)
lemma s974 : SubRefuteFrom 32715696030 (inpA 1975) 8 := subRefuteFrom_of_rootFree q973
lemma t975 : SubRefuteFrom 32715696030 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s974
lemma t976 : SubRefuteFrom 32723437470 (inpA 4031) 8 := transportA [(31,33),(25,27),(19,21),(16,22),(15,19),(14,20),(13,21),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s974
lemma t977 : SubRefuteFrom 238551950 (inpA 3003) 6 := transportA [(27,29),(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t978 : SubRefuteFrom 647498150 (inpA 3003) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t979 : SubRefuteFrom 40802191782 (inpA 3003) 5 := transportA [(34,35),(31,34),(29,31),(28,35),(26,32),(11,29),(10,11),(7,29),(5,28),(2,26),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t980 : SubRefuteFrom 47244643116 (inpA 3003) 5 := transportA [(34,35),(33,34),(32,33),(29,33),(28,35),(26,32),(11,29),(10,11),(9,29),(5,28),(3,26),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q981 : RootFree 50175937454 (inpA 3003) 8 [] := prove_rootFreeS (target := 15804664452) (ngoal := 34371273002) (m60 := 0xffffffffffffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(238551950,7),(647498150,7),(40802191782,6),(47244643116,6)]) (by decide +kernel) (bc t977 (bc t978 (bc t979 (bc t980 ball_nil)))) (by decide +kernel)
lemma s982 : SubRefuteFrom 50175937454 (inpA 3003) 8 := subRefuteFrom_of_rootFree q981
lemma t983 : SubRefuteFrom 50175937454 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s982
lemma t984 : SubRefuteFrom 63265546240 (inpA 3773) 7 := transportA [(31,32),(29,33),(25,26),(23,34),(21,28),(19,20),(17,31),(16,19),(15,25),(11,31),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s676
lemma t985 : SubRefuteFrom 45108338730 (inpA 3773) 6 := transportA [(33,35),(29,33),(28,35),(26,31),(21,22),(19,20),(15,17),(11,15),(10,17),(8,13),(5,21),(4,23),(3,4),(2,19),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t986 : SubRefuteFrom 436314138 (inpA 3773) 3 := transportA [(29,35),(25,35),(22,23),(21,22),(16,34),(15,33),(13,29),(4,23),(3,22),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t987 : SubRefuteFrom 443023386 (inpA 3773) 3 := transportA [(33,34),(29,35),(27,35),(25,35),(23,29),(22,33),(21,23),(19,34),(4,33),(3,29),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t988 : SubRefuteFrom 839065650 (inpA 3773) 3 := transportA [(33,34),(29,35),(27,29),(25,35),(21,23),(17,34),(16,33),(13,27),(5,23),(4,22),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t989 : SubRefuteFrom 54525952050 (inpA 3773) 3 := transportA [(31,33),(25,27),(5,23),(4,22),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t990 : SubRefuteFrom 60129771576 (inpA 3773) 3 := transportA [(17,29),(16,28),(15,27),(5,23),(4,22),(3,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t991 : SubRefuteFrom 61069066296 (inpA 3773) 3 := transportA [(5,23),(4,22),(3,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q992 : RootFree 63265546298 (inpA 3773) 8 [] := prove_rootFreeS (target := 11442749440) (ngoal := 51822796858) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x924924924860) (lanes := [(63265546240,8),(45108338730,7),(436314138,4),(443023386,4),(839065650,4),(54525952050,4),(60129771576,4),(61069066296,4)]) (by decide +kernel) (bc t984 (bc t985 (bc t986 (bc t987 (bc t988 (bc t989 (bc t990 (bc t991 ball_nil)))))))) (by decide +kernel)
lemma s993 : SubRefuteFrom 63265546298 (inpA 3773) 8 := subRefuteFrom_of_rootFree q992
lemma t994 : SubRefuteFrom 63265546298 (inpA 4031) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s993
lemma t995 : SubRefuteFrom 65447116860 (inpA 4031) 8 := transportA [(31,32),(25,26),(19,20),(13,14),(5,23),(4,22),(3,21),(2,20),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s993
lemma t996 : SubRefuteFrom 58254 (inpA 1943) 5 := transportA [(19,23),(15,23),(14,20),(13,19),(9,11),(7,9),(3,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t997 : SubRefuteFrom 116508 (inpA 1943) 5 := transportA [(19,20),(16,23),(15,20),(14,19),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t998 : SubRefuteFrom 369100182 (inpA 1943) 5 := transportA [(34,35),(32,35),(29,35),(25,35),(11,34),(7,34),(4,32),(2,29),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t999 : SubRefuteFrom 469763868 (inpA 1943) 5 := transportA [(32,34),(29,35),(27,35),(11,34),(9,34),(4,32),(3,29),(2,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1000 : RootFree 503441310 (inpA 1943) 7 [] := prove_rootFreeS (target := 234915460) (ngoal := 268525850) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 8788065) (lanes := [(58254,6),(116508,6),(369100182,6),(469763868,6)]) (by decide +kernel) (bc t996 (bc t997 (bc t998 (bc t999 ball_nil)))) (by decide +kernel)
lemma s1001 : SubRefuteFrom 503441310 (inpA 1943) 7 := subRefuteFrom_of_rootFree q1000
lemma t1002 : SubRefuteFrom 503441310 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1001
lemma t1003 : SubRefuteFrom 511303710 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s860
lemma t1004 : SubRefuteFrom 920346678 (inpA 4031) 7 := transportA [(27,29),(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s860
lemma t1005 : SubRefuteFrom 32220241950 (inpA 4031) 7 := transportA [(28,34),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s860
lemma t1006 : SubRefuteFrom 49404185518 (inpA 4031) 7 := transportA [(31,33),(28,35),(27,31),(26,32),(25,33),(19,21),(16,23),(15,19),(14,20),(13,21),(10,11),(7,9),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1001
lemma t1007 : SubRefuteFrom 40802347392 (inpA 2990) 5 := transportA [(34,35),(31,34),(29,32),(28,35),(26,31),(17,29),(14,28),(13,26),(11,31),(10,32),(8,35),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t1008 : SubRefuteFrom 45108338688 (inpA 2990) 5 := transportA [(33,34),(31,32),(29,33),(28,35),(26,31),(23,29),(21,28),(19,26),(15,17),(11,15),(10,17),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1009 : RootFree 49404373888 (inpA 2990) 7 [] := prove_rootFreeS (target := 15033076352) (ngoal := 34371297536) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(40802347392,6),(45108338688,6)]) (by decide +kernel) (bc t1007 (bc t1008 ball_nil)) (by decide +kernel)
lemma s1010 : SubRefuteFrom 49404373888 (inpA 2990) 7 := subRefuteFrom_of_rootFree q1009
lemma t1011 : SubRefuteFrom 49404373888 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1010
lemma t1012 : SubRefuteFrom 41449840640 (inpA 3004) 6 := transportA [(32,35),(26,29),(20,23),(14,17),(11,32),(8,35),(7,31),(5,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t1013 : SubRefuteFrom 715825152 (inpA 3004) 4 := transportA [(33,34),(32,33),(29,34),(26,33),(25,33),(23,32),(21,28),(19,26),(17,19),(15,25),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1014 : RootFree 50176122880 (inpA 3004) 7 [] := prove_rootFreeS (target := 15804825600) (ngoal := 34371297280) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2208) (lanes := [(41449840640,7),(715825152,5)]) (by decide +kernel) (bc t1012 (bc t1013 ball_nil)) (by decide +kernel)
lemma s1015 : SubRefuteFrom 50176122880 (inpA 3004) 7 := subRefuteFrom_of_rootFree q1014
lemma t1016 : SubRefuteFrom 50176122880 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1015
lemma t1017 : SubRefuteFrom 369100182 (inpA 3507) 5 := transportA [(34,35),(32,35),(29,35),(25,35),(11,34),(7,34),(4,32),(2,29),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t1018 : SubRefuteFrom 40802191782 (inpA 3507) 5 := transportA [(34,35),(31,34),(29,31),(28,35),(26,32),(11,29),(10,11),(7,29),(5,28),(2,26),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
lemma t1019 : SubRefuteFrom 56706993408 (inpA 3507) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1020 : RootFree 58888031670 (inpA 3507) 7 [] := prove_rootFreeS (target := 7079988356) (ngoal := 51808043314) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(369100182,6),(40802191782,6),(56706993408,6)]) (by decide +kernel) (bc t1017 (bc t1018 (bc t1019 ball_nil))) (by decide +kernel)
lemma s1021 : SubRefuteFrom 58888031670 (inpA 3507) 7 := subRefuteFrom_of_rootFree q1020
lemma t1022 : SubRefuteFrom 58888031670 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1021
lemma t1023 : SubRefuteFrom 58902405120 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s911
lemma t1024 : SubRefuteFrom 62292467712 (inpA 3758) 6 := transportA [(34,35),(33,34),(31,35),(29,33),(28,31),(26,34),(23,34),(21,31),(20,35),(16,35),(15,23),(13,17),(11,31),(10,19),(8,13),(5,35),(4,23),(2,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
lemma t1025 : SubRefuteFrom 27924211328 (inpA 3758) 5 := transportA [(33,34),(31,34),(29,33),(28,31),(26,34),(25,31),(23,34),(21,25),(20,23),(16,23),(15,20),(13,31),(11,31),(10,19),(9,13),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1026 : RootFree 62292471424 (inpA 3758) 7 [] := prove_rootFreeS (target := 10738110080) (ngoal := 51554361344) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(62292467712,7),(27924211328,6)]) (by decide +kernel) (bc t1024 (bc t1025 ball_nil)) (by decide +kernel)
lemma s1027 : SubRefuteFrom 62292471424 (inpA 3758) 7 := subRefuteFrom_of_rootFree q1026
lemma t1028 : SubRefuteFrom 62292471424 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1027
lemma t1029 : SubRefuteFrom 63265546240 (inpA 4031) 7 := transportA [(31,32),(29,33),(25,26),(23,34),(21,28),(19,20),(17,31),(16,19),(15,25),(11,31),(10,19),(9,25),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s676
lemma t1030 : SubRefuteFrom 65431146300 (inpA 4031) 7 := transportA [(31,33),(25,27),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1021
lemma t1031 : SubRefuteFrom 65431388220 (inpA 4031) 7 := transportA [(32,34),(29,33),(26,28),(23,34),(21,28),(20,22),(17,23),(16,22),(15,21),(14,20),(11,32),(10,14),(9,26),(8,14),(5,11),(4,10),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s676
lemma t1032 : SubRefuteFrom 65431392000 (inpA 4031) 7 := transportA [(31,34),(29,33),(28,34),(25,34),(23,34),(21,28),(20,23),(19,20),(17,32),(16,23),(15,26),(11,21),(10,20),(9,19),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1015
lemma t1033 : SubRefuteFrom 58254 (inpA 927) 5 := transportA [(19,23),(15,23),(14,20),(13,19),(9,11),(7,9),(3,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
lemma t1034 : SubRefuteFrom 3670926 (inpA 927) 5 := transportA [(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1035 : RootFree 238609294 (inpA 927) 7 [] := prove_rootFreeS (target := 235438724) (ngoal := 3170570) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(58254,6),(3670926,6)]) (by decide +kernel) (bc t1033 (bc t1034 ball_nil)) (by decide +kernel)
lemma s1036 : SubRefuteFrom 238609294 (inpA 927) 7 := subRefuteFrom_of_rootFree q1035
lemma t1037 : SubRefuteFrom 238609294 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1036
lemma t1038 : SubRefuteFrom 477103900 (inpA 1823) 6 := transportA [(27,29),(21,23),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1039 : RootFree 477218588 (inpA 1823) 7 [] := prove_rootFreeS (target := 201360900) (ngoal := 275857688) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(477103900,7)]) (by decide +kernel) (bc t1038 ball_nil) (by decide +kernel)
lemma s1040 : SubRefuteFrom 477218588 (inpA 1823) 7 := subRefuteFrom_of_rootFree q1039
lemma t1041 : SubRefuteFrom 477218588 (inpA 4031) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1040
lemma t1042 : SubRefuteFrom 647653798 (inpA 4031) 7 := transportA [(27,29),(21,23),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1036
lemma t1043 : SubRefuteFrom 886263092 (inpA 4031) 7 := transportA [(27,29),(21,23),(15,17),(9,11),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1040
lemma t1044 : SubRefuteFrom 30072227612 (inpA 4031) 7 := transportA [(28,34),(27,33),(26,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1040
lemma t1045 : SubRefuteFrom 41449840678 (inpA 4031) 7 := transportA [(32,35),(29,32),(27,29),(26,29),(23,35),(21,23),(20,23),(17,31),(15,17),(9,32),(8,35),(7,31),(5,14),(3,14),(2,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1036
abbrev L1046 : List (ℕ × ℕ) := [(67628437438,11),(67628687422,11),(65447120700,11),(511305630,10),(920350134,10),(32220243870,10),(58902408576,10),(65431392060,10),(49404370990,9),(64424759100,9),(41439881638,9),(40802347430,8),(32715696030,9),(32723437470,9),(50175937454,9),(63265546298,9),(65447116860,9),(503441310,8),(511303710,8),(920346678,8),(32220241950,8),(49404185518,8),(49404373888,8),(50176122880,8),(58888031670,8),(58902405120,8),(62292471424,8),(63265546240,8),(65431146300,8),(65431388220,8),(65431392000,8),(238609294,8),(477218588,8),(647653798,8),(886263092,8),(30072227612,8),(41449840678,8)]
abbrev I1046 : List W := mkInpwA 67628691390 15804829316 L1046 (inpA 4031)
abbrev f1046 (k : ℕ) (s : St) : Bool := !noptF 67628691390 15804829316 51823862074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev r1046 : List St := (I1046.sublists.filter (fun l => reqIn 67628691390 [34905131040, 8726282760] l && okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 0x249249249249249249249249249249238e38e39238e38a28a28a1861 12 l)).map (fun l => ⟨0, Nat.sub 0x249249249249249249249249249249238e38e39238e38a28a28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1046 : checkNodeS 67628691390 15804829316 51823862074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 0x249249249249249249249249249249238e38e39238e38a28a28a1861 12 L1046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_0 : ((r1046).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_1 : (((r1046).drop 1).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_2 : (((r1046).drop 2).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_3 : (((r1046).drop 3).take 2).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_4 : (((r1046).drop 5).take 1).all (f1046 12) = true := by decide +kernel
def o1046_5k : List St := (((r1046).drop 6).take 1).flatMap (kidsL 67628691390 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_5s_0 : ((o1046_5k).take 14).all (f1046 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_5s_1 : ((o1046_5k).drop 14).all (f1046 11) = true := by decide +kernel
lemma o1046_5s : (o1046_5k).all (f1046 11) = true := all_first (o1046_5k) (f1046 11) 14 o1046_5s_0 o1046_5s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_5 : (((r1046).drop 6).take 1).all (f1046 12) = true := expand_refute 67628691390 15804829316 51823862074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 9 (((r1046).drop 6).take 1) (by decide +kernel) o1046_5s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_6 : (((r1046).drop 7).take 7).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_7 : (((r1046).drop 14).take 1).all (f1046 12) = true := by decide +kernel
def o1046_8k : List St := (((r1046).drop 15).take 1).flatMap (kidsL 67628691390 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_8s_0 : ((o1046_8k).take 4).all (f1046 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_8s_1 : ((o1046_8k).drop 4).all (f1046 11) = true := by decide +kernel
lemma o1046_8s : (o1046_8k).all (f1046 11) = true := all_first (o1046_8k) (f1046 11) 4 o1046_8s_0 o1046_8s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_8 : (((r1046).drop 15).take 1).all (f1046 12) = true := expand_refute 67628691390 15804829316 51823862074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 9 (((r1046).drop 15).take 1) (by decide +kernel) o1046_8s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_9 : (((r1046).drop 16).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_10 : (((r1046).drop 17).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_11 : (((r1046).drop 18).take 2).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_12 : (((r1046).drop 20).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_13 : (((r1046).drop 21).take 1).all (f1046 12) = true := by decide +kernel
def o1046_14k : List St := (((r1046).drop 22).take 1).flatMap (kidsL 67628691390 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_14s_0 : ((o1046_14k).take 8).all (f1046 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_14s_1 : ((o1046_14k).drop 8).all (f1046 11) = true := by decide +kernel
lemma o1046_14s : (o1046_14k).all (f1046 11) = true := all_first (o1046_14k) (f1046 11) 8 o1046_14s_0 o1046_14s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_14 : (((r1046).drop 22).take 1).all (f1046 12) = true := expand_refute 67628691390 15804829316 51823862074 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 9 (((r1046).drop 22).take 1) (by decide +kernel) o1046_14s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_15 : (((r1046).drop 23).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_16 : (((r1046).drop 24).take 2).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_17 : (((r1046).drop 26).take 1).all (f1046 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1046_18 : ((r1046).drop 27).all (f1046 12) = true := by decide +kernel
lemma o1046 : (r1046).all (f1046 12) = true := all_first (r1046) (f1046 12) 1 o1046_0 (all_next (r1046) (f1046 12) 1 1 o1046_1 (all_next (r1046) (f1046 12) 2 1 o1046_2 (all_next (r1046) (f1046 12) 3 2 o1046_3 (all_next (r1046) (f1046 12) 5 1 o1046_4 (all_next (r1046) (f1046 12) 6 1 o1046_5 (all_next (r1046) (f1046 12) 7 7 o1046_6 (all_next (r1046) (f1046 12) 14 1 o1046_7 (all_next (r1046) (f1046 12) 15 1 o1046_8 (all_next (r1046) (f1046 12) 16 1 o1046_9 (all_next (r1046) (f1046 12) 17 1 o1046_10 (all_next (r1046) (f1046 12) 18 2 o1046_11 (all_next (r1046) (f1046 12) 20 1 o1046_12 (all_next (r1046) (f1046 12) 21 1 o1046_13 (all_next (r1046) (f1046 12) 22 1 o1046_14 (all_next (r1046) (f1046 12) 23 1 o1046_15 (all_next (r1046) (f1046 12) 24 2 o1046_16 (all_next (r1046) (f1046 12) 26 1 o1046_17 o1046_18)))))))))))))))))
lemma q1046 : RootFree 67628691390 (inpA 4031) 12 [34905131040, 8726282760] := prove_rootFreeS c1046 (bc t715 (bc t776 (bc t819 (bc t876 (bc t877 (bc t878 (bc t930 (bc t931 (bc t932 (bc t933 (bc t951 (bc t952 (bc t975 (bc t976 (bc t983 (bc t994 (bc t995 (bc t1002 (bc t1003 (bc t1004 (bc t1005 (bc t1006 (bc t1011 (bc t1016 (bc t1022 (bc t1023 (bc t1028 (bc t1029 (bc t1030 (bc t1031 (bc t1032 (bc t1037 (bc t1041 (bc t1042 (bc t1043 (bc t1044 (bc t1045 ball_nil))))))))))))))))))))))))))))))))))))) o1046
lemma q1047 : RootFree 67628691390 (inpA 4031) 12 [8726282760] := rootFree_split 34905131040 (by decide +kernel) q606 q1046
lemma q1048 : RootFree 67628691390 (inpA 4031) 12 [] := rootFree_split 8726282760 (by decide +kernel) q556 q1047
lemma s1049 : SubRefuteFrom 67628691390 (inpA 4031) 12 := subRefuteFrom_of_rootFree q1048
lemma t1050 : SubRefuteFrom 67628691390 (inpA 4095) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1051 : RootFree 68719476735 (inpA 4095) 13 [1090785345, 63] := prove_rootFreeS (target := 15804829316) (ngoal := 52914647419) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67628691390,13)]) (by decide +kernel) (bc t1050 ball_nil) (by decide +kernel)
lemma q1052 : RootFree 68719476735 (inpA 4095) 13 [63] := rootFree_split 1090785345 (by decide +kernel) q481 q1051
lemma q1053 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 63 (by decide +kernel) q61 q1052
lemma sTop : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) (subRefuteFrom_of_rootFree q1053))
lemma main_refute : SubRefute CELL_FULL 13 := sTop

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (15804829316 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (15804829316 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125449__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [6, 21]⟩, ⟨.or, [18, 20]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_125449__k14_aux


namespace PEqualNP.Outside.V_meta_125449__k14

open PEqualNP.Outside.V_meta_125449__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel


def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [6, 21]⟩, ⟨.or, [18, 20]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_125449__k14

theorem PEqualNP.Outside.V_meta_125449__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15804829316 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_125449__k14.methodDonorExact
