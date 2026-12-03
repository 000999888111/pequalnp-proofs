import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124814__k14_aux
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
def TARGET_FULL : ℕ := 6852223361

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
lemma hGOAL_eq : enc (allCells.map (fun p => (6852223361 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
lemma L413 : SubRefuteFrom 721596459 (inpA 2043) 6 := prove_submatAS (target := 134258689) (ngoal := 587337770) (m60 := 0xffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L414 : SubRefuteFrom 178923 (inpA 2043) 6 := transportA [(28,26),(26,23),(26,22),(23,19),(22,18),(21,16),(20,14),(19,11),(18,10),(16,9),(14,8),(13,15),(11,29),(10,7),(9,25),(8,6),(7,27),(6,24),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L0 : SubRefuteFrom 12884951040 (inpA 2015) 3 := prove_submatAS (target := 4295000064) (ngoal := 8589950976) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L14 : SubRefuteFrom 5368709125 (inpA 2015) 3 := transportA [(31,30),(30,33),(13,11),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,1),(2,14),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L17 : SubRefuteFrom 31138631709 (inpA 2015) 6 := prove_submatAS (target := 4295000065) (ngoal := 26843631644) (m60 := 0x7ffffff) (guard := 2080) (binit := 2210) (lanes := [(5368709125,4),(12884951040,4)]) (by decide +kernel) (bc L14 (bc L0 ball_nil)) (by decide +kernel)
lemma L314 : SubRefuteFrom 855846963 (inpA 4091) 6 := transportA [(31,28),(31,27),(29,16),(28,15),(27,25),(26,24),(25,14),(24,12),(15,34),(16,33),(15,17),(14,13),(13,32),(12,30),(4,3),(3,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L17
lemma L406 : SubRefuteFrom 855846963 (inpA 2043) 6 := subRefuteFrom_mono (by decide +kernel) L314
lemma L408 : SubRefuteFrom 187245 (inpA 2043) 6 := transportA [(27,23),(26,22),(22,21),(22,20),(23,19),(22,18),(21,15),(20,14),(19,11),(18,10),(14,9),(15,13),(14,16),(13,8),(11,29),(10,7),(9,25),(8,28),(7,6),(6,24),(3,1),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L15 : SubRefuteFrom 5370019840 (inpA 2015) 3 := transportA [(31,30),(30,33),(14,20),(14,15),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L28 : SubRefuteFrom 7518027776 (inpA 2015) 4 := prove_submatAS (target := 6443237376) (ngoal := 1074790400) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(5370019840,4)]) (by decide +kernel) (bc L15 ball_nil) (by decide +kernel)
lemma L34 : SubRefuteFrom 15036055552 (inpA 2015) 4 := transportA [(30,33),(18,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L35 : SubRefuteFrom 15036055566 (inpA 2015) 5 := prove_submatAS (target := 6445072384) (ngoal := 8590983182) (m60 := 0xfffff) (guard := 32) (binit := 32) (lanes := [(15036055552,5)]) (by decide +kernel) (bc L34 ball_nil) (by decide +kernel)
lemma L102 : SubRefuteFrom 15032442894 (inpA 2015) 5 := transportA [(18,15),(17,14),(16,13),(15,21),(14,20),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L103 : SubRefuteFrom 32212377630 (inpA 2015) 6 := prove_submatAS (target := 6442491904) (ngoal := 25769885726) (m60 := 0xffffffff) (guard := 32) (binit := 32) (lanes := [(15032442894,6)]) (by decide +kernel) (bc L102 ball_nil) (by decide +kernel)
lemma L315 : SubRefuteFrom 973316154 (inpA 4091) 6 := transportA [(28,27),(30,26),(29,16),(28,15),(27,13),(26,25),(25,14),(14,34),(16,33),(15,31),(14,17),(13,32),(4,3),(3,1),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L103
lemma L407 : SubRefuteFrom 973316154 (inpA 2043) 6 := subRefuteFrom_mono (by decide +kernel) L315
lemma L409 : SubRefuteFrom 191406 (inpA 2043) 6 := transportA [(26,23),(26,22),(24,20),(23,19),(22,18),(21,14),(20,12),(19,11),(18,10),(14,9),(14,16),(13,15),(12,8),(11,29),(10,7),(9,25),(8,28),(7,27),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L410 : SubRefuteFrom 195567 (inpA 2043) 8 := prove_submatAS (target := 41345) (ngoal := 154222) (m60 := 0x3ffffffffffff) (guard := 0x20820) (binit := 0x21861) (lanes := [(178923,7),(187245,7),(191406,7)]) (by decide +kernel) (bc L414 (bc L408 (bc L409 ball_nil))) (by decide +kernel)
lemma L478 : SubRefuteFrom 50466058287 (inpA 2015) 8 := transportA [(17,35),(17,14),(17,15),(17,13),(14,34),(15,33),(13,32),(17,31),(12,30),(14,29),(15,28),(13,27),(17,26),(12,25),(14,24),(15,23),(17,11),(13,22),(15,8),(14,9),(13,7),(12,6),(11,21),(6,20),(9,19),(8,18),(7,16),(6,10),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L468 : SubRefuteFrom 58902183936 (inpA 2015) 7 := prove_submatAS (target := 6715604992) (ngoal := 52186578944) (m60 := 0x7ffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L470 : SubRefuteFrom 50164064256 (inpA 2015) 7 := transportA [(33,34),(27,28),(21,17),(18,16),(16,15),(18,14),(17,23),(16,13),(15,22),(14,20),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L468
lemma L488 : SubRefuteFrom 49392312366 (inpA 2015) 6 := transportA [(17,35),(17,16),(13,15),(16,34),(17,33),(15,32),(13,31),(16,30),(16,26),(17,29),(16,14),(15,28),(14,25),(13,27),(2,4),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L407
lemma L489 : SubRefuteFrom 49073356845 (inpA 2015) 6 := transportA [(17,35),(17,16),(16,13),(13,34),(17,33),(17,28),(16,25),(25,32),(13,31),(12,30),(17,27),(16,26),(13,23),(12,22),(17,21),(16,20),(13,19),(12,18),(13,15),(12,14),(3,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L490 : SubRefuteFrom 46892318763 (inpA 2015) 6 := transportA [(17,35),(17,16),(16,34),(17,33),(17,28),(16,32),(13,31),(12,30),(17,27),(16,26),(13,23),(12,22),(17,21),(16,20),(13,19),(12,18),(13,15),(12,14),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L491 : SubRefuteFrom 41876090919 (inpA 2015) 6 := transportA [(17,35),(17,34),(13,15),(17,33),(15,32),(13,31),(12,30),(15,28),(12,26),(17,29),(15,14),(14,25),(13,27),(12,24),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L492 : SubRefuteFrom 51254587439 (inpA 2015) 10 := prove_submatAS (target := 6576709633) (ngoal := 44677877806) (m60 := 0xfffffffffffffffffffff) (guard := 0x820820820) (binit := 0x8e38e38a1) (lanes := [(50466058287,9),(50164064256,8),(49392312366,7),(49073356845,7),(46892318763,7),(41876090919,7)]) (by decide +kernel) (bc L478 (bc L470 (bc L488 (bc L489 (bc L490 (bc L491 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L493 : SubRefuteFrom 68702957631 (inpA 2015) 11 := prove_submatAS (target := 6845145089) (ngoal := 61857812542) (m60 := 0x7fffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(51254587439,11)]) (by decide +kernel) (bc L492 ball_nil) (by decide +kernel)
lemma L494 : SubRefuteFrom 68702957631 (inpA 2013) 11 := subRefuteFrom_mono (by decide +kernel) L493
lemma L1 : SubRefuteFrom 13086228480 (inpA 2015) 3 := transportA [(15,27),(14,26),(15,25),(14,24),(15,23),(14,22),(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
lemma L2 : SubRefuteFrom 21810380800 (inpA 2015) 3 := transportA [(33,34),(15,28),(15,27),(14,26),(15,25),(14,24),(15,23),(14,22),(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L3 : SubRefuteFrom 30534647808 (inpA 2015) 6 := prove_submatAS (target := 4697653248) (ngoal := 25836994560) (m60 := 0xfffff) (guard := 0x20820) (binit := 0x228a2) (lanes := [(12884951040,4),(13086228480,4),(21810380800,4)]) (by decide +kernel) (bc L0 (bc L1 (bc L2 ball_nil))) (by decide +kernel)
lemma L4 : SubRefuteFrom 30072225792 (inpA 2015) 6 := transportA [(25,22),(24,21),(23,20),(22,28),(21,27),(20,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L5 : SubRefuteFrom 14180155392 (inpA 2015) 6 := transportA [(31,30),(30,34),(25,15),(25,24),(24,16),(16,27),(14,26),(16,21),(15,28),(14,20),(16,19),(15,18),(14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L6 : SubRefuteFrom 13962104832 (inpA 2015) 6 := transportA [(31,30),(30,34),(25,22),(24,21),(23,20),(22,19),(21,27),(20,26),(19,18),(18,28),(13,12),(12,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L7 : SubRefuteFrom 22906404864 (inpA 2015) 6 := transportA [(33,31),(31,30),(30,34),(25,24),(24,16),(16,27),(16,22),(14,26),(16,21),(15,28),(14,20),(16,19),(15,18),(14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L8 : SubRefuteFrom 12888047616 (inpA 2015) 3 := transportA [(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L9 : SubRefuteFrom 13089374208 (inpA 2015) 4 := prove_submatAS (target := 4431282176) (ngoal := 8658092032) (m60 := 511) (guard := 32) (binit := 32) (lanes := [(12888047616,4)]) (by decide +kernel) (bc L8 ball_nil) (by decide +kernel)
lemma L10 : SubRefuteFrom 21480079360 (inpA 2015) 3 := transportA [(33,34),(15,22),(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L11 : SubRefuteFrom 31632773120 (inpA 2015) 9 := prove_submatAS (target := 4704206848) (ngoal := 26928566272) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820) (binit := 0x259228a28a2) (lanes := [(30534647808,7),(30072225792,7),(14180155392,7),(13962104832,7),(22906404864,7),(13089374208,5),(21480079360,4)]) (by decide +kernel) (bc L3 (bc L4 (bc L5 (bc L6 (bc L7 (bc L9 (bc L10 ball_nil))))))) (by decide +kernel)
lemma L12 : SubRefuteFrom 22554083349 (inpA 2015) 6 := transportA [(31,30),(30,33),(25,22),(24,21),(23,20),(22,28),(21,19),(20,26),(19,18),(18,27),(13,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,16),(3,1),(2,14),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L13 : SubRefuteFrom 13962051597 (inpA 2015) 6 := transportA [(31,34),(31,30),(30,33),(25,24),(25,22),(24,21),(23,20),(22,19),(21,28),(20,26),(19,18),(18,27),(13,12),(13,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,16),(2,14),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L16 : SubRefuteFrom 13962104845 (inpA 2015) 8 := prove_submatAS (target := 4297359361) (ngoal := 9664745484) (m60 := 0x7ffffffff) (guard := 0x820820820) (binit := 0x924924861) (lanes := [(13962051597,7),(13962104832,7),(5368709125,4),(5370019840,4),(12884951040,4),(12888047616,4)]) (by decide +kernel) (bc L13 (bc L6 (bc L14 (bc L15 (bc L0 (bc L8 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L18 : SubRefuteFrom 31146233885 (inpA 2015) 9 := prove_submatAS (target := 4301553665) (ngoal := 26844680220) (m60 := 0xfffffffffffffff) (guard := 0x20820820) (binit := 0x228258a2) (lanes := [(22554083349,7),(30072225792,7),(21480079360,4),(13962104845,9),(31138631709,7)]) (by decide +kernel) (bc L12 (bc L4 (bc L10 (bc L16 (bc L17 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L19 : SubRefuteFrom 31625052189 (inpA 2015) 6 := prove_submatAS (target := 4697620481) (ngoal := 26927431708) (m60 := 0xffffffff) (guard := 0x20820) (binit := 0x228a2) (lanes := [(5368709125,4),(13086228480,4),(21810380800,4)]) (by decide +kernel) (bc L14 (bc L1 (bc L2 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L20 : SubRefuteFrom 31625170973 (inpA 2015) 9 := prove_submatAS (target := 4697653249) (ngoal := 26927517724) (m60 := 0x7fffffffffffff) (guard := 0x20820820820) (binit := 0x229659658a2) (lanes := [(31138631709,7),(30534647808,7),(12884951040,4),(13086228480,4),(5368709125,4),(21810380800,4),(31625052189,7)]) (by decide +kernel) (bc L17 (bc L3 (bc L0 (bc L1 (bc L14 (bc L2 (bc L19 ball_nil))))))) (by decide +kernel)
lemma L21 : SubRefuteFrom 22906404885 (inpA 2015) 8 := transportA [(33,34),(15,28),(15,27),(15,12),(14,26),(12,21),(21,25),(15,24),(14,23),(12,22),(15,19),(14,17),(12,16),(12,13),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L16
lemma L22 : SubRefuteFrom 14180155405 (inpA 2015) 8 := transportA [(15,27),(15,12),(14,26),(12,25),(15,24),(14,23),(12,22),(15,19),(14,17),(12,16),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L23 : SubRefuteFrom 30072225820 (inpA 2015) 7 := prove_submatAS (target := 4301291520) (ngoal := 25770934300) (m60 := 0xffffffff) (guard := 32) (binit := 32) (lanes := [(30072225792,7)]) (by decide +kernel) (bc L4 ball_nil) (by decide +kernel)
lemma L24 : SubRefuteFrom 22906490880 (inpA 2015) 7 := transportA [(33,31),(31,30),(30,34),(15,28),(15,27),(15,16),(14,26),(16,21),(21,25),(15,24),(16,22),(14,23),(16,3),(15,19),(14,2),(3,18),(3,4),(2,17),(4,13),(3,12),(2,11),(4,10),(3,9),(2,8),(4,7),(3,6),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L25 : SubRefuteFrom 5453926400 (inpA 2015) 5 := prove_submatAS (target := 4295229440) (ngoal := 1158696960) (m60 := 4095) (guard := 32) (binit := 33) (lanes := [(5370019840,4)]) (by decide +kernel) (bc L15 ball_nil) (by decide +kernel)
abbrev LL26 : List (ℕ × ℕ) := [(31632773120,10),(31146233885,10),(31625170973,10),(22906404885,9),(14180155405,9),(30072225820,8),(22906490880,8),(14180155392,7),(5453926400,6),(21480079360,4),(12888047616,4),(21810380800,4)]
abbrev II26 : List W := mkInpwA 31632773149 4704206849 LL26 (inpA 2015)
abbrev ff26 (k : ℕ) (s : St) : Bool := !noptF 31632773149 4704206849 26928566300 0xffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rr26 : List St := (II26.sublists.filter (fun l => reqIn 31632773149 [] l && okRoot 0xffffffffffffffffffffffff 0x820820820820820820 0x9e79e59238e28a1861 11 l)).map (fun l => ⟨0, Nat.sub 0x9e79e59238e28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc26 : checkNodeS 31632773149 4704206849 26928566300 0xffffffffffffffffffffffff 0x820820820820820820 0x9e79e59238e28a1861 11 LL26 = true := by decide +kernel
def ok26 : List St := (rr26).flatMap (kidsL 31632773149 0xffffffffffffffffffffffff 0x820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os26_0 : ((ok26).take 30).all (ff26 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os26_1 : ((ok26).drop 30).all (ff26 10) = true := by decide +kernel
lemma os26 : (ok26).all (ff26 10) = true := all_first (ok26) (ff26 10) 30 os26_0 os26_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo26 : (rr26).all (ff26 11) = true := expand_refute 31632773149 4704206849 26928566300 0xffffffffffffffffffffffff 0x820820820820820820 8 (rr26) (by decide +kernel) os26
lemma qq26 : RootFree 31632773149 (inpA 2015) 11 [] := prove_rootFreeS cc26 (bc L11 (bc L18 (bc L20 (bc L21 (bc L22 (bc L23 (bc L24 (bc L5 (bc L25 (bc L10 (bc L8 (bc L2 ball_nil)))))))))))) oo26
lemma L26 : SubRefuteFrom 31632773149 (inpA 2015) 11 := subRefuteFrom_of_rootFree qq26
lemma L467 : SubRefuteFrom 31632773149 (inpA 2013) 11 := subRefuteFrom_mono (by decide +kernel) L26
lemma L32 : SubRefuteFrom 15032442880 (inpA 2015) 4 := transportA [(30,33),(17,14),(16,13),(15,18),(14,20),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L33 : SubRefuteFrom 16110120960 (inpA 2015) 7 := prove_submatAS (target := 6445375488) (ngoal := 9664745472) (m60 := 0x7ffffffff) (guard := 0x20820) (binit := 0x228a0) (lanes := [(13962104832,7),(7518027776,5),(15032442880,5)]) (by decide +kernel) (bc L6 (bc L28 (bc L32 ball_nil))) (by decide +kernel)
lemma L39 : SubRefuteFrom 32220241920 (inpA 2015) 7 := transportA [(30,34),(18,22),(12,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L33
lemma L483 : SubRefuteFrom 49404182574 (inpA 2015) 6 := transportA [(17,35),(17,16),(17,13),(16,34),(13,33),(17,32),(15,31),(16,30),(16,26),(13,29),(13,23),(17,28),(16,25),(15,27),(13,22),(17,21),(16,20),(15,19),(13,18),(13,14),(2,4),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L407
lemma L480 : SubRefuteFrom 57996214326 (inpA 2015) 6 := transportA [(17,35),(16,34),(17,33),(13,32),(15,31),(16,30),(16,26),(17,29),(13,28),(17,23),(16,25),(15,27),(13,22),(17,21),(16,20),(15,19),(13,18),(13,14),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L529 : SubRefuteFrom 66588500030 (inpA 2015) 9 := prove_submatAS (target := 6449307648) (ngoal := 60139192382) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x20820820) (binit := 0x228a2861) (lanes := [(30072225820,8),(32220241920,8),(49392312366,7),(49404182574,7),(57996214326,7)]) (by decide +kernel) (bc L23 (bc L39 (bc L488 (bc L483 (bc L480 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L81 : SubRefuteFrom 27917393946 (inpA 4095) 3 := prove_submatAS (target := 2147524608) (ngoal := 25769869338) (m60 := 0x3ffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L250 : SubRefuteFrom 835129344 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,34),(28,31),(27,26),(26,25),(25,24),(24,33),(16,23),(13,22),(16,21),(13,15),(16,4),(16,1),(15,20),(4,19),(13,18),(1,17),(4,14),(3,12),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L251 : SubRefuteFrom 835129344 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L250
lemma L252 : SubRefuteFrom 596520960 (inpA 4095) 3 := transportA [(32,29),(29,28),(30,27),(29,4),(28,26),(27,25),(26,24),(25,16),(24,34),(16,1),(16,23),(16,22),(16,21),(4,31),(1,3),(16,20),(13,19),(4,18),(13,15),(3,33),(1,17),(4,14),(3,12),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L253 : SubRefuteFrom 596520960 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L80 : SubRefuteFrom 436314138 (inpA 4095) 4 := prove_submatAS (target := 402694144) (ngoal := 33619994) (m60 := 0xfffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L254 : SubRefuteFrom 852172800 (inpA 4095) 4 := transportA [(4,29),(4,27),(3,23),(4,22),(4,15),(3,21),(16,25),(15,20),(4,19),(3,18),(1,17),(4,14),(3,12),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L255 : SubRefuteFrom 852172800 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L256 : SubRefuteFrom 869216256 (inpA 2047) 6 := prove_submatAS (target := 273424384) (ngoal := 595791872) (m60 := 0x7ffffffff) (guard := 0x20820) (binit := 0x218a2) (lanes := [(835129344,4),(596520960,4),(852172800,5)]) (by decide +kernel) (bc L251 (bc L253 (bc L255 ball_nil))) (by decide +kernel)
lemma L372 : SubRefuteFrom 13578291 (inpA 2047) 6 := transportA [(27,21),(26,20),(21,15),(21,14),(21,11),(20,10),(18,22),(18,19),(15,29),(11,24),(15,9),(14,8),(10,28),(8,25),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,17),(4,12),(3,1),(2,0),(1,16),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L373 : SubRefuteFrom 13372659 (inpA 2047) 6 := transportA [(27,21),(26,20),(20,15),(20,14),(21,11),(20,10),(18,22),(18,19),(9,8),(15,7),(14,6),(8,5),(11,29),(10,24),(9,3),(8,2),(7,28),(6,25),(5,17),(4,12),(3,1),(2,0),(1,16),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L374 : SubRefuteFrom 11274987 (inpA 2047) 6 := transportA [(27,21),(26,20),(20,15),(20,14),(21,11),(21,18),(20,10),(18,22),(18,19),(10,9),(10,8),(15,7),(14,6),(8,5),(10,4),(11,29),(10,3),(9,24),(8,2),(7,28),(6,25),(5,17),(4,1),(3,12),(2,0),(1,16),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L266 : SubRefuteFrom 732868608 (inpA 4095) 4 := prove_submatAS (target := 137142272) (ngoal := 595726336) (m60 := 0xfffffffff) (guard := 32) (binit := 32) (lanes := [(596520960,4)]) (by decide +kernel) (bc L252 ball_nil) (by decide +kernel)
lemma L271 : SubRefuteFrom 971476992 (inpA 4095) 4 := transportA [(13,28),(13,26),(19,22),(19,20),(17,29),(13,25),(15,27),(13,16),(13,14),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L266
lemma L272 : SubRefuteFrom 971476992 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L271
lemma L346 : SubRefuteFrom 939757056 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,27),(29,16),(28,15),(27,13),(13,34),(16,33),(15,31),(13,17),(13,14),(4,3),(3,1),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L347 : SubRefuteFrom 939757056 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L346
lemma L339 : SubRefuteFrom 14913024 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,15),(21,13),(13,34),(16,33),(15,31),(13,17),(13,14),(4,3),(3,1),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L340 : SubRefuteFrom 14913024 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L339
lemma L348 : SubRefuteFrom 698616384 (inpA 4095) 3 := transportA [(32,29),(30,28),(30,27),(29,34),(28,26),(27,31),(26,25),(25,24),(24,33),(16,23),(16,13),(13,22),(16,21),(13,20),(16,19),(15,18),(13,17),(13,14),(4,11),(4,1),(1,10),(4,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L349 : SubRefuteFrom 698616384 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L348
lemma L239 : SubRefuteFrom 834931776 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,34),(28,31),(27,26),(26,25),(25,24),(24,33),(16,23),(13,22),(16,21),(13,20),(16,19),(15,18),(13,17),(13,14),(4,11),(1,10),(4,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L350 : SubRefuteFrom 834931776 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L351 : SubRefuteFrom 954437120 (inpA 2047) 4 := prove_submatAS (target := 408977408) (ngoal := 545459712) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(14913024,4)]) (by decide +kernel) (bc L340 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L352 : SubRefuteFrom 971480640 (inpA 2047) 6 := prove_submatAS (target := 409239552) (ngoal := 562241088) (m60 := 0xfffffffffffffff) (guard := 0x820820820) (binit := 0x8628a28a1) (lanes := [(971476992,5),(939757056,4),(14913024,4),(698616384,4),(834931776,4),(954437120,5)]) (by decide +kernel) (bc L272 (bc L347 (bc L340 (bc L349 (bc L350 (bc L351 ball_nil)))))) (by decide +kernel)
lemma L375 : SubRefuteFrom 15445690 (inpA 2047) 6 := transportA [(26,25),(26,19),(25,14),(20,13),(19,18),(19,22),(20,8),(19,21),(18,7),(14,29),(8,24),(7,28),(14,5),(13,27),(8,4),(5,17),(8,12),(4,16),(8,3),(7,15),(4,2),(5,11),(4,6),(3,10),(2,1),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L352
lemma L258 : SubRefuteFrom 15175737 (inpA 2047) 6 := transportA [(27,26),(27,21),(26,20),(21,15),(20,14),(21,18),(21,22),(20,11),(18,10),(18,19),(14,29),(11,24),(15,28),(14,9),(10,8),(8,25),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,17),(4,12),(3,16),(2,1),(1,0),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L60 : SubRefuteFrom 15267266560 (inpA 4095) 3 := prove_submatAS (target := 6576668672) (ngoal := 8690597888) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L84 : SubRefuteFrom 45067 (inpA 4095) 3 := transportA [(30,24),(29,23),(28,22),(23,21),(22,19),(24,18),(23,17),(22,16),(21,15),(20,14),(19,13),(18,12),(17,11),(16,10),(15,32),(14,9),(13,31),(12,33),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,26),(2,0),(1,25),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L85 : SubRefuteFrom 184594443 (inpA 4095) 5 := prove_submatAS (target := 134258689) (ngoal := 50335754) (m60 := 0xfffff) (guard := 32) (binit := 33) (lanes := [(45067,4)]) (by decide +kernel) (bc L84 ball_nil) (by decide +kernel)
lemma L121 : SubRefuteFrom 45771 (inpA 4095) 5 := transportA [(26,23),(23,22),(23,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,14),(17,11),(16,10),(10,27),(14,9),(10,15),(11,3),(11,8),(10,7),(9,25),(8,6),(7,13),(6,1),(3,24),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L376 : SubRefuteFrom 45771 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L121
lemma L295 : SubRefuteFrom 10915881 (inpA 4095) 4 := transportA [(26,23),(23,22),(24,21),(23,3),(22,20),(21,27),(20,19),(19,18),(18,15),(4,17),(15,28),(4,12),(12,16),(4,1),(4,5),(3,25),(1,0),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L377 : SubRefuteFrom 10915881 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L295
lemma L378 : SubRefuteFrom 11184810 (inpA 2047) 4 := transportA [(26,25),(25,24),(26,20),(25,19),(24,18),(18,29),(20,28),(20,13),(19,27),(18,12),(12,23),(14,22),(14,7),(13,21),(12,6),(6,17),(6,5),(8,16),(8,4),(7,15),(6,3),(5,11),(4,2),(3,10),(2,1),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L351
lemma L261 : SubRefuteFrom 14909496 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,15),(21,13),(13,34),(16,33),(15,31),(13,17),(13,14),(4,3),(3,1),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L262 : SubRefuteFrom 14909496 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L261
lemma L379 : SubRefuteFrom 10918464 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,20),(21,13),(20,19),(19,18),(18,15),(16,34),(16,17),(15,31),(13,12),(12,33),(4,11),(4,1),(1,10),(4,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L380 : SubRefuteFrom 10918464 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L379
lemma L381 : SubRefuteFrom 13110450 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,15),(21,20),(20,19),(19,13),(16,14),(15,12),(14,11),(13,10),(12,9),(11,34),(10,33),(9,8),(8,7),(7,31),(4,3),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L382 : SubRefuteFrom 13110450 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L381
lemma L383 : SubRefuteFrom 11012778 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,20),(21,15),(20,19),(19,13),(16,14),(15,12),(14,11),(13,10),(12,9),(11,34),(10,8),(9,33),(8,7),(7,31),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L384 : SubRefuteFrom 11012778 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L383
lemma L385 : SubRefuteFrom 174762 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,14),(18,12),(17,16),(16,11),(14,10),(12,9),(11,34),(10,8),(9,33),(8,7),(7,31),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L386 : SubRefuteFrom 174762 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L385
lemma L86 : SubRefuteFrom 419532825 (inpA 4095) 5 := transportA [(27,15),(15,28),(15,26),(15,25),(15,13),(13,16),(13,14),(3,1),(1,24),(3,12),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L291 : SubRefuteFrom 426086425 (inpA 4095) 6 := prove_submatAS (target := 409239553) (ngoal := 16846872) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(419532825,6)]) (by decide +kernel) (bc L86 ball_nil) (by decide +kernel)
lemma L237 : SubRefuteFrom 834928689 (inpA 4095) 4 := transportA [(4,29),(4,24),(24,16),(16,3),(3,27),(16,23),(3,22),(16,21),(3,20),(16,19),(15,18),(3,17),(3,14),(3,1),(4,25),(3,5),(1,0),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L296 : SubRefuteFrom 971477049 (inpA 4095) 7 := prove_submatAS (target := 409239553) (ngoal := 562237496) (m60 := 0x7fffffffffffffff) (guard := 0x820820820) (binit := 0x8e28a2860) (lanes := [(426086425,7),(419532825,6),(10915881,5),(834928689,5),(971476992,5),(14909496,4)]) (by decide +kernel) (bc L291 (bc L86 (bc L295 (bc L237 (bc L271 (bc L261 ball_nil)))))) (by decide +kernel)
lemma L387 : SubRefuteFrom 11451115 (inpA 4095) 7 := transportA [(25,20),(26,19),(25,14),(14,13),(19,11),(19,22),(20,10),(19,21),(11,29),(10,28),(14,8),(13,27),(8,24),(11,17),(10,7),(9,16),(8,6),(7,15),(6,12),(2,4),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L296
lemma L388 : SubRefuteFrom 11451115 (inpA 2047) 7 := subRefuteFrom_mono (by decide +kernel) L387
abbrev LL389 : List (ℕ × ℕ) := [(13578291,7),(13372659,7),(11274987,7),(15445690,7),(15175737,7),(45771,6),(10915881,5),(11184810,5),(14909496,4),(10918464,4),(13110450,4),(11012778,4),(14913024,4),(174762,4),(11451115,8)]
abbrev II389 : List W := mkInpwA 15711995 7118977 LL389 (inpA 2047)
abbrev ff389 (k : ℕ) (s : St) : Bool := !noptF 15711995 7118977 8593018 0xffffffffffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev rr389 : List St := (II389.sublists.filter (fun l => reqIn 15711995 [] l && okRoot 0xffffffffffffffffffffffff 0x20820820820820820820820 0x219659659659248e28a28a2 9 l)).map (fun l => ⟨0, Nat.sub 0x219659659659248e28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc389 : checkNodeS 15711995 7118977 8593018 0xffffffffffffffffffffffff 0x20820820820820820820820 0x219659659659248e28a28a2 9 LL389 = true := by decide +kernel
def ok389 : List St := (rr389).flatMap (kidsL 15711995 0xffffffffffffffffffffffff 0x20820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os389_0 : ((ok389).take 85).all (ff389 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os389_1 : ((ok389).drop 85).all (ff389 8) = true := by decide +kernel
lemma os389 : (ok389).all (ff389 8) = true := all_first (ok389) (ff389 8) 85 os389_0 os389_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo389 : (rr389).all (ff389 9) = true := expand_refute 15711995 7118977 8593018 0xffffffffffffffffffffffff 0x20820820820820820820820 6 (rr389) (by decide +kernel) os389
lemma qq389 : RootFree 15711995 (inpA 2047) 9 [] := prove_rootFreeS cc389 (bc L372 (bc L373 (bc L374 (bc L375 (bc L258 (bc L376 (bc L377 (bc L378 (bc L262 (bc L380 (bc L382 (bc L384 (bc L340 (bc L386 (bc L388 ball_nil))))))))))))))) oo389
lemma L389 : SubRefuteFrom 15711995 (inpA 2047) 9 := subRefuteFrom_of_rootFree qq389
lemma L506 : SubRefuteFrom 63366475835 (inpA 2047) 9 := transportA [(10,9),(11,35),(11,7),(10,6),(9,34),(6,33),(7,32),(11,31),(10,30),(9,29),(6,28),(7,27),(11,26),(10,25),(9,24),(6,20),(7,14),(6,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L389
lemma L507 : SubRefuteFrom 63366475835 (inpA 2015) 9 := subRefuteFrom_mono (by decide +kernel) L506
lemma L479 : SubRefuteFrom 41886154791 (inpA 2015) 7 := transportA [(33,30),(30,34),(27,24),(27,21),(21,18),(24,17),(24,16),(18,15),(21,14),(18,22),(17,13),(16,12),(15,11),(14,10),(13,9),(12,8),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,29),(4,1),(3,0),(2,26),(1,25),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L486 : SubRefuteFrom 67662508095 (inpA 2015) 11 := prove_submatAS (target := 6449569793) (ngoal := 61212938302) (m60 := 0x7fffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x249238a1861) (lanes := [(66588500030,10),(31146233885,10),(63366475835,10),(50466058287,9),(41886154791,8),(13962104832,7),(49404182574,7)]) (by decide +kernel) (bc L529 (bc L18 (bc L507 (bc L478 (bc L479 (bc L6 (bc L483 ball_nil))))))) (by decide +kernel)
lemma L487 : SubRefuteFrom 67662508095 (inpA 2013) 11 := subRefuteFrom_mono (by decide +kernel) L486
lemma L484 : SubRefuteFrom 46182170667 (inpA 2047) 6 := transportA [(29,35),(29,24),(24,34),(24,28),(24,25),(29,33),(28,32),(25,31),(24,30),(25,27),(24,26),(21,18),(18,22),(18,19),(15,14),(15,11),(14,10),(10,9),(11,8),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,17),(4,1),(3,12),(2,0),(1,16),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L485 : SubRefuteFrom 46182170667 (inpA 2015) 6 := subRefuteFrom_mono (by decide +kernel) L484
lemma L498 : SubRefuteFrom 46903590912 (inpA 2047) 6 := transportA [(29,35),(29,25),(25,34),(29,28),(29,17),(28,33),(17,13),(25,32),(25,16),(24,12),(13,31),(13,19),(12,30),(19,22),(17,27),(16,26),(13,21),(12,20),(13,15),(12,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L499 : SubRefuteFrom 46903590912 (inpA 2015) 6 := subRefuteFrom_mono (by decide +kernel) L498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L511 : SubRefuteFrom 46903590955 (inpA 2015) 8 := prove_submatAS (target := 2284584961) (ngoal := 44619005994) (m60 := 0xfffffffffffffff) (guard := 0x20820) (binit := 0x21861) (lanes := [(46182170667,7),(46892318763,7),(46903590912,7)]) (by decide +kernel) (bc L485 (bc L490 (bc L499 ball_nil))) (by decide +kernel)
lemma L474 : SubRefuteFrom 50175934464 (inpA 2015) 7 := transportA [(33,34),(27,28),(21,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L468
lemma L518 : SubRefuteFrom 42540466176 (inpA 2015) 6 := transportA [(17,35),(17,34),(13,16),(15,5),(17,33),(16,32),(17,1),(16,3),(16,4),(15,29),(5,31),(13,30),(4,25),(3,27),(1,28),(17,26),(16,24),(15,23),(5,22),(13,21),(4,20),(3,19),(1,18),(5,14),(4,12),(3,11),(1,10),(5,9),(4,8),(3,7),(1,6),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L519 : SubRefuteFrom 51266715695 (inpA 2015) 10 := prove_submatAS (target := 6579552257) (ngoal := 44687163438) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238e38a2861) (lanes := [(14180155405,9),(46903590955,9),(50175934464,8),(41886154791,8),(46892318763,7),(49404182574,7),(42540466176,7)]) (by decide +kernel) (bc L22 (bc L511 (bc L474 (bc L479 (bc L490 (bc L483 (bc L518 ball_nil))))))) (by decide +kernel)
lemma L520 : SubRefuteFrom 51266715695 (inpA 2013) 10 := subRefuteFrom_mono (by decide +kernel) L519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L469 : SubRefuteFrom 58902405120 (inpA 2015) 8 := prove_submatAS (target := 6715613184) (ngoal := 52186791936) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902183936,8)]) (by decide +kernel) (bc L468 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L471 : SubRefuteFrom 67612434432 (inpA 2015) 8 := prove_submatAS (target := 6845145088) (ngoal := 60767289344) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(50164064256,8)]) (by decide +kernel) (bc L470 ball_nil) (by decide +kernel)
lemma L78 : SubRefuteFrom 19629416448 (inpA 4095) 3 := transportA [(26,34),(26,30),(26,32),(30,29),(29,28),(28,27),(27,24),(26,23),(24,33),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,15),(16,25),(15,14),(14,13),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L79 : SubRefuteFrom 28353601536 (inpA 4095) 5 := prove_submatAS (target := 2550177792) (ngoal := 25803423744) (m60 := 0xfffff) (guard := 32) (binit := 33) (lanes := [(19629416448,4)]) (by decide +kernel) (bc L78 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L82 : SubRefuteFrom 28353601562 (inpA 4095) 6 := prove_submatAS (target := 2550177792) (ngoal := 25803423770) (m60 := 0x7ffffffff) (guard := 0x20820) (binit := 0x22860) (lanes := [(28353601536,6),(436314138,5),(27917393946,4)]) (by decide +kernel) (bc L79 (bc L80 (bc L81 ball_nil))) (by decide +kernel)
lemma L341 : SubRefuteFrom 973319808 (inpA 4095) 6 := transportA [(32,29),(30,26),(30,24),(29,1),(24,31),(26,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,14),(17,3),(3,33),(14,12),(13,27),(12,11),(11,4),(1,34),(3,16),(1,10),(4,28),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L337 : SubRefuteFrom 715655808 (inpA 4095) 4 := transportA [(4,29),(4,28),(4,16),(4,3),(4,23),(16,27),(4,22),(16,15),(15,21),(4,20),(16,19),(15,18),(4,17),(4,14),(1,11),(3,25),(1,10),(4,13),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L120 : SubRefuteFrom 436315776 (inpA 4095) 5 := transportA [(32,29),(29,26),(30,24),(29,23),(23,31),(26,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,14),(18,12),(17,11),(12,33),(14,10),(13,27),(12,9),(11,8),(10,34),(9,16),(8,7),(7,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L79
lemma L76 : SubRefuteFrom 419430425 (inpA 4095) 3 := transportA [(29,28),(30,24),(29,23),(28,32),(23,31),(24,33),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,26),(3,25),(2,1),(1,0),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L307 : SubRefuteFrom 425984025 (inpA 4095) 4 := prove_submatAS (target := 409206785) (ngoal := 16777240) (m60 := 0x3ffff) (guard := 32) (binit := 32) (lanes := [(419430425,4)]) (by decide +kernel) (bc L76 ball_nil) (by decide +kernel)
lemma L342 : SubRefuteFrom 443025024 (inpA 4095) 4 := transportA [(24,25),(18,19),(4,10),(4,0),(3,9),(0,8),(4,7),(3,6),(0,5),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L343 : SubRefuteFrom 443131520 (inpA 4095) 6 := prove_submatAS (target := 409510016) (ngoal := 33621504) (m60 := 0xffffffff) (guard := 2080) (binit := 2144) (lanes := [(436315776,6),(443025024,5)]) (by decide +kernel) (bc L120 (bc L342 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L344 : SubRefuteFrom 988524160 (inpA 4095) 7 := prove_submatAS (target := 409510016) (ngoal := 579014144) (m60 := 0xffffffffffffffff) (guard := 0x820820) (binit := 0x8228a0) (lanes := [(973319808,7),(715655808,5),(852172800,5),(443131520,7)]) (by decide +kernel) (bc L341 (bc L337 (bc L254 (bc L343 ball_nil)))) (by decide +kernel)
lemma L472 : SubRefuteFrom 63265546240 (inpA 4095) 7 := transportA [(11,35),(11,7),(10,34),(9,33),(7,32),(11,31),(10,30),(9,26),(7,24),(11,20),(10,18),(9,14),(7,12),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L344
lemma L473 : SubRefuteFrom 63265546240 (inpA 2015) 7 := subRefuteFrom_mono (by decide +kernel) L472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L475 : SubRefuteFrom 67628687360 (inpA 2015) 10 := prove_submatAS (target := 6851960832) (ngoal := 60776726528) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820) (binit := 0x8a28618e3) (lanes := [(30534647808,7),(30072225792,7),(58902405120,9),(67612434432,9),(63265546240,8),(50175934464,8)]) (by decide +kernel) (bc L3 (bc L4 (bc L469 (bc L471 (bc L473 (bc L474 ball_nil)))))) (by decide +kernel)
lemma L640 : SubRefuteFrom 67628687360 (inpA 2013) 10 := subRefuteFrom_mono (by decide +kernel) L475
lemma L530 : SubRefuteFrom 66588500030 (inpA 2013) 9 := subRefuteFrom_mono (by decide +kernel) L529
lemma L743 : SubRefuteFrom 46903590955 (inpA 2013) 8 := subRefuteFrom_mono (by decide +kernel) L511
lemma L642 : SubRefuteFrom 22906404885 (inpA 2013) 8 := subRefuteFrom_mono (by decide +kernel) L21
lemma L512 : SubRefuteFrom 55629840435 (inpA 2015) 8 := transportA [(33,34),(27,28),(21,22),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L511
lemma L645 : SubRefuteFrom 55629840435 (inpA 2013) 8 := subRefuteFrom_mono (by decide +kernel) L512
lemma L648 : SubRefuteFrom 22906490880 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L24
lemma L647 : SubRefuteFrom 41886154791 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L479
lemma L636 : SubRefuteFrom 30072225820 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L23
lemma L920 : SubRefuteFrom 988524160 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L344
lemma L646 : SubRefuteFrom 58902183936 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L468
lemma L635 : SubRefuteFrom 50175934464 (inpA 2013) 7 := subRefuteFrom_mono (by decide +kernel) L474
lemma L637 : SubRefuteFrom 57996214326 (inpA 2013) 6 := subRefuteFrom_mono (by decide +kernel) L480
lemma L496 : SubRefuteFrom 55629840384 (inpA 2047) 6 := transportA [(29,35),(25,34),(29,17),(28,13),(17,33),(25,32),(25,16),(24,12),(13,31),(12,30),(19,22),(17,27),(16,26),(13,21),(12,20),(13,15),(12,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L649 : SubRefuteFrom 55629840384 (inpA 2013) 6 := subRefuteFrom_mono (by decide +kernel) L496
lemma L751 : SubRefuteFrom 42540466176 (inpA 2013) 6 := subRefuteFrom_mono (by decide +kernel) L518
lemma L653 : SubRefuteFrom 46903590912 (inpA 2013) 6 := subRefuteFrom_mono (by decide +kernel) L498
lemma L650 : SubRefuteFrom 14180155392 (inpA 2013) 6 := subRefuteFrom_mono (by decide +kernel) L5
abbrev LL531 : List (ℕ × ℕ) := [(68702957631,12),(31632773149,12),(67662508095,12),(51266715695,11),(67628687360,11),(66588500030,10),(46903590955,9),(22906404885,9),(55629840435,9),(22906490880,8),(41886154791,8),(30072225820,8),(988524160,8),(58902183936,8),(50175934464,8),(57996214326,7),(55629840384,7),(42540466176,7),(46903590912,7),(14180155392,7)]
abbrev II531 : List W := mkInpwA 68719476735 6852223361 LL531 (inpA 2013)
abbrev ff531 (k : ℕ) (s : St) : Bool := !noptF 68719476735 6852223361 61867253374 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rr531 : List St := (II531.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 0x9a69a69a59659659649248e28a1861 13 l)).map (fun l => ⟨0, Nat.sub 0x9a69a69a59659659649248e28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc531 : checkNodeS 68719476735 6852223361 61867253374 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 0x9a69a69a59659659649248e28a1861 13 LL531 = true := by decide +kernel
def ok531 : List St := (rr531).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_0 : ((ok531).take 5).all (ff531 12) = true := by decide +kernel
def ok531_1 : List St := (((ok531).drop 5).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_1_0 : ((ok531_1).take 2).all (ff531 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_1_1 : (((ok531_1).drop 2).take 6).all (ff531 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_1_2 : ((ok531_1).drop 8).all (ff531 11) = true := by decide +kernel
lemma os531_1_all : (ok531_1).all (ff531 11) = true := all_first (ok531_1) (ff531 11) 2 os531_1_0 (all_next (ok531_1) (ff531 11) 2 6 os531_1_1 os531_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_1 : (((ok531).drop 5).take 1).all (ff531 12) = true := expand_refute 68719476735 6852223361 61867253374 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 9 (((ok531).drop 5).take 1) (by decide +kernel) os531_1_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os531_2 : ((ok531).drop 6).all (ff531 12) = true := by decide +kernel
lemma os531 : (ok531).all (ff531 12) = true := all_first (ok531) (ff531 12) 5 os531_0 (all_next (ok531) (ff531 12) 5 1 os531_1 os531_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo531 : (rr531).all (ff531 13) = true := expand_refute 68719476735 6852223361 61867253374 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820 10 (rr531) (by decide +kernel) os531
lemma L531 : RootFree 68719476735 (inpA 2013) 13 [] := prove_rootFreeS cc531 (bc L494 (bc L467 (bc L487 (bc L520 (bc L640 (bc L530 (bc L743 (bc L642 (bc L645 (bc L648 (bc L647 (bc L636 (bc L920 (bc L646 (bc L635 (bc L637 (bc L649 (bc L751 (bc L653 (bc L650 ball_nil)))))))))))))))))))) oo531
lemma L27 : SubRefuteFrom 3221225475 (inpA 2015) 3 := transportA [(31,30),(31,32),(30,33),(13,12),(13,11),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,1),(2,0),(1,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L29 : SubRefuteFrom 7518027783 (inpA 2015) 6 := prove_submatAS (target := 6443237377) (ngoal := 1074790406) (m60 := 0xfffff) (guard := 0x20820) (binit := 0x218a2) (lanes := [(3221225475,4),(5368709125,4),(7518027776,5)]) (by decide +kernel) (bc L27 (bc L14 (bc L28 ball_nil))) (by decide +kernel)
lemma L42 : SubRefuteFrom 23997186048 (inpA 2015) 6 := transportA [(30,34),(30,33),(0,28),(0,1),(1,27),(2,26),(1,18),(0,25),(18,24),(2,23),(1,22),(0,21),(2,17),(1,16),(0,15),(2,14),(1,13),(0,12),(2,11),(1,10),(0,9),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L29
lemma L48 : SubRefuteFrom 7635468288 (inpA 2015) 5 := transportA [(30,33),(2,26),(1,25),(3,24),(3,21),(2,23),(1,22),(3,18),(2,17),(1,16),(3,15),(2,14),(1,13),(3,12),(2,11),(1,10),(3,9),(2,8),(1,7),(3,6),(2,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L35
lemma L49 : SubRefuteFrom 23628087318 (inpA 2015) 5 := transportA [(33,34),(21,22),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L35
lemma L44 : SubRefuteFrom 19629342720 (inpA 2015) 3 := transportA [(33,34),(31,32),(15,28),(15,27),(15,14),(14,26),(15,25),(14,24),(15,23),(14,22),(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L50 : SubRefuteFrom 25087967255 (inpA 2015) 9 := prove_submatAS (target := 6715867137) (ngoal := 18372100118) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820) (binit := 0x259638e28a0) (lanes := [(22906404885,9),(7518027783,7),(23997186048,7),(7635468288,6),(23628087318,6),(3221225475,4),(19629342720,4)]) (by decide +kernel) (bc L21 (bc L29 (bc L42 (bc L48 (bc L49 (bc L27 (bc L44 ball_nil))))))) (by decide +kernel)
lemma L52 : SubRefuteFrom 16361717775 (inpA 2015) 9 := transportA [(33,34),(27,28),(21,22),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L30 : SubRefuteFrom 16110059535 (inpA 2015) 7 := prove_submatAS (target := 6445334529) (ngoal := 9664725006) (m60 := 0xfffffffff) (guard := 2080) (binit := 2080) (lanes := [(13962051597,7),(7518027783,7)]) (by decide +kernel) (bc L13 (bc L29 ball_nil)) (by decide +kernel)
lemma L53 : SubRefuteFrom 29444014107 (inpA 2015) 6 := transportA [(31,32),(25,26),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L19
lemma L54 : SubRefuteFrom 16361717760 (inpA 2015) 7 := transportA [(30,33),(0,3),(3,27),(2,26),(18,21),(1,25),(0,24),(3,23),(2,22),(1,17),(0,16),(3,15),(2,14),(1,13),(0,12),(3,11),(2,10),(1,9),(0,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L30
lemma L41 : SubRefuteFrom 15270936576 (inpA 2015) 6 := transportA [(30,33),(0,27),(2,26),(1,25),(0,18),(18,24),(2,23),(1,22),(0,21),(2,17),(1,16),(0,15),(2,14),(1,13),(0,12),(2,11),(1,10),(0,9),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L29
lemma L45 : SubRefuteFrom 10905190400 (inpA 2015) 3 := transportA [(31,32),(15,27),(15,14),(14,26),(15,25),(14,24),(15,23),(14,22),(15,21),(14,20),(15,19),(14,18),(15,17),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L55 : SubRefuteFrom 32723435520 (inpA 2015) 7 := prove_submatAS (target := 6851919872) (ngoal := 25871515648) (m60 := 0x7ffffffff) (guard := 0x20820820) (binit := 0x238e3820) (lanes := [(15270936576,7),(23997186048,7),(10905190400,4),(12888047616,4),(13086228480,4)]) (by decide +kernel) (bc L41 (bc L42 (bc L45 (bc L8 (bc L1 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L56 : SubRefuteFrom 33814216704 (inpA 2015) 8 := prove_submatAS (target := 6852182016) (ngoal := 26962034688) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(16361717760,8),(32723435520,8)]) (by decide +kernel) (bc L54 (bc L55 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L57 : SubRefuteFrom 32723435550 (inpA 2015) 8 := prove_submatAS (target := 6851919872) (ngoal := 25871515678) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32723435520,8)]) (by decide +kernel) (bc L55 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L58 : SubRefuteFrom 10907811850 (inpA 2015) 5 := prove_submatAS (target := 2284322816) (ngoal := 8623489034) (m60 := 65535) (guard := 32) (binit := 33) (lanes := [(10905190400,4)]) (by decide +kernel) (bc L45 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L59 : SubRefuteFrom 31625052160 (inpA 2015) 4 := prove_submatAS (target := 4697620480) (ngoal := 26927431680) (m60 := 32767) (guard := 32) (binit := 32) (lanes := [(13086228480,4)]) (by decide +kernel) (bc L1 ball_nil) (by decide +kernel)
lemma L61 : SubRefuteFrom 28353495040 (inpA 4095) 3 := transportA [(26,34),(26,32),(27,31),(26,28),(25,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L62 : SubRefuteFrom 32715571200 (inpA 4095) 4 := prove_submatAS (target := 6845104128) (ngoal := 25870467072) (m60 := 65535) (guard := 2080) (binit := 2080) (lanes := [(15267266560,4),(28353495040,4)]) (by decide +kernel) (bc L60 (bc L61 ball_nil)) (by decide +kernel)
lemma L63 : SubRefuteFrom 32715571200 (inpA 2015) 4 := subRefuteFrom_mono (by decide +kernel) L62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L64 : SubRefuteFrom 13086228492 (inpA 2015) 4 := prove_submatAS (target := 4429185024) (ngoal := 8657043468) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(13086228480,4)]) (by decide +kernel) (bc L1 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L65 : SubRefuteFrom 33814216735 (inpA 2015) 10 := prove_submatAS (target := 6852182017) (ngoal := 26962034718) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820) (binit := 0x9659648619638e2860) (lanes := [(16361717775,10),(22906404885,9),(16110059535,8),(29444014107,7),(31625052189,7),(15036055552,5),(33814216704,9),(32723435550,9),(10907811850,6),(31625052160,5),(32715571200,5),(13086228492,5)]) (by decide +kernel) (bc L52 (bc L21 (bc L30 (bc L53 (bc L19 (bc L34 (bc L56 (bc L57 (bc L58 (bc L59 (bc L63 (bc L64 ball_nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L51 : SubRefuteFrom 25088061463 (inpA 2015) 10 := prove_submatAS (target := 6715875329) (ngoal := 18372186134) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087967255,10)]) (by decide +kernel) (bc L50 ball_nil) (by decide +kernel)
lemma L40 : SubRefuteFrom 15267323904 (inpA 2015) 6 := transportA [(30,33),(0,27),(2,26),(1,25),(0,24),(2,23),(1,22),(0,21),(0,18),(2,20),(1,19),(0,15),(2,14),(1,13),(0,12),(2,11),(1,10),(0,9),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L29
lemma L43 : SubRefuteFrom 21815623680 (inpA 2015) 4 := transportA [(33,34),(27,28),(21,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L46 : SubRefuteFrom 32723558400 (inpA 2015) 9 := prove_submatAS (target := 6851960832) (ngoal := 25871597568) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820820) (binit := 0x259659228a28a1) (lanes := [(32220241920,8),(30534647808,7),(15267323904,7),(15270936576,7),(23997186048,7),(21815623680,5),(19629342720,4),(10905190400,4),(13086228480,4)]) (by decide +kernel) (bc L39 (bc L3 (bc L40 (bc L41 (bc L42 (bc L43 (bc L44 (bc L45 (bc L1 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L47 : SubRefuteFrom 32723558430 (inpA 2015) 10 := prove_submatAS (target := 6851960832) (ngoal := 25871597598) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32723558400,10)]) (by decide +kernel) (bc L46 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L31 : SubRefuteFrom 7518056455 (inpA 2015) 7 := prove_submatAS (target := 6443245569) (ngoal := 1074810886) (m60 := 0xfffffffff) (guard := 32) (binit := 32) (lanes := [(7518027783,7)]) (by decide +kernel) (bc L29 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L36 : SubRefuteFrom 7518056448 (inpA 2015) 5 := prove_submatAS (target := 6443245568) (ngoal := 1074810880) (m60 := 0xfffff) (guard := 32) (binit := 32) (lanes := [(7518027776,5)]) (by decide +kernel) (bc L28 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L37 : SubRefuteFrom 16110120975 (inpA 2015) 9 := prove_submatAS (target := 6445375489) (ngoal := 9664745486) (m60 := 0xffffffffffffffff) (guard := 0x820820820820) (binit := 0x9238e1861960) (lanes := [(13962104845,9),(3221225475,4),(16110059535,8),(7518056455,8),(16110120960,8),(15036055566,6),(7518056448,6),(15032442880,5)]) (by decide +kernel) (bc L16 (bc L27 (bc L30 (bc L31 (bc L33 (bc L35 (bc L36 (bc L32 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L38 : SubRefuteFrom 33294250015 (inpA 2015) 10 := prove_submatAS (target := 6449569793) (ngoal := 26844680222) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(31146233885,10),(16110120975,10)]) (by decide +kernel) (bc L18 (bc L37 ball_nil)) (by decide +kernel)
lemma L66 : SubRefuteFrom 12888096768 (inpA 2015) 4 := transportA [(25,23),(24,22),(23,19),(22,18),(19,27),(18,26),(19,17),(18,16),(17,15),(16,14),(15,21),(14,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L67 : SubRefuteFrom 16357847040 (inpA 2015) 7 := prove_submatAS (target := 6576709632) (ngoal := 9781137408) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(15267323904,7)]) (by decide +kernel) (bc L40 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L68 : SubRefuteFrom 7635496960 (inpA 2015) 6 := prove_submatAS (target := 6443245568) (ngoal := 1192251392) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(7518056448,6)]) (by decide +kernel) (bc L36 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L69 : SubRefuteFrom 10907852800 (inpA 2015) 5 := prove_submatAS (target := 2284363776) (ngoal := 8623489024) (m60 := 4095) (guard := 32) (binit := 33) (lanes := [(10905190400,4)]) (by decide +kernel) (bc L45 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L70 : SubRefuteFrom 16361779200 (inpA 2015) 9 := prove_submatAS (target := 6579593216) (ngoal := 9782185984) (m60 := 0xffffffffffffffff) (guard := 0x820820820820820) (binit := 0x8e28659248e28a1) (lanes := [(16110120960,8),(15270936576,7),(14180155392,7),(5453926400,6),(15036055552,5),(12888096768,5),(13086228480,4),(16357847040,8),(7635496960,7),(10907852800,6)]) (by decide +kernel) (bc L33 (bc L41 (bc L5 (bc L25 (bc L34 (bc L66 (bc L1 (bc L67 (bc L68 (bc L69 ball_nil)))))))))) (by decide +kernel)
lemma L71 : SubRefuteFrom 25087967232 (inpA 2015) 7 := transportA [(30,34),(30,33),(0,28),(0,3),(3,27),(2,18),(18,26),(18,21),(1,25),(0,24),(3,23),(2,22),(1,17),(0,16),(3,15),(2,14),(1,13),(0,12),(3,11),(2,10),(1,9),(0,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L72 : SubRefuteFrom 25088061440 (inpA 2015) 8 := prove_submatAS (target := 6715875328) (ngoal := 18372186112) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087967232,8)]) (by decide +kernel) (bc L71 ball_nil) (by decide +kernel)
lemma L77 : SubRefuteFrom 3221237763 (inpA 4095) 3 := transportA [(29,32),(30,26),(29,28),(28,24),(26,23),(26,22),(24,21),(24,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,12),(15,11),(14,10),(13,31),(12,25),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,1),(2,0),(1,33),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L83 : SubRefuteFrom 29444124672 (inpA 4095) 6 := transportA [(4,30),(28,31),(4,29),(4,1),(1,26),(4,24),(1,23),(4,22),(1,21),(4,20),(1,19),(16,33),(4,18),(13,27),(1,17),(4,14),(3,12),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L87 : SubRefuteFrom 11811205131 (inpA 4095) 5 := transportA [(25,33),(25,27),(27,24),(24,32),(25,31),(27,30),(24,29),(25,28),(24,26),(13,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L88 : SubRefuteFrom 29444124699 (inpA 4095) 8 := prove_submatAS (target := 2550177793) (ngoal := 26893946906) (m60 := 0xfffffffffffffff) (guard := 0x20820820820820) (binit := 0x228a2861924924) (lanes := [(419430425,4),(3221237763,4),(19629416448,4),(28353495040,4),(28353601562,7),(29444124672,7),(184594443,6),(419532825,6),(11811205131,6)]) (by decide +kernel) (bc L76 (bc L77 (bc L78 (bc L61 (bc L82 (bc L83 (bc L85 (bc L86 (bc L87 ball_nil))))))))) (by decide +kernel)
lemma L89 : SubRefuteFrom 29444124699 (inpA 2015) 8 := subRefuteFrom_mono (by decide +kernel) L88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L73 : SubRefuteFrom 32220241950 (inpA 2015) 8 := prove_submatAS (target := 6449307648) (ngoal := 25770934302) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32220241920,8)]) (by decide +kernel) (bc L39 ball_nil) (by decide +kernel)
lemma L74 : SubRefuteFrom 30534647836 (inpA 2015) 7 := transportA [(22,28),(21,27),(20,26),(22,25),(21,24),(20,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L75 : SubRefuteFrom 32715694110 (inpA 2015) 8 := prove_submatAS (target := 6845145088) (ngoal := 25870549022) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(30534647836,8),(15267323904,7)]) (by decide +kernel) (bc L74 (bc L40 ball_nil)) (by decide +kernel)
lemma L93 : SubRefuteFrom 10905231370 (inpA 2015) 5 := transportA [(20,18),(18,17),(18,16),(17,15),(16,14),(15,21),(14,13),(13,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L94 : SubRefuteFrom 10907852810 (inpA 2015) 6 := prove_submatAS (target := 2284363776) (ngoal := 8623489034) (m60 := 0xffffff) (guard := 32) (binit := 32) (lanes := [(10905231370,6)]) (by decide +kernel) (bc L93 ball_nil) (by decide +kernel)
abbrev LL104 : List (ℕ × ℕ) := [(31632773149,12),(33814216735,11),(25088061463,11),(32723558430,11),(33294250015,11),(16361779200,10),(25088061440,9),(29444124699,9),(32220241950,9),(32715694110,9),(16357847040,8),(10907852810,7),(7635496960,7),(15036055566,6),(15032442880,5),(19629342720,4),(3221225475,4)]
abbrev II104 : List W := mkInpwA 33814343711 6852222977 LL104 (inpA 2015)
abbrev ff104 (k : ℕ) (s : St) : Bool := !noptF 33814343711 6852222977 26962120734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 k s.ls s.pz s.ws
abbrev rr104 : List St := (II104.sublists.filter (fun l => reqIn 33814343711 [] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x28a279a59648e38e38a1861860 12 l)).map (fun l => ⟨0, Nat.sub 0x28a279a59648e38e38a1861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc104 : checkNodeS 33814343711 6852222977 26962120734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x28a279a59648e38e38a1861860 12 LL104 = true := by decide +kernel
def ok104 : List St := (rr104).flatMap (kidsL 33814343711 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os104_0 : ((ok104).take 8).all (ff104 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os104_1 : ((ok104).drop 8).all (ff104 11) = true := by decide +kernel
lemma os104 : (ok104).all (ff104 11) = true := all_first (ok104) (ff104 11) 8 os104_0 os104_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo104 : (rr104).all (ff104 12) = true := expand_refute 33814343711 6852222977 26962120734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9 (rr104) (by decide +kernel) os104
lemma qq104 : RootFree 33814343711 (inpA 2015) 12 [] := prove_rootFreeS cc104 (bc L26 (bc L65 (bc L51 (bc L47 (bc L38 (bc L70 (bc L72 (bc L89 (bc L73 (bc L75 (bc L67 (bc L94 (bc L68 (bc L35 (bc L32 (bc L44 (bc L27 ball_nil))))))))))))))))) oo104
lemma L104 : SubRefuteFrom 33814343711 (inpA 2015) 12 := subRefuteFrom_of_rootFree qq104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L466 : RootFree 68719476735 (inpA 2015) 13 [4032] := prove_rootFreeS (target := 6852223361) (ngoal := 61867253374) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33814343711,13)]) (by decide +kernel) (bc L104 ball_nil) (by decide +kernel)
lemma L532 : RootFree 68719476735 (inpA 2015) 13 [] := rootFree_split 4032 (by decide +kernel) L531 L466
lemma L533 : SubRefuteFrom 68719476735 (inpA 2015) 13 := subRefuteFrom_of_rootFree L532
lemma L534 : RootFree 68719476735 (inpA 2015) 13 [] := rootFree_of_subRefuteFrom [] L533
lemma L105 : SubRefuteFrom 528349151 (inpA 4093) 12 := transportA [(29,23),(23,17),(17,11),(11,10),(29,9),(23,8),(17,7),(11,6),(10,34),(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L104
lemma L458 : SubRefuteFrom 528349151 (inpA 2045) 12 := subRefuteFrom_mono (by decide +kernel) L105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L459 : RootFree 1073741823 (inpA 2045) 12 [] := prove_rootFreeS (target := 409772417) (ngoal := 663969406) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(528349151,13)]) (by decide +kernel) (bc L458 ball_nil) (by decide +kernel)
lemma L150 : SubRefuteFrom 29127 (inpA 4095) 5 := transportA [(26,23),(22,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,14),(17,11),(16,10),(10,9),(14,25),(11,27),(9,24),(11,8),(10,7),(9,6),(8,13),(7,15),(6,12),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L221 : SubRefuteFrom 369190272 (inpA 4095) 5 := transportA [(0,28),(1,26),(1,24),(1,16),(3,25),(0,27),(3,14),(3,12),(3,10),(0,13),(1,15),(3,9),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L222 : SubRefuteFrom 302064768 (inpA 4095) 3 := transportA [(30,29),(30,24),(29,23),(28,27),(27,22),(24,21),(23,33),(24,20),(23,19),(22,18),(21,17),(20,16),(19,15),(18,14),(17,13),(16,26),(15,12),(14,11),(13,32),(12,10),(11,9),(10,25),(9,8),(8,7),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L223 : SubRefuteFrom 12483 (inpA 4095) 3 := transportA [(29,28),(30,24),(29,23),(28,22),(24,21),(24,20),(22,19),(24,18),(23,17),(22,16),(21,15),(20,14),(19,13),(18,12),(17,11),(16,10),(15,9),(14,8),(13,32),(12,26),(11,7),(10,6),(9,5),(8,4),(7,31),(6,25),(5,3),(4,2),(3,1),(2,0),(1,33),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L110 : SubRefuteFrom 119275975 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,23),(23,22),(26,4),(22,3),(24,1),(23,20),(22,19),(21,18),(20,16),(19,15),(18,13),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,6),(8,28),(7,27),(6,25),(4,2),(3,0),(2,34),(1,33),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L111 : SubRefuteFrom 374867350 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,23),(23,31),(24,22),(26,34),(22,33),(24,21),(23,20),(22,13),(21,19),(20,16),(19,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,25),(9,7),(8,28),(7,27),(1,2),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L224 : SubRefuteFrom 1835463 (inpA 4095) 5 := transportA [(32,29),(30,26),(30,24),(29,23),(24,22),(24,21),(26,20),(21,19),(24,18),(23,17),(22,14),(21,12),(20,33),(19,15),(18,27),(17,11),(15,9),(14,8),(12,6),(11,5),(10,4),(9,3),(8,31),(7,13),(6,25),(5,2),(4,1),(3,0),(2,34),(1,16),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L79
lemma L113 : SubRefuteFrom 5506389 (inpA 4095) 5 := transportA [(26,23),(23,22),(23,20),(22,27),(21,19),(20,3),(19,18),(18,15),(15,14),(14,11),(11,10),(11,8),(10,24),(9,7),(8,0),(7,6),(6,12),(3,25),(3,4),(1,2),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L115 : SubRefuteFrom 357827904 (inpA 4095) 5 := transportA [(27,28),(24,26),(24,25),(15,22),(15,21),(15,13),(12,20),(13,19),(15,18),(12,17),(13,16),(12,14),(3,10),(3,9),(3,1),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L114 : SubRefuteFrom 374867328 (inpA 4095) 5 := transportA [(32,29),(29,26),(30,24),(29,23),(23,31),(24,22),(26,34),(22,33),(24,21),(23,20),(22,13),(21,19),(20,16),(19,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,25),(9,7),(8,28),(7,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L79
lemma L122 : SubRefuteFrom 357826581 (inpA 4095) 4 := transportA [(26,4),(4,24),(24,16),(16,27),(16,22),(16,21),(3,20),(16,19),(15,18),(3,17),(3,14),(4,25),(3,2),(2,1),(1,0),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L225 : SubRefuteFrom 455 (inpA 4095) 3 := transportA [(30,24),(29,23),(28,22),(23,20),(22,19),(24,18),(23,17),(22,16),(21,15),(20,14),(19,13),(18,12),(17,11),(16,10),(15,9),(14,8),(13,7),(12,6),(11,5),(10,4),(9,3),(8,32),(7,31),(6,33),(5,2),(4,1),(3,0),(2,26),(1,25),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L226 : SubRefuteFrom 369100160 (inpA 4095) 3 := transportA [(30,28),(30,24),(29,23),(28,27),(27,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,33),(9,7),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L227 : SubRefuteFrom 391906775 (inpA 4095) 8 := prove_submatAS (target := 273416577) (ngoal := 118490198) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820820) (binit := 0x249238a28a2861) (lanes := [(119275975,7),(374867350,7),(1835463,6),(5506389,6),(357827904,6),(374867328,6),(357826581,5),(455,4),(369100160,4)]) (by decide +kernel) (bc L110 (bc L111 (bc L224 (bc L113 (bc L115 (bc L114 (bc L122 (bc L225 (bc L226 ball_nil))))))))) (by decide +kernel)
lemma L124 : SubRefuteFrom 1863687 (inpA 4095) 4 := transportA [(26,23),(24,22),(24,21),(23,20),(22,19),(21,18),(20,3),(19,27),(18,15),(15,14),(15,12),(14,4),(3,28),(12,16),(4,2),(3,0),(2,1),(1,25),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L123 : SubRefuteFrom 374956032 (inpA 4095) 4 := transportA [(26,4),(4,27),(4,22),(4,3),(3,21),(4,20),(16,25),(15,19),(4,1),(3,18),(1,17),(4,14),(3,12),(1,11),(4,10),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L228 : SubRefuteFrom 391999511 (inpA 4095) 7 := prove_submatAS (target := 273424385) (ngoal := 118575126) (m60 := 0xfffffffffffffff) (guard := 0x20820) (binit := 0x228a2) (lanes := [(1863687,5),(357826581,5),(374956032,5)]) (by decide +kernel) (bc L124 (bc L122 (bc L123 ball_nil))) (by decide +kernel)
lemma L229 : SubRefuteFrom 5768598 (inpA 4095) 4 := transportA [(26,23),(23,22),(24,21),(23,20),(22,28),(21,19),(20,25),(19,27),(14,11),(11,10),(12,9),(11,8),(10,16),(9,7),(8,13),(7,15),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L230 : SubRefuteFrom 5858710 (inpA 4095) 5 := prove_submatAS (target := 4727168) (ngoal := 1131542) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(5768598,5)]) (by decide +kernel) (bc L229 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L231 : SubRefuteFrom 392000983 (inpA 4095) 9 := prove_submatAS (target := 273424769) (ngoal := 118576214) (m60 := 0xffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238609658e3) (lanes := [(29127,6),(369190272,6),(302064768,4),(12483,4),(391906775,9),(391999511,8),(5858710,6)]) (by decide +kernel) (bc L150 (bc L221 (bc L222 (bc L223 (bc L227 (bc L228 (bc L230 ball_nil))))))) (by decide +kernel)
lemma L232 : SubRefuteFrom 869010675 (inpA 4095) 7 := transportA [(26,29),(26,27),(20,23),(20,21),(15,11),(11,10),(11,14),(10,16),(9,7),(8,6),(7,13),(6,12),(2,5),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L228
lemma L233 : SubRefuteFrom 920128896 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,4),(24,23),(26,34),(23,16),(24,22),(23,3),(22,27),(16,33),(16,20),(15,19),(16,18),(15,17),(4,12),(12,11),(11,1),(3,25),(3,10),(1,31),(4,13),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L234 : SubRefuteFrom 10226151 (inpA 4095) 6 := transportA [(32,30),(32,29),(29,26),(30,24),(29,23),(23,22),(24,21),(26,20),(24,18),(23,3),(22,17),(21,14),(20,33),(19,15),(18,27),(17,12),(15,10),(14,9),(12,8),(12,7),(11,1),(10,6),(9,5),(8,31),(7,13),(6,25),(5,4),(4,2),(3,0),(2,34),(1,16),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L235 : SubRefuteFrom 869010624 (inpA 4095) 5 := transportA [(4,29),(22,28),(22,10),(4,1),(22,19),(1,27),(10,26),(19,7),(7,25),(16,24),(4,23),(1,21),(13,18),(7,17),(10,20),(4,15),(7,12),(7,8),(1,14),(2,11),(4,9),(1,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L230
lemma L236 : SubRefuteFrom 13372659 (inpA 4095) 5 := transportA [(1,23),(1,21),(13,7),(13,18),(13,17),(13,12),(13,11),(12,9),(11,4),(9,16),(9,6),(7,22),(6,10),(5,2),(4,14),(2,0),(1,20),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L230
lemma L125 : SubRefuteFrom 119275968 (inpA 4095) 4 := transportA [(26,24),(26,4),(24,1),(16,15),(15,13),(13,20),(16,19),(15,18),(13,17),(13,14),(1,28),(4,27),(3,25),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L238 : SubRefuteFrom 851968050 (inpA 4095) 3 := transportA [(32,29),(30,27),(29,34),(28,31),(27,26),(26,25),(25,33),(16,23),(13,22),(16,15),(15,21),(13,20),(16,19),(15,18),(13,17),(13,14),(4,1),(1,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L240 : SubRefuteFrom 596377635 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,27),(29,4),(28,26),(27,25),(26,24),(25,34),(24,16),(4,1),(4,23),(4,22),(4,21),(16,31),(4,13),(13,20),(16,19),(4,18),(13,17),(13,14),(4,3),(4,5),(3,2),(2,0),(1,33),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L241 : SubRefuteFrom 12848241 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,1),(22,31),(21,20),(20,19),(19,18),(18,13),(1,14),(1,12),(14,11),(13,10),(12,9),(11,4),(10,34),(9,8),(8,7),(7,6),(6,16),(4,33),(3,5),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
abbrev LL242 : List (ℕ × ℕ) := [(391906775,9),(869010675,8),(920128896,7),(10226151,7),(357827904,6),(869010624,6),(13372659,6),(5506389,6),(119275968,5),(834928689,5),(5768598,5),(851968050,4),(834931776,4),(596377635,4),(12848241,4)]
abbrev II242 : List W := mkInpwA 937168375 273416577 LL242 (inpA 4095)
abbrev ff242 (k : ℕ) (s : St) : Bool := !noptF 937168375 273416577 663751798 0x7ffffffffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev rr242 : List St := (II242.sublists.filter (fun l => reqIn 937168375 [] l && okRoot 0x7ffffffffffffffffffffff 0x20820820820820820820820 0x259659649248e38e38a2860 9 l)).map (fun l => ⟨0, Nat.sub 0x259659649248e38e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc242 : checkNodeS 937168375 273416577 663751798 0x7ffffffffffffffffffffff 0x20820820820820820820820 0x259659649248e38e38a2860 9 LL242 = true := by decide +kernel
def ok242 : List St := (rr242).flatMap (kidsL 937168375 0x7ffffffffffffffffffffff 0x20820820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os242_0 : ((ok242).take 84).all (ff242 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os242_1 : ((ok242).drop 84).all (ff242 8) = true := by decide +kernel
lemma os242 : (ok242).all (ff242 8) = true := all_first (ok242) (ff242 8) 84 os242_0 os242_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo242 : (rr242).all (ff242 9) = true := expand_refute 937168375 273416577 663751798 0x7ffffffffffffffffffffff 0x20820820820820820820820 6 (rr242) (by decide +kernel) os242
lemma qq242 : RootFree 937168375 (inpA 4095) 9 [] := prove_rootFreeS cc242 (bc L227 (bc L232 (bc L233 (bc L234 (bc L115 (bc L235 (bc L236 (bc L113 (bc L125 (bc L237 (bc L229 (bc L238 (bc L239 (bc L240 (bc L241 ball_nil))))))))))))))) oo242
lemma L242 : SubRefuteFrom 937168375 (inpA 4095) 9 := subRefuteFrom_of_rootFree qq242
lemma L243 : SubRefuteFrom 869216307 (inpA 4095) 7 := transportA [(26,29),(26,27),(20,23),(20,21),(14,17),(14,15),(2,5),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L244 : SubRefuteFrom 869219571 (inpA 4095) 8 := prove_submatAS (target := 273424513) (ngoal := 595795058) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x820820) (binit := 0x924820) (lanes := [(869216307,8),(869010675,8),(302064768,4),(12483,4)]) (by decide +kernel) (bc L243 (bc L232 (bc L222 (bc L223 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L245 : SubRefuteFrom 937393655 (inpA 4095) 10 := prove_submatAS (target := 273424769) (ngoal := 663968886) (m60 := 0xffffffffffffffffffffffffffffffffff) (guard := 0x820820) (binit := 0x8a1820) (lanes := [(392000983,10),(937168375,10),(869219571,9),(869216307,8)]) (by decide +kernel) (bc L231 (bc L242 (bc L244 (bc L243 ball_nil)))) (by decide +kernel)
lemma L444 : SubRefuteFrom 937393655 (inpA 2039) 10 := subRefuteFrom_mono (by decide +kernel) L245
lemma L318 : SubRefuteFrom 869216307 (inpA 4094) 7 := subRefuteFrom_mono (by decide +kernel) L243
lemma L319 : SubRefuteFrom 419532825 (inpA 4094) 6 := transportA [(31,25),(30,24),(29,23),(24,22),(25,21),(24,26),(23,20),(22,19),(21,18),(20,17),(19,13),(18,12),(17,11),(12,10),(13,9),(12,14),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,34),(3,33),(2,1),(1,0),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
lemma L320 : SubRefuteFrom 184594443 (inpA 4094) 6 := transportA [(31,25),(30,24),(29,23),(25,16),(24,14),(23,20),(22,19),(21,18),(20,17),(19,13),(18,12),(17,11),(16,10),(15,27),(14,9),(13,28),(12,26),(11,8),(10,7),(9,6),(8,5),(7,4),(6,3),(5,2),(4,1),(3,33),(2,0),(1,34),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L321 : RootFree 1005563963 (inpA 4094) 9 [] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820) (binit := 0x228a1) (lanes := [(869216307,8),(419532825,7),(184594443,7)]) (by decide +kernel) (bc L318 (bc L319 (bc L320 ball_nil))) (by decide +kernel)
lemma L298 : SubRefuteFrom 732868651 (inpA 4095) 7 := transportA [(26,25),(25,16),(20,19),(19,22),(17,29),(16,14),(15,27),(14,13),(13,28),(12,24),(2,1),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L296
lemma L312 : SubRefuteFrom 732868651 (inpA 4091) 7 := subRefuteFrom_mono (by decide +kernel) L298
lemma L313 : SubRefuteFrom 971477049 (inpA 4091) 7 := subRefuteFrom_mono (by decide +kernel) L296
lemma L149 : SubRefuteFrom 419532825 (inpA 4091) 5 := subRefuteFrom_mono (by decide +kernel) L86
lemma L153 : SubRefuteFrom 436314112 (inpA 4091) 4 := transportA [(29,26),(28,18),(27,19),(26,25),(25,20),(20,17),(19,16),(18,15),(17,14),(16,30),(15,31),(14,13),(13,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L316 : SubRefuteFrom 12291 (inpA 4091) 3 := transportA [(31,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,13),(16,12),(11,10),(13,32),(12,33),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,1),(2,0),(1,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
lemma L154 : SubRefuteFrom 36873 (inpA 4091) 3 := transportA [(31,30),(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,16),(17,13),(16,12),(13,32),(13,10),(12,33),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,14),(2,1),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L317 : RootFree 1005563963 (inpA 4091) 9 [63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x9659238a2861) (lanes := [(732868651,8),(971477049,8),(855846963,7),(973316154,7),(419532825,6),(436314112,5),(12291,4),(36873,4)]) (by decide +kernel) (bc L312 (bc L313 (bc L314 (bc L315 (bc L149 (bc L153 (bc L316 (bc L154 ball_nil)))))))) (by decide +kernel)
lemma L289 : SubRefuteFrom 869216307 (inpA 4087) 7 := subRefuteFrom_mono (by decide +kernel) L243
lemma L290 : SubRefuteFrom 852172800 (inpA 4087) 4 := subRefuteFrom_mono (by decide +kernel) L254
lemma L292 : SubRefuteFrom 187478027 (inpA 4095) 6 := transportA [(26,25),(25,16),(20,19),(19,22),(16,14),(15,27),(14,13),(13,28),(12,24),(2,1),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L293 : SubRefuteFrom 460173339 (inpA 4095) 7 := prove_submatAS (target := 409772033) (ngoal := 50401306) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(426086425,7),(187478027,7)]) (by decide +kernel) (bc L291 (bc L292 ball_nil)) (by decide +kernel)
lemma L294 : SubRefuteFrom 460173339 (inpA 4087) 7 := subRefuteFrom_mono (by decide +kernel) L293
lemma L297 : SubRefuteFrom 971477049 (inpA 4087) 7 := subRefuteFrom_mono (by decide +kernel) L296
lemma L299 : SubRefuteFrom 732868651 (inpA 4087) 7 := subRefuteFrom_mono (by decide +kernel) L298
lemma L300 : SubRefuteFrom 869216256 (inpA 4095) 5 := transportA [(4,22),(22,29),(4,28),(22,10),(4,16),(4,1),(22,19),(10,27),(16,26),(19,7),(4,13),(13,2),(16,20),(7,25),(1,24),(13,8),(1,14),(2,23),(10,21),(4,18),(8,17),(7,15),(1,12),(2,11),(4,9),(1,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L301 : SubRefuteFrom 1005563904 (inpA 4095) 6 := prove_submatAS (target := 409772032) (ngoal := 595791872) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(869216256,6)]) (by decide +kernel) (bc L300 ball_nil) (by decide +kernel)
lemma L302 : SubRefuteFrom 1005563904 (inpA 4087) 6 := subRefuteFrom_mono (by decide +kernel) L301
lemma L303 : SubRefuteFrom 732692523 (inpA 4095) 5 := transportA [(4,29),(4,28),(16,10),(22,27),(1,19),(4,26),(19,13),(13,7),(10,25),(16,24),(7,23),(1,21),(13,18),(10,17),(7,15),(10,12),(7,11),(7,9),(7,6),(6,5),(5,2),(4,3),(3,20),(2,0),(1,14),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L230
lemma L304 : SubRefuteFrom 732692523 (inpA 4087) 5 := subRefuteFrom_mono (by decide +kernel) L303
lemma L305 : SubRefuteFrom 15175737 (inpA 4095) 5 := transportA [(1,13),(13,23),(19,21),(13,7),(13,4),(1,22),(4,18),(13,17),(1,15),(10,12),(1,11),(1,9),(7,6),(6,5),(5,2),(4,14),(2,20),(2,3),(1,0),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L230
lemma L306 : SubRefuteFrom 15175737 (inpA 4087) 5 := subRefuteFrom_mono (by decide +kernel) L305
lemma L308 : SubRefuteFrom 425984025 (inpA 4087) 4 := subRefuteFrom_mono (by decide +kernel) L307
lemma L309 : SubRefuteFrom 2928651 (inpA 4095) 4 := transportA [(26,25),(26,23),(25,20),(23,19),(23,17),(19,16),(19,22),(20,15),(19,21),(17,14),(16,13),(15,28),(14,12),(13,27),(12,24),(2,4),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L307
lemma L310 : SubRefuteFrom 2928651 (inpA 4087) 4 := subRefuteFrom_mono (by decide +kernel) L309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L311 : RootFree 1005563963 (inpA 4087) 9 [258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9248e38a1861921) (lanes := [(869216307,8),(852172800,5),(460173339,8),(971477049,8),(732868651,8),(1005563904,7),(732692523,6),(15175737,6),(425984025,5),(2928651,5)]) (by decide +kernel) (bc L289 (bc L290 (bc L294 (bc L297 (bc L299 (bc L302 (bc L304 (bc L306 (bc L308 (bc L310 ball_nil)))))))))) (by decide +kernel)
lemma L575 : SubRefuteFrom 971477049 (inpA 4079) 7 := subRefuteFrom_mono (by decide +kernel) L296
lemma L576 : SubRefuteFrom 732868651 (inpA 4079) 7 := subRefuteFrom_mono (by decide +kernel) L298
lemma L283 : SubRefuteFrom 973316154 (inpA 4079) 6 := transportA [(30,29),(30,26),(29,34),(28,32),(27,31),(26,25),(25,33),(16,14),(14,17),(13,15),(4,2),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L103
lemma L285 : SubRefuteFrom 855846963 (inpA 4079) 6 := transportA [(31,29),(31,27),(29,34),(28,32),(27,25),(26,24),(25,33),(24,30),(16,14),(14,17),(14,13),(13,15),(4,2),(2,5),(2,1),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L17
lemma L286 : SubRefuteFrom 184594443 (inpA 4079) 5 := subRefuteFrom_mono (by decide +kernel) L85
lemma L186 : SubRefuteFrom 436314112 (inpA 4079) 4 := transportA [(29,28),(29,27),(29,26),(28,32),(27,31),(26,25),(25,30),(17,16),(17,15),(17,14),(16,20),(15,19),(14,13),(13,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L287 : SubRefuteFrom 285212689 (inpA 4079) 3 := transportA [(31,29),(30,28),(29,27),(28,32),(27,26),(26,25),(25,24),(24,33),(13,11),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,14),(3,2),(2,1),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
lemma L187 : SubRefuteFrom 150994953 (inpA 4079) 3 := transportA [(31,30),(31,29),(30,28),(29,27),(28,26),(27,32),(26,25),(25,24),(24,33),(13,12),(13,11),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,2),(3,14),(2,1),(1,0),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L288 : RootFree 1005563963 (inpA 4079) 9 [16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x9659238a2861) (lanes := [(971477049,8),(732868651,8),(973316154,7),(855846963,7),(184594443,6),(436314112,5),(285212689,4),(150994953,4)]) (by decide +kernel) (bc L575 (bc L576 (bc L283 (bc L285 (bc L286 (bc L186 (bc L287 (bc L187 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L282 : RootFree 1005563963 (inpA 4031) 9 [1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma L280 : SubRefuteFrom 869216307 (inpA 3967) 7 := subRefuteFrom_mono (by decide +kernel) L243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L281 : RootFree 1005563963 (inpA 3967) 9 [1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(869216307,8)]) (by decide +kernel) (bc L280 ball_nil) (by decide +kernel)
lemma L276 : SubRefuteFrom 419532825 (inpA 3583) 5 := subRefuteFrom_mono (by decide +kernel) L86
lemma L277 : SubRefuteFrom 184594443 (inpA 3583) 5 := subRefuteFrom_mono (by decide +kernel) L85
lemma L278 : SubRefuteFrom 436314138 (inpA 3583) 4 := subRefuteFrom_mono (by decide +kernel) L80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L279 : RootFree 1005563963 (inpA 3583) 9 [2181570690,1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820) (binit := 0x248e3) (lanes := [(419532825,6),(184594443,6),(436314138,5)]) (by decide +kernel) (bc L276 (bc L277 (bc L278 ball_nil))) (by decide +kernel)
lemma L274 : SubRefuteFrom 869216307 (inpA 3071) 7 := subRefuteFrom_mono (by decide +kernel) L243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L275 : RootFree 1005563963 (inpA 3071) 9 [8726282760,2181570690,1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(869216307,8)]) (by decide +kernel) (bc L274 ball_nil) (by decide +kernel)
lemma L248 : SubRefuteFrom 436314138 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L80
lemma L249 : SubRefuteFrom 851968050 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L238
lemma L257 : SubRefuteFrom 732692523 (inpA 2047) 6 := transportA [(27,28),(24,25),(21,22),(18,19),(15,14),(15,11),(14,10),(10,9),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,17),(4,1),(3,16),(2,0),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L259 : SubRefuteFrom 453095451 (inpA 4095) 6 := prove_submatAS (target := 402694145) (ngoal := 50401306) (m60 := 0x7ffffffff) (guard := 2080) (binit := 2080) (lanes := [(184594443,6),(419532825,6)]) (by decide +kernel) (bc L85 (bc L86 ball_nil)) (by decide +kernel)
lemma L260 : SubRefuteFrom 453095451 (inpA 2047) 6 := subRefuteFrom_mono (by decide +kernel) L259
lemma L263 : SubRefuteFrom 715653162 (inpA 4095) 3 := transportA [(32,29),(30,28),(30,27),(29,34),(28,26),(27,31),(26,25),(25,33),(16,23),(16,13),(13,22),(16,15),(15,21),(13,20),(16,19),(15,18),(13,17),(13,14),(4,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L264 : SubRefuteFrom 715653162 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L265 : SubRefuteFrom 988520506 (inpA 2047) 6 := prove_submatAS (target := 409509888) (ngoal := 579010618) (m60 := 0x7fffffffffffffff) (guard := 0x820820) (binit := 0x8a2861) (lanes := [(436314138,5),(852172800,5),(14909496,4),(715653162,4)]) (by decide +kernel) (bc L248 (bc L255 (bc L262 (bc L264 ball_nil)))) (by decide +kernel)
lemma L267 : SubRefuteFrom 732868608 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L266
lemma L268 : SubRefuteFrom 13312050 (inpA 4095) 3 := transportA [(32,30),(32,29),(30,28),(30,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,16),(22,15),(21,20),(20,19),(19,13),(15,34),(16,33),(15,17),(13,31),(4,3),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L81
lemma L269 : SubRefuteFrom 13312050 (inpA 2047) 3 := subRefuteFrom_mono (by decide +kernel) L268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L270 : SubRefuteFrom 15441978 (inpA 2047) 4 := prove_submatAS (target := 6856704) (ngoal := 8585274) (m60 := 0x7ffffffff) (guard := 32) (binit := 32) (lanes := [(13312050,4)]) (by decide +kernel) (bc L269 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L273 : RootFree 1005563963 (inpA 2047) 9 [17452565520,8726282760,2181570690,1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9249228a28a2964) (lanes := [(436314138,5),(851968050,4),(869216256,7),(732692523,7),(15175737,7),(453095451,7),(988520506,7),(732868608,5),(15441978,5),(971476992,5)]) (by decide +kernel) (bc L248 (bc L249 (bc L256 (bc L257 (bc L258 (bc L260 (bc L265 (bc L267 (bc L270 (bc L272 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L247 : RootFree 1005563963 (inpA 4095) 9 [34905131040,17452565520,8726282760,2181570690,1090785345,1056964608,16515072,258048,63] := prove_rootFreeS (target := 409772033) (ngoal := 595791930) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820) (binit := 0x922861861) (lanes := [(971477049,8),(732868651,8),(869216307,8),(460173339,8),(453095451,7),(436314138,5)]) (by decide +kernel) (bc L296 (bc L298 (bc L243 (bc L293 (bc L259 (bc L80 ball_nil)))))) (by decide +kernel)
lemma L322 : RootFree 1005563963 (inpA 4095) 9 [17452565520,8726282760,2181570690,1090785345,1056964608,16515072,258048,63] := rootFree_split 34905131040 (by decide +kernel) L273 L247
lemma L323 : RootFree 1005563963 (inpA 4095) 9 [8726282760,2181570690,1090785345,1056964608,16515072,258048,63] := rootFree_split 17452565520 (by decide +kernel) L275 L322
lemma L324 : RootFree 1005563963 (inpA 4095) 9 [2181570690,1090785345,1056964608,16515072,258048,63] := rootFree_split 8726282760 (by decide +kernel) L279 L323
lemma L325 : RootFree 1005563963 (inpA 4095) 9 [1090785345,1056964608,16515072,258048,63] := rootFree_split 2181570690 (by decide +kernel) L281 L324
lemma L326 : RootFree 1005563963 (inpA 4095) 9 [1056964608,16515072,258048,63] := rootFree_split 1090785345 (by decide +kernel) L282 L325
lemma L327 : RootFree 1005563963 (inpA 4095) 9 [16515072,258048,63] := rootFree_split 1056964608 (by decide +kernel) L288 L326
lemma L328 : RootFree 1005563963 (inpA 4095) 9 [258048,63] := rootFree_split 16515072 (by decide +kernel) L311 L327
lemma L329 : RootFree 1005563963 (inpA 4095) 9 [63] := rootFree_split 258048 (by decide +kernel) L317 L328
lemma L330 : RootFree 1005563963 (inpA 4095) 9 [] := rootFree_split 63 (by decide +kernel) L321 L329
lemma L331 : SubRefuteFrom 1005563963 (inpA 4095) 9 := subRefuteFrom_of_rootFree L330
lemma L445 : SubRefuteFrom 1005563963 (inpA 2039) 9 := subRefuteFrom_mono (by decide +kernel) L331
lemma L446 : SubRefuteFrom 15711995 (inpA 2039) 9 := subRefuteFrom_mono (by decide +kernel) L389
lemma L370 : SubRefuteFrom 800852975 (inpA 4095) 9 := transportA [(27,28),(21,22),(9,10),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L242
lemma L447 : SubRefuteFrom 800852975 (inpA 2039) 9 := subRefuteFrom_mono (by decide +kernel) L370
lemma L333 : SubRefuteFrom 869010624 (inpA 2047) 6 := transportA [(15,11),(14,10),(11,17),(10,16),(9,7),(8,6),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L334 : SubRefuteFrom 732695232 (inpA 2047) 6 := transportA [(27,28),(21,22),(15,11),(14,10),(10,9),(11,17),(10,7),(9,16),(8,6),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L335 : SubRefuteFrom 704817792 (inpA 4095) 4 := transportA [(4,29),(4,28),(16,3),(16,17),(4,27),(4,15),(1,11),(3,25),(1,10),(4,13),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
lemma L336 : SubRefuteFrom 704817792 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L335
lemma L338 : SubRefuteFrom 715655808 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L337
lemma L345 : SubRefuteFrom 988524160 (inpA 2047) 7 := subRefuteFrom_mono (by decide +kernel) L344
lemma L353 : SubRefuteFrom 973319808 (inpA 2047) 6 := subRefuteFrom_mono (by decide +kernel) L341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L354 : SubRefuteFrom 1005567680 (inpA 2047) 9 := prove_submatAS (target := 409772160) (ngoal := 595795520) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820820820) (binit := 0x9228a19649249228a2) (lanes := [(869010624,7),(732695232,7),(869216256,7),(704817792,5),(715655808,5),(852172800,5),(732868608,5),(14913024,4),(988524160,8),(971480640,7),(973319808,7),(954437120,5)]) (by decide +kernel) (bc L333 (bc L334 (bc L256 (bc L336 (bc L338 (bc L255 (bc L267 (bc L340 (bc L345 (bc L352 (bc L353 (bc L351 ball_nil)))))))))))) (by decide +kernel)
lemma L448 : SubRefuteFrom 1005567680 (inpA 2039) 9 := subRefuteFrom_mono (by decide +kernel) L354
lemma L355 : SubRefuteFrom 771943296 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,4),(4,23),(4,28),(26,34),(23,16),(24,22),(23,21),(22,20),(21,19),(20,18),(19,17),(18,14),(17,3),(16,12),(4,27),(14,33),(4,15),(12,11),(11,1),(3,25),(1,31),(4,13),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L356 : SubRefuteFrom 783813504 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,4),(24,23),(24,28),(26,34),(23,16),(24,22),(23,3),(22,21),(21,27),(16,33),(16,20),(15,19),(16,18),(15,17),(4,12),(12,11),(11,1),(3,25),(1,31),(4,13),(3,9),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L116 : SubRefuteFrom 7456512 (inpA 4095) 5 := transportA [(26,23),(23,22),(23,21),(23,20),(22,27),(21,15),(20,3),(15,25),(15,13),(3,1),(13,16),(3,14),(1,24),(3,12),(1,10),(3,9),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L357 : SubRefuteFrom 7989120 (inpA 4095) 6 := transportA [(26,23),(25,20),(20,19),(23,17),(17,15),(19,27),(20,3),(19,21),(17,13),(15,28),(14,4),(13,22),(11,10),(10,12),(3,24),(4,18),(3,9),(0,8),(4,7),(3,6),(0,5),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L291
lemma L117 : SubRefuteFrom 238551936 (inpA 4095) 5 := transportA [(32,30),(32,29),(30,26),(30,24),(29,23),(23,22),(24,31),(26,34),(22,33),(24,21),(23,20),(22,19),(21,13),(20,16),(19,15),(16,14),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,25),(8,28),(7,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L79
lemma L358 : SubRefuteFrom 204473088 (inpA 4095) 3 := transportA [(30,29),(30,28),(30,24),(29,23),(28,22),(22,32),(24,21),(24,20),(23,19),(22,18),(21,31),(20,25),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(9,33),(8,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L359 : SubRefuteFrom 234939264 (inpA 4095) 5 := transportA [(32,29),(29,26),(30,24),(29,23),(23,22),(22,31),(26,34),(24,33),(24,21),(23,20),(22,19),(21,18),(20,17),(19,14),(18,12),(17,11),(14,10),(14,16),(13,15),(12,9),(11,8),(10,7),(9,25),(8,28),(7,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L79
lemma L146 : SubRefuteFrom 469878528 (inpA 4095) 5 := transportA [(27,15),(15,28),(3,26),(15,25),(15,13),(3,1),(13,16),(3,14),(1,24),(3,12),(1,10),(3,9),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L360 : SubRefuteFrom 234881920 (inpA 4095) 3 := transportA [(30,24),(29,23),(28,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,33),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L361 : SubRefuteFrom 436209280 (inpA 4095) 3 := transportA [(29,28),(30,24),(29,23),(28,32),(23,31),(24,33),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,26),(9,25),(8,7),(7,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
lemma L362 : SubRefuteFrom 469763840 (inpA 4095) 3 := transportA [(29,28),(30,24),(29,23),(28,32),(23,31),(24,33),(24,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,26),(9,25),(8,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L363 : SubRefuteFrom 503441280 (inpA 4095) 7 := prove_submatAS (target := 402694528) (ngoal := 100746752) (m60 := 0xfffffffff) (guard := 0x820820820820) (binit := 0x8e38e3861861) (lanes := [(234939264,6),(369190272,6),(436315776,6),(469878528,6),(234881920,4),(369100160,4),(436209280,4),(469763840,4)]) (by decide +kernel) (bc L359 (bc L221 (bc L120 (bc L146 (bc L360 (bc L226 (bc L361 (bc L362 ball_nil)))))))) (by decide +kernel)
lemma L364 : SubRefuteFrom 7341824 (inpA 4095) 3 := transportA [(29,28),(30,24),(29,23),(28,22),(23,21),(24,20),(24,19),(24,18),(23,17),(22,32),(21,31),(20,33),(19,16),(18,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,26),(9,25),(8,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L365 : SubRefuteFrom 511182720 (inpA 4095) 6 := prove_submatAS (target := 409469312) (ngoal := 101713408) (m60 := 0x7ffffffff) (guard := 0x20820820) (binit := 0x228a1820) (lanes := [(238551936,6),(374867328,6),(443025024,5),(7341824,4),(469763840,4)]) (by decide +kernel) (bc L117 (bc L114 (bc L342 (bc L364 (bc L362 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L366 : SubRefuteFrom 511305600 (inpA 4095) 8 := prove_submatAS (target := 409510272) (ngoal := 101795328) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820820) (binit := 0x218248e28a2861) (lanes := [(7989120,7),(443131520,7),(374867328,6),(238551936,6),(7456512,6),(443025024,5),(204473088,4),(503441280,8),(511182720,7)]) (by decide +kernel) (bc L357 (bc L343 (bc L114 (bc L117 (bc L116 (bc L342 (bc L358 (bc L363 (bc L365 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L367 : SubRefuteFrom 1022611200 (inpA 4095) 6 := prove_submatAS (target := 408977664) (ngoal := 613633536) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(7456512,6)]) (by decide +kernel) (bc L116 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L368 : SubRefuteFrom 1056698240 (inpA 4095) 9 := prove_submatAS (target := 409510272) (ngoal := 647187968) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820820820) (binit := 0x228259248e28a28a1) (lanes := [(988524160,8),(973319808,7),(771943296,7),(920128896,7),(783813504,7),(7456512,6),(852172800,5),(715655808,5),(14913024,4),(511305600,9),(1022611200,7)]) (by decide +kernel) (bc L344 (bc L341 (bc L355 (bc L233 (bc L356 (bc L116 (bc L254 (bc L337 (bc L339 (bc L366 (bc L367 ball_nil))))))))))) (by decide +kernel)
lemma L449 : SubRefuteFrom 1056698240 (inpA 2039) 9 := subRefuteFrom_mono (by decide +kernel) L368
lemma L450 : SubRefuteFrom 971477049 (inpA 2039) 7 := subRefuteFrom_mono (by decide +kernel) L296
lemma L451 : SubRefuteFrom 732692523 (inpA 2039) 6 := subRefuteFrom_mono (by decide +kernel) L257
lemma L452 : SubRefuteFrom 869010624 (inpA 2039) 6 := subRefuteFrom_mono (by decide +kernel) L333
lemma L453 : SubRefuteFrom 13372659 (inpA 2039) 6 := subRefuteFrom_mono (by decide +kernel) L373
lemma L454 : SubRefuteFrom 766774080 (inpA 2039) 6 := transportA [(24,26),(24,25),(17,23),(17,15),(15,22),(12,13),(17,21),(13,20),(15,19),(12,18),(13,16),(12,14),(5,11),(5,3),(3,10),(0,1),(5,9),(1,8),(3,7),(0,6),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
lemma L455 : SubRefuteFrom 15978240 (inpA 2039) 6 := transportA [(28,26),(26,23),(26,22),(22,21),(23,17),(22,13),(21,15),(20,12),(17,29),(13,25),(15,27),(12,24),(13,16),(12,14),(5,3),(1,0),(3,11),(0,10),(5,9),(1,8),(3,7),(0,6),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
lemma L456 : SubRefuteFrom 13897077 (inpA 2039) 6 := transportA [(28,26),(26,22),(22,21),(23,20),(23,17),(22,13),(21,19),(20,12),(19,18),(18,15),(17,16),(16,14),(15,11),(14,10),(13,9),(12,8),(11,5),(10,1),(9,7),(8,0),(7,6),(6,3),(5,29),(3,25),(3,4),(1,24),(1,2),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L457 : RootFree 1073741823 (inpA 2039) 12 [4032] := prove_rootFreeS (target := 409772417) (ngoal := 663969406) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x259659659648a28a28a1) (lanes := [(937393655,11),(1005563963,10),(15711995,10),(800852975,10),(1005567680,10),(1056698240,10),(971477049,8),(732692523,7),(869010624,7),(13372659,7),(766774080,7),(15978240,7),(13897077,7)]) (by decide +kernel) (bc L444 (bc L445 (bc L446 (bc L447 (bc L448 (bc L449 (bc L450 (bc L451 (bc L452 (bc L453 (bc L454 (bc L455 (bc L456 ball_nil))))))))))))) (by decide +kernel)
lemma L431 : SubRefuteFrom 937393655 (inpA 2046) 10 := subRefuteFrom_mono (by decide +kernel) L245
lemma L432 : SubRefuteFrom 1005563963 (inpA 2046) 9 := subRefuteFrom_mono (by decide +kernel) L331
lemma L189 : SubRefuteFrom 486659933 (inpA 4094) 9 := transportA [(31,23),(23,22),(29,21),(25,20),(24,26),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(13,8),(12,14),(11,7),(10,4),(9,3),(8,0),(7,6),(6,2),(4,34),(3,33),(2,30),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L20
lemma L433 : SubRefuteFrom 486659933 (inpA 2046) 9 := subRefuteFrom_mono (by decide +kernel) L189
lemma L434 : SubRefuteFrom 1056698240 (inpA 2046) 9 := subRefuteFrom_mono (by decide +kernel) L368
lemma L435 : SubRefuteFrom 15711995 (inpA 2046) 9 := subRefuteFrom_mono (by decide +kernel) L389
lemma L436 : SubRefuteFrom 800852975 (inpA 2046) 9 := subRefuteFrom_mono (by decide +kernel) L370
lemma L437 : SubRefuteFrom 184595147 (inpA 2046) 8 := transportA [(31,29),(31,28),(28,27),(29,26),(28,25),(27,15),(26,24),(25,12),(24,14),(15,19),(12,17),(19,16),(17,11),(16,10),(15,21),(14,9),(13,18),(12,20),(11,8),(10,7),(9,3),(8,6),(7,0),(6,2),(3,33),(2,1),(1,30),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L16
lemma L438 : SubRefuteFrom 15175737 (inpA 2046) 6 := subRefuteFrom_mono (by decide +kernel) L258
lemma L402 : SubRefuteFrom 869007411 (inpA 2047) 6 := transportA [(24,25),(18,19),(15,14),(15,11),(14,10),(10,9),(11,8),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,17),(4,16),(3,1),(2,0),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L256
lemma L439 : SubRefuteFrom 869007411 (inpA 2046) 6 := subRefuteFrom_mono (by decide +kernel) L402
lemma L440 : SubRefuteFrom 732692523 (inpA 2046) 6 := subRefuteFrom_mono (by decide +kernel) L257
lemma L441 : SubRefuteFrom 855641331 (inpA 2046) 6 := transportA [(24,25),(15,11),(14,10),(11,5),(10,4),(9,7),(8,6),(7,0),(6,1),(5,17),(4,16),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L442 : SubRefuteFrom 11274987 (inpA 2046) 6 := subRefuteFrom_mono (by decide +kernel) L374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L443 : RootFree 1073741823 (inpA 2046) 12 [16515072,4032] := prove_rootFreeS (target := 409772417) (ngoal := 663969406) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820820) (binit := 0x9659659638a28a28a1) (lanes := [(937393655,11),(1005563963,10),(486659933,10),(1056698240,10),(15711995,10),(800852975,10),(184595147,9),(15175737,7),(869007411,7),(732692523,7),(855641331,7),(11274987,7)]) (by decide +kernel) (bc L431 (bc L432 (bc L433 (bc L434 (bc L435 (bc L436 (bc L437 (bc L438 (bc L439 (bc L440 (bc L441 (bc L442 ball_nil)))))))))))) (by decide +kernel)
lemma L417 : SubRefuteFrom 937393655 (inpA 2031) 10 := subRefuteFrom_mono (by decide +kernel) L245
lemma L418 : SubRefuteFrom 1056698240 (inpA 2031) 9 := subRefuteFrom_mono (by decide +kernel) L368
lemma L419 : SubRefuteFrom 1005567680 (inpA 2031) 9 := subRefuteFrom_mono (by decide +kernel) L354
lemma L420 : SubRefuteFrom 800852975 (inpA 2031) 9 := subRefuteFrom_mono (by decide +kernel) L370
lemma L421 : SubRefuteFrom 990097467 (inpA 2031) 8 := transportA [(15,13),(17,29),(15,14),(15,12),(13,28),(14,27),(17,26),(12,25),(15,24),(13,23),(17,11),(15,9),(15,7),(14,22),(13,8),(12,6),(11,21),(6,20),(9,19),(8,18),(7,16),(6,10),(3,1),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L410
lemma L422 : SubRefuteFrom 971477049 (inpA 2031) 7 := subRefuteFrom_mono (by decide +kernel) L296
lemma L423 : SubRefuteFrom 1006882560 (inpA 2031) 6 := transportA [(13,28),(12,26),(17,29),(13,25),(15,27),(12,24),(13,16),(12,14),(5,3),(1,0),(3,11),(0,10),(5,9),(1,8),(3,7),(0,6),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L413
lemma L424 : SubRefuteFrom 973316154 (inpA 2031) 6 := subRefuteFrom_mono (by decide +kernel) L283
lemma L425 : SubRefuteFrom 732695232 (inpA 2031) 6 := subRefuteFrom_mono (by decide +kernel) L334
lemma L426 : SubRefuteFrom 783813504 (inpA 2031) 6 := subRefuteFrom_mono (by decide +kernel) L356
lemma L427 : SubRefuteFrom 855641331 (inpA 2031) 6 := transportA [(17,15),(16,14),(15,11),(14,10),(13,9),(12,8),(11,29),(10,25),(9,7),(8,6),(7,28),(6,24),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L428 : SubRefuteFrom 889195893 (inpA 2031) 6 := transportA [(16,26),(13,12),(17,15),(16,14),(15,11),(14,10),(13,9),(12,8),(11,29),(10,25),(9,7),(8,28),(7,6),(6,24),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
lemma L429 : SubRefuteFrom 754977645 (inpA 2031) 6 := transportA [(27,13),(13,16),(13,26),(16,12),(17,15),(16,14),(15,11),(14,10),(13,9),(12,8),(11,29),(10,7),(9,25),(8,28),(7,6),(6,24),(3,1),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L430 : RootFree 1073741823 (inpA 2031) 12 [63,16515072,4032] := prove_rootFreeS (target := 409772417) (ngoal := 663969406) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820820820) (binit := 0x259659659659238a28a1) (lanes := [(937393655,11),(1056698240,10),(1005567680,10),(800852975,10),(990097467,9),(971477049,8),(1006882560,7),(973316154,7),(732695232,7),(783813504,7),(855641331,7),(889195893,7),(754977645,7)]) (by decide +kernel) (bc L417 (bc L418 (bc L419 (bc L420 (bc L421 (bc L422 (bc L423 (bc L424 (bc L425 (bc L426 (bc L427 (bc L428 (bc L429 ball_nil))))))))))))) (by decide +kernel)
lemma L404 : SubRefuteFrom 771943296 (inpA 2043) 6 := subRefuteFrom_mono (by decide +kernel) L355
lemma L405 : SubRefuteFrom 973319808 (inpA 2043) 6 := subRefuteFrom_mono (by decide +kernel) L341
lemma L411 : SubRefuteFrom 990097467 (inpA 2043) 8 := transportA [(11,29),(9,6),(8,28),(7,27),(11,26),(6,25),(9,24),(8,23),(7,14),(14,22),(13,15),(11,21),(6,20),(9,19),(8,18),(7,16),(6,10),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L412 : SubRefuteFrom 1040445312 (inpA 2043) 8 := prove_submatAS (target := 402694528) (ngoal := 637750784) (m60 := 0x3fffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(973319808,7),(771943296,7)]) (by decide +kernel) (bc L405 (bc L404 ball_nil)) (by decide +kernel)
abbrev LL415 : List (ℕ × ℕ) := [(771943296,7),(973319808,7),(855846963,7),(973316154,7),(195567,9),(990097467,9),(1040445312,9),(721596459,7),(187245,7),(178923,7),(191406,7)]
abbrev II415 : List W := mkInpwA 1057226751 402694529 LL415 (inpA 2043)
abbrev ff415 (k : ℕ) (s : St) : Bool := !noptF 1057226751 402694529 654532222 0x7fffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rr415 : List St := (II415.sublists.filter (fun l => reqIn 1057226751 [] l && okRoot 0x7fffffffffffffffffffffffffffff 0x20820820820820820 0x249249228a2924924 11 l)).map (fun l => ⟨0, Nat.sub 0x249249228a2924924 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc415 : checkNodeS 1057226751 402694529 654532222 0x7fffffffffffffffffffffffffffff 0x20820820820820820 0x249249228a2924924 11 LL415 = true := by decide +kernel
def ok415 : List St := (rr415).flatMap (kidsL 1057226751 0x7fffffffffffffffffffffffffffff 0x20820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os415_0 : ((ok415).take 6).all (ff415 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os415_1 : ((ok415).drop 6).all (ff415 10) = true := by decide +kernel
lemma os415 : (ok415).all (ff415 10) = true := all_first (ok415) (ff415 10) 6 os415_0 os415_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo415 : (rr415).all (ff415 11) = true := expand_refute 1057226751 402694529 654532222 0x7fffffffffffffffffffffffffffff 0x20820820820820820 8 (rr415) (by decide +kernel) os415
lemma qq415 : RootFree 1057226751 (inpA 2043) 11 [] := prove_rootFreeS cc415 (bc L404 (bc L405 (bc L406 (bc L407 (bc L410 (bc L411 (bc L412 (bc L413 (bc L408 (bc L414 (bc L409 ball_nil))))))))))) oo415
lemma L415 : SubRefuteFrom 1057226751 (inpA 2043) 11 := subRefuteFrom_of_rootFree qq415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L416 : RootFree 1073741823 (inpA 2043) 12 [1056964608,63,16515072,4032] := prove_rootFreeS (target := 409772417) (ngoal := 663969406) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1057226751,12)]) (by decide +kernel) (bc L415 ball_nil) (by decide +kernel)
lemma L246 : SubRefuteFrom 937393655 (inpA 2047) 10 := subRefuteFrom_mono (by decide +kernel) L245
lemma L369 : SubRefuteFrom 1056698240 (inpA 2047) 9 := subRefuteFrom_mono (by decide +kernel) L368
lemma L371 : SubRefuteFrom 800852975 (inpA 2047) 9 := subRefuteFrom_mono (by decide +kernel) L370
lemma L332 : SubRefuteFrom 1005563963 (inpA 2047) 9 := subRefuteFrom_mono (by decide +kernel) L331
lemma L108 : SubRefuteFrom 453097179 (inpA 4095) 8 := transportA [(32,26),(26,22),(29,21),(26,20),(23,19),(22,18),(21,17),(20,14),(19,11),(18,10),(17,9),(14,8),(11,7),(10,34),(9,33),(8,6),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L88
lemma L220 : SubRefuteFrom 453097179 (inpA 2047) 8 := subRefuteFrom_mono (by decide +kernel) L108
lemma L170 : SubRefuteFrom 221512512 (inpA 4095) 5 := transportA [(24,26),(24,25),(15,21),(15,13),(12,20),(13,19),(15,18),(12,17),(13,16),(12,14),(3,9),(3,1),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L118 : SubRefuteFrom 3461952 (inpA 4095) 5 := transportA [(26,23),(23,22),(23,21),(23,20),(22,19),(21,15),(20,3),(19,18),(18,27),(15,13),(13,1),(13,14),(1,25),(1,12),(1,9),(3,24),(0,8),(1,7),(3,6),(0,5),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L390 : SubRefuteFrom 1039654720 (inpA 4095) 8 := prove_submatAS (target := 409239808) (ngoal := 630414912) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9249248a28a28a1) (lanes := [(1022611200,7),(357827904,6),(469878528,6),(221512512,6),(7456512,6),(3461952,6),(939757056,4),(835129344,4),(834931776,4),(14913024,4)]) (by decide +kernel) (bc L367 (bc L115 (bc L146 (bc L170 (bc L116 (bc L118 (bc L346 (bc L250 (bc L239 (bc L339 ball_nil)))))))))) (by decide +kernel)
lemma L391 : SubRefuteFrom 1039654720 (inpA 2047) 8 := subRefuteFrom_mono (by decide +kernel) L390
lemma L395 : SubRefuteFrom 732868651 (inpA 2047) 7 := subRefuteFrom_mono (by decide +kernel) L298
lemma L392 : SubRefuteFrom 869216307 (inpA 2047) 7 := subRefuteFrom_mono (by decide +kernel) L243
lemma L396 : SubRefuteFrom 7989150 (inpA 4095) 7 := transportA [(26,20),(26,19),(25,14),(14,13),(13,15),(19,27),(20,3),(19,21),(11,10),(14,9),(15,28),(14,4),(13,22),(10,8),(11,7),(10,12),(9,24),(8,0),(7,18),(4,17),(3,29),(2,5),(0,23),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L296
lemma L397 : SubRefuteFrom 7989150 (inpA 2047) 7 := subRefuteFrom_mono (by decide +kernel) L396
lemma L401 : SubRefuteFrom 920128896 (inpA 2047) 6 := subRefuteFrom_mono (by decide +kernel) L233
lemma L400 : SubRefuteFrom 771943296 (inpA 2047) 6 := subRefuteFrom_mono (by decide +kernel) L355
lemma L598 : SubRefuteFrom 469878528 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L146
lemma L599 : SubRefuteFrom 419532825 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L86
lemma L600 : SubRefuteFrom 357827904 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L115
lemma L601 : SubRefuteFrom 184594443 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L85
lemma L602 : SubRefuteFrom 221512512 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L170
lemma L605 : SubRefuteFrom 369190272 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L221
lemma L606 : SubRefuteFrom 7456512 (inpA 2047) 5 := subRefuteFrom_mono (by decide +kernel) L116
lemma L609 : SubRefuteFrom 834928689 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L237
lemma L610 : SubRefuteFrom 1863687 (inpA 2047) 4 := subRefuteFrom_mono (by decide +kernel) L124
abbrev LL403 : List (ℕ × ℕ) := [(937393655,11),(1056698240,10),(15711995,10),(800852975,10),(1005563963,10),(1005567680,10),(453097179,9),(1039654720,9),(732868651,8),(869216307,8),(7989150,8),(971480640,7),(973319808,7),(988520506,7),(920128896,7),(869007411,7),(771943296,7),(732695232,7),(15175737,7),(469878528,6),(419532825,6),(357827904,6),(184594443,6),(221512512,6),(45771,6),(369190272,6),(7456512,6),(834928689,5),(10915881,5),(1863687,5),(436314138,5),(939757056,4),(174762,4),(596520960,4),(715653162,4),(14909496,4),(13110450,4)]
abbrev II403 : List W := mkInpwA 1073741823 409772417 LL403 (inpA 2047)
abbrev ff403 (k : ℕ) (s : St) : Bool := !noptF 1073741823 409772417 663969406 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rr403 : List St := (II403.sublists.filter (fun l => reqIn 1073741823 [258048,1056964608,63,16515072,4032] l && okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 0x28a28a28a279e79e69a69a69a69a59659659659649248e38a28a28a1 12 l)).map (fun l => ⟨0, Nat.sub 0x28a28a28a279e79e69a69a69a69a59659659659649248e38a28a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc403 : checkNodeS 1073741823 409772417 663969406 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 0x28a28a28a279e79e69a69a69a69a59659659659649248e38a28a28a1 12 LL403 = true := by decide +kernel
def ok403 : List St := (rr403).flatMap (kidsL 1073741823 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_0 : ((ok403).take 2).all (ff403 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_1 : (((ok403).drop 2).take 5).all (ff403 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_2 : (((ok403).drop 7).take 2).all (ff403 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_3 : (((ok403).drop 9).take 2).all (ff403 11) = true := by decide +kernel
def ok403_4 : List St := (((ok403).drop 11).take 1).flatMap (kidsL 1073741823 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_4_0 : ((ok403_4).take 10).all (ff403 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_4_1 : ((ok403_4).drop 10).all (ff403 10) = true := by decide +kernel
lemma os403_4_all : (ok403_4).all (ff403 10) = true := all_first (ok403_4) (ff403 10) 10 os403_4_0 os403_4_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_4 : (((ok403).drop 11).take 1).all (ff403 11) = true := expand_refute 1073741823 409772417 663969406 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 8 (((ok403).drop 11).take 1) (by decide +kernel) os403_4_all
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_5 : (((ok403).drop 12).take 2).all (ff403 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_6 : (((ok403).drop 14).take 6).all (ff403 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os403_7 : ((ok403).drop 20).all (ff403 11) = true := by decide +kernel
lemma os403 : (ok403).all (ff403 11) = true := all_first (ok403) (ff403 11) 2 os403_0 (all_next (ok403) (ff403 11) 2 5 os403_1 (all_next (ok403) (ff403 11) 7 2 os403_2 (all_next (ok403) (ff403 11) 9 2 os403_3 (all_next (ok403) (ff403 11) 11 1 os403_4 (all_next (ok403) (ff403 11) 12 2 os403_5 (all_next (ok403) (ff403 11) 14 6 os403_6 os403_7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo403 : (rr403).all (ff403 12) = true := expand_refute 1073741823 409772417 663969406 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820820820820820820820 9 (rr403) (by decide +kernel) os403
lemma L403 : RootFree 1073741823 (inpA 2047) 12 [258048,1056964608,63,16515072,4032] := prove_rootFreeS cc403 (bc L246 (bc L369 (bc L389 (bc L371 (bc L332 (bc L354 (bc L220 (bc L391 (bc L395 (bc L392 (bc L397 (bc L352 (bc L353 (bc L265 (bc L401 (bc L402 (bc L400 (bc L334 (bc L258 (bc L598 (bc L599 (bc L600 (bc L601 (bc L602 (bc L376 (bc L605 (bc L606 (bc L609 (bc L377 (bc L610 (bc L248 (bc L347 (bc L386 (bc L253 (bc L264 (bc L262 (bc L382 ball_nil))))))))))))))))))))))))))))))))))))) oo403
lemma L460 : RootFree 1073741823 (inpA 2047) 12 [1056964608,63,16515072,4032] := rootFree_split 258048 (by decide +kernel) L416 L403
lemma L461 : RootFree 1073741823 (inpA 2047) 12 [63,16515072,4032] := rootFree_split 1056964608 (by decide +kernel) L430 L460
lemma L462 : RootFree 1073741823 (inpA 2047) 12 [16515072,4032] := rootFree_split 63 (by decide +kernel) L443 L461
lemma L463 : RootFree 1073741823 (inpA 2047) 12 [4032] := rootFree_split 16515072 (by decide +kernel) L457 L462
lemma L464 : RootFree 1073741823 (inpA 2047) 12 [] := rootFree_split 4032 (by decide +kernel) L459 L463
lemma L465 : SubRefuteFrom 1073741823 (inpA 2047) 12 := subRefuteFrom_of_rootFree L464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L535 : RootFree 68719476735 (inpA 2047) 13 [67645734912] := prove_rootFreeS (target := 6852223361) (ngoal := 61867253374) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1073741823,13)]) (by decide +kernel) (bc L465 ball_nil) (by decide +kernel)
lemma L536 : RootFree 68719476735 (inpA 2047) 13 [] := rootFree_split 67645734912 (by decide +kernel) L534 L535
lemma L537 : SubRefuteFrom 68719476735 (inpA 2047) 13 := subRefuteFrom_of_rootFree L536
lemma L538 : RootFree 68719476735 (inpA 2047) 13 [] := rootFree_of_subRefuteFrom [] L537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L217 : RootFree 33814345695 (inpA 4093) 12 [] := prove_rootFreeS (target := 6852223361) (ngoal := 26962122334) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(528349151,13)]) (by decide +kernel) (bc L105 ball_nil) (by decide +kernel)
lemma L106 : SubRefuteFrom 528349151 (inpA 4093) 11 := fun hb => L105 (build_mono hb (Nat.le_succ 11))
lemma L107 : RootFree 528349151 (inpA 4093) 11 [] := rootFree_of_subRefuteFrom [] L106
lemma L192 : SubRefuteFrom 385971671 (inpA 3071) 9 := transportA [(31,25),(31,23),(29,22),(29,21),(23,32),(23,20),(25,14),(25,26),(21,2),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(14,34),(14,16),(13,28),(2,4),(11,7),(10,33),(9,6),(8,15),(7,27),(6,3),(4,30),(3,1),(2,12),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L20
lemma L193 : SubRefuteFrom 392000960 (inpA 3071) 8 := transportA [(33,29),(29,21),(29,17),(27,32),(27,15),(23,11),(11,31),(21,10),(20,25),(17,9),(9,30),(15,8),(14,24),(13,18),(11,7),(10,34),(9,6),(8,28),(7,22),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L72
lemma L194 : SubRefuteFrom 374867350 (inpA 3071) 7 := transportA [(29,23),(29,22),(29,21),(28,32),(20,14),(21,19),(23,18),(22,31),(21,17),(20,25),(19,13),(18,16),(17,11),(16,10),(13,9),(14,8),(13,7),(11,5),(10,33),(9,4),(8,27),(7,15),(6,3),(5,2),(4,30),(3,1),(2,24),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L67
lemma L195 : SubRefuteFrom 374956054 (inpA 3071) 6 := transportA [(30,26),(29,25),(28,32),(27,24),(26,2),(25,14),(24,23),(23,22),(22,31),(14,1),(14,13),(13,20),(14,19),(1,33),(13,18),(14,3),(13,15),(3,17),(3,12),(3,11),(3,10),(3,9),(3,8),(3,7),(3,6),(2,34),(3,5),(2,4),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L103
lemma L196 : SubRefuteFrom 323825664 (inpA 3071) 5 := transportA [(29,28),(29,27),(29,26),(28,32),(27,25),(26,24),(25,20),(24,14),(20,31),(20,22),(20,21),(14,30),(14,16),(14,15),(13,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L36
lemma L197 : SubRefuteFrom 289669137 (inpA 3071) 4 := transportA [(29,28),(29,27),(29,26),(28,32),(27,25),(26,24),(25,23),(24,20),(23,22),(22,31),(20,17),(17,16),(17,19),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,30),(3,2),(2,1),(1,0),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L198 : SubRefuteFrom 306709632 (inpA 3071) 4 := transportA [(29,28),(29,26),(28,32),(27,25),(26,24),(25,20),(24,23),(23,22),(22,31),(20,17),(17,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,30),(9,8),(8,7),(7,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L199 : SubRefuteFrom 5244160 (inpA 3071) 3 := transportA [(31,29),(30,28),(29,27),(28,26),(27,25),(26,24),(25,23),(24,22),(23,21),(22,32),(21,20),(20,14),(14,12),(13,11),(12,10),(11,9),(10,33),(9,8),(8,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L200 : SubRefuteFrom 392000983 (inpA 3071) 10 := prove_submatAS (target := 273424769) (ngoal := 118576214) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x9a59648e2860) (lanes := [(385971671,10),(392000960,9),(374867350,8),(374956054,7),(323825664,6),(289669137,5),(306709632,5),(5244160,4)]) (by decide +kernel) (bc L192 (bc L193 (bc L194 (bc L195 (bc L196 (bc L197 (bc L198 (bc L199 ball_nil)))))))) (by decide +kernel)
lemma L202 : SubRefuteFrom 392000983 (inpA 4031) 10 := transportA [(18,22),(12,16),(6,10),(4,24),(2,26),(1,25),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L203 : RootFree 528349151 (inpA 4031) 11 [4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(392000983,11)]) (by decide +kernel) (bc L202 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L201 : RootFree 528349151 (inpA 3071) 11 [1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(392000983,11)]) (by decide +kernel) (bc L200 ball_nil) (by decide +kernel)
lemma L190 : SubRefuteFrom 385971671 (inpA 4094) 9 := transportA [(31,29),(31,25),(31,23),(29,22),(29,21),(23,0),(23,20),(21,4),(25,3),(22,2),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(13,8),(12,16),(13,15),(12,14),(11,7),(10,24),(9,6),(8,28),(7,27),(6,26),(4,30),(3,1),(2,34),(1,33),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L191 : RootFree 528349151 (inpA 4094) 11 [17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(486659933,10),(385971671,10)]) (by decide +kernel) (bc L189 (bc L190 ball_nil)) (by decide +kernel)
lemma L179 : SubRefuteFrom 385971671 (inpA 4079) 9 := transportA [(31,29),(31,25),(31,23),(29,22),(29,21),(23,32),(23,20),(22,34),(25,33),(21,30),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(13,8),(14,16),(13,15),(11,7),(10,26),(9,6),(8,28),(7,27),(6,24),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L20
lemma L109 : SubRefuteFrom 251720655 (inpA 4095) 8 := transportA [(32,26),(29,21),(23,31),(26,34),(21,33),(22,30),(23,19),(22,18),(21,17),(20,14),(19,11),(18,10),(17,9),(14,8),(14,16),(13,15),(11,7),(10,6),(9,25),(8,28),(7,27),(6,24),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L88
lemma L180 : SubRefuteFrom 251720655 (inpA 4079) 8 := subRefuteFrom_mono (by decide +kernel) L109
lemma L181 : SubRefuteFrom 503441310 (inpA 4079) 8 := transportA [(30,22),(29,21),(24,32),(23,31),(22,34),(21,33),(24,20),(23,19),(22,18),(21,17),(20,12),(19,11),(18,10),(17,9),(14,16),(13,15),(12,8),(11,7),(10,26),(9,25),(8,28),(7,27),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L75
lemma L182 : SubRefuteFrom 453097152 (inpA 4079) 7 := transportA [(29,21),(28,32),(23,31),(22,20),(21,33),(20,30),(23,19),(22,18),(21,17),(20,16),(19,11),(18,10),(17,9),(16,14),(14,8),(13,15),(11,7),(10,26),(9,25),(8,6),(7,27),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L67
lemma L90 : SubRefuteFrom 21810462740 (inpA 2015) 5 := transportA [(30,34),(30,33),(30,31),(18,28),(18,27),(18,25),(20,19),(19,17),(18,16),(17,15),(16,24),(15,13),(13,26),(13,11),(11,9),(10,8),(9,7),(8,6),(7,5),(6,4),(5,3),(4,12),(3,2),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L25
lemma L91 : SubRefuteFrom 19629342738 (inpA 2015) 4 := transportA [(33,34),(31,32),(27,28),(25,26),(3,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L92 : SubRefuteFrom 23991509014 (inpA 2015) 6 := prove_submatAS (target := 6710894592) (ngoal := 17280614422) (m60 := 0xffffffff) (guard := 2080) (binit := 2144) (lanes := [(21810462740,6),(19629342738,5)]) (by decide +kernel) (bc L90 (bc L91 ball_nil)) (by decide +kernel)
lemma L183 : SubRefuteFrom 469878556 (inpA 4079) 6 := transportA [(33,30),(30,24),(29,23),(23,32),(27,31),(24,34),(24,22),(24,21),(23,20),(22,19),(21,18),(20,17),(19,15),(18,12),(17,11),(15,13),(14,16),(13,10),(12,9),(11,8),(10,26),(9,25),(8,28),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L92
lemma L184 : SubRefuteFrom 238551936 (inpA 4079) 5 := subRefuteFrom_mono (by decide +kernel) L117
lemma L185 : SubRefuteFrom 221512512 (inpA 4079) 5 := subRefuteFrom_mono (by decide +kernel) L170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L188 : RootFree 528349151 (inpA 4079) 11 [63,17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x279a59648e28a1) (lanes := [(385971671,10),(251720655,9),(503441310,9),(453097152,8),(469878556,7),(238551936,6),(221512512,6),(436314112,5),(150994953,4)]) (by decide +kernel) (bc L179 (bc L180 (bc L181 (bc L182 (bc L183 (bc L184 (bc L185 (bc L186 (bc L187 ball_nil))))))))) (by decide +kernel)
lemma L119 : SubRefuteFrom 3408717 (inpA 4095) 5 := transportA [(26,23),(23,22),(22,21),(23,20),(22,19),(21,27),(20,3),(19,18),(18,15),(15,14),(14,11),(11,10),(10,9),(11,8),(10,7),(9,24),(8,0),(7,6),(6,12),(3,25),(1,2),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L85
lemma L169 : SubRefuteFrom 3408717 (inpA 4087) 5 := subRefuteFrom_mono (by decide +kernel) L119
lemma L171 : SubRefuteFrom 221512512 (inpA 4087) 5 := subRefuteFrom_mono (by decide +kernel) L170
lemma L172 : SubRefuteFrom 1835456 (inpA 4087) 4 := transportA [(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,17),(22,16),(21,15),(15,30),(16,31),(17,32),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,6),(8,18),(7,19),(6,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L173 : SubRefuteFrom 3146508 (inpA 4087) 4 := transportA [(31,30),(31,29),(30,28),(29,25),(28,24),(23,22),(25,21),(24,20),(23,19),(22,18),(21,32),(20,33),(19,17),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(9,26),(8,27),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L64
lemma L174 : SubRefuteFrom 3670912 (inpA 4087) 4 := transportA [(29,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,17),(22,16),(21,32),(17,30),(16,31),(17,15),(17,14),(16,13),(15,12),(14,11),(13,10),(12,9),(11,8),(10,7),(9,20),(8,18),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L175 : SubRefuteFrom 85197120 (inpA 4087) 4 := transportA [(31,29),(30,28),(29,25),(28,24),(24,23),(24,3),(25,22),(24,2),(23,21),(22,20),(21,19),(20,33),(19,18),(18,32),(3,27),(3,8),(2,26),(3,7),(2,6),(3,5),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L64
abbrev LL176 : List (ℕ × ℕ) := [(3408717,6),(221512512,6),(1835456,5),(3146508,5),(3670912,5),(85197120,5)]
abbrev II176 : List W := mkInpwA 255591375 137101697 LL176 (inpA 4087)
abbrev ff176 (k : ℕ) (s : St) : Bool := !noptF 255591375 137101697 118489678 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rr176 : List St := (II176.sublists.filter (fun l => reqIn 255591375 [] l && okRoot 0x7fffffffffffffff 0x820820820 0x9249248e3 9 l)).map (fun l => ⟨0, Nat.sub 0x9249248e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc176 : checkNodeS 255591375 137101697 118489678 0x7fffffffffffffff 0x820820820 0x9249248e3 9 LL176 = true := by decide +kernel
def ok176 : List St := (rr176).flatMap (kidsL 255591375 0x7fffffffffffffff 0x820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os176_0 : ((ok176).take 97).all (ff176 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os176_1 : (((ok176).drop 97).take 88).all (ff176 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os176_2 : ((ok176).drop 185).all (ff176 8) = true := by decide +kernel
lemma os176 : (ok176).all (ff176 8) = true := all_first (ok176) (ff176 8) 97 os176_0 (all_next (ok176) (ff176 8) 97 88 os176_1 os176_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo176 : (rr176).all (ff176 9) = true := expand_refute 255591375 137101697 118489678 0x7fffffffffffffff 0x820820820 6 (rr176) (by decide +kernel) os176
lemma qq176 : RootFree 255591375 (inpA 4087) 9 [] := prove_rootFreeS cc176 (bc L169 (bc L171 (bc L172 (bc L173 (bc L174 (bc L175 ball_nil)))))) oo176
lemma L176 : SubRefuteFrom 255591375 (inpA 4087) 9 := subRefuteFrom_of_rootFree qq176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L177 : SubRefuteFrom 255652815 (inpA 4087) 10 := prove_submatAS (target := 137142657) (ngoal := 118510158) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(255591375,10)]) (by decide +kernel) (bc L176 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L178 : RootFree 528349151 (inpA 4087) 11 [1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(255652815,11)]) (by decide +kernel) (bc L177 ball_nil) (by decide +kernel)
lemma L167 : SubRefuteFrom 494262080 (inpA 3839) 9 := transportA [(31,23),(23,19),(29,17),(19,34),(25,13),(23,11),(22,27),(17,33),(19,10),(17,9),(16,24),(15,18),(11,30),(13,8),(11,7),(10,26),(9,20),(8,32),(7,6),(6,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L168 : RootFree 528349151 (inpA 3839) 11 [16515072,1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(494262080,10)]) (by decide +kernel) (bc L167 ball_nil) (by decide +kernel)
lemma L568 : SubRefuteFrom 7989120 (inpA 3967) 6 := subRefuteFrom_mono (by decide +kernel) L357
lemma L156 : SubRefuteFrom 436315776 (inpA 3967) 6 := transportA [(29,27),(29,26),(28,0),(27,18),(26,25),(25,30),(0,17),(18,16),(18,15),(17,14),(16,1),(15,19),(14,13),(13,31),(0,20),(2,10),(1,32),(0,9),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L29
lemma L157 : SubRefuteFrom 306709632 (inpA 3967) 4 := transportA [(29,28),(29,26),(28,18),(27,25),(26,24),(25,30),(24,23),(23,22),(22,19),(18,17),(19,31),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,20),(9,8),(8,7),(7,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L159 : SubRefuteFrom 306782208 (inpA 3967) 4 := transportA [(29,28),(29,26),(28,18),(27,25),(26,24),(25,30),(24,23),(23,22),(22,19),(18,17),(19,31),(18,16),(17,15),(16,20),(15,14),(14,13),(13,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L161 : SubRefuteFrom 167813760 (inpA 3967) 4 := transportA [(29,28),(28,27),(29,26),(28,25),(27,18),(26,24),(25,30),(24,23),(23,22),(22,21),(21,17),(18,16),(18,14),(17,13),(16,12),(15,19),(14,11),(13,31),(12,10),(11,9),(10,8),(9,20),(8,7),(7,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L158 : SubRefuteFrom 369188864 (inpA 3967) 4 := transportA [(31,29),(30,28),(29,25),(28,27),(27,24),(24,3),(25,33),(24,23),(23,22),(22,21),(21,20),(20,19),(19,18),(18,17),(17,16),(16,26),(3,32),(2,14),(3,13),(2,12),(3,11),(2,10),(3,9),(2,8),(3,7),(2,6),(3,5),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L64
lemma L160 : SubRefuteFrom 170394240 (inpA 3967) 4 := transportA [(29,28),(28,27),(29,26),(28,25),(27,18),(26,24),(25,30),(24,23),(23,22),(22,21),(21,19),(19,31),(18,16),(17,15),(16,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(9,20),(8,7),(7,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
lemma L163 : SubRefuteFrom 167772800 (inpA 3967) 3 := transportA [(31,30),(31,29),(30,28),(29,27),(28,26),(27,15),(26,25),(25,33),(15,13),(13,12),(13,11),(12,10),(11,9),(10,8),(9,14),(8,7),(7,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
lemma L162 : SubRefuteFrom 301991040 (inpA 3967) 3 := transportA [(31,29),(30,28),(29,27),(28,15),(27,26),(26,25),(25,33),(15,13),(13,11),(12,10),(11,9),(10,14),(9,8),(8,7),(7,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L0
abbrev LL164 : List (ℕ × ℕ) := [(7989120,7),(436315776,7),(306709632,5),(306782208,5),(167813760,5),(369188864,5),(170394240,5),(167772800,4),(301991040,4)]
abbrev II164 : List W := mkInpwA 511305600 409510272 LL164 (inpA 3967)
abbrev ff164 (k : ℕ) (s : St) : Bool := !noptF 511305600 409510272 101795328 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rr164 : List St := (II164.sublists.filter (fun l => reqIn 511305600 [] l && okRoot 0x7fffffffffffffff 0x20820820820820 0x259649249248a2 9 l)).map (fun l => ⟨0, Nat.sub 0x259649249248a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc164 : checkNodeS 511305600 409510272 101795328 0x7fffffffffffffff 0x20820820820820 0x259649249248a2 9 LL164 = true := by decide +kernel
def ok164 : List St := (rr164).flatMap (kidsL 511305600 0x7fffffffffffffff 0x20820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os164_0 : ((ok164).take 108).all (ff164 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os164_1 : ((ok164).drop 108).all (ff164 8) = true := by decide +kernel
lemma os164 : (ok164).all (ff164 8) = true := all_first (ok164) (ff164 8) 108 os164_0 os164_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo164 : (rr164).all (ff164 9) = true := expand_refute 511305600 409510272 101795328 0x7fffffffffffffff 0x20820820820820 6 (rr164) (by decide +kernel) os164
lemma qq164 : RootFree 511305600 (inpA 3967) 9 [] := prove_rootFreeS cc164 (bc L568 (bc L156 (bc L157 (bc L159 (bc L161 (bc L158 (bc L160 (bc L163 (bc L162 ball_nil))))))))) oo164
lemma L164 : SubRefuteFrom 511305600 (inpA 3967) 9 := subRefuteFrom_of_rootFree qq164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L165 : SubRefuteFrom 528349120 (inpA 3967) 10 := prove_submatAS (target := 409772416) (ngoal := 118576704) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(511305600,10)]) (by decide +kernel) (bc L164 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L166 : RootFree 528349151 (inpA 3967) 11 [4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(528349120,11)]) (by decide +kernel) (bc L165 ball_nil) (by decide +kernel)
lemma L544 : SubRefuteFrom 392000983 (inpA 4091) 9 := subRefuteFrom_mono (by decide +kernel) L231
lemma L545 : SubRefuteFrom 511305600 (inpA 4091) 8 := subRefuteFrom_mono (by decide +kernel) L366
lemma L140 : SubRefuteFrom 453097179 (inpA 4091) 8 := subRefuteFrom_mono (by decide +kernel) L108
lemma L139 : SubRefuteFrom 251720655 (inpA 4091) 8 := subRefuteFrom_mono (by decide +kernel) L109
lemma L99 : SubRefuteFrom 21810462720 (inpA 2015) 4 := transportA [(33,34),(27,28),(3,16),(3,15),(2,14),(3,13),(2,12),(3,11),(2,10),(3,9),(2,8),(3,7),(2,6),(3,5),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L100 : SubRefuteFrom 25082032128 (inpA 2015) 6 := prove_submatAS (target := 6710894592) (ngoal := 18371137536) (m60 := 0xffffffff) (guard := 2080) (binit := 2209) (lanes := [(21810462720,5),(19629342720,4)]) (by decide +kernel) (bc L99 (bc L44 ball_nil)) (by decide +kernel)
lemma L142 : SubRefuteFrom 251719695 (inpA 4091) 6 := transportA [(33,29),(23,22),(29,21),(22,20),(27,13),(21,12),(23,14),(22,16),(23,19),(22,18),(21,17),(20,15),(19,11),(18,10),(17,9),(16,8),(15,31),(14,30),(13,32),(12,34),(11,7),(10,6),(9,5),(8,4),(7,3),(6,2),(5,1),(4,0),(3,25),(2,24),(1,26),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L100
lemma L552 : SubRefuteFrom 426086425 (inpA 4091) 6 := subRefuteFrom_mono (by decide +kernel) L291
lemma L144 : SubRefuteFrom 112347 (inpA 4091) 6 := transportA [(33,29),(29,27),(27,23),(23,22),(29,21),(27,19),(23,18),(21,15),(23,11),(22,10),(21,9),(20,8),(19,7),(18,6),(17,5),(6,30),(15,32),(9,4),(7,31),(10,34),(11,3),(10,12),(9,14),(8,2),(7,13),(6,16),(5,1),(4,24),(3,26),(2,0),(1,25),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L100
lemma L143 : SubRefuteFrom 120669 (inpA 4091) 6 := transportA [(31,27),(27,26),(29,25),(28,24),(27,23),(26,22),(25,21),(24,20),(23,19),(22,18),(21,17),(20,13),(19,11),(18,10),(17,9),(10,34),(13,32),(9,33),(13,8),(11,30),(11,7),(10,16),(9,14),(8,15),(7,6),(6,12),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L17
lemma L147 : SubRefuteFrom 469878528 (inpA 4091) 5 := subRefuteFrom_mono (by decide +kernel) L146
lemma L151 : SubRefuteFrom 29127 (inpA 4091) 5 := subRefuteFrom_mono (by decide +kernel) L150
lemma L148 : SubRefuteFrom 3461952 (inpA 4091) 5 := subRefuteFrom_mono (by decide +kernel) L118
lemma L152 : SubRefuteFrom 58240 (inpA 4091) 4 := transportA [(29,27),(29,26),(28,25),(27,24),(26,23),(25,22),(24,21),(23,17),(22,16),(21,15),(17,14),(16,13),(17,12),(17,11),(16,10),(15,32),(14,30),(13,31),(12,9),(11,8),(10,7),(9,20),(8,18),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L28
abbrev LL155 : List (ℕ × ℕ) := [(392000983,10),(511305600,9),(453097179,9),(251720655,9),(251719695,7),(426086425,7),(112347,7),(120669,7),(469878528,6),(29127,6),(3461952,6),(436314112,5),(58240,5),(36873,4)]
abbrev II155 : List W := mkInpwA 528349151 409772417 LL155 (inpA 4091)
abbrev ff155 (k : ℕ) (s : St) : Bool := !noptF 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rr155 : List St := (II155.sublists.filter (fun l => reqIn 528349151 [2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9e69a59659249248a28a1 11 l)).map (fun l => ⟨0, Nat.sub 0x9e69a59659249248a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc155 : checkNodeS 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9e69a59659249248a28a1 11 LL155 = true := by decide +kernel
def ok155 : List St := (rr155).flatMap (kidsL 528349151 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os155_0 : ((ok155).take 43).all (ff155 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os155_1 : ((ok155).drop 43).all (ff155 10) = true := by decide +kernel
lemma os155 : (ok155).all (ff155 10) = true := all_first (ok155) (ff155 10) 43 os155_0 os155_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo155 : (rr155).all (ff155 11) = true := expand_refute 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 8 (rr155) (by decide +kernel) os155
lemma L155 : RootFree 528349151 (inpA 4091) 11 [2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS cc155 (bc L544 (bc L545 (bc L140 (bc L139 (bc L142 (bc L552 (bc L144 (bc L143 (bc L147 (bc L151 (bc L148 (bc L153 (bc L152 (bc L154 ball_nil)))))))))))))) oo155
lemma L128 : SubRefuteFrom 453097179 (inpA 3583) 8 := subRefuteFrom_mono (by decide +kernel) L108
lemma L129 : SubRefuteFrom 255591360 (inpA 3583) 7 := transportA [(29,27),(29,26),(28,25),(27,32),(26,2),(25,20),(20,14),(20,24),(20,23),(14,31),(20,1),(1,13),(13,22),(14,21),(13,17),(14,16),(13,15),(2,11),(11,10),(10,9),(9,30),(2,0),(1,18),(0,12),(2,8),(1,7),(0,6),(2,5),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L31
lemma L130 : SubRefuteFrom 234939278 (inpA 3583) 7 := transportA [(29,23),(28,22),(29,21),(28,20),(22,32),(20,19),(23,18),(22,17),(21,16),(20,11),(19,10),(18,9),(17,8),(16,7),(7,31),(14,25),(10,6),(11,5),(10,4),(9,33),(8,27),(7,15),(6,3),(5,2),(4,1),(3,30),(2,24),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L67
lemma L131 : SubRefuteFrom 419534425 (inpA 3583) 6 := transportA [(33,29),(29,27),(27,23),(23,22),(29,21),(27,31),(13,20),(13,19),(13,25),(23,18),(22,17),(21,15),(20,11),(19,10),(18,9),(17,8),(8,14),(15,32),(14,7),(13,6),(10,26),(11,5),(10,12),(9,30),(8,4),(7,3),(6,24),(5,2),(4,16),(3,34),(2,1),(1,0),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L100
lemma L132 : SubRefuteFrom 251719695 (inpA 3583) 6 := transportA [(33,30),(30,29),(30,27),(30,24),(29,23),(24,22),(27,32),(24,2),(23,14),(24,26),(23,21),(22,20),(21,19),(20,18),(19,17),(18,15),(17,12),(14,11),(15,31),(14,1),(12,25),(11,10),(10,9),(9,8),(8,7),(7,6),(6,5),(5,3),(2,0),(3,34),(2,4),(1,16),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L92
lemma L133 : SubRefuteFrom 486659904 (inpA 3583) 6 := transportA [(33,30),(30,24),(29,23),(23,13),(27,31),(13,25),(25,22),(24,1),(23,21),(22,20),(21,19),(20,18),(19,17),(18,15),(17,12),(13,14),(15,32),(14,26),(13,11),(12,2),(11,10),(10,16),(1,34),(2,28),(1,9),(1,4),(2,8),(4,7),(1,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L92
lemma L134 : SubRefuteFrom 7456512 (inpA 3583) 5 := subRefuteFrom_mono (by decide +kernel) L116
lemma L135 : SubRefuteFrom 3408717 (inpA 3583) 5 := subRefuteFrom_mono (by decide +kernel) L119
lemma L136 : SubRefuteFrom 184595136 (inpA 3583) 5 := transportA [(30,29),(30,27),(29,26),(28,25),(27,32),(26,24),(25,20),(24,2),(20,18),(20,17),(18,15),(17,14),(16,13),(15,31),(14,12),(13,19),(12,1),(2,33),(2,9),(1,21),(2,8),(1,7),(3,6),(2,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L35
lemma L137 : SubRefuteFrom 221511693 (inpA 3583) 5 := transportA [(30,29),(30,27),(29,26),(28,25),(27,32),(26,2),(25,24),(24,20),(20,31),(20,1),(18,19),(2,33),(2,3),(1,0),(0,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L138 : RootFree 528349151 (inpA 3583) 11 [258048,2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS (target := 409772417) (ngoal := 118576734) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9659659249238e2) (lanes := [(453097179,9),(255591360,8),(234939278,8),(419534425,7),(251719695,7),(486659904,7),(7456512,6),(3408717,6),(184595136,6),(221511693,6)]) (by decide +kernel) (bc L128 (bc L129 (bc L130 (bc L131 (bc L132 (bc L133 (bc L134 (bc L135 (bc L136 (bc L137 ball_nil)))))))))) (by decide +kernel)
lemma L112 : SubRefuteFrom 453097152 (inpA 4095) 6 := transportA [(32,29),(29,26),(30,24),(29,23),(23,31),(26,22),(24,1),(23,21),(22,20),(21,19),(20,18),(19,17),(18,14),(17,12),(1,33),(14,11),(13,27),(12,3),(11,10),(10,34),(1,16),(1,9),(3,28),(3,4),(1,8),(4,7),(3,6),(1,5),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L82
lemma L126 : SubRefuteFrom 3461133 (inpA 4095) 4 := transportA [(26,23),(23,22),(24,21),(23,20),(22,19),(21,27),(20,3),(19,18),(18,15),(15,28),(14,4),(4,12),(12,16),(4,2),(3,25),(2,1),(1,0),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L80
abbrev LL127 : List (ℕ × ℕ) := [(392000983,10),(251720655,9),(391906775,9),(453097179,9),(391999511,8),(503441280,8),(426086425,7),(453097152,7),(187478027,7),(7456512,6),(45771,6),(3408717,6),(374867328,6),(357827904,6),(3461952,6),(119275968,5),(436314138,5),(1863687,5),(374956032,5),(3461133,5),(357826581,5)]
abbrev II127 : List W := mkInpwA 528349151 409772417 LL127 (inpA 4095)
abbrev ff127 (k : ℕ) (s : St) : Bool := !noptF 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 k s.ls s.pz s.ws
abbrev rr127 : List St := (II127.sublists.filter (fun l => reqIn 528349151 [8726282760,258048,2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x269a69a69a59659659649248e38a28a1 11 l)).map (fun l => ⟨0, Nat.sub 0x269a69a69a59659659649248e38a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cc127 : checkNodeS 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x269a69a69a59659659649248e38a28a1 11 LL127 = true := by decide +kernel
def ok127 : List St := (rr127).flatMap (kidsL 528349151 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os127_0 : ((ok127).take 47).all (ff127 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os127_1 : ((ok127).drop 47).all (ff127 10) = true := by decide +kernel
lemma os127 : (ok127).all (ff127 10) = true := all_first (ok127) (ff127 10) 47 os127_0 os127_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oo127 : (rr127).all (ff127 11) = true := expand_refute 528349151 409772417 118576734 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 8 (rr127) (by decide +kernel) os127
lemma L127 : RootFree 528349151 (inpA 4095) 11 [8726282760,258048,2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := prove_rootFreeS cc127 (bc L231 (bc L109 (bc L227 (bc L108 (bc L228 (bc L363 (bc L291 (bc L112 (bc L292 (bc L116 (bc L121 (bc L119 (bc L114 (bc L115 (bc L118 (bc L125 (bc L80 (bc L124 (bc L123 (bc L126 (bc L122 ball_nil))))))))))))))))))))) oo127
lemma L204 : RootFree 528349151 (inpA 4095) 11 [258048,2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := rootFree_split 8726282760 (by decide +kernel) L138 L127
lemma L205 : RootFree 528349151 (inpA 4095) 11 [2181570690,4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := rootFree_split 258048 (by decide +kernel) L155 L204
lemma L206 : RootFree 528349151 (inpA 4095) 11 [4363141380,16515072,1056964608,63,17452565520,1090785345,4032] := rootFree_split 2181570690 (by decide +kernel) L166 L205
lemma L207 : RootFree 528349151 (inpA 4095) 11 [16515072,1056964608,63,17452565520,1090785345,4032] := rootFree_split 4363141380 (by decide +kernel) L168 L206
lemma L208 : RootFree 528349151 (inpA 4095) 11 [1056964608,63,17452565520,1090785345,4032] := rootFree_split 16515072 (by decide +kernel) L178 L207
lemma L209 : RootFree 528349151 (inpA 4095) 11 [63,17452565520,1090785345,4032] := rootFree_split 1056964608 (by decide +kernel) L188 L208
lemma L210 : RootFree 528349151 (inpA 4095) 11 [17452565520,1090785345,4032] := rootFree_split 63 (by decide +kernel) L191 L209
lemma L211 : RootFree 528349151 (inpA 4095) 11 [1090785345,4032] := rootFree_split 17452565520 (by decide +kernel) L201 L210
lemma L212 : RootFree 528349151 (inpA 4095) 11 [4032] := rootFree_split 1090785345 (by decide +kernel) L203 L211
lemma L213 : RootFree 528349151 (inpA 4095) 11 [] := rootFree_split 4032 (by decide +kernel) L107 L212
lemma L214 : SubRefuteFrom 528349151 (inpA 4095) 11 := subRefuteFrom_of_rootFree L213
lemma L215 : SubRefuteFrom 33814343711 (inpA 4095) 11 := transportA [(10,9),(10,8),(10,7),(10,6),(9,34),(8,33),(7,32),(6,31),(10,30),(9,29),(8,23),(7,17),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) L214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L216 : RootFree 33814345695 (inpA 4095) 12 [4032] := prove_rootFreeS (target := 6852223361) (ngoal := 26962122334) (m60 := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33814343711,12)]) (by decide +kernel) (bc L215 ball_nil) (by decide +kernel)
lemma L218 : RootFree 33814345695 (inpA 4095) 12 [] := rootFree_split 4032 (by decide +kernel) L217 L216
lemma L219 : SubRefuteFrom 33814345695 (inpA 4095) 12 := subRefuteFrom_of_rootFree L218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L539 : RootFree 68719476735 (inpA 4095) 13 [34905131040] := prove_rootFreeS (target := 6852223361) (ngoal := 61867253374) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33814345695,13)]) (by decide +kernel) (bc L219 ball_nil) (by decide +kernel)
lemma L540 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 34905131040 (by decide +kernel) L538 L539
lemma L541 : SubRefuteFrom 68719476735 (inpA 4095) 13 := subRefuteFrom_of_rootFree L540
lemma sTop : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) L541)
lemma main_refute : SubRefute CELL_FULL 13 := sTop

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6852223361 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (6852223361 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124814__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [21, 17]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124814__k14_aux

namespace PEqualNP.Outside.V_meta_124814__k14

open PEqualNP.Outside.V_meta_124814__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [21, 17]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [19, 16]⟩, ⟨.or, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_124814__k14

theorem PEqualNP.Outside.V_meta_124814__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124814__k14.methodWitness, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.V_meta_124814__k14.methodWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
    all_goals rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro C hf hb _ hr
    exact PEqualNP.Outside.V_meta_124814__k14.methodDonorExact.2 C hf hb hr
