import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125447__k15_aux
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
def mkPairs0 (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

def hdP (pq : ℕ × ℕ) : Bool := Nat.beq (pq.1 / 6) (pq.2 / 6) || Nat.beq (pq.1 % 6) (pq.2 % 6)
def hdL : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: l, s => bif hdP x then s :: hdL l (s + 1) else hdL l (s + 1)
def ixH (n : ℕ) (h : List ℕ) : List ℕ := if n ≤ 64 then [] else (List.range 64).map fun t => h.getD ((t * 37) % h.length) 0
def mkPre (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := (ixH P.length (hdL P 0)).map fun r => P.getD r (0, 0)
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  mkPre (mkPairs0 M target cells) ++ mkPairs0 M target cells
lemma hdL_lt (r : ℕ) : ∀ (P : List (ℕ × ℕ)) (s : ℕ), r ∈ hdL P s → r < s + P.length
  | [], s, h => by simp [hdL] at h
  | x :: l, s, h => by
    simp only [hdL, List.length_cons] at h ⊢
    cases hx : hdP x
    · rw [hx] at h; have := hdL_lt r l (s + 1) h; omega
    · rw [hx] at h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := hdL_lt r l (s + 1) h; omega
lemma ixH_lt {P : List (ℕ × ℕ)} {r : ℕ} (h : r ∈ ixH P.length (hdL P 0)) : r < P.length := by
  unfold ixH at h
  split_ifs at h with hl
  · simp at h
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    by_cases hb : t * 37 % (hdL P 0).length < (hdL P 0).length
    · rw [List.getD_eq_getElem _ _ hb]
      have := hdL_lt _ P 0 (List.getElem_mem hb); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)]; omega
lemma mkPre_length (P : List (ℕ × ℕ)) : (mkPre P).length = if P.length ≤ 64 then 0 else 64 := by
  unfold mkPre ixH; split_ifs <;> simp
lemma mkPre_mem {P : List (ℕ × ℕ)} {x : ℕ × ℕ} (h : x ∈ mkPre P) : x ∈ P := by
  unfold mkPre at h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  rw [List.getD_eq_getElem _ _ (ixH_lt hr)]
  exact List.getElem_mem _
lemma valid_mkPairs0 (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs0 M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  rcases List.mem_append.mp hpq with h | h
  · exact valid_mkPairs0 M target cells pq (mkPre_mem h)
  · exact valid_mkPairs0 M target cells pq h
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
def bOneK (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb : ℕ) (pre mid post : List W) (tt pz0 : ℕ) (z : W) (baseZ : ℕ) : Bool :=
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext))))
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    bOneK m60 guard d maxNext sz next a b sa sb pre mid post tt pz0 ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ baseZ)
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
def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true
def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))
def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))
def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n
def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)
def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x
def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x
def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))
def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b
def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b
def qUnsignedCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: rest =>
    let c := qUnsignedCovers rest
    (w.s1 ||| c.1, (w.s1 &&& c.1) ||| c.2)
def qSignedMasks (dup : ℕ) (w : W) : ℕ × ℕ :=
  let u := w.s1 ^^^ (w.s1 &&& dup)
  let p := u &&& w.s0
  (p,u ^^^ p)
def qSide (d : Bool) (x : ℕ × ℕ) : ℕ := if d then x.1 else x.2
def qPairOr (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ||| b.1,a.2 ||| b.2)
def qForceFold (dup : ℕ) : List W → ℕ × ℕ
  | [] => (0,0)
  | w::ws =>
    let x := qSignedMasks dup w
    let tail := qForceFold dup ws
    if x.1 == 0 || x.2 == 0 then tail else qPairOr x tail
def qForceMasks (ws : List W) := qForceFold (qUnsignedCovers ws).2 ws
def QForcePrivate (ws : List W) (w : W) (r : ℕ) (d : Bool) : Prop :=
  w ∈ ws ∧ w.s1.testBit r = true ∧ w.s0.testBit r = d ∧ ∀ u ∈ ws, u.s1.testBit r = true → u = w
def kwForce (n d rowStarts : ℕ) (ws : List W) : Bool :=
  let a := qForceMasks ws
  (kwRowBits rowStarts d a.1 &&& kwRowBits rowStarts d a.2 == 0) &&
  (kwColBits n d a.1 &&& kwColBits n d a.2 == 0)
def stP {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : β := Prod.rec (motive := fun _ => β) f p
theorem stP_eq {β : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → β) : stP p f = f p.1 p.2 := by cases p; rfl
def qCovS (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) ws
def qForceFoldS (dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) ws

def fdN (a s : ℕ) : ℕ := Nat.lor a (Nat.shiftRight a s)

def rowT (L x : ℕ) : ℕ := Nat.lor (Nat.add (Nat.land x L) L) x

def colT (d x : ℕ) : ℕ :=
  fdN (fdN (fdN (fdN (fdN x (Nat.mul 16 d)) (Nat.mul 8 d)) (Nat.mul 4 d)) (Nat.mul 2 d)) (Nat.mul 1 d)
def kwForceM (d L H cm full : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qForceFoldS dup ws) fun a1 a2 => stT (Nat.land a1 full) fun x => stT (Nat.land a2 full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)
def kwTop (n d : ℕ) : ℕ := Nat.shiftRight (Nat.mul (kwRowStarts d n) (Nat.pow 2 d)) 1
def kwFull (n d : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul n d)) 1

def shW (D : ℕ) (ws : List W) : List W :=
  List.rec (motive := fun _ => List W) []
    (fun w _ ih => (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D, Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: ih) ws
def preD (n d : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 64 0 (Nat.ble (Nat.mul n d) 64)
def qFoldR (B dup : ℕ) (ws : List W) : ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun w _ ih => stP ih fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble B q))
            (Nat.ble B p)) ws
def kwForceR (d L H cm full D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun _ dp => stT dp fun dup =>
    stP (qFoldR (Nat.pow 2 D) dup ws) fun a1 a2 =>
    stT (Nat.land (Nat.shiftRight a1 D) full) fun x => stT (Nat.land (Nat.shiftRight a2 D) full) fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (Nat.beq (Nat.land cm (Nat.land (colT d x) (colT d y))) 0)
            (Nat.beq (Nat.land H (Nat.land (rowT L x) (rowT L y))) 0))
          true (Nat.beq y 0))
        true (Nat.beq x 0)

structure V where
  p : ℕ
  m : ℕ
  c : ℕ

def ndf (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)
def vCol (p m U : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) 0 p (Nat.beq (Nat.land m U) 0))
    (Bool.rec (motive := fun _ => ℕ) m (Nat.lor p m) (Nat.beq (Nat.land m U) 0))
    (Nat.beq (Nat.land p U) 0)
def vMk (U p m : ℕ) : V := ⟨p, m, vCol p m U⟩
def vOf (D U : ℕ) (w : W) : V := vMk U (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D)
def vAll (D U : ℕ) (k : List V → Bool) (ws : List W) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun w _ ih acc => ih (vOf D U w :: acc)) ws
def vAcc (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) k
    (fun v _ ih a b c e => ih (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))) vs
def vFix (v : V) (z : ℕ) : V :=
  Bool.rec (motive := fun _ => V)
    (Bool.rec (motive := fun _ => V) ⟨0, 0, 0⟩ ⟨0, 0, Nat.land v.c v.p⟩ (Nat.beq (Nat.land z v.m) 0))
    (Bool.rec (motive := fun _ => V) ⟨0, 0, Nat.land v.c v.m⟩ v (Nat.beq (Nat.land z v.m) 0))
    (Nat.beq (Nat.land z v.p) 0)
def vUp1 (on : ℕ) (v : V) : V :=
  Bool.rec (motive := fun _ => V) (vFix v (Nat.land v.c on)) v (Nat.beq (Nat.land v.c on) 0)
def vUpd (on : ℕ) (k : List V → Bool) (vs : List V) : List V → Bool :=
  List.rec (motive := fun _ => List V → Bool) k (fun v _ ih acc => ih (vUp1 on v :: acc)) vs
def rowS (d L H cm x : ℕ) : ℕ := Nat.mul (Nat.shiftRight (Nat.land H (rowT L x)) (Nat.pred d)) cm
def colS (d cm RS x : ℕ) : ℕ := Nat.mul (Nat.land cm (colT d x)) RS
def vR4 (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (on A B C E : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) (vUpd on (fun vs' => ih vs' A B C E) vs []) (ih vs A B C E) (Nat.beq on 0))
      (Nat.beq (Nat.land C E) 0))
    (Nat.beq (Nat.land A B) 0)
def vR3 (d L H cm RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b fp fn on : ℕ) : Bool :=
  vR4 ih vs on
    (Nat.lor A (rowS d L H cm (Nat.lor fp (ndf C b))))
    (Nat.lor B (rowS d L H cm (Nat.lor fn (ndf E a))))
    (Nat.lor C (colS d cm RS (Nat.lor fn (ndf A a))))
    (Nat.lor E (colS d cm RS (Nat.lor fp (ndf B b))))
def vR2 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m g : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (vR3 d L H cm RS ih vs A B C E a b (ndf full (Nat.lor m c1)) (ndf full (Nat.lor p c1)) (ndf full (Nat.lor g c2)))
    (Nat.beq (ndf full (Nat.lor g c1)) 0)
def vR1 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 p m : ℕ) : Bool :=
  vR2 d L H cm full RS ih vs A B C E a b c1 c2 p m (Nat.lor p m)
def vR0 (d L H cm full RS : ℕ) (ih : List V → ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) (A B C E a b c1 c2 : ℕ) : Bool :=
  vR1 d L H cm full RS ih vs A B C E a b c1 c2 (ndf a (Nat.lor B C)) (ndf b (Nat.lor A E))
def vRound (d L H cm full RS : ℕ) : ℕ → List V → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => List V → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih vs A B C E => vAcc (vR0 d L H cm full RS ih vs A B C E) vs 0 0 0 0)
def qProp (fuel d L H cm full RS D : ℕ) (ws : List W) : Bool :=
  stP (qCovS ws) fun u1 u2 =>
      vAll D (Nat.shiftRight (ndf u1 u2) D) (fun vs => vRound d L H cm full RS fuel vs 0 0 0 0) ws []
def kwGuardQ (cell target k : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) true
    (stT (kwPos cell target (List.range 36)).length fun n =>
     stT (kwNeg cell target (List.range 36)).length fun d =>
     stT (kwTop n d) fun H => stT (kwFull n d) fun full =>
     stT (Nat.xor full H) fun L =>
     stT (Nat.sub (Nat.pow 2 d) 1) fun cm => stT (preD n d) fun D =>
     Bool.rec (motive := fun _ => Bool) false
       (Bool.rec (motive := fun _ => Bool) true (stT (kwRowStarts d n) fun RS => qProp 4 d L H cm full RS D ws) (Nat.ble 1 d))
       (kwForceR d L H cm full D ws))
    (Nat.beq k (Nat.succ (lenW ws)))
def kwGuardH (m60 cell target k : ℕ) (ws : List W) : Bool := kwGuardQ cell target k ws
lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuardH m60 cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  unfold bOne bOneL bOneG bOneK kidsBOne rOfW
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
  change !(kwGuardH m60 cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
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
theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp
theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp
theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]
theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)
theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh
theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r
theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm
theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩
theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩
theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi
theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh
def QDir (d : Bool) (w i j : ℕ) := w.testBit i = d ∧ w.testBit j = !d
structure Q2Fact (pairs : List (ℕ × ℕ)) (s : Finset ℕ) where
  word : ℕ
  color : ℕ → Option Bool
  mono : ∀ i j, QDir true word i j → ∃ w ∈ s, color w = none ∧ QDir true w i j
  covers : ∀ i j, (i,j) ∈ pairs → word.testBit i ≠ word.testBit j ∨
    ∃ w ∈ s, ∃ d : Bool, color w = some d ∧ QDir d w i j
def QUnate (pairs : List (ℕ × ℕ)) (s : Finset ℕ) (sg : ℕ → Bool) : Prop :=
  ∀ i j, (i,j) ∈ pairs → ∃ w ∈ s, QDir (sg w) w i j
theorem q2_of_unate {ps s sg} (h : QUnate ps s sg) : Nonempty (Q2Fact ps s) := by
  refine ⟨⟨0,fun w => some (sg w), ?_, ?_⟩⟩
  · intro i j hh; simp [QDir] at hh
  · intro i j hij; obtain ⟨w,hw,hd⟩ := h i j hij; exact Or.inr ⟨w,hw,sg w,rfl,hd⟩
theorem qDir_ne {d : Bool} {w i j : ℕ} (h : QDir d w i j) : w.testBit i ≠ w.testBit j := by
  obtain ⟨h1,h2⟩ := h; rw [h1,h2]; cases d <;> decide
theorem qDir_bop {d : Bool} {M a b z i j : ℕ} (hz : z ∈ bopM M a b) (h : QDir d z i j) :
    QDir d a i j ∨ QDir d b i j := by
  cases d
  · exact bopM_anti M i j a b z hz h
  · exact bopM_mon M i j a b z hz h
theorem q2_pure {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ}
    (na : a ∉ r) (nb : b ∉ r) (hz : z ∈ bopM M a b) (old : Q2Fact ps (insert z r)) :
    Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let color := fun w => if w = a ∨ w = b then old.color z else old.color w
  have move {d : Bool} {c : Option Bool} {i j w : ℕ} (hw : w ∈ insert z r) (hc : old.color w = c)
      (hd : QDir d w i j) : ∃ v ∈ insert a (insert b r), color v = c ∧ QDir d v i j := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases qDir_bop hz hd with ha | hb
      · exact ⟨a,by simp,by simp [color,hc],ha⟩
      · exact ⟨b,by simp,by simp [color,hc],hb⟩
    · have hna : w ≠ a := fun e => na (e ▸ hw)
      have hnb : w ≠ b := fun e => nb (e ▸ hw)
      exact ⟨w,by simp [hw],by simp [color,hna,hnb,hc],hd⟩
  refine ⟨⟨old.word,color,?_,?_⟩⟩
  · intro i j hq
    obtain ⟨w,hw,hc,hd⟩ := old.mono i j hq
    exact move hw hc hd
  · intro i j hij; rcases old.covers i j hij with hq | ⟨w,hw,d,hc,hd⟩
    · exact Or.inl hq
    · obtain ⟨v,hv,vc,vd⟩ := move hw hc hd; exact Or.inr ⟨v,hv,d,vc,vd⟩
theorem q2_unary {ps : List (ℕ × ℕ)} {M a z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hm : ∀ p ∈ ps, M.testBit p.1 = true ∧ M.testBit p.2 = true)
    (hz : z ∈ uopM M a) (old : QUnate ps (insert z r) sg) :
    Nonempty (Q2Fact ps (insert a r)) := by
  let c := fun v => if v = a then none else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Or.inl (uopM_sep M i j (hm _ hij).1 (hm _ hij).2 a v hz (qDir_ne hd))
  · by_cases eq : v = a
    · exact Or.inl (eq ▸ qDir_ne hd)
    · exact Or.inr ⟨v,by simp [hv],sg v,by simp [c,eq],hd⟩
theorem q2_shared {ps : List (ℕ × ℕ)} {M a b z : ℕ} {r : Finset ℕ} {sg : ℕ → Bool}
    (hab : a ≠ b) (hz : z ∈ bopM M a b) (hb : b ∈ r → sg b = sg z)
    (old : QUnate ps (insert z r) sg) : Nonempty (Q2Fact ps (insert a (insert b r))) := by
  let c := fun v => if v = a then none else if v = b then some (sg z) else some (sg v)
  refine ⟨⟨a,c,fun _ _ h => ⟨a,by simp,by simp [c],h⟩,?_⟩⟩
  intro i j hij; obtain ⟨v,hv,hd⟩ := old i j hij
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases qDir_bop hz hd with ha | hb'
    · exact Or.inl (qDir_ne ha)
    · exact Or.inr ⟨b,by simp,sg v,by simp [c,Ne.symm hab],hb'⟩
  · by_cases ea : v = a
    · exact Or.inl (ea ▸ qDir_ne hd)
    · refine Or.inr ⟨v,by simp [hv],sg v,?_,hd⟩
      by_cases eb : v = b
      · subst v; simp [c,Ne.symm hab,hb hv]
      · simp [c,ea,eb]
theorem qUnate_tight {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ p ∈ ps, target.testBit p.1 = true ∧ target.testBit p.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : s.card = zs.length+1) :
    QUnate ps s (fun _ => true) := by
  intro i j him
  exact liveTrace_tight (fun w => QDir true w i j) (hp _ him) (fun _ _ _ hz h => qDir_bop hz h) h hc
theorem qUnate_slack {M target : ℕ} {ps : List (ℕ × ℕ)} {zs : List ℕ} {s : Finset ℕ}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card) : ∃ sg, QUnate ps s sg := by
  have card := liveTrace_card h
  by_cases eq : s.card = zs.length+1
  · exact ⟨_,qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) h eq⟩
  · obtain ⟨R,S,hR,hS,hd,hc'⟩ := liveTrace_slack1_split hp zs s h (by omega)
    refine ⟨fun w => decide (w ∈ R),?_⟩
    intro i j hm
    obtain ⟨idx,hi,he⟩ := List.getElem_of_mem hm
    rcases hc' idx hi with ⟨w,hw,hd'⟩ | ⟨w,hw,hd'⟩
    · exact ⟨w,hR hw,by simpa [QDir,he,hw] using hd'⟩
    · have nr := Finset.disjoint_right.mp hd hw
      exact ⟨w,hS hw,by simpa [QDir,he,nr] using hd'⟩
theorem q2_of_trace {M target : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ ps, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hc : zs.length ≤ s.card+1) :
    Nonempty (Q2Fact ps s) := by
  induction zs generalizing s with
  | nil =>
    obtain ⟨sg,hs⟩ := qUnate_slack hp h (by simp); exact q2_of_unate hs
  | cons z zs ih =>
    by_cases small : (z::zs).length ≤ s.card
    · obtain ⟨sg,hs⟩ := qUnate_slack hp h small; exact q2_of_unate hs
    have exactCard : s.card = zs.length := by simp only [List.length_cons] at hc small; omega
    rcases h with ⟨s',⟨F,r,hok,hout,hs,rfl⟩,ht⟩
    have znot : z ∉ r := fun hz => hout (hs ▸ Finset.mem_union_right _ hz)
    have newCard : (insert z r).card = r.card+1 := Finset.card_insert_of_notMem znot
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hset : s = insert a (insert b r) := by rw [hs]; ext w; simp
      rw [hset] at exactCard ⊢
      by_cases ha : a ∈ r <;> by_cases hb : b ∈ r
      · have rc : r.card = zs.length := by simpa [ha,hb] using exactCard
        exact q2_shared hab hz (fun _ => rfl) (qUnate_tight (fun p h => ⟨(hp p h).2.1,(hp p h).2.2.2⟩) ht (by omega))
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        exact q2_shared hab hz (fun h => (hb h).elim) hsg
      · have rc : r.card+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
        have hz' : z ∈ bopM M b a := by simpa [bopM,Nat.and_comm b a,Nat.or_comm b a] using hz
        rw [Finset.insert_comm a b]
        exact q2_shared (Ne.symm hab) hz' (fun h => (ha h).elim) hsg
      · have rc : r.card+1+1 = zs.length := by simpa [ha,hb,hab,Finset.card_insert_of_notMem] using exactCard
        obtain ⟨ft⟩ := ih ht (by omega)
        exact q2_pure ha hb hz ft
    · have hset : s = insert a r := by rw [hs]; ext; simp
      rw [hset] at exactCard ⊢
      have rc : zs.length ≤ r.card+1 := by rw [← exactCard]; exact Finset.card_insert_le _ _
      obtain ⟨sg,hsg⟩ := qUnate_slack hp ht (by omega)
      exact q2_unary (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) hz hsg
def QUniq (s : Finset ℕ) (w i j : ℕ) : Prop :=
  ∀ v ∈ s, v.testBit i ≠ v.testBit j → v = w
theorem qUniqueQDir {ps s w i j} (q : Q2Fact ps s) (hu : QUniq s w i j)
    (diff : q.word.testBit i ≠ q.word.testBit j) :
    q.color w = none ∧ (q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) := by
  cases h1 : q.word.testBit i <;> cases h2 : q.word.testBit j <;> simp_all only [ne_eq,not_true_eq_false]
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono j i ⟨h2,h1⟩
    have eq := hu v hv (by simp [v0,v1])
    subst w; exact ⟨vc,v0.symm,v1.symm⟩
  · obtain ⟨v,hv,vc,v1,v0⟩ := q.mono i j ⟨h1,h2⟩
    have eq := hu v hv (by simp [v1,v0])
    subst w; exact ⟨vc,v1.symm,v0.symm⟩
theorem qUnique_alt {ps s w i j} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hu : QUniq s w i j) :
    (q.color w = none ∧ q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j) ∨
    (∃ d, q.color w = some d ∧ QDir d w i j) := by
  rcases q.covers i j hp with hd | ⟨v,hv,d,vc,vd⟩
  · exact Or.inl (qUniqueQDir q hu hd)
  · have eq := hu v hv (qDir_ne vd)
    subst w; exact Or.inr ⟨d,vc,vd⟩
theorem qShared_forced {ps s w i j i' j'} (q : Q2Fact ps s) (hp : (i,j) ∈ ps) (hp' : (i',j') ∈ ps)
    (hu : QUniq s w i j) (hu' : QUniq s w i' j') (opp : w.testBit i ≠ w.testBit i') :
    q.word.testBit i = w.testBit i ∧ q.word.testBit j = w.testBit j := by
  rcases qUnique_alt q hp hu with hh | ⟨d,hd,hi,_⟩
  · exact hh.2
  · rcases qUnique_alt q hp' hu' with hh | ⟨d',hd',hi',_⟩
    · simp [hd] at hh
    · have he : d = d' := Option.some.inj (hd.symm.trans hd')
      exact (opp (hi.trans (he.trans hi'.symm))).elim
theorem qCover_mem {ws : List W} {w : W} {r : ℕ} (hm : w ∈ ws) (hw : w.s1.testBit r = true) :
    (qUnsignedCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hm
  | cons a t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with he | ht
    · subst w; exact Or.inl hw
    · exact Or.inr (ih ht)
theorem qCover_double {ws : List W} {a b : W} {r : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b)
    (h1 : a.s1.testBit r = true) (h2 : b.s1.testBit r = true) : (qUnsignedCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at ha
  | cons w t ih =>
    rw [qUnsignedCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp ha with e1 | t1 <;> rcases List.mem_cons.mp hb with e2 | t2
    · exact False.elim (hne (e1.trans e2.symm))
    · subst a; exact Or.inl ⟨h1,qCover_mem t2 h2⟩
    · subst b; exact Or.inl ⟨h2,qCover_mem t1 h1⟩
    · exact Or.inr (ih t1 t2)
theorem qSigned_true {dup : ℕ} {w : W} {r : ℕ} {d : Bool} (h : (qSide d (qSignedMasks dup w)).testBit r = true) :
    w.s1.testBit r = true ∧ dup.testBit r = false ∧ w.s0.testBit r = d := by
  cases d <;> cases h1 : w.s1.testBit r <;> cases hd : dup.testBit r <;> cases h0 : w.s0.testBit r <;>
    simp_all [qSide,qSignedMasks,Nat.testBit_xor]
theorem qSide_or (d : Bool) (a b : ℕ × ℕ) :
    qSide d (qPairOr a b) = qSide d a ||| qSide d b := by cases d <;> rfl
theorem qForceFold_bit {dup r : ℕ} {ws : List W} {d : Bool} :
    (qSide d (qForceFold dup ws)).testBit r = true →
    ∃ w ∈ ws, (qSide d (qSignedMasks dup w)).testBit r = true ∧ qSide (!d) (qSignedMasks dup w) ≠ 0 := by
  induction ws with
  | nil => cases d <;> simp [qForceFold,qSide]
  | cons w t ih =>
    intro h
    simp only [qForceFold] at h
    split at h
    · obtain ⟨u,ht,hb,hm⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ ht,hb,hm⟩
    · rename_i hn
      rw [qSide_or,Nat.testBit_lor,Bool.or_eq_true] at h
      rcases h with hw | ht
      · refine ⟨w,List.mem_cons_self,hw,?_⟩
        cases d <;> simp_all [qSide,Bool.or_eq_true]
      · obtain ⟨u,hu,hb,hm⟩ := ih ht
        exact ⟨u,List.mem_cons_of_mem _ hu,hb,hm⟩
theorem qSigned_private {ws : List W} {w : W} {r : ℕ} {d : Bool} (hm : w ∈ ws)
    (h : (qSide d (qSignedMasks (qUnsignedCovers ws).2 w)).testBit r = true) : QForcePrivate ws w r d := by
  obtain ⟨hw,hd,h0⟩ := qSigned_true h
  refine ⟨hm,hw,h0,?_⟩
  intro u hu hb
  by_contra hn
  have hh := qCover_double hu hm hn hb hw
  simp_all
theorem qForce_private {ws : List W} {r : ℕ} {d : Bool}
    (h : (qSide d (qForceMasks ws)).testBit r = true) :
    ∃ w, QForcePrivate ws w r d ∧ ∃ s, QForcePrivate ws w s (!d) := by
  obtain ⟨w,hm,hw,hn⟩ := qForceFold_bit h
  obtain ⟨s,hs⟩ := Nat.exists_testBit_of_ne_zero hn
  exact ⟨w,qSigned_private hm hw,s,qSigned_private hm hs⟩
theorem kwForce_sound {n d : ℕ} {ws : List W} (rows cols : ℕ → Bool)
    (hp : ∀ i < n, ∀ j < d, (qForceMasks ws).1.testBit (i*d+j) = true → rows i = true ∧ cols j = false)
    (hn : ∀ i < n, ∀ j < d, (qForceMasks ws).2.testBit (i*d+j) = true → rows i = false ∧ cols j = true) :
    kwForce n d (kwRowStarts d n) ws = true := by
  simp only [kwForce,Bool.and_eq_true,beq_iff_eq]
  constructor
  · by_contra h
    obtain ⟨i,hi,⟨j,hj,h1⟩,j',hj',h2⟩ := kwRows_overlap h
    have := (hp i hi j hj h1).1
    have := (hn i hi j' hj' h2).1
    simp_all
  · by_contra h
    obtain ⟨j,hj,⟨i,hi,h1⟩,i',hi',h2⟩ := kwCols_overlap h
    have := (hp i hi j hj h1).2
    have := (hn i' hi' j hj h2).2
    simp_all
theorem qForce_private_data {M : ℕ} {ws : List W} {w : W} {ps lanes : List (ℕ × ℕ)} {r : ℕ} {d : Bool}
    (hf : ∀ v ∈ ws, WWF M ps lanes v) (hp : QForcePrivate ws w r d) :
    ∃ hr : r < ps.length,
      QUniq (ws.map W.tt).toFinset w.tt ps[r].1 ps[r].2 ∧ QDir d w.tt ps[r].1 ps[r].2 := by
  obtain ⟨hm,h1,h0,hu⟩ := hp
  rw [WWF_testBit_s1 (hf w hm)] at h1
  by_cases hr : r < ps.length
  · rw [dite_eq_left hr] at h1
    rw [WWF_testBit_s0 (hf w hm),dite_eq_left hr] at h0
    refine ⟨hr,?_,?_⟩
    · intro v hv hne
      obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have hot : u.s1.testBit r = true := by
        rw [WWF_testBit_s1 (hf u hmu),dite_eq_left hr]
        simpa using hne
      exact congrArg W.tt (hu u hmu hot)
    · unfold QDir
      cases hP : w.tt.testBit ps[r].1 <;> cases hN : w.tt.testBit ps[r].2 <;> cases d <;> simp_all
  · simp [hr] at h1
theorem qForce_endpoints {M : ℕ} {ws : List W} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)} {d : Bool}
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset) (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (qSide d (qForceMasks ws)).testBit (i*ns.length+j) = true) :
    q.word.testBit ps[i] = d ∧ q.word.testBit ns[j] = !d := by
  obtain ⟨v,pv,r,pr⟩ := qForce_private h
  obtain ⟨_,u1,d1⟩ := qForce_private_data hf pv
  obtain ⟨hr,u2,d2⟩ := qForce_private_data hf pr
  rw [kwPairs_get hi hj] at u1 d1
  have hm : (ps[i],ns[j]) ∈ kwPairs ps ns := kwPairs_get hi hj ▸ List.getElem_mem (kwPairs_index_lt hi hj)
  have hm' := List.getElem_mem hr
  have opp : v.tt.testBit ps[i] ≠ v.tt.testBit (kwPairs ps ns)[r].1 := by
    rw [d1.1, d2.1]; cases d <;> decide
  obtain ⟨hpos,hneg⟩ := qShared_forced q hm (by simpa only [Prod.mk.eta] using hm') u1 u2 opp
  exact ⟨hpos.trans d1.1,hneg.trans d1.2⟩
theorem qForce_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs0 M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs0 M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  let ps := kwPos M t cells; let ns := kwNeg M t cells
  let rows := fun i => if hh : i < ps.length then q.word.testBit ps[i] else false
  let cols := fun j => if hh : j < ns.length then q.word.testBit ns[j] else false
  apply kwForce_sound rows cols
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := true) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
  · intro i hi j hj h
    have hh := qForce_endpoints (ps := ps) (ns := ns) (d := false) q hf hi hj h
    have hi' : i < ps.length := hi
    have hj' : j < ns.length := hj
    simpa [rows,cols,hi',hj'] using hh
theorem nbeq0 (a : ℕ) : Nat.beq a 0 = (a == 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · have h1 : Nat.beq a 0 = false := by
      cases hh : Nat.beq a 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [h1]; symm; simpa using h
theorem qCovS_eq (ws : List W) : qCovS ws = qUnsignedCovers ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qCovS (w :: ws) = stP (qCovS ws)
      (fun c1 c2 => stT c1 fun u => stT c2 fun dd => (Nat.lor w.s1 u, Nat.lor (Nat.land w.s1 u) dd)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qUnsignedCovers]
    rfl
theorem qForceFoldS_eq (dup : ℕ) (ws : List W) : qForceFoldS dup ws = qForceFold dup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : qForceFoldS dup (w :: ws) = stP (qForceFoldS dup ws)
      (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor w.s1 (Nat.land w.s1 dup)) fun u =>
        stT (Nat.land u w.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := rfl
    rw [e, stP_eq, ih]
    simp only [stT_eq, qForceFold, qSignedMasks, qPairOr, nbeq0]
    generalize qForceFold dup ws = tail
    obtain ⟨t1, t2⟩ := tail
    have e1 : Nat.land (Nat.xor w.s1 (Nat.land w.s1 dup)) w.s0 = (w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 := rfl
    have e2 : Nat.xor (Nat.xor w.s1 (Nat.land w.s1 dup)) ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)
        = (w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) := rfl
    simp only [e1, e2]
    by_cases hp : ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0) = 0
    · simp [hp]
    · by_cases hq : ((w.s1 ^^^ (w.s1 &&& dup)) ^^^ ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0)) = 0
      · simp [hp, hq]
        cases ((w.s1 ^^^ (w.s1 &&& dup)) &&& w.s0 == 0) <;> rfl
      · simp [hp, hq]
        rw [beq_false_of_ne hp, beq_false_of_ne hq]
theorem fdN_bit {a s r : ℕ} (h : (fdN a s).testBit r = true) : a.testBit r = true ∨ a.testBit (r + s) = true := by
  have h' : (a ||| (a >>> s)).testBit r = true := h
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, Nat.add_comm s r] at h'
  exact h'
theorem fdN_ex {x a c d : ℕ} (ha : ∀ r, a.testBit r = true → ∃ t, x.testBit (r + t * d) = true) :
    ∀ r, (fdN a (Nat.mul c d)).testBit r = true → ∃ t, x.testBit (r + t * d) = true := by
  intro r h
  rcases fdN_bit h with h | h
  · exact ha r h
  · obtain ⟨t, ht⟩ := ha _ h
    refine ⟨c + t, ?_⟩
    have e : r + (c + t) * d = r + Nat.mul c d + t * d := by
      show r + (c + t) * d = r + c * d + t * d
      rw [Nat.add_mul]; omega
    rw [e]; exact ht
theorem colT_bit {d x r : ℕ} (h : (colT d x).testBit r = true) : ∃ t, x.testBit (r + t * d) = true :=
  fdN_ex (fdN_ex (fdN_ex (fdN_ex (fdN_ex (fun r h => ⟨0, by simpa using h⟩))))) r h
theorem rowT_bit {n d L x i : ℕ} (hd : 0 < d) (hL : ∀ i < n, L.testBit (i * d + (d - 1)) = false) (hi : i < n)
    (h : (rowT L x).testBit (i * d + (d - 1)) = true) : ∃ j < d, x.testBit (i * d + j) = true := by
  by_contra hc
  have hz : ∀ j < d, x.testBit (i * d + j) = false := by
    intro j hj
    cases hx : x.testBit (i * d + j)
    · rfl
    · exact absurd ⟨j, hj, hx⟩ hc
  have h' : (((x &&& L) + L) ||| x).testBit (i * d + (d - 1)) = true := h
  rw [Nat.testBit_lor, hz (d - 1) (by omega), Bool.or_false] at h'
  generalize hm : i * d = m at *
  have hA : ∀ r, m ≤ r → ((x &&& L) % 2 ^ (m + d)).testBit r = false := by
    intro r hr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_land]
    by_cases hr2 : r < m + d
    · have := hz (r - m) (by omega)
      rw [show m + (r - m) = r by omega] at this
      simp [this]
    · simp [hr2]
  have hB : L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    apply Nat.lt_pow_two_of_testBit
    intro r hr
    rw [Nat.testBit_mod_two_pow]
    by_cases hr2 : r < m + d
    · rw [show r = m + (d - 1) by omega, ← hm, hL i hi]; simp
    · simp [hr2]
  have key : (x &&& L) % 2 ^ (m + d) + L % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have hm0 : m = 0 := by rw [← hm, h0]; simp
      have : (x &&& L) % 2 ^ (m + d) < 2 ^ 0 := Nat.lt_pow_two_of_testBit _ (fun r hr => hA r (by omega))
      have e : (2:ℕ) ^ 0 = 1 := rfl
      omega
    · have hprev : L.testBit (m - 1) = false := by
        have := hL (i - 1) (by omega)
        have e : (i - 1) * d + (d - 1) = m - 1 := by
          rw [Nat.sub_mul, hm]; have : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
          omega
        rwa [e] at this
      have hmd : d ≤ m := by rw [← hm]; exact Nat.le_mul_of_pos_left d h0
      have hA' : (x &&& L) % 2 ^ (m + d) < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        by_cases e : r = m - 1
        · rw [e, Nat.testBit_mod_two_pow, Nat.testBit_land, hprev]; simp
        · exact hA r (by omega)
      have hlo : (L % 2 ^ (m + d)) % 2 ^ m < 2 ^ (m - 1) := by
        apply Nat.lt_pow_two_of_testBit
        intro r hr
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases e : r = m - 1
        · rw [e, hprev]; simp
        · have : ¬ r < m := by omega
          simp [this]
      have hhi : (L % 2 ^ (m + d)) / 2 ^ m < 2 ^ (d - 1) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add]; exact hB
      have hdm := Nat.div_add_mod (L % 2 ^ (m + d)) (2 ^ m)
      have e2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
        omega
      have hmul : 2 ^ m * ((L % 2 ^ (m + d)) / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hhi
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
      omega
  have hlt : ((x &&& L) + L) % 2 ^ (m + d) < 2 ^ (m + (d - 1)) := by
    rw [Nat.add_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) key
  have hf := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_mod_two_pow] at hf
  have : m + (d - 1) < m + d := by omega
  simp [this, h'] at hf
theorem kwTop_bit {n d r : ℕ} : (kwTop n d).testBit r = true ↔ ∃ i < n, 0 < d ∧ r = i * d + (d - 1) := by
  have e : kwTop n d = (kwRowStarts d n * 2 ^ d) >>> 1 := rfl
  rw [e, Nat.testBit_shiftRight, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq, kwRowStarts_bit]
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at h2
    · exact ⟨i, hi, h0, by omega⟩
  · rintro ⟨i, hi, h0, h⟩
    exact ⟨by omega, i, hi, by omega⟩
theorem kwFull_bit {n d r : ℕ} : (kwFull n d).testBit r = true ↔ r < n * d := by
  have e : kwFull n d = 2 ^ (n * d) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem kwForceM_of {n d : ℕ} {ws : List W} (h : kwForce n d (kwRowStarts d n) ws = true) :
    kwForceM d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) ws = true := by
  unfold kwForceM
  simp only [stP_eq, stT_eq, qCovS_eq, qForceFoldS_eq]
  unfold kwForce qForceMasks at h
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hr, hc⟩ := h
  generalize (qForceFold (qUnsignedCovers ws).2 ws).1 = a1 at *
  generalize (qForceFold (qUnsignedCovers ws).2 ws).2 = a2 at *
  have hfull : ∀ a q : ℕ, (Nat.land a (kwFull n d)).testBit q = true → a.testBit q = true ∧ q < n * d := by
    intro a q hq
    have hq' : (a &&& kwFull n d).testBit q = true := hq
    rw [Nat.testBit_land, Bool.and_eq_true, kwFull_bit] at hq'
    exact hq'
  have hrow : Nat.land (kwTop n d) (Nat.land (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)))
      (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : (kwTop n d &&& (rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a1 (kwFull n d)) &&&
      rowT (Nat.xor (kwFull n d) (kwTop n d)) (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, kwTop_bit] at hne'
    obtain ⟨⟨i, hi, hd, rfl⟩, h1, h2⟩ := hne'
    have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
      intro i hi
      have e : (Nat.xor (kwFull n d) (kwTop n d)) = kwFull n d ^^^ kwTop n d := rfl
      have hlt : i * d + (d - 1) < n * d := by
        have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
        rw [Nat.add_mul] at this; omega
      rw [e, Nat.testBit_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
    obtain ⟨j1, hj1, hx⟩ := rowT_bit hd hL hi h1
    obtain ⟨j2, hj2, hy⟩ := rowT_bit hd hL hi h2
    have b : (kwRowBits (kwRowStarts d n) d a1 &&& kwRowBits (kwRowStarts d n) d a2).testBit (i * d) = true := by
      simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one]
      exact ⟨⟨⟨i, hi, rfl⟩, j1, hj1, (hfull _ _ hx).1⟩, ⟨i, hi, rfl⟩, j2, hj2, (hfull _ _ hy).1⟩
    rw [hr] at b; simp at b
  have hcol : Nat.land (Nat.sub (Nat.pow 2 d) 1) (Nat.land (colT d (Nat.land a1 (kwFull n d))) (colT d (Nat.land a2 (kwFull n d)))) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.zero_testBit]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hne' : ((2 ^ d - 1) &&& (colT d (Nat.land a1 (kwFull n d)) &&& colT d (Nat.land a2 (kwFull n d)))).testBit r = true := hne
    rw [Nat.testBit_land, Nat.testBit_land, Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hne'
    obtain ⟨hrd, h1, h2⟩ := hne'
    obtain ⟨t1, hx⟩ := colT_bit h1
    obtain ⟨t2, hy⟩ := colT_bit h2
    have tn : ∀ t, r + t * d < n * d → t < n := by
      intro t ht
      exact Nat.lt_of_mul_lt_mul_right (a := d) (by omega)
    have b : (kwColBits n d a1 &&& kwColBits n d a2).testBit r = true := by
      simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit]
      exact ⟨⟨hrd, t1, tn _ (hfull _ _ hx).2, (hfull _ _ hx).1⟩, hrd, t2, tn _ (hfull _ _ hy).2, (hfull _ _ hy).1⟩
    rw [hc] at b; simp at b
  rw [hrow, hcol]
  cases Nat.beq (Nat.land a1 (kwFull n d)) 0 <;> cases Nat.beq (Nat.land a2 (kwFull n d)) 0 <;> rfl
theorem shW_eq (D : ℕ) (ws : List W) : shW D ws = ws.map fun w =>
    (⟨w.tt, w.lo >>> D, w.hi >>> D, w.s0 >>> D, w.s1 >>> D, w.a, w.b, w.c⟩ : W) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e, ih]; rfl
theorem preD_eq (M t : ℕ) (cells : List ℕ) :
    preD (kwPos M t cells).length (kwNeg M t cells).length = (mkPre (mkPairs0 M t cells)).length := by
  have e : mkPairs0 M t cells = kwPairs (kwPos M t cells) (kwNeg M t cells) := rfl
  rw [mkPre_length, e, kwPairs_length]
  unfold preD
  cases h : Nat.ble (Nat.mul (kwPos M t cells).length (kwNeg M t cells).length) 64
  · have : ¬ (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := fun hh => by
      rw [← Nat.ble_eq] at hh
      exact Bool.false_ne_true (h.symm.trans hh)
    rw [if_neg this]
  · have hh : (kwPos M t cells).length * (kwNeg M t cells).length ≤ 64 := Nat.ble_eq.mp h
    rw [if_pos hh]
theorem loOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : loOf (A ++ P) w >>> A.length = loOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_loOf, testBit_loOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem hiOf_shift (A P : List (ℕ × ℕ)) (w : ℕ) : hiOf (A ++ P) w >>> A.length = hiOf P w := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < P.length
  · have h2 : A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_pos hr, dif_pos h2, List.getElem_append_right (by omega)]
    simp
  · have h2 : ¬ A.length + r < (A ++ P).length := by rw [List.length_append]; omega
    rw [dif_neg hr, dif_neg h2]
theorem WWF_shift {M : ℕ} {A P lanes : List (ℕ × ℕ)} {w : W} (h : WWF M (A ++ P) lanes w) :
    WWF M P lanes ⟨w.tt, w.lo >>> A.length, w.hi >>> A.length, w.s0 >>> A.length, w.s1 >>> A.length, w.a, w.b, w.c⟩ where
  sub := h.sub
  hlo := by show w.lo >>> A.length = _; rw [h.hlo, loOf_shift]
  hhi := by show w.hi >>> A.length = _; rw [h.hhi, hiOf_shift]
  hs1 := by show w.s1 >>> A.length = (w.lo >>> A.length) ^^^ (w.hi >>> A.length); rw [h.hs1, Nat.shiftRight_xor_distrib]
  hs0 := by show w.s0 >>> A.length = (w.lo >>> A.length) &&& (w.s1 >>> A.length); rw [h.hs0, Nat.shiftRight_and_distrib]
  ha := h.ha
  hb := h.hb
  hc := h.hc
theorem qForce_shift {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (q : Q2Fact (mkPairs M t cells) (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwForce (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length)
      (shW (preD (kwPos M t cells).length (kwNeg M t cells).length) ws) = true := by
  rw [preD_eq, shW_eq]
  have e : (ws.map fun w => (⟨w.tt, w.lo >>> (mkPre (mkPairs0 M t cells)).length, w.hi >>> (mkPre (mkPairs0 M t cells)).length,
      w.s0 >>> (mkPre (mkPairs0 M t cells)).length, w.s1 >>> (mkPre (mkPairs0 M t cells)).length, w.a, w.b, w.c⟩ : W)).map W.tt
      = ws.map W.tt := by
    rw [List.map_map]; rfl
  refine qForce_mkPairs (lanes := lanes) ?_ ?_
  · rw [e]
    exact ⟨q.word, q.color, q.mono, fun i j h => q.covers i j (List.mem_append_right _ h)⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact WWF_shift (hf u hu)
theorem bleS (D p : ℕ) : Nat.ble (Nat.pow 2 D) p = !Nat.beq (Nat.shiftRight p D) 0 := by
  have e : Nat.shiftRight p D = p / 2 ^ D := Nat.shiftRight_eq_div_pow p D
  rw [e]
  cases h : Nat.ble (Nat.pow 2 D) p
  · have h1 : ¬ 2 ^ D ≤ p := fun hh => by
      have := Nat.ble_eq.mpr hh
      exact Bool.false_ne_true (h.symm.trans this)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · have h1 : 2 ^ D ≤ p := Nat.ble_eq.mp h
    have h2 : 0 < p / 2 ^ D := Nat.div_pos h1 (Nat.two_pow_pos D)
    cases h3 : Nat.beq (p / 2 ^ D) 0
    · rfl
    · have := Nat.beq_eq.mp h3; omega
theorem qCovS_sh (D : ℕ) (ws : List W) :
    qCovS (shW D ws) = (Nat.shiftRight (qCovS ws).1 D, Nat.shiftRight (qCovS ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e1 : ∀ (v : W) (vs : List W), qCovS (v :: vs) =
        (v.s1 ||| (qCovS vs).1, (v.s1 &&& (qCovS vs).1) ||| (qCovS vs).2) := by
      intro v vs
      have h : qCovS (v :: vs) = stP (qCovS vs) (fun c1 c2 => stT c1 fun u => stT c2 fun dd =>
        (Nat.lor v.s1 u, Nat.lor (Nat.land v.s1 u) dd)) := rfl
      rw [h]; simp only [stP_eq, stT_eq]; rfl
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    rw [e2, e1, e1, ih]
    refine Prod.ext ?_ ?_
    · exact (Nat.shiftRight_or_distrib).symm
    · change ((w.s1 >>> D) &&& ((qCovS ws).1 >>> D)) ||| ((qCovS ws).2 >>> D) = ((w.s1 &&& (qCovS ws).1) ||| (qCovS ws).2) >>> D
      rw [Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib]
theorem qFoldR_sh (D dup : ℕ) (ws : List W) :
    qForceFoldS (Nat.shiftRight dup D) (shW D ws) =
      (Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).1 D, Nat.shiftRight (qFoldR (Nat.pow 2 D) dup ws).2 D) := by
  induction ws with
  | nil => exact Prod.ext (Nat.zero_shiftRight D).symm (Nat.zero_shiftRight D).symm
  | cons w ws ih =>
    have e2 : shW D (w :: ws) = (⟨w.tt, Nat.shiftRight w.lo D, Nat.shiftRight w.hi D, Nat.shiftRight w.s0 D,
      Nat.shiftRight w.s1 D, w.a, w.b, w.c⟩ : W) :: shW D ws := rfl
    have f1 : ∀ (dp : ℕ) (v : W) (vs : List W), qForceFoldS dp (v :: vs) =
        stP (qForceFoldS dp vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dp)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (Nat.lor p t1, Nat.lor q t2) (t1, t2) (Nat.beq q 0))
            (t1, t2) (Nat.beq p 0)) := fun _ _ _ => rfl
    have f2 : ∀ (v : W) (vs : List W), qFoldR (Nat.pow 2 D) dup (v :: vs) =
        stP (qFoldR (Nat.pow 2 D) dup vs) (fun c1 c2 => stT c1 fun t1 => stT c2 fun t2 =>
        stT (Nat.xor v.s1 (Nat.land v.s1 dup)) fun u =>
        stT (Nat.land u v.s0) fun p =>
        stT (Nat.xor u p) fun q =>
          Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2)
            (Bool.rec (motive := fun _ => ℕ × ℕ) (t1, t2) (Nat.lor p t1, Nat.lor q t2) (Nat.ble (Nat.pow 2 D) q))
            (Nat.ble (Nat.pow 2 D) p)) := fun _ _ => rfl
    rw [e2, f1, f2, ih]
    simp only [stP_eq, stT_eq, bleS]
    have eu : Nat.xor (Nat.shiftRight w.s1 D) (Nat.land (Nat.shiftRight w.s1 D) (Nat.shiftRight dup D)) =
        Nat.shiftRight (Nat.xor w.s1 (Nat.land w.s1 dup)) D := by
      change (w.s1 >>> D) ^^^ ((w.s1 >>> D) &&& (dup >>> D)) = (w.s1 ^^^ (w.s1 &&& dup)) >>> D
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib]
    rw [eu]
    generalize Nat.xor w.s1 (Nat.land w.s1 dup) = u
    have ep : Nat.land (Nat.shiftRight u D) (Nat.shiftRight w.s0 D) = Nat.shiftRight (Nat.land u w.s0) D := by
      change (u >>> D) &&& (w.s0 >>> D) = (u &&& w.s0) >>> D
      rw [Nat.shiftRight_and_distrib]
    rw [ep]
    generalize Nat.land u w.s0 = p
    have eq : Nat.xor (Nat.shiftRight u D) (Nat.shiftRight p D) = Nat.shiftRight (Nat.xor u p) D := by
      change (u >>> D) ^^^ (p >>> D) = (u ^^^ p) >>> D
      rw [Nat.shiftRight_xor_distrib]
    rw [eq]
    generalize Nat.xor u p = q
    have eo : ∀ a b : ℕ, Nat.lor (Nat.shiftRight a D) (Nat.shiftRight b D) = Nat.shiftRight (Nat.lor a b) D := by
      intro a b
      change (a >>> D) ||| (b >>> D) = (a ||| b) >>> D
      rw [Nat.shiftRight_or_distrib]
    rw [eo, eo]
    cases Nat.beq (Nat.shiftRight p D) 0 <;> cases Nat.beq (Nat.shiftRight q D) 0 <;> rfl
theorem kwForceR_eq (d L H cm full D : ℕ) (ws : List W) :
    kwForceR d L H cm full D ws = kwForceM d L H cm full (shW D ws) := by
  unfold kwForceR kwForceM
  simp only [stP_eq, stT_eq]
  rw [qCovS_sh]
  simp only [qFoldR_sh]

def pickM (I : List W) : ℕ → List W :=
  List.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun w _ ih m => Bool.rec (motive := fun _ => List W) (ih (Nat.div m 2)) (w :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) I
def rootM (b : ℕ) (I : List W) (m : ℕ) : St := ⟨0, Nat.sub b (sumC (pickM I m)), pickM I m⟩
theorem all_of_eq {L R : List St} {f : St → Bool} (e : L = R) (h : R.all f = true) : L.all f = true := by
  subst e; exact h
theorem tb_ndf (x y r : ℕ) : (ndf x y).testBit r = (x.testBit r && !y.testBit r) := by
  have e : ndf x y = x ^^^ (x &&& y) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_land]
  cases x.testBit r <;> cases y.testBit r <;> rfl
theorem tb_lor (x y r : ℕ) : (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := Nat.testBit_lor x y r
theorem tb_land (x y r : ℕ) : (Nat.land x y).testBit r = (x.testBit r && y.testBit r) := Nat.testBit_land x y r
theorem tb_xor (x y r : ℕ) : (Nat.xor x y).testBit r = (x.testBit r ^^ y.testBit r) := Nat.testBit_xor x y r
theorem tb_shr (x D r : ℕ) : (Nat.shiftRight x D).testBit r = x.testBit (D + r) := Nat.testBit_shiftRight x
theorem bne0 {x : ℕ} (h : Nat.beq x 0 = false) : ∃ r, x.testBit r = true := by
  apply Nat.exists_testBit_of_ne_zero
  intro e; subst e; exact Bool.noConfusion h
theorem mulRow {d : ℕ} (hd : 0 < d) : ∀ (n z : ℕ), z < 2 ^ n → (∀ k, z.testBit k = true → k % d = 0) →
    ∀ r, (z * (2 ^ d - 1)).testBit r = true → z.testBit (r / d * d) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hk r hr
    by_cases z0 : z = 0
    · subst z0; simp at hr
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hz; omega
      · exact h
    have hlow : z % 2 ^ d ≤ 1 := by
      have : z % 2 ^ d < 2 ^ 1 := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_mod_two_pow]
        by_cases h1 : i < d
        · cases hb : z.testBit i
          · simp
          · have := hk i hb; rw [Nat.mod_eq_of_lt h1] at this; omega
        · simp [h1]
      omega
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hb : z % 2 ^ d * (2 ^ d - 1) < 2 ^ d := by
      calc _ ≤ 1 * (2 ^ d - 1) := Nat.mul_le_mul_right _ hlow
        _ < 2 ^ d := by omega
    have e : z * (2 ^ d - 1) = 2 ^ d * (z / 2 ^ d * (2 ^ d - 1)) + z % 2 ^ d * (2 ^ d - 1) := by
      conv_lhs => rw [← Nat.div_add_mod z (2 ^ d)]
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.testBit_two_pow_mul_add _ hb] at hr
    by_cases h : r < d
    · rw [ite_eq_left h] at hr
      rw [Nat.div_eq_of_lt h, Nat.zero_mul]
      have : z % 2 ^ d = 1 := by
        rcases Nat.lt_or_ge (z % 2 ^ d) 1 with h0 | h0
        · have : z % 2 ^ d = 0 := by omega
          rw [this, Nat.zero_mul, Nat.zero_testBit] at hr; exact Bool.noConfusion hr
        · omega
      have h2 : (z % 2 ^ d).testBit 0 = true := by rw [this]; rfl
      rw [Nat.testBit_mod_two_pow] at h2
      simpa [hd] using h2
    · rw [ite_eq_right h] at hr
      have hlt : z / 2 ^ d < 2 ^ (n - d) := by
        by_cases hdn : d ≤ n
        · rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]; rwa [Nat.sub_add_cancel hdn]
        · have : z < 2 ^ d := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.div_eq_of_lt this]; exact Nat.two_pow_pos _
      have h3 := ih (n - d) (by omega) (z / 2 ^ d) hlt (by
        intro k hk2
        rw [Nat.testBit_div_two_pow] at hk2
        have := hk _ hk2
        rwa [Nat.add_mod_right] at this) (r - d) hr
      rw [Nat.testBit_div_two_pow] at h3
      have e2 : (r - d) / d * d + d = r / d * d := by
        have : r / d = (r - d) / d + 1 := by
          conv_lhs => rw [show r = (r - d) + d by omega]
          exact Nat.add_div_right _ hd
        rw [this, Nat.add_mul, Nat.one_mul]
      rwa [e2] at h3
theorem rowS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' / d = r / d ∧ x.testBit r' = true := by
  have hL : ∀ i < n, (Nat.xor (kwFull n d) (kwTop n d)).testBit (i * d + (d - 1)) = false := by
    intro i hi
    have hlt : i * d + (d - 1) < n * d := by
      have : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
      rw [Nat.add_mul] at this; omega
    rw [tb_xor, kwFull_bit.mpr hlt, kwTop_bit.mpr ⟨i, hi, hd, rfl⟩]; rfl
  generalize hz : Nat.shiftRight (Nat.land (kwTop n d) (rowT (Nat.xor (kwFull n d) (kwTop n d)) x)) (Nat.pred d) = z at *
  have hzb : ∀ k, z.testBit k = true → ∃ i < n, k = i * d ∧ ∃ j < d, x.testBit (i * d + j) = true := by
    intro k hk
    rw [← hz, tb_shr, tb_land, Bool.and_eq_true, kwTop_bit] at hk
    obtain ⟨⟨i, hi, _, e⟩, h2⟩ := hk
    have e' : d - 1 + k = i * d + (d - 1) := e
    refine ⟨i, hi, by omega, ?_⟩
    have h2' : (rowT (Nat.xor (kwFull n d) (kwTop n d)) x).testBit (d - 1 + k) = true := h2
    rw [e'] at h2'
    exact rowT_bit hd hL hi h2'
  have h' : (z * (2 ^ d - 1)).testBit r = true := by rw [← hz]; exact h
  have h1 := mulRow hd z z Nat.lt_two_pow_self (fun k hk => by
    obtain ⟨i, _, e, _⟩ := hzb k hk; rw [e]; exact Nat.mul_mod_left i d) r h'
  obtain ⟨i, hi, e, j, hj, hx⟩ := hzb _ h1
  have ei : r / d = i := Nat.eq_of_mul_eq_mul_right hd e
  refine ⟨?_, i * d + j, ?_, hx⟩
  · rw [← Nat.div_lt_iff_lt_mul hd, ei]; exact hi
  · rw [ei, Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
theorem mulCol {d c : ℕ} (hd : 0 < d) (hc : c < 2 ^ d) : ∀ n, c * kwRowStarts d n < 2 ^ (n * d) ∧
    ∀ r, (c * kwRowStarts d n).testBit r = true → r < n * d ∧ c.testBit (r % d) = true := by
  intro n
  induction n with
  | zero => exact ⟨by simp [kwRowStarts], fun r h => by simp [kwRowStarts] at h⟩
  | succ n ih =>
    have hlt : kwRowStarts d n < 2 ^ (n * d) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases hb : (kwRowStarts d n).testBit i
      · rfl
      · obtain ⟨j, hj, e⟩ := (kwRowStarts_bit d n i).mp hb
        have : j * d < n * d := Nat.mul_lt_mul_of_pos_right hj hd
        omega
    have e0 : kwRowStarts d (n + 1) = 2 ^ (n * d) * 1 + kwRowStarts d n := by
      rw [Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one, Nat.or_comm]; rfl
    have e : c * kwRowStarts d (n + 1) = 2 ^ (n * d) * c + c * kwRowStarts d n := by
      rw [e0, Nat.mul_add, Nat.mul_one, Nat.mul_comm c]
    constructor
    · rw [e, Nat.add_mul, Nat.one_mul, Nat.pow_add]
      calc _ < 2 ^ (n * d) * c + 2 ^ (n * d) := Nat.add_lt_add_left ih.1 _
        _ = 2 ^ (n * d) * (c + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    · intro r hr
      rw [e, Nat.testBit_two_pow_mul_add _ ih.1] at hr
      by_cases h : r < n * d
      · rw [ite_eq_left h] at hr
        obtain ⟨h1, h2⟩ := ih.2 r hr
        exact ⟨by rw [Nat.add_mul]; omega, h2⟩
      · rw [ite_eq_right h] at hr
        have hrd : r - n * d < d := by
          by_contra hge
          have : c < 2 ^ (r - n * d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow this] at hr; exact Bool.noConfusion hr
        refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
        have : r % d = r - n * d := by
          conv_lhs => rw [show r = (r - n * d) + n * d by omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]
        rwa [this]
theorem colS_bit {n d x r : ℕ} (hd : 0 < d)
    (h : (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) x).testBit r = true) :
    r < n * d ∧ ∃ r', r' % d = r % d ∧ x.testBit r' = true := by
  have hc : Nat.land (Nat.sub (Nat.pow 2 d) 1) (colT d x) < 2 ^ d := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [tb_land]
    have : (Nat.sub (Nat.pow 2 d) 1).testBit i = false := by
      have e : Nat.sub (Nat.pow 2 d) 1 = 2 ^ d - 1 := rfl
      rw [e, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [this]; rfl
  obtain ⟨h1, h2⟩ := (mulCol hd hc n).2 r h
  refine ⟨h1, ?_⟩
  rw [tb_land, Bool.and_eq_true] at h2
  obtain ⟨t, ht⟩ := colT_bit h2.2
  exact ⟨r % d + t * d, by rw [Nat.add_mul_mod_self_right, Nat.mod_mod], ht⟩
theorem vAll_eq (D U : ℕ) (k : List V → Bool) (ws : List W) : ∀ acc, vAll D U k ws acc = k ((ws.map (vOf D U)).reverse ++ acc) := by
  induction ws with
  | nil => intro acc; rfl
  | cons w ws ih =>
    intro acc
    have e : vAll D U k (w :: ws) acc = vAll D U k ws (vOf D U w :: acc) := rfl
    rw [e, ih]; simp
theorem vUpd_eq (on : ℕ) (k : List V → Bool) (vs : List V) : ∀ acc, vUpd on k vs acc = k ((vs.map (vUp1 on)).reverse ++ acc) := by
  induction vs with
  | nil => intro acc; rfl
  | cons v vs ih =>
    intro acc
    have e : vUpd on k (v :: vs) acc = vUpd on k vs (vUp1 on v :: acc) := rfl
    rw [e, ih]; simp
def orF (f : V → ℕ) : List V → ℕ → ℕ
  | [], a => a
  | v :: vs, a => orF f vs (Nat.lor a (f v))
def dupF : List V → ℕ → ℕ → ℕ
  | [], _, e => e
  | v :: vs, c, e => dupF vs (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c))
theorem vAcc_eq (k : ℕ → ℕ → ℕ → ℕ → Bool) (vs : List V) : ∀ a b c e,
    vAcc k vs a b c e = k (orF V.p vs a) (orF V.m vs b) (orF V.c vs c) (dupF vs c e) := by
  induction vs with
  | nil => intros; rfl
  | cons v vs ih =>
    intro a b c e
    have h : vAcc k (v :: vs) a b c e = vAcc k vs (Nat.lor a v.p) (Nat.lor b v.m) (Nat.lor c v.c) (Nat.lor e (Nat.land c v.c)) := rfl
    rw [h, ih]; rfl
theorem orF_bit (f : V → ℕ) (r : ℕ) (vs : List V) : ∀ a, (a.testBit r = true ∨ ∃ v ∈ vs, (f v).testBit r = true) →
    (orF f vs a).testBit r = true := by
  induction vs with
  | nil => intro a h; rcases h with h | ⟨v, hv, _⟩; exact h; simp at hv
  | cons v vs ih =>
    intro a h
    apply ih
    rw [tb_lor, Bool.or_eq_true]
    rcases h with h | ⟨u, hu, hb⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨u, hu, hb⟩

theorem dupF_bit {r : ℕ} (L : List (V × ℕ)) : ∀ c e, (dupF (L.map Prod.fst) c e).testBit r = false →
    e.testBit r = false ∧ (c.testBit r = true → ∀ x ∈ L, x.1.c.testBit r = false) ∧
    ∀ x ∈ L, ∀ y ∈ L, x.1.c.testBit r = true → y.1.c.testBit r = true → x = y := by
  induction L with
  | nil => intro c e h; exact ⟨h, fun _ x hx => by simp at hx, fun x hx => by simp at hx⟩
  | cons z L ih =>
    intro c e h
    obtain ⟨h1, h2, h3⟩ := ih _ _ h
    rw [tb_lor, tb_land, Bool.or_eq_false_iff] at h1
    rw [tb_lor, Bool.or_eq_true] at h2
    have hz : c.testBit r = true → z.1.c.testBit r = false := by
      intro hc; have := h1.2; rw [hc, Bool.true_and] at this; exact this
    refine ⟨h1.1, ?_, ?_⟩
    · intro hc x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hz hc
      · exact h2 (Or.inl hc) x hx
    · intro x hx y hy bx by'
      rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
      · rw [ex, ey]
      · rw [ex] at bx; rw [h2 (Or.inr bx) y my] at by'; exact Bool.noConfusion by'
      · rw [ey] at by'; rw [h2 (Or.inr by') x mx] at bx; exact Bool.noConfusion bx
      · exact h3 x mx y my bx by'

structure QD (N d : ℕ) (T : List ℕ) where
  row : ℕ → Bool
  col : ℕ → Bool
  kap : ℕ → Option Bool
  sp : ℕ → ℕ → Bool
  sm : ℕ → ℕ → Bool
  h1 : ∀ r < N, row (r / d) = true → col (r % d) = false → ∃ t ∈ T, kap t = none ∧ sp t r = true
  h2 : ∀ r < N, row (r / d) = false → col (r % d) = true → ∃ t ∈ T, kap t = none ∧ sm t r = true
  h3 : ∀ r < N, row (r / d) = col (r % d) → ∃ t ∈ T, (kap t = some true ∧ sp t r = true) ∨ (kap t = some false ∧ sm t r = true)
  hx : ∀ t r, sp t r = true → sm t r = true → False
def VOk {N d : ℕ} {T : List ℕ} (q : QD N d T) (v : V) (t : ℕ) : Prop :=
  ((∀ r < N, v.p.testBit r = q.sp t r ∧ v.m.testBit r = q.sm t r) ∨ ((∀ r, v.p.testBit r = false ∧ v.m.testBit r = false) ∧ q.kap t ≠ none)) ∧
  (q.kap t = some true → ∀ r < N, q.sp t r = true → v.c.testBit r = true) ∧
  (q.kap t = some false → ∀ r < N, q.sm t r = true → v.c.testBit r = true)
theorem vUp1_ok {N d : ℕ} {T : List ℕ} {q : QD N d T} {v : V} {t on : ℕ} (hv : VOk q v t)
    (hon : ∀ r, on.testBit r = true → v.c.testBit r = true → r < N ∧
      ((q.kap t = some true ∧ q.sp t r = true) ∨ (q.kap t = some false ∧ q.sm t r = true))) :
    VOk q (vUp1 on v) t := by
  unfold vUp1
  cases hz : Nat.beq (Nat.land v.c on) 0
  · show VOk q (vFix v (Nat.land v.c on)) t
    unfold vFix
    have up : ∀ r, (Nat.land (Nat.land v.c on) v.p).testBit r = true → q.kap t = some true ∧ ∀ r < N, v.p.testBit r = q.sp t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).1⟩
        rcases hk with hk | hk
        · exact hk.1
        · have := (he r hN).1; rw [hp] at this
          exact (q.hx t r this.symm hk.2).elim
      · rw [(he r).1] at hp; exact Bool.noConfusion hp
    have um : ∀ r, (Nat.land (Nat.land v.c on) v.m).testBit r = true → q.kap t = some false ∧ ∀ r < N, v.m.testBit r = q.sm t r := by
      intro r hr
      rw [tb_land, tb_land, Bool.and_eq_true, Bool.and_eq_true] at hr
      obtain ⟨⟨hc, ho⟩, hp⟩ := hr
      obtain ⟨hN, hk⟩ := hon r ho hc
      rcases hv.1 with he | ⟨he, _⟩
      · refine ⟨?_, fun r hr => (he r hr).2⟩
        rcases hk with hk | hk
        · have := (he r hN).2; rw [hp] at this
          exact (q.hx t r hk.2 this.symm).elim
        · exact hk.1
      · rw [(he r).2] at hp; exact Bool.noConfusion hp
    cases hp : Nat.beq (Nat.land (Nat.land v.c on) v.p) 0 <;> cases hm : Nat.beq (Nat.land (Nat.land v.c on) v.m) 0
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨r', hr'⟩ := bne0 hm
      have a := (up r hr).1; have b := (um r' hr').1
      rw [a] at b; exact Bool.noConfusion (Option.some.inj b)
    · obtain ⟨r, hr⟩ := bne0 hp
      obtain ⟨a, b⟩ := up r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk r hr hs
        show (Nat.land v.c v.p).testBit r = true
        rw [tb_land, hv.2.1 hk r hr hs, b r hr, hs]; rfl
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
    · obtain ⟨r, hr⟩ := bne0 hm
      obtain ⟨a, b⟩ := um r hr
      refine ⟨Or.inr ⟨fun r => ⟨Nat.zero_testBit r, Nat.zero_testBit r⟩, by rw [a]; simp⟩, ?_, ?_⟩
      · intro hk; rw [a] at hk; exact Bool.noConfusion (Option.some.inj hk)
      · intro hk r hr hs
        show (Nat.land v.c v.m).testBit r = true
        rw [tb_land, hv.2.2 hk r hr hs, b r hr, hs]; rfl
    · exact hv
  · exact hv
theorem vRound_sound {n d : ℕ} {T : List ℕ} (hd : 0 < d) (q : QD (n * d) d T) : ∀ (fuel : ℕ) (L : List (V × ℕ)) (A B C E : ℕ),
    (∀ x ∈ L, VOk q x.1 x.2) → (∀ t ∈ T, ∃ x ∈ L, x.2 = t) →
    (∀ r, A.testBit r = true → r < n * d ∧ q.row (r / d) = true) →
    (∀ r, B.testBit r = true → r < n * d ∧ q.row (r / d) = false) →
    (∀ r, C.testBit r = true → r < n * d ∧ q.col (r % d) = true) →
    (∀ r, E.testBit r = true → r < n * d ∧ q.col (r % d) = false) →
    vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      fuel (L.map Prod.fst) A B C E = true := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro L A B C E hL hT hA hB hC hE
    have e : vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (fuel + 1) (L.map Prod.fst) A B C E = vAcc (vR0 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n)
      (vRound d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwFull n d) (kwRowStarts d n) fuel) (L.map Prod.fst) A B C E) (L.map Prod.fst) 0 0 0 0 := rfl
    rw [e, vAcc_eq]
    have memL : ∀ x ∈ L, x.1 ∈ L.map Prod.fst := fun x hx => List.mem_map_of_mem hx
    have ga : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (orF V.p (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h1 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).1]; exact hs⟩)
      · exact (he hk).elim
    have gb : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (orF V.m (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1 h2
      obtain ⟨t, ht, hk, hs⟩ := q.h2 r hr h1 h2
      obtain ⟨x, hx, rfl⟩ := hT t ht
      rcases (hL x hx).1 with he | ⟨_, he⟩
      · exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, by rw [(he r hr).2]; exact hs⟩)
      · exact (he hk).elim
    have gc0 : ∀ r < n * d, q.row (r / d) = q.col (r % d) → ∃ x ∈ L, x.1.c.testBit r = true ∧
        ((q.kap x.2 = some true ∧ q.sp x.2 r = true) ∨ (q.kap x.2 = some false ∧ q.sm x.2 r = true)) := by
      intro r hr h1
      obtain ⟨t, ht, hk⟩ := q.h3 r hr h1
      obtain ⟨x, hx, rfl⟩ := hT t ht
      refine ⟨x, hx, ?_, hk⟩
      rcases hk with hk | hk
      · exact (hL x hx).2.1 hk.1 r hr hk.2
      · exact (hL x hx).2.2 hk.1 r hr hk.2
    have gc : ∀ r < n * d, q.row (r / d) = q.col (r % d) → (orF V.c (L.map Prod.fst) 0).testBit r = true := by
      intro r hr h1
      obtain ⟨x, hx, hb, _⟩ := gc0 r hr h1
      exact orF_bit _ _ _ _ (Or.inr ⟨x.1, memL x hx, hb⟩)
    have gu := fun r => dupF_bit (r := r) L 0 0
    generalize orF V.p (L.map Prod.fst) 0 = a at *
    generalize orF V.m (L.map Prod.fst) 0 = b at *
    generalize orF V.c (L.map Prod.fst) 0 = c1 at *
    generalize dupF (L.map Prod.fst) 0 0 = c2 at *
    unfold vR0 vR1 vR2
    have gp : ∀ r < n * d, q.row (r / d) = true → q.col (r % d) = false → (ndf a (Nat.lor B C)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, ga r hr h1 h2]
      cases hb : B.testBit r
      · cases hc : C.testBit r
        · rfl
        · rw [(hC r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hB r hb).2] at h1; exact Bool.noConfusion h1
    have gm : ∀ r < n * d, q.row (r / d) = false → q.col (r % d) = true → (ndf b (Nat.lor A E)).testBit r = true := by
      intro r hr h1 h2
      rw [tb_ndf, tb_lor, gb r hr h1 h2]
      cases hb : A.testBit r
      · cases hc : E.testBit r
        · rfl
        · rw [(hE r hc).2] at h2; exact Bool.noConfusion h2
      · rw [(hA r hb).2] at h1; exact Bool.noConfusion h1
    generalize ndf a (Nat.lor B C) = p at *
    generalize ndf b (Nat.lor A E) = m at *
    have cov : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0 = true := by
      cases h : Nat.beq (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c1)) 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
        obtain ⟨hN, hr⟩ := hr
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rfl
    rw [cov]
    show vR3 d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) _ _ A B C E a b _ _ _ = true
    have ffp : ∀ r, (ndf (kwFull n d) (Nat.lor m c1)).testBit r = true → r < n * d ∧ q.row (r / d) = true ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · rw [gm r hN h1 h2] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have ffn : ∀ r, (ndf (kwFull n d) (Nat.lor p c1)).testBit r = true → r < n * d ∧ q.row (r / d) = false ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_ndf, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
      · exact ⟨rfl, rfl⟩
      · rw [gp r hN h1 h2] at hr; simp at hr
      · rw [gc r hN (h1.trans h2.symm)] at hr; simp at hr
    have fon : ∀ r, (ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2)).testBit r = true → r < n * d ∧ q.row (r / d) = q.col (r % d) ∧ c2.testBit r = false := by
      intro r hr
      rw [tb_ndf, tb_lor, tb_lor, Bool.and_eq_true, kwFull_bit] at hr
      obtain ⟨hN, hr⟩ := hr
      refine ⟨hN, ?_⟩
      cases hc : c2.testBit r
      · refine ⟨?_, rfl⟩
        cases h1 : q.row (r / d) <;> cases h2 : q.col (r % d)
        · rfl
        · rw [gm r hN h1 h2] at hr; simp at hr
        · rw [gp r hN h1 h2] at hr; simp at hr
        · rfl
      · rw [hc] at hr; simp at hr
    generalize ndf (kwFull n d) (Nat.lor m c1) = fp at *
    generalize ndf (kwFull n d) (Nat.lor p c1) = fn at *
    generalize ndf (kwFull n d) (Nat.lor (Nat.lor p m) c2) = on at *
    unfold vR3
    have nA : ∀ r, (Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hA r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hC r' hx
          cases h1 : q.row (r' / d)
          · rw [gb r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
          · rfl
    have nB : ∀ r, (Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a)))).testBit r = true →
        r < n * d ∧ q.row (r / d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hB r hr
      · obtain ⟨hN, r', er, hx⟩ := rowS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.1
        · obtain ⟨hN', hcol⟩ := hE r' hx
          cases h1 : q.row (r' / d)
          · rfl
          · rw [ga r' hN' h1 hcol] at hb; exact Bool.noConfusion hb
    have nC : ∀ r, (Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = true := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hC r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffn r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hA r' hx
          cases h1 : q.col (r' % d)
          · rw [ga r' hN' hrow h1] at hb; exact Bool.noConfusion hb
          · rfl
    have nE : ∀ r, (Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b)))).testBit r = true →
        r < n * d ∧ q.col (r % d) = false := by
      intro r hr
      rw [tb_lor, Bool.or_eq_true] at hr
      rcases hr with hr | hr
      · exact hE r hr
      · obtain ⟨hN, r', er, hx⟩ := colS_bit hd hr
        refine ⟨hN, ?_⟩
        rw [← er]
        rw [tb_lor, Bool.or_eq_true, tb_ndf, Bool.and_eq_true] at hx
        rcases hx with hx | ⟨hx, hb⟩
        · exact (ffp r' hx).2.2
        · obtain ⟨hN', hrow⟩ := hB r' hx
          cases h1 : q.col (r' % d)
          · rfl
          · rw [gb r' hN' hrow h1] at hb; exact Bool.noConfusion hb
    generalize Nat.lor A (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fp (ndf C b))) = A' at *
    generalize Nat.lor B (rowS d (Nat.xor (kwFull n d) (kwTop n d)) (kwTop n d) (Nat.sub (Nat.pow 2 d) 1) (Nat.lor fn (ndf E a))) = B' at *
    generalize Nat.lor C (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fn (ndf A a))) = C' at *
    generalize Nat.lor E (colS d (Nat.sub (Nat.pow 2 d) 1) (kwRowStarts d n) (Nat.lor fp (ndf B b))) = E' at *
    unfold vR4
    have z1 : Nat.beq (Nat.land A' B') 0 = true := by
      cases h : Nat.beq (Nat.land A' B') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nA r hr.1).2; rw [(nB r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    have z2 : Nat.beq (Nat.land C' E') 0 = true := by
      cases h : Nat.beq (Nat.land C' E') 0
      · obtain ⟨r, hr⟩ := bne0 h
        rw [tb_land, Bool.and_eq_true] at hr
        have x := (nC r hr.1).2; rw [(nE r hr.2).2] at x; exact Bool.noConfusion x
      · rfl
    rw [z1, z2]
    cases hon : Nat.beq on 0
    · show vUpd on _ (L.map Prod.fst) [] = true
      rw [vUpd_eq, List.append_nil]
      have e2 : ((L.map Prod.fst).map (vUp1 on)).reverse = ((L.map fun x => (vUp1 on x.1, x.2)).reverse).map Prod.fst := by
        rw [List.map_reverse, List.map_map, List.map_map]; rfl
      rw [e2]
      apply ih
      · intro y hy
        rw [List.mem_reverse, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        apply vUp1_ok (hL x hx)
        intro r ho hc
        obtain ⟨hN, heq, hd2⟩ := fon r ho
        obtain ⟨y, hy, hyc, hyk⟩ := gc0 r hN heq
        have := (gu r hd2).2.2 x hx y hy hc hyc
        subst this
        exact ⟨hN, hyk⟩
      · intro t ht
        obtain ⟨x, hx, e⟩ := hT t ht
        exact ⟨(vUp1 on x.1, x.2), by rw [List.mem_reverse, List.mem_map]; exact ⟨x, hx, rfl⟩, e⟩
      · exact nA
      · exact nB
      · exact nC
      · exact nE
    · exact ih L A' B' C' E' hL hT nA nB nC nE
def qdOf {ps ns T : List ℕ} (q : Q2Fact (kwPairs ps ns) T.toFinset) : QD (ps.length * ns.length) ns.length T where
  row i := q.word.testBit (ps.getD i 0)
  col j := q.word.testBit (ns.getD j 0)
  kap := q.color
  sp t r := t.testBit (ps.getD (r / ns.length) 0) && !t.testBit (ns.getD (r % ns.length) 0)
  sm t r := !t.testBit (ps.getD (r / ns.length) 0) && t.testBit (ns.getD (r % ns.length) 0)
  h1 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h1, h2⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h2 := by
    intro r _ h1 h2
    obtain ⟨w, hw, hc, a, b⟩ := q.mono _ _ ⟨h2, h1⟩
    exact ⟨w, List.mem_toFinset.mp hw, hc, by rw [a, b]; rfl⟩
  h3 := by
    intro r hr he
    have hd : 0 < ns.length := by
      rcases Nat.eq_zero_or_pos ns.length with h | h
      · rw [h] at hr; simp at hr
      · exact h
    have h1 : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have h2 : r % ns.length < ns.length := Nat.mod_lt _ hd
    have hm : (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) ∈ kwPairs ps ns := by
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      unfold kwPairs
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_map.mpr ⟨_, List.getElem_mem h2, rfl⟩⟩
    rcases q.covers _ _ hm with h | ⟨w, hw, dd, hc, a, b⟩
    · exact (h he).elim
    · refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      cases dd
      · exact Or.inr ⟨hc, by rw [a, b]; rfl⟩
      · exact Or.inl ⟨hc, by rw [a, b]; rfl⟩
  hx := by
    intro t r h1 h2
    cases h : t.testBit (ps.getD (r / ns.length) 0)
    · rw [h] at h1; exact Bool.noConfusion h1
    · rw [h] at h2; exact Bool.noConfusion h2
theorem qProp_sound {ps ns : List ℕ} {D : ℕ} {ws : List W} (hd : 0 < ns.length) (fuel : ℕ)
    (q : Q2Fact (kwPairs ps ns) (ws.map W.tt).toFinset)
    (h1 : ∀ w ∈ ws, ∀ r, w.s1.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 != w.tt.testBit (kwPairs ps ns)[r].2) else false)
    (h0 : ∀ w ∈ ws, ∀ r, w.s0.testBit (D + r) = if h : r < (kwPairs ps ns).length then
      (w.tt.testBit (kwPairs ps ns)[r].1 && !w.tt.testBit (kwPairs ps ns)[r].2) else false) :
    qProp fuel ns.length (Nat.xor (kwFull ps.length ns.length) (kwTop ps.length ns.length)) (kwTop ps.length ns.length)
      (Nat.sub (Nat.pow 2 ns.length) 1) (kwFull ps.length ns.length) (kwRowStarts ns.length ps.length) D ws = true := by
  have hpair : ∀ r < ps.length * ns.length, ∃ h : r < (kwPairs ps ns).length,
      (kwPairs ps ns)[r] = (ps.getD (r / ns.length) 0, ns.getD (r % ns.length) 0) := by
    intro r hr
    have a : r / ns.length < ps.length := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have b : r % ns.length < ns.length := Nat.mod_lt _ hd
    have e := kwPairs_get a b
    have er : r / ns.length * ns.length + r % ns.length = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r _
    refine ⟨by rw [kwPairs_length]; exact hr, ?_⟩
    rw [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, ← e]
    congr 1; exact er.symm
  have bp : ∀ w ∈ ws, ∀ r, (Nat.shiftRight w.s0 D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, h0 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have bm : ∀ w ∈ ws, ∀ r, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = true → r < ps.length * ns.length := by
    intro w hw r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw] at hr
    by_contra hc
    rw [dite_eq_right (by rw [kwPairs_length]; exact hc), dite_eq_right (by rw [kwPairs_length]; exact hc)] at hr; exact Bool.noConfusion hr
  have ep : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight w.s0 D).testBit r = (qdOf q).sp w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, h0 w hw, dite_eq_left h, e]; rfl
  have em : ∀ w ∈ ws, ∀ r < ps.length * ns.length, (Nat.shiftRight (Nat.xor w.s1 w.s0) D).testBit r = (qdOf q).sm w.tt r := by
    intro w hw r hr
    obtain ⟨h, e⟩ := hpair r hr
    rw [tb_shr, tb_xor, h0 w hw, h1 w hw, dite_eq_left h, dite_eq_left h, e]
    show _ = (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0))
    cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> rfl
  have es : ∀ w ∈ ws, ∀ r, ((qdOf q).sp w.tt r = true ∨ (qdOf q).sm w.tt r = true) → r < ps.length * ns.length → w.s1.testBit (D + r) = true := by
    intro w hw r hr hN
    obtain ⟨h, e⟩ := hpair r hN
    rw [h1 w hw, dite_eq_left h, e]
    rcases hr with hr | hr
    · have hr' : (w.tt.testBit (ps.getD (r / ns.length) 0) && !w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
    · have hr' : (!w.tt.testBit (ps.getD (r / ns.length) 0) && w.tt.testBit (ns.getD (r % ns.length) 0)) = true := hr
      revert hr'
      cases w.tt.testBit (ps.getD (r / ns.length) 0) <;> cases w.tt.testBit (ns.getD (r % ns.length) 0) <;> simp
  unfold qProp
  rw [stP_eq, vAll_eq, qCovS_eq, List.append_nil]

  have uq : ∀ w ∈ ws, ∀ r < ps.length * ns.length, w.s1.testBit (D + r) = true →
      (Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D).testBit r = true →
      (qdOf q).kap w.tt = none ∨ ((qdOf q).kap w.tt = some true ∧ (qdOf q).sp w.tt r = true) ∨
        ((qdOf q).kap w.tt = some false ∧ (qdOf q).sm w.tt r = true) := by
    intro w hw r hN hs hU
    rw [tb_shr, tb_ndf, Bool.and_eq_true] at hU
    have un : ∀ t ∈ ws.map W.tt, ((qdOf q).sp t r = true ∨ (qdOf q).sm t r = true) → t = w.tt := by
      intro t ht hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      by_contra hne
      have := qCover_double hu hw (fun e => hne (by rw [e])) (es u hu r hb hN) hs
      rw [this] at hU; simp at hU
    cases a : (qdOf q).row (r / ns.length) <;> cases b : (qdOf q).col (r % ns.length)
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h2 r hN a b
      have := un t ht (Or.inr hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk, hh⟩ := (qdOf q).h1 r hN a b
      have := un t ht (Or.inl hh); subst this; exact Or.inl hk
    · obtain ⟨t, ht, hk⟩ := (qdOf q).h3 r hN (a.trans b.symm)
      rcases hk with hk | hk
      · have := un t ht (Or.inl hk.2); subst this; exact Or.inr (Or.inl hk)
      · have := un t ht (Or.inr hk.2); subst this; exact Or.inr (Or.inr hk)
  generalize Nat.shiftRight (ndf (qUnsignedCovers ws).1 (qUnsignedCovers ws).2) D = U at *
  have eL : (ws.map (vOf D U)).reverse = ((ws.map fun w => (vOf D U w, w.tt)).reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_map]; rfl
  rw [eL]
  apply vRound_sound hd (qdOf q)
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨Or.inl fun r hr => ⟨ep w hw r hr, em w hw r hr⟩, ?_, ?_⟩
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (ep w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bm w hw r' hr'.1
          have hsm := (em w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inr hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · exact ((qdOf q).hx _ _ hh.2 hsm).elim
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp]; rfl
    · intro hk r hr hs
      show (vCol (Nat.shiftRight w.s0 D) (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U).testBit r = true
      have hp := (em w hw r hr).trans hs
      have hm : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0 = true := by
        cases h : Nat.beq (Nat.land (Nat.shiftRight w.s0 D) U) 0
        · obtain ⟨r', hr'⟩ := bne0 h
          rw [tb_land, Bool.and_eq_true] at hr'
          have hN := bp w hw r' hr'.1
          have hsm := (ep w hw r' hN).symm.trans hr'.1
          rcases uq w hw r' hN (es w hw r' (Or.inl hsm) hN) hr'.2 with hh | hh | hh
          · rw [hk] at hh; exact absurd hh (by simp)
          · rw [hk] at hh; exact Bool.noConfusion (Option.some.inj hh.1)
          · exact ((qdOf q).hx _ _ hsm hh.2).elim
        · rfl
      unfold vCol
      rw [hm]
      cases Nat.beq (Nat.land (Nat.shiftRight (Nat.xor w.s1 w.s0) D) U) 0
      · exact hp
      · show (Nat.lor _ _).testBit r = true
        rw [tb_lor, hp, Bool.or_true]
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    exact ⟨(vOf D U w, w.tt), by rw [List.mem_reverse, List.mem_map]; exact ⟨w, hw, rfl⟩, rfl⟩
  all_goals intro r hr; rw [Nat.zero_testBit] at hr; exact Bool.noConfusion hr
theorem kwGuardQ_of {M target k : ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (hf : ∀ v ∈ ws, WWF M (mkPairs M target (List.range 36)) lanes v)
    (h : Nat.beq k (Nat.succ (lenW ws)) = true → Nonempty (Q2Fact (mkPairs M target (List.range 36)) (ws.map W.tt).toFinset)) :
    kwGuardQ M target k ws = true := by
  unfold kwGuardQ
  simp only [stT_eq]
  cases hb : Nat.beq k (Nat.succ (lenW ws))
  · rfl
  · obtain ⟨q⟩ := h hb
    have e1 : kwForceR (kwNeg M target (List.range 36)).length
        (Nat.xor (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length))
        (kwTop (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) (Nat.sub (Nat.pow 2 (kwNeg M target (List.range 36)).length) 1)
        (kwFull (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length)
        (preD (kwPos M target (List.range 36)).length (kwNeg M target (List.range 36)).length) ws = true := by
      rw [kwForceR_eq]; exact kwForceM_of (qForce_shift q hf)
    rw [e1]
    cases hd : Nat.ble 1 (kwNeg M target (List.range 36)).length
    · rfl
    replace hd := Nat.ble_eq.mp hd
    show qProp 4 _ _ _ _ _ _ _ ws = true
    have e0 : mkPairs0 M target (List.range 36) = kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36)) := rfl
    have q' : Q2Fact (kwPairs (kwPos M target (List.range 36)) (kwNeg M target (List.range 36))) (ws.map W.tt).toFinset :=
      ⟨q.word, q.color, q.mono, fun i j hh => q.covers i j (List.mem_append_right _ hh)⟩
    refine qProp_sound (ps := kwPos M target (List.range 36)) (ns := kwNeg M target (List.range 36)) hd 4 q' ?_ ?_
    · intro w hw r
      have := WWF_testBit_s1 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
    · intro w hw r
      have := WWF_testBit_s0 (WWF_shift (hf w hw)) r
      rw [Nat.testBit_shiftRight, ← preD_eq] at this
      exact this
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 36))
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
        change (kwGuardH (2 ^ pairs.length - 1) M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · have hcard : (ws.map W.tt).toFinset.card = ws.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          show kwGuardQ M target (k + 3) ws = true
          apply kwGuardQ_of (hpLayout ▸ hwf)
          intro hq
          rw [lenW_eq, Nat.beq_eq] at hq
          obtain ⟨q⟩ := q2_of_trace hp (livePor_to_trace hpor) (by omega)
          exact ⟨hpLayout ▸ q⟩
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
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
def TARGET_FULL : ℕ := 15737490517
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
lemma hGOAL_eq : enc (allCells.map (fun p => (15737490517 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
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
          simp only [pairs, mkPairs, List.mem_append]
          right
          simp only [mkPairs0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def swF (i j w : ℕ) : ℕ :=
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight w i)) (Nat.land 1 (Nat.shiftRight w j))) w
    (Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))
def pgF (xs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) w (fun p _ ih => swF p.1 p.2 ih) xs
theorem swF_eq (i j w : ℕ) : swF i j w = swapGateWord i j w := by
  have key : ∀ a : ℕ, Nat.land 1 (Nat.shiftRight w a) = (w.testBit a).toNat := by
    intro a
    change 1 &&& (w >>> a) = _
    rw [Nat.one_and_eq_mod_two, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  unfold swF swapGateWord
  rw [key i, key j]
  cases w.testBit i <;> cases w.testBit j <;> rfl
theorem pgF_eq (xs : List (ℕ × ℕ)) (w : ℕ) : pgF xs w = permGateWord xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, j⟩ := p
    change swF i j (pgF xs w) = swapGateWord i j (permGateWord xs w)
    rw [swF_eq, ih]
def tbIn (M' p : ℕ) (B : List ℕ) : Bool :=
  !Nat.beq p 0 && !Nat.beq p M' && B.any (fun b => Nat.beq (Nat.land b M') p)
def tbW (xs : List (ℕ × ℕ)) (M M' : ℕ) (B : List ℕ) (w : ℕ) : Bool :=
  Nat.beq w 0 || Nat.beq w M || tbIn M' (pgF xs w) B
def tbC (xs : List (ℕ × ℕ)) (M M' : ℕ) (A B : List ℕ) : Bool :=
  Nat.beq (pgF xs M) M' && Nat.beq (pgF xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
    A.all (fun a => tbW xs M M' B (Nat.land a M))
theorem transportB (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hc : tbC xs M M' A A' = true) (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  simp only [tbC, Bool.and_eq_true, Nat.beq_eq, pgF_eq, List.all_eq_true] at hc
  obtain ⟨⟨hM, hT⟩, hA⟩ := hc
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  have hT' : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M' := hT
  rw [hM, hT'] at hb'
  refine h (build_subset hb' ?_)
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hw ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hw
  have hw := hA a ha
  have e0 : Nat.beq (Nat.land a M) 0 = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
  have e1 : Nat.beq (Nat.land a M) M = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
  rw [tbW, e0, e1, Bool.false_or, Bool.false_or, pgF_eq] at hw
  simp only [tbIn, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨p0, p1⟩, b, hbB, hbe⟩ := hw
  refine ⟨⟨b, hbB, hbe⟩, ?_, ?_⟩
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) 0 = true := Nat.beq_eq.mpr h'
    rw [p0] at this; exact Bool.noConfusion this
  · intro h'
    have : Nat.beq (permGateWord xs (Nat.land a M)) M' = true := Nat.beq_eq.mpr h'
    rw [p1] at this; exact Bool.noConfusion this
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))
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
lemma tbNat (w i : ℕ) : (w.testBit i).toNat = Nat.land (Nat.shiftRight w i) 1 := by
  show (w.testBit i).toNat = (w >>> i) &&& 1
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w >>> i) with h | h <;> simp [h]
def loOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 ih)) pairs
def hiOfS (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun pq _ ih => Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 ih)) pairs
theorem loOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : loOfS pairs w = loOf pairs w := by
  unfold loOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : loOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.1) 1) (Nat.mul 2 (loOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
theorem hiOfS_eq (pairs : List (ℕ × ℕ)) (w : ℕ) : hiOfS pairs w = hiOf pairs w := by
  unfold hiOf
  induction pairs with
  | nil => rfl
  | cons pq t ih =>
    have e : hiOfS (pq :: t) w = Nat.add (Nat.land (Nat.shiftRight w pq.2) 1) (Nat.mul 2 (hiOfS t w)) := rfl
    rw [e, ih, ← tbNat]; rfl
def mkWS (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOfS pairs w
  let hi := hiOfS pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
theorem mkWS_eq (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) : mkWS pairs lanes = mkW pairs lanes := by
  funext w; unfold mkWS mkW; simp only [loOfS_eq, hiOfS_eq]
def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWS pairs lanes)
theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA; simp only [mkWS_eq]
theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwF M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeS hchk hL (by rw [← mkInpwF_eq]; exact hRoots)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)
abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
def rq (m60 : ℕ) (rem : List W) : List W → ℕ → List (List W) → List (List W) :=
  List.rec (motive := fun _ => List W → ℕ → List (List W) → List (List W))
    (fun acc X out => Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60))
    (fun w _ ih acc X out => stT (Nat.lor X (Nat.lor w.s0 w.s1)) fun Y => ih acc X (ih (w :: acc) Y out)) rem
theorem rq_nil (m60 : ℕ) (acc : List W) (X : ℕ) (out : List (List W)) : rq m60 [] acc X out =
    Bool.rec (motive := fun _ => List (List W)) out (acc :: out) (Nat.beq (Nat.land X m60) m60) := rfl
theorem rq_cons (m60 : ℕ) (w : W) (rem acc : List W) (X : ℕ) (out : List (List W)) : rq m60 (w :: rem) acc X out =
    rq m60 rem acc X (rq m60 rem (w :: acc) (Nat.lor X (Nat.lor w.s0 w.s1)) out) := by
  have h : rq m60 (w :: rem) acc X out = stT (Nat.lor X (Nat.lor w.s0 w.s1))
    (fun Y => rq m60 rem acc X (rq m60 rem (w :: acc) Y out)) := rfl
  rw [h, stT_eq]
theorem rq_out (m60 : ℕ) (l : List W) : ∀ (rem acc : List W) (X : ℕ) (out : List (List W)),
    l ∈ out → l ∈ rq m60 rem acc X out
  | [], acc, X, out, h => by
    rw [rq_nil]
    cases Nat.beq (Nat.land X m60) m60
    · exact h
    · exact List.mem_cons_of_mem _ h
  | w :: rem, acc, X, out, h => by
    rw [rq_cons]
    exact rq_out m60 l rem _ _ _ (rq_out m60 l rem _ _ _ h)
theorem rq_mem (m60 : ℕ) {t rem : List W} (h : t.Sublist rem) : ∀ (acc : List W) (X : ℕ) (out : List (List W)),
    (∀ b, m60.testBit b = true → X.testBit b = true ∨ ∃ w ∈ t, (w.s0 ||| w.s1).testBit b = true) →
    t.reverse ++ acc ∈ rq m60 rem acc X out := by
  induction h with
  | slnil =>
    intro acc X out cov
    have e : Nat.land X m60 = m60 := by
      apply Nat.eq_of_testBit_eq; intro b
      have e1 : (Nat.land X m60).testBit b = (X.testBit b && m60.testBit b) := Nat.testBit_land X m60 b
      rw [e1]
      cases hb : m60.testBit b
      · exact Bool.and_false _
      · rcases cov b hb with h | ⟨w, hw, _⟩
        · rw [h]; rfl
        · exact absurd hw List.not_mem_nil
    rw [rq_nil, Nat.beq_eq.mpr e]
    exact List.mem_cons_self
  | cons a _ ih =>
    intro acc X out cov
    rw [rq_cons]
    exact ih acc X _ cov
  | cons_cons a _ ih =>
    intro acc X out cov
    rw [rq_cons, List.reverse_cons, List.append_assoc]
    refine rq_out m60 _ _ _ _ _ (ih (a :: acc) _ out ?_)
    intro b hb
    have e1 : (Nat.lor X (Nat.lor a.s0 a.s1)).testBit b = (X.testBit b || (a.s0 ||| a.s1).testBit b) :=
      Nat.testBit_lor X (a.s0 ||| a.s1) b
    rw [e1]
    rcases cov b hb with h | ⟨w, hw, h⟩
    · left; rw [h]; rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · left; rw [h, Bool.or_true]
      · exact Or.inr ⟨w, hw, h⟩
theorem ncuts_bit (d : Bool) (b : ℕ) : ∀ l : List W, (ncuts d l).testBit b = true →
    ∃ w ∈ l, (w.s0 ||| w.s1).testBit b = true
  | [], h => by
    have e : ncuts d [] = 0 := rfl
    rw [e, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | w :: l, h => by
    have e : ncuts d (w :: l) = wsep d w ||| ncuts d l := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨w, List.mem_cons_self, ?_⟩
      rw [Nat.testBit_lor]
      cases d
      · have h' : w.s0.testBit b = true := h
        rw [h']; rfl
      · have h' : w.s1.testBit b = true := h
        rw [h', Bool.or_true]
    · obtain ⟨v, hv, h2⟩ := ncuts_bit d b l h
      exact ⟨v, List.mem_cons_of_mem _ hv, h2⟩
def rootsQ (m60 : ℕ) (I : List W) (p : List W → Bool) : List (List W) := (rq m60 I.reverse [] 0 []).filter p
theorem rootsQ_all {M m60 guard binit K : ℕ} {req : List ℕ} {I : List W} {g : List W → St} {f : St → Bool}
    (h : ((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true) :
    ((I.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map g).all f = true := by
  rw [List.all_eq_true] at h ⊢
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
  refine h _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_, hl2⟩, rfl⟩)
  have hsub : l.reverse.Sublist I.reverse := (List.mem_sublists.mp hl1).reverse
  have hok : okRoot m60 guard binit K l = true := by
    rw [Bool.and_eq_true] at hl2; exact hl2.2
  have hc : ∃ d, ncuts d l = m60 := by
    unfold okRoot at hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨_, Nat.beq_eq.mp hok.1.2⟩
  obtain ⟨d, hd⟩ := hc
  have := rq_mem m60 hsub [] 0 [] (by
    intro b hb
    rw [← hd] at hb
    obtain ⟨w, hw, h2⟩ := ncuts_bit d b l hb
    exact Or.inr ⟨w, List.mem_reverse.mpr hw, h2⟩)
  rwa [List.reverse_reverse, List.append_nil] at this
def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwF M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((rootsQ m60 inpw (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))
theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeF h.1 hL (rootsQ_all h.2)
theorem enc_app (a b : List Bool) : enc (a ++ b) = enc a + 2 ^ a.length * enc b := by
  induction a with
  | nil => simp [enc]
  | cons x a ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring
theorem enc_const (b : Bool) (l : List ℕ) : enc (l.map fun _ => b) = b.toNat * (2 ^ l.length - 1) := by
  induction l with
  | nil => simp [enc]
  | cons x l ih =>
    simp only [List.map_cons, enc, ih, List.length_cons, pow_succ]
    have := Nat.one_le_two_pow (n := l.length)
    cases b
    · simp
    · simp only [Bool.toNat_true]; omega
def cpr (w : ℕ) (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 ih)) L
theorem cpr_eq (w : ℕ) (L : List ℕ) : cpr w L = enc (L.map w.testBit) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have e : cpr w (c :: L) = Nat.add (Nat.land (Nat.shiftRight w c) 1) (Nat.mul 2 (cpr w L)) := rfl
    rw [e, ih, ← tbNat]; rfl
def loB (w B F : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) F) (Nat.mul B ih)) P
def hiB (h B : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul B ih)) P
def pr0 (P Z : List ℕ) : List (ℕ × ℕ) := P.flatMap fun p => Z.map fun q => (p, q)
theorem loB_eq (w : ℕ) (Z P : List ℕ) : loB w (2 ^ Z.length) (2 ^ Z.length - 1) P = loOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : loB w (2 ^ Z.length) (2 ^ Z.length - 1) (p :: P) =
      Nat.add (Nat.mul (Nat.land (Nat.shiftRight w p) 1) (2 ^ Z.length - 1)) (Nat.mul (2 ^ Z.length) (loB w (2 ^ Z.length) (2 ^ Z.length - 1) P)) := rfl
    have e2 : loOf (pr0 (p :: P) Z) w = enc ((Z.map fun _ => w.testBit p) ++ ((pr0 P Z).map fun pq => w.testBit pq.1)) := by
      unfold loOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, enc_const, ih, ← tbNat, List.length_map]; rfl
theorem hiB_eq (w : ℕ) (Z P : List ℕ) : hiB (cpr w Z) (2 ^ Z.length) P = hiOf (pr0 P Z) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : hiB (cpr w Z) (2 ^ Z.length) (p :: P) = Nat.add (cpr w Z) (Nat.mul (2 ^ Z.length) (hiB (cpr w Z) (2 ^ Z.length) P)) := rfl
    have e2 : hiOf (pr0 (p :: P) Z) w = enc ((Z.map w.testBit) ++ ((pr0 P Z).map fun pq => w.testBit pq.2)) := by
      unfold hiOf pr0; simp [List.flatMap_cons, List.map_append, Function.comp_def]
    rw [e, e2, enc_app, ih, cpr_eq, List.length_map]; rfl
theorem pre_map (P : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (x : ℕ) (hx : ∀ r, x.testBit r = if h : r < P.length then f P[r] else false) :
    (mkPre P).map f = (ixH P.length (hdL P 0)).map x.testBit := by
  unfold mkPre; rw [List.map_map]
  apply List.map_congr_left; intro r hr
  simp only [Function.comp]
  rw [hx, dif_pos (ixH_lt hr), List.getD_eq_getElem _ _ (ixH_lt hr)]
def hdZ (p : ℕ) (Z : List ℕ) (k : ℕ → List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) k
    (fun q _ ih s => Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) ih) (s :: stT (Nat.succ s) ih) (hdP (p, q))) Z
def hdG (P Z : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun p _ ih => hdZ p Z ih) P
theorem hdZ_eq (p : ℕ) (Z : List ℕ) (l : List (ℕ × ℕ)) : ∀ s, hdZ p Z (hdL l) s = hdL ((Z.map fun q => (p, q)) ++ l) s := by
  induction Z with
  | nil => intro s; rfl
  | cons q Z ih =>
    intro s
    have e : hdZ p (q :: Z) (hdL l) s = Bool.rec (motive := fun _ => List ℕ) (stT (Nat.succ s) (hdZ p Z (hdL l)))
      (s :: stT (Nat.succ s) (hdZ p Z (hdL l))) (hdP (p, q)) := rfl
    rw [e, stT_eq, ih, List.map_cons, List.cons_append, hdL]
    cases hdP (p, q) <;> rfl
theorem hdG_eq (Z P : List ℕ) : hdG P Z = hdL (pr0 P Z) := by
  induction P with
  | nil => funext s; rfl
  | cons p P ih =>
    have e : hdG (p :: P) Z = hdZ p Z (hdG P Z) := rfl
    funext s; rw [e, ih, hdZ_eq]; rfl
theorem loPre (P : List (ℕ × ℕ)) (w : ℕ) : loOf (mkPre P ++ P) w =
    cpr (loOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * loOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.1).length := by
    rw [pre_map P (fun pq => w.testBit pq.1) (loOf P w) (fun r => testBit_loOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
theorem hiPre (P : List (ℕ × ℕ)) (w : ℕ) : hiOf (mkPre P ++ P) w =
    cpr (hiOf P w) (ixH P.length (hdL P 0)) + 2 ^ (ixH P.length (hdL P 0)).length * hiOf P w := by
  rw [cpr_eq, ← pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r)]
  have : (ixH P.length (hdL P 0)).length = ((mkPre P).map fun pq => w.testBit pq.2).length := by
    rw [pre_map P (fun pq => w.testBit pq.2) (hiOf P w) (fun r => testBit_hiOf P w r), List.length_map]
  rw [this]; show enc ((mkPre P ++ P).map _) = enc _ + _ * enc (P.map _)
  rw [List.map_append, enc_app]
def szK (M t : ℕ) (cells : List ℕ) (k : List ℕ → List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → List ℕ → Bool) → Bool) (fun k => k [] [])
    (fun c _ ih k => ih fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c)) cells k
theorem szK_eq (M t : ℕ) (cells : List ℕ) : ∀ k, szK M t cells k =
    k (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := by
  induction cells with
  | nil => intro k; rfl
  | cons c cells ih =>
    intro k
    have e : szK M t (c :: cells) k = szK M t cells fun P Z => Bool.rec (motive := fun _ => Bool) (k P Z)
      (Bool.rec (motive := fun _ => Bool) (k P (c :: Z)) (k (c :: P) Z) (t.testBit c)) (M.testBit c) := rfl
    rw [e, ih, List.filter_cons, List.filter_cons]
    cases M.testBit c <;> cases t.testBit c <;> rfl
def lK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => st x fun x => k (x :: L)) l k
theorem lK_eq (l : List ℕ) : ∀ k, lK l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    have e : lK (x :: l) k = lK l fun L => st x fun x => k (x :: L) := rfl
    rw [e, ih, st_eq]
def wK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) : Bool :=
  st (cpr x Z) fun h => st (loB x B F P) fun l0 => st (hiB h B P) fun h0 =>
  st (Nat.add (cpr l0 IX) (Nat.mul E l0)) fun lo => st (Nat.add (cpr h0 IX) (Nat.mul E h0)) fun hi =>
  st (Nat.xor lo hi) fun s1 => st (Nat.land lo s1) fun s0 => st (packFlatA x lanes) fun a => st (packFlatB x lanes) fun b =>
  st (Nat.lor a b) fun c => k ⟨x, lo, hi, s0, s1, a, b, c⟩
theorem pr0_eq (M t : ℕ) (cells : List ℕ) : mkPairs0 M t cells =
    pr0 (cells.filter fun b => M.testBit b && t.testBit b) (cells.filter fun b => M.testBit b && !t.testBit b) := rfl
theorem pr0_len (P Z : List ℕ) : (pr0 P Z).length = P.length * Z.length := by
  unfold pr0; simp [List.length_flatMap]
theorem wK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (x : ℕ) (k : W → Bool) :
    wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x k =
      k (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes x) := by
  unfold wK mkW
  simp only [st_eq, loB_eq, hiB_eq]
  rw [loPre, hiPre, pr0_len]; rfl
def wsK (P Z IX : List ℕ) (B F E : ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih fun L => wK P Z IX B F E lanes x fun w => k (w :: L)) xs k
theorem wsK_eq (P Z : List ℕ) (lanes : List (ℕ × ℕ)) (xs : List ℕ) : ∀ k : List W → Bool,
    wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs k =
      k (xs.map (mkW (mkPre (pr0 P Z) ++ pr0 P Z) lanes)) := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes (x :: xs) k =
      wsK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes xs
        fun L => wK P Z (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)) (2 ^ Z.length) (2 ^ Z.length - 1) (2 ^ (ixH (P.length * Z.length) (hdL (pr0 P Z) 0)).length) lanes x
          fun w => k (w :: L) := rfl
    rw [e, ih, wK_eq]; rfl
def evalCaseG (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  st (Nat.land TARGET_FULL M) fun t => szK M t (List.range NM) fun P Z => st (P.length * Z.length) fun n =>
  lK (hdG P Z 0) fun h => lK (ixH n h) fun IX => st (2 ^ Z.length) fun B => st (B - 1) fun F => st (2 ^ IX.length) fun E =>
  st (2 ^ (IX.length + n) - 1) fun m60 => st (packedGuard lanes.length) fun guard => st (packedBInit K lanes) fun binit =>
  st (Nat.xor M t) fun ng =>
  lK (dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []) fun xs =>
  wsK P Z IX B F E lanes xs fun I =>
  (Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq t 0 && !Nat.beq t M && Nat.ble K 14 &&
    lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
      !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
      Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))) &&
    (((rootsQ m60 I (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M t ng m60 guard K s.ls s.pz s.ws))
theorem pairs_len (M t : ℕ) : (ixH (mkPairs0 M t (List.range NM)).length (hdL (mkPairs0 M t (List.range NM)) 0)).length + (mkPairs0 M t (List.range NM)).length =
    (mkPairs M t (List.range NM)).length := by
  have h := congrArg List.length (pre_map (mkPairs0 M t (List.range NM)) (fun pq => Nat.testBit 0 pq.1) (loOf (mkPairs0 M t (List.range NM)) 0)
    (fun r => testBit_loOf _ 0 r))
  rw [List.length_map, List.length_map] at h
  unfold mkPairs; rw [List.length_append, h]
theorem evalG {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (h : evalCaseG M K lanes A req = true) :
    evalCase M K lanes A req = true := by
  unfold evalCaseG at h
  simp only [st_eq, szK_eq, lK_eq, hdG_eq, wsK_eq] at h
  rw [← pr0_len, ← pr0_eq, pairs_len] at h
  have e : mkPre (mkPairs0 M (Nat.land TARGET_FULL M) (List.range NM)) ++ mkPairs0 M (Nat.land TARGET_FULL M) (List.range NM) =
    mkPairs M (Nat.land TARGET_FULL M) (List.range NM) := rfl
  rw [e, ← mkWS_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hb : ∀ n : ℕ, Nat.beq n n = true := fun n => Nat.beq_eq.mpr rfl
  unfold evalCase checkNodeS
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hb _⟩, h2⟩, h3⟩, hb _⟩, hb _⟩, hb _⟩, hb _⟩, h4⟩, h5⟩, h6⟩
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem sm {m a a' k ls} (h : X m a' k) (t : D a ls) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
    D a ((m,k+1)::ls) := cc (subRefuteFrom_mono hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCaseG m k ls (inpA a) [] = true := by decide +kernel) : X m a k :=
  subRefuteFrom_of_rootFree (solveCase h (evalG v))
theorem zz {m a k q ls} (h : D a ls) (v : evalCaseG m k ls (inpA a) q = true := by decide +kernel) : E m a k q := solveCase h (evalG v)
theorem sp (w : ℕ) {m a a' k : ℕ} {q : List ℕ} (h1 : X m a' k) (h2 : E m a k (w :: q))
    (hA : (inpA a).all (fun x => x == w || (inpA a').contains x) = true := by decide +kernel) : E m a k q :=
  rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem fin {m a k} (h : E m a k []) : X m a k := subRefuteFrom_of_rootFree h
def uT (n : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun _ ih n => cond (Nat.beq n 0) [] ((Nat.land (Nat.shiftRight n 6) 63, Nat.land n 63) :: ih (Nat.shiftRight n 12))) 40 n
theorem tP (n : ℕ) {M M' k : ℕ} {A A' : List ℕ} (h : SubRefuteFrom M' A' k)
    (hc : tbC (uT n) M M' A A' = true := by decide +kernel) : SubRefuteFrom M A k := transportB (uT n) hc h
def nxl (M : ℕ) (S : List ℕ) : List ℕ := S.flatMap fun a => Nat.xor M (Nat.land a M) ::
  S.flatMap fun b => [Nat.land (Nat.land a M) (Nat.land b M), Nat.lor (Nat.land a M) (Nat.land b M)]
theorem mem_nxl {M z : ℕ} {S : List ℕ} : z ∈ nxl M S ↔ ∃ a ∈ S, z = M ^^^ (a &&& M) ∨
    ∃ b ∈ S, z = (a &&& M) &&& (b &&& M) ∨ z = (a &&& M) ||| (b &&& M) := by
  simp only [nxl, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]; rfl
theorem mem_avMA {M x : ℕ} {S : List ℕ} : x ∈ avMA M S ↔ (∃ a ∈ S, a &&& M = x) ∧ x ≠ 0 ∧ x ≠ M := by
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map]
theorem inAv {M p a : ℕ} {S : List ℕ} (hp : p &&& M = p) (ha : a ∈ S) : inAvailM p (avMA p S) ((a &&& M) &&& p) := by
  have e : (a &&& M) &&& p = a &&& p := by rw [Nat.and_assoc, Nat.and_comm M p, hp]
  rw [e]; unfold inAvailM
  by_cases h0 : a &&& p = 0
  · exact Or.inl h0
  · by_cases h1 : a &&& p = p
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩))
theorem avMA_sub {p r : ℕ} {S : List ℕ} (h : inAvailM p (avMA p S) (r &&& p)) : avMA p (r :: S) ⊆ avMA p S := by
  intro x hx
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := mem_avMA.mp hx
  rcases List.mem_cons.mp ha with rfl | ha
  · rcases h with h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact h
  · exact mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩
theorem avMA_ins {p r : ℕ} {S : List ℕ} : avMA p (r :: S) ⊆ insert (r &&& p) (avMA p S) := by
  intro x hx
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := mem_avMA.mp hx
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_avMA.mpr ⟨⟨a, ha, rfl⟩, h0, h1⟩)
def isN (M : ℕ) (S : List ℕ) (r : ℕ) : Bool := !Nat.beq r 0 && !Nat.beq r M && (nxl M S).any (Nat.beq r)
theorem isN_iff {M r : ℕ} {S : List ℕ} (h : isN M S r = true) : r ≠ 0 ∧ r ≠ M ∧ r ∈ nxl M S := by
  unfold isN at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h0, h1⟩, x, hx, e⟩ := h
  have nb : ∀ a b : ℕ, Nat.beq a b = false → a ≠ b := fun a b h e => by
    rw [Nat.beq_eq.mpr e] at h; exact Bool.noConfusion h
  exact ⟨nb _ _ h0, nb _ _ h1, e ▸ hx⟩
theorem add1 {M r p m : ℕ} {S : List ℕ} (hr : isN M S r = true) (hp : p &&& M = p)
    (h : SubRefuteFrom p S (m + 1)) : SubRefuteFrom p (r :: S) m := by
  obtain ⟨h0, h1, hm⟩ := isN_iff hr
  intro hb
  apply h
  obtain ⟨a, ha, e | ⟨b, hb', e⟩⟩ := mem_nxl.mp hm
  · have hz : r ∈ uopM M (a &&& M) := Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr e, h0, h1⟩
    rcases restrict_step_uop hp (avMA p S) (inAv hp ha) hz with h | ⟨a', ha', hz'⟩
    · exact Or.inl (build_subset hb (avMA_sub h))
    · exact Or.inr (Or.inr ⟨a', ha', _, hz', build_subset hb avMA_ins⟩)
  · have hz : r ∈ bopM M (a &&& M) (b &&& M) := Finset.mem_filter.mpr
      ⟨by rcases e with e | e <;> simp [e], h0, h1⟩
    rcases restrict_step_bop (avMA p S) (inAv hp ha) (inAv hp hb') hz with h | ⟨a', ha', b', hb2, hab, hz'⟩
    · exact Or.inl (build_subset hb (avMA_sub h))
    · exact Or.inr (Or.inl ⟨a', ha', b', hb2, hab, _, hz', build_subset hb avMA_ins⟩)
theorem insAv {M z : ℕ} {S : List ℕ} (hz : z &&& M = z) (h0 : z ≠ 0) (h1 : z ≠ M) :
    insert z (avMA M S) ⊆ avMA M (z :: S) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact mem_avMA.mpr ⟨⟨x, List.mem_cons_self, hz⟩, h0, h1⟩
  · obtain ⟨⟨a, ha, e⟩, h2, h3⟩ := mem_avMA.mp hx
    exact mem_avMA.mpr ⟨⟨a, List.mem_cons_of_mem _ ha, e⟩, h2, h3⟩
theorem split1 {M m : ℕ} {S : List ℕ} (h0 : SubRefuteFrom M S m)
    (h : ∀ z ∈ nxl M S, z ≠ 0 → z ≠ M → SubRefuteFrom M (z :: S) m) : SubRefuteFrom M S (m + 1) := by
  rintro (hb | ⟨a, ha, b, hb, -, z, hz, t⟩ | ⟨a, ha, z, hz, t⟩)
  · exact h0 hb
  · obtain ⟨⟨a, ia, rfl⟩, -, -⟩ := mem_avMA.mp ha
    obtain ⟨⟨b, ib, rfl⟩, -, -⟩ := mem_avMA.mp hb
    simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
    refine h z (mem_nxl.mpr ⟨a, ia, Or.inr ⟨b, ib, hz.1⟩⟩) hz.2.1 hz.2.2 (build_subset t (insAv ?_ hz.2.1 hz.2.2))
    apply Nat.eq_of_testBit_eq; intro r
    rcases hz.1 with rfl | rfl <;> simp only [Nat.testBit_land, Nat.testBit_lor] <;>
      cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
  · obtain ⟨⟨a, ia, rfl⟩, -, -⟩ := mem_avMA.mp ha
    simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
    refine h z (mem_nxl.mpr ⟨a, ia, Or.inl hz.1⟩) hz.2.1 hz.2.2 (build_subset t (insAv ?_ hz.2.1 hz.2.2))
    rw [hz.1]; apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor]; cases a.testBit r <;> cases M.testBit r <;> rfl
theorem indQ {M K : ℕ} {S : List ℕ} (h0 : SubRefuteFrom M S 0)
    (h : ∀ m, m + 1 ≤ K → SubRefuteFrom M S m → SubRefuteFrom M S (m + 1)) : SubRefuteFrom M S K := by
  have H : ∀ n, n ≤ K → SubRefuteFrom M S n := by
    intro n; induction n with
    | zero => exact fun _ => h0
    | succ n ih => exact fun hn => h n hn (ih (by omega))
  exact H K le_rfl
def cvC (au : List ℕ) (M : ℕ) (S : List ℕ) (cs : List (List ℕ × List (ℕ × ℕ))) : Bool :=
  (nxl M S).all fun z => Nat.beq z 0 || Nat.beq z M || S.any (fun a => Nat.beq (Nat.land a M) (Nat.land z M)) ||
    cs.any fun c => c.2.any fun q => Nat.beq q.1 z && tbC (uT (au.getD q.2 0)) M M (z :: S) c.1
theorem cv {au : List ℕ} {M m : ℕ} {S : List ℕ} {cs : List (List ℕ × List (ℕ × ℕ))} (h0 : SubRefuteFrom M S m)
    (hT : ∀ c ∈ cs, SubRefuteFrom M c.1 m) (hc : cvC au M S cs = true) : SubRefuteFrom M S (m + 1) := by
  refine split1 h0 fun z hz z0 z1 => ?_
  have h := List.all_eq_true.mp hc z hz
  simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ((h | h) | ⟨a, ha, e⟩) | ⟨c, hcs, q, hq, rfl, ht⟩
  · exact absurd h z0
  · exact absurd h z1
  · refine fun hb => h0 (build_subset hb ?_)
    intro x hx
    obtain ⟨⟨b, hb, rfl⟩, h2, h3⟩ := mem_avMA.mp hx
    rcases List.mem_cons.mp hb with rfl | hb
    · exact mem_avMA.mpr ⟨⟨a, ha, e⟩, h2, h3⟩
    · exact mem_avMA.mpr ⟨⟨b, hb, rfl⟩, h2, h3⟩
  · exact transportB _ ht (hT c hcs)
theorem rfm {M A K m q} (h : RootFree M A K q) (hm : m ≤ K) : RootFree M A m q := fun zs S hz => h zs S (hz.trans hm)
theorem om (w : ℕ) {M m : ℕ} {A A' q : List ℕ} (h1 : SubRefuteFrom M A' m) (h2 : RootFree M A m (w :: q))
    (hA : A.all (fun x => x == w || A'.contains x) = true := by decide +kernel) : RootFree M A m q :=
  rootFree_split w hA (rootFree_of_subRefuteFrom _ h1) h2
theorem sdn {M m K : ℕ} {S : List ℕ} (h : SubRefuteFrom M S K) (hm : m ≤ K) : SubRefuteFrom M S m :=
  fun hb => h (build_mono hb hm)
def lw (M : ℕ) (S : List ℕ) (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.land r p.1) 0 || Nat.beq (Nat.land r p.1) p.1 || S.any fun a => Nat.beq (Nat.land a p.1) (Nat.land r p.1)) p (p.1, p.2 - 1)
def lnC (M : ℕ) (S : List ℕ) (r : ℕ) (ls : List (ℕ × ℕ)) : Bool :=
  isN M S r && ls.all (fun p => Nat.beq (Nat.land p.1 M) p.1 && Nat.ble 2 p.2)
theorem ln (r : ℕ) {M : ℕ} {S : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1))
    (hc : lnC M S r ls = true) : ∀ p ∈ ls.map (lw M S r), SubRefuteFrom p.1 (r :: S) (p.2 - 1) := by
  unfold lnC at hc
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨hr, hl⟩ := hc
  intro p hp
  obtain ⟨p, ip, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hM, h2⟩ := hl p ip
  have H := h p ip
  unfold lw
  cases hb : (Nat.beq (Nat.land r p.1) 0 || Nat.beq (Nat.land r p.1) p.1 || S.any fun a => Nat.beq (Nat.land a p.1) (Nat.land r p.1))
  · refine add1 hr hM ?_
    have e : p.2 - 1 - 1 + 1 = p.2 - 1 := by omega
    show SubRefuteFrom p.1 S (p.2 - 1 - 1 + 1)
    rw [e]; exact H
  · simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at hb
    refine fun hb' => H (build_subset hb' (avMA_sub ?_))
    rcases hb with (h | h) | ⟨a, ha, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : r &&& p.1 = 0
      · exact Or.inl h0
      · by_cases h1 : r &&& p.1 = p.1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (mem_avMA.mpr ⟨⟨a, ha, e⟩, h0, h1⟩))
def lwD (M : ℕ) (S : List ℕ) (ls : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => ls
  | r :: D => (lwD M S ls D).map (lw M (D ++ S) r)
def lnD (M : ℕ) (S : List ℕ) (ls : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | r :: D => lnC M (D ++ S) r (lwD M S ls D) && lnD M S ls D
theorem lnA {M : ℕ} {S : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1)) :
    ∀ D : List ℕ, lnD M S ls D = true → ∀ p ∈ lwD M S ls D, SubRefuteFrom p.1 (D ++ S) (p.2 - 1)
  | [], _ => h
  | r :: D, hc => by
    unfold lnD at hc
    simp only [Bool.and_eq_true] at hc
    exact ln r (lnA h D hc.2) hc.1
theorem gs {M K : ℕ} {S D q : List ℕ} {ls : List (ℕ × ℕ)} (h : ∀ p ∈ ls, SubRefuteFrom p.1 S (p.2 - 1)) (ls' : List (ℕ × ℕ))
    (v : evalCaseG M K ls' (D ++ S) q = true := by decide +kernel)
    (hc : (lnD M S ls D && decide (lwD M S ls D = ls')) = true := by decide +kernel) : RootFree M (D ++ S) K q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hc, rfl⟩ := hc
  exact solveCase (lnA h D hc) (evalG v)
theorem g0 {M : ℕ} {S : List ℕ} (v : evalCaseG M 0 [] S [] = true := by decide +kernel) : SubRefuteFrom M S 0 :=
  subRefuteFrom_of_rootFree (solveCase ball_nil (evalG v))
theorem ad (r : ℕ) {M m : ℕ} {S : List ℕ} (h : SubRefuteFrom M S (m + 1)) (hr : isN M S r = true := by decide +kernel) :
    SubRefuteFrom M (r :: S) m := add1 hr (Nat.and_self M) h
theorem c2 {M m : ℕ} {T : List ℕ} {q : List (ℕ × ℕ)} {cs : List (List ℕ × List (ℕ × ℕ))} (h : SubRefuteFrom M T m)
    (t : ∀ c ∈ cs, SubRefuteFrom M c.1 m) : ∀ c ∈ (T, q) :: cs, SubRefuteFrom M c.1 m := ball_cons h t
theorem c0 {M m : ℕ} : ∀ c ∈ ([] : List (List ℕ × List (ℕ × ℕ))), SubRefuteFrom M c.1 m := ball_nil
theorem mo {m a a' k : ℕ} (h : X m a' k) (hx : (inpA a).all (fun x => (inpA a').contains x) = true := by decide +kernel) :
    X m a k := subRefuteFrom_mono hx h
def f0 : X 872628276 4095 5 := xx ee
def f1 : X 835129344 4095 5 := xx ee
def t0 : X 13045809 4095 5 := tP 0x209111014c30e49a59c5dd69d f0
def t1 : X 822284337 4095 5 := tP 0x230e61a f0
def t2 : X 834928689 4095 5 := tP 0xc11015131149d59c5d8 f1
def f2 : X 835129393 4095 7 := xx (sm t0 (sm t1 (sm t2 (sm f1 ee))))
def f3 : X 56707203072 4063 6 := xx ee
def f4 : X 13045809 4091 6 := xx ee
def f5 : X 402751488 3583 3 := xx ee
def f6 : X 61069069824 3581 7 := xx ee
def f7 : X 65431146240 3325 8 := xx ee
def f8 : X 65431146240 3581 8 := fin (sp 4363141380 f7 (zz (sm f6 ee)))
def f9 : X 47983018028 3579 8 := xx ee
def f10 : X 40349206848 3999 6 := xx ee
def t3 : X 738377772 3582 6 := tP 0x860c814b19b21a2dd3983de46061e69e6e3760823 f10
def t4 : X 60129771576 3582 6 := tP 0xc610814b1882222d03d841a45d61a6a37a2821862 f10
def t5 : X 30534647836 3582 8 := tP 0x880c910a20f29b2e13a13dd4236a16dd7217608238638a3 f8
def t6 : X 47983018028 3582 8 := tP 0x910cf14e6a36e1760 f9
def t7 : X 65431142460 3582 8 := tP 0x880c910a14b20b6a36e1722760 f8
def f11 : X 65431388220 3582 10 := xx (sm t3 (sm t4 (sm t5 (sm t6 (sm t7 ee)))))
def f12 : X 44034165312 3551 7 := xx ee
def f13 : X 44722031168 3535 8 := xx ee
def f14 : X 44722031168 3551 8 := fin (sp 1056964608 f13 (zz (sm f12 ee)))
def f15 : X 47983017984 3551 6 := xx ee
def f16 : X 47982837804 3551 6 := xx ee
def t8 : X 30534533148 3551 6 := tP 0x8e0cf11139c3e26e071d8a3 f15
def t9 : X 61069295672 3551 8 := tP 0xc610914b19024f2d13d241545761c7a2 f14
def t10 : X 64424755260 3551 8 := tP 0x860c910b1521902623953d741845b49b5635db6236e07637a08238a3 f14
def f17 : X 65431388220 3551 10 := xx (sm t8 (sm f16 (sm f15 (sm t9 (sm t10 ee)))))
def t11 : X 201326604 3583 3 := tP 0x8f0d03d069c f5
def t12 : X 402653208 3583 3 := tP 0xcf110 f5
def t13 : X 25769803800 3583 3 := tP 0xcf1106e1722 f5
def t14 : X 25769902080 3583 3 := tP 0x6e1722 f5
def t15 : X 42949836800 3583 3 := tP 0x4116e1723 f5
def t16 : X 469876764 3583 6 := tP 0x910dd12039c3e24606e3760823 f3
def t17 : X 30534533148 3583 6 := tP 0x20c512015a31a42145b4a05a25dc6e1721862 f4
def t18 : X 60129771576 3583 6 := tP 0xce11a15c3a23dd41a45a6a3763821 f3
def t19 : X 61069295616 3583 6 := tP 0x1111d16330f3d141b46149b59c5e26dd7237618a3 f4
def t20 : X 65431388220 3579 10 := tP 0x910cf11014e6a36e1722760 f11
def t21 : X 65431388220 3567 10 := tP 0x910cf11014e6a36e1722760 f17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f18 : X 65431388220 3583 10 := fin (sp 67645734912 f17 (sp 1056964608 t21 (sp 258048 t20 (sp 63 f11 (zz (sm t11 (sm t12 (sm f5 (sm t13 (sm t14 (sm t15 (sm t16 (sm t17 (sm t18 (sm t19 ee)))))))))))))))
def t22 : X 754977645 4095 7 := tP 0x840cc1061581902112522d631841645d49659d5da6dc71d f2
def t23 : X 14176748365 4095 7 := tP 0x840c518c21025131e42046149e5a05e169e6e071e7607a1821 f2
def t24 : X 40349206885 4095 7 := tP 0x208418c2102d13104a059e5e361a6a0720823 f2
def t25 : X 44711283305 4095 7 := tP 0x60c410b14918c2502d131841d45b49859d5db61e6de7237617a1 f2
def t26 : X 47982840620 4095 7 := tP 0x200a00c412116320c2502d131a41b45d4a05a15e361a6a06e1721823863 f2
def t27 : X 48318385005 4095 7 := tP 0x60840cc10615e1902112522d631146049659e5e361e7207617a3823863 f2
def t28 : X 49073356845 4095 7 := tP 0x20840cc12015a42145b4a059e5d861a6a17237a0 f2
def t29 : X 49073359680 4095 7 := tP 0xb11d16318b21d2632cc32341b4614a35985de61d69b6e17217607a3863 f2
def t30 : X 49073359725 4094 10 := tP 0x408b0c511d16318e20f2502d13903e341b46161c6a36e17237607a28218a3 f18
def t31 : X 49073359725 4093 10 := tP 0x40c812015a18e20f2502d138f3d042145b61c7237a2 f18
def t32 : X 49073359725 4079 10 := tP 0x40860d815e18e20f2502d138f3da41a46061c7617a2 f18
def t33 : X 49073359725 4063 10 := tP 0x40840de10615818e20f2502d13983e341145d61c69e6e171d7617a28218a3 f18
def t34 : X 49073359725 4031 10 := tP 0x409d0d811b15a18e20f2502d13a33de42146061c7a28638a3 f18
def t35 : X 49073359725 3839 10 := tP 0x409b0da11d15818e20f2502d139041161c7a28218a3 f18
def t36 : X 49073359725 3583 10 := tP 0x418e20f2502d138f3d061c7a2 f18
def t37 : X 49073359725 2047 10 := tP 0x40840c518e20f2502d139e3e342046161c69c6dd7a28228a3 f18
def yA : List ℕ := [0x0,0x20c51a021e2632e161a6dd,0x608b0c914861e6a36e1760,0x200a10e315e1a122325e2e062369e6e0761,0x1d09b0da15818b2097a3821,0x1b09d0d815a1a122325e2e0,0xb0860c814919d21825a2db62369e6e0761,0x210a00de16319b21a2582dd,0x860d815e25a2e0761,0x20a00da1481a021e2582e061e6a36dd7607a3821,0x60860de15818b2182632dd62369e6e17617a3821,0x200c815a1a12db623,0x1d08b0c516319b2092632e161a6a36e17607a3821,0x1b0a114919d22369e,0xb09d0e321825e6e0,0x2109b0c91491a021a25a2db61e69e6e07617a3821]
abbrev yS : List ℕ := inpA 2931
abbrev yR (D : List ℕ) (k : ℕ) (q : List ℕ) := RootFree 49073359725 (D ++ yS) k q
abbrev yQ (m : ℕ) := SubRefuteFrom 49073359725 yS m
theorem yB : SubRefuteFrom 49073359725 (yS) 0 := g0
theorem yx0 : X 49073359725 2930 10 := mo t30
theorem yx9 : X 49073359725 2419 10 := mo t36
theorem yx5 : X 49073359725 2899 10 := mo t33
theorem yx11 : X 49073359725 883 10 := mo t37
theorem yx8 : X 49073359725 2675 10 := mo t35
theorem yx6 : X 49073359725 2867 10 := mo t34
theorem yx4 : X 49073359725 2915 10 := mo t32
theorem yx1 : X 49073359725 2929 10 := mo t31
theorem yL : D 2931 [(754977645,8),(14176748365,8),(40349206885,8),(44711283305,8),(47982840620,8),(48318385005,8),(49073356845,8),(49073359680,8)] := (sm t22 (sm t23 (sm t24 (sm t25 (sm t26 (sm t27 (sm t28 (sm t29 ee))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y0_s : yR [8] 9 [8,4032,1056964608,1090785345,4363141380,34905131040,67645734912] := gs (yL) [(754977645,7),(14176748365,7),(40349206885,8),(44711283305,7),(47982840620,7),(48318385005,7),(49073356845,7),(49073359680,8)]
theorem y0 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (8 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8 (sdn yx5 hm)) (om 34905131040 (ad 8 (sdn yx11 hm)) (om 4363141380 (ad 8 (sdn yx8 hm)) (om 1090785345 (ad 8 (sdn yx6 hm)) (om 1056964608 (ad 8 (sdn yx4 hm)) (om 4032 (ad 8 (sdn yx1 hm)) (om 8 hQ (rfm y0_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y1_s : yR [1] 9 [1,4032,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,7),(14176748365,7),(40349206885,7),(44711283305,7),(47982840620,8),(48318385005,7),(49073356845,7),(49073359680,8)]
theorem y1 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (1 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1 (sdn yx5 hm)) (om 34905131040 (ad 1 (sdn yx11 hm)) (om 8726282760 (ad 1 (sdn yx9 hm)) (om 4363141380 (ad 1 (sdn yx8 hm)) (om 1056964608 (ad 1 (sdn yx4 hm)) (om 4032 (ad 1 (sdn yx1 hm)) (om 1 hQ (rfm y1_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y2_s : yR [754977645] 9 [754977645,63,4032,1056964608,1090785345,4363141380,8726282760,34905131040] := gs (yL) [(754977645,8),(14176748365,7),(40349206885,7),(44711283305,7),(47982840620,7),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y2 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (754977645 :: yS) m := subRefuteFrom_of_rootFree (om 34905131040 (ad 754977645 (sdn yx11 hm)) (om 8726282760 (ad 754977645 (sdn yx9 hm)) (om 4363141380 (ad 754977645 (sdn yx8 hm)) (om 1090785345 (ad 754977645 (sdn yx6 hm)) (om 1056964608 (ad 754977645 (sdn yx4 hm)) (om 4032 (ad 754977645 (sdn yx1 hm)) (om 63 (ad 754977645 (sdn yx0 hm)) (om 754977645 hQ (rfm y2_s (by omega))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y4_s : yR [5452595525,754974765] 8 [754974765,5452595525,4032,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y4 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (5452595525 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 5452595525 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 5452595525 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 5452595525 (ad 754974765 (sdn yx9 hm))) (om 4032 (ad 5452595525 (ad 754974765 (sdn yx1 hm))) (om 5452595525 (ad 754974765 hQ) (om 754974765 (ad 5452595525 hQ) (rfm y4_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y5_s : yR [9814671945,754974765] 8 [754974765,9814671945,4032,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y5 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (9814671945 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 9814671945 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 9814671945 (ad 754974765 (sdn yx11 hm))) (om 4363141380 (ad 9814671945 (ad 754974765 (sdn yx8 hm))) (om 4032 (ad 9814671945 (ad 754974765 (sdn yx1 hm))) (om 9814671945 (ad 754974765 hQ) (om 754974765 (ad 9814671945 hQ) (rfm y5_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y6_s : yR [13086229260,754974765] 8 [754974765,13086229260,4032,1090785345,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,7),(47982840620,6),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y6 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (13086229260 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 13086229260 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 13086229260 (ad 754974765 (sdn yx11 hm))) (om 1090785345 (ad 13086229260 (ad 754974765 (sdn yx6 hm))) (om 4032 (ad 13086229260 (ad 754974765 (sdn yx1 hm))) (om 13086229260 (ad 754974765 hQ) (om 754974765 (ad 13086229260 hQ) (rfm y6_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y7_s : yR [48318384960,754974765] 8 [754974765,48318384960,63,4032,1056964608,1090785345,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,7),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y7 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (48318384960 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 48318384960 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 48318384960 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 48318384960 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 48318384960 (ad 754974765 (sdn yx8 hm))) (om 1090785345 (ad 48318384960 (ad 754974765 (sdn yx6 hm))) (om 1056964608 (ad 754974765 (ad 48318384960 (sdn yx4 hm))) (om 4032 (ad 48318384960 (ad 754974765 (sdn yx1 hm))) (om 63 (ad 754974765 (ad 48318384960 (sdn yx0 hm))) (om 48318384960 (ad 754974765 hQ) (om 754974765 (ad 48318384960 hQ) (rfm y7_s (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y8_s : yR [16777217,754974765] 8 [16777217,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y8 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (16777217 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 16777217 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 16777217 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 16777217 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 16777217 (ad 754974765 (sdn yx8 hm))) (om 4032 (ad 16777217 (ad 754974765 (sdn yx1 hm))) (om 16777217 (ad 754974765 hQ) (rfm y8_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y9_s : yR [1090519149,754974765] 8 [754974765,1090519149,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,8)]
theorem y9 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090519149 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090519149 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 1090519149 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 1090519149 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 1090519149 (ad 754974765 (sdn yx8 hm))) (om 4032 (ad 1090519149 (ad 754974765 (sdn yx1 hm))) (om 1090519149 (ad 754974765 hQ) (om 754974765 (ad 1090519149 hQ) (rfm y9_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y10_s : yR [1828716653,754974765] 8 [1828716653,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y10 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716653 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716653 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 1828716653 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 1828716653 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 1828716653 (ad 754974765 (sdn yx8 hm))) (om 4032 (ad 1828716653 (ad 754974765 (sdn yx1 hm))) (om 1828716653 (ad 754974765 hQ) (rfm y10_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y11_s : yR [1090521921,754974765] 8 [754974765,1090521921,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y11 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090521921 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090521921 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 1090521921 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 1090521921 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 1090521921 (ad 754974765 (sdn yx8 hm))) (om 1090521921 (ad 754974765 hQ) (om 754974765 (ad 1090521921 hQ) (rfm y11_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y12_s : yR [2925,754974765] 8 [754974765,2925,1090785345,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,8)]
theorem y12 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (2925 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 2925 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 2925 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 2925 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 2925 (ad 754974765 (sdn yx8 hm))) (om 1090785345 (ad 2925 (ad 754974765 (sdn yx6 hm))) (om 2925 (ad 754974765 hQ) (om 754974765 (ad 2925 hQ) (rfm y12_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y13_s : yR [1828716609,754974765] 8 [754974765,1828716609,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,8),(49073356845,6),(49073359680,7)]
theorem y13 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716609 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716609 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 1828716609 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 1828716609 (ad 754974765 (sdn yx9 hm))) (om 4363141380 (ad 1828716609 (ad 754974765 (sdn yx8 hm))) (om 4032 (ad 1828716609 (ad 754974765 (sdn yx1 hm))) (om 1828716609 (ad 754974765 hQ) (om 754974765 (ad 1828716609 hQ) (rfm y13_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y14_s : yR [4362079044,754974765] 8 [754974765,4362079044,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y14 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362079044 :: 754974765 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362079044 (ad 754974765 (sdn yx5 hm))) (om 34905131040 (ad 4362079044 (ad 754974765 (sdn yx11 hm))) (om 8726282760 (ad 4362079044 (ad 754974765 (sdn yx9 hm))) (om 1090785345 (ad 4362079044 (ad 754974765 (sdn yx6 hm))) (om 4362079044 (ad 754974765 hQ) (om 754974765 (ad 4362079044 hQ) (rfm y14_s (by omega))))))))
theorem y3_b : SubRefuteFrom 49073359725 (754974765 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y3_c : cvC yA 49073359725 (754974765 :: yS) [(5452595525 :: 754974765 :: yS, [(5452595525,0),(43620764200,4)]), (9814671945 :: 754974765 :: yS, [(9814671945,0),(39258687780,1)]), (13086229260 :: 754974765 :: yS, [(13086229260,0),(35987130465,1)]), (48318384960 :: 754974765 :: yS, [(48318384960,0)]), (16777217 :: 754974765 :: yS, [(16777217,0),(67108868,1),(134217736,5),(536870944,4)]), (1090519149 :: 754974765 :: yS, [(1090519149,0),(4362076461,1),(9344909832,5),(35114715168,4)]), (1828716653 :: 754974765 :: yS, [(1828716653,0),(5049942317,1),(9344909869,5),(35114715181,4)]), (1090521921 :: 754974765 :: yS, [(1090521921,0),(34896612192,4),(48385491204,1),(48452600328,5)]), (2925 :: 754974765 :: yS, [(2925,0),(754977600,4),(48318382125,1),(49073356800,5)]), (1828716609 :: 754974765 :: yS, [(1828716609,0),(5049942276,1),(8724152877,5),(34896611373,4)]), (4362079044 :: 754974765 :: yS, [(4362079044,0),(8724155208,4),(48335159361,1),(48855255072,5)]), (754974765 :: 1 :: yS, [(1,0),(4,1),(134217728,5),(536870912,4)]), (754974765 :: 8 :: yS, [(8,0),(32,1),(16777216,5),(67108864,4)]), (48318384960 :: 1 :: yS, [(64,2),(2048,6),(4294967296,3),(8589934592,7)]), (48318384960 :: 8 :: yS, [(256,6),(512,2),(1073741824,7),(34359738368,3)]), (754974765 :: 754977645 :: yS, [(754977645,0),(49073356845,1)]), (9814671945 :: 754977645 :: yS, [(14176748365,8),(40349206885,9),(44711283305,13),(47982840620,12)]), (48318384960 :: 754977645 :: yS, [(48318385005,2),(49073359680,6)])] = true := by decide +kernel
theorem y3 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (754974765 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y3_b
  | m + 1, hm, hQ => cv (ad 754974765 hQ) (c2 (y4 m (by omega) hQ) (c2 (y5 m (by omega) hQ) (c2 (y6 m (by omega) hQ) (c2 (y7 m (by omega) hQ) (c2 (y8 m (by omega) hQ) (c2 (y9 m (by omega) hQ) (c2 (y10 m (by omega) hQ) (c2 (y11 m (by omega) hQ) (c2 (y12 m (by omega) hQ) (c2 (y13 m (by omega) hQ) (c2 (y14 m (by omega) hQ) (c2 (ad 754974765 (y1 (m + 1) (by omega) hQ)) (c2 (ad 754974765 (y0 (m + 1) (by omega) hQ)) (c2 (ad 48318384960 (y1 (m + 1) (by omega) hQ)) (c2 (ad 48318384960 (y0 (m + 1) (by omega) hQ)) (c2 (ad 754974765 (y2 (m + 1) (by omega) hQ)) (c2 (ad 9814671945 (y2 (m + 1) (by omega) hQ)) (c2 (ad 48318384960 (y2 (m + 1) (by omega) hQ)) c0)))))))))))))))))) y3_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y16_s : yR [5452595525,2925] 8 [2925,5452595525,1056964608,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y16 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (5452595525 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 5452595525 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 5452595525 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 5452595525 (ad 2925 (sdn yx9 hm))) (om 1056964608 (ad 5452595525 (ad 2925 (sdn yx4 hm))) (om 5452595525 (ad 2925 hQ) (om 2925 (ad 5452595525 hQ) (rfm y16_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y17_s : yR [13086229260,2925] 8 [2925,13086229260,1056964608,1090785345,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,7),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y17 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (13086229260 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 13086229260 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 13086229260 (ad 2925 (sdn yx11 hm))) (om 1090785345 (ad 13086229260 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 13086229260 (ad 2925 (sdn yx4 hm))) (om 13086229260 (ad 2925 hQ) (om 2925 (ad 13086229260 hQ) (rfm y17_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y18_s : yR [49073356800,2925] 8 [2925,49073356800,63,4032,1056964608,1090785345,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,7),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y18 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (49073356800 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 49073356800 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 49073356800 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 49073356800 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 49073356800 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 49073356800 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 49073356800 (ad 2925 (sdn yx4 hm))) (om 4032 (ad 2925 (ad 49073356800 (sdn yx1 hm))) (om 63 (ad 2925 (ad 49073356800 (sdn yx0 hm))) (om 49073356800 (ad 2925 hQ) (om 2925 (ad 49073356800 hQ) (rfm y18_s (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y19_s : yR [260,2925] 8 [260,1056964608,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y19 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (260 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 260 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 260 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 260 (ad 2925 (sdn yx9 hm))) (om 1090785345 (ad 260 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 260 (ad 2925 (sdn yx4 hm))) (om 260 (ad 2925 hQ) (rfm y19_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y20_s : yR [4362076461,2925] 8 [2925,4362076461,1056964608,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,8)]
theorem y20 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362076461 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362076461 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 4362076461 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 4362076461 (ad 2925 (sdn yx9 hm))) (om 1090785345 (ad 4362076461 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 4362076461 (ad 2925 (sdn yx4 hm))) (om 4362076461 (ad 2925 hQ) (om 2925 (ad 4362076461 hQ) (rfm y20_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y21_s : yR [520,2925] 8 [520,1056964608,1090785345,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y21 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (520 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 520 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 520 (ad 2925 (sdn yx11 hm))) (om 4363141380 (ad 520 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 520 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 520 (ad 2925 (sdn yx4 hm))) (om 520 (ad 2925 hQ) (rfm y21_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y22_s : yR [35114715168,2925] 8 [2925,35114715168,1090785345,4363141380,8726282760,67645734912] := gs (yL) [(754977645,6),(14176748365,7),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y22 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (35114715168 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 35114715168 (ad 2925 (sdn yx5 hm))) (om 8726282760 (ad 35114715168 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 35114715168 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 35114715168 (ad 2925 (sdn yx6 hm))) (om 35114715168 (ad 2925 hQ) (om 2925 (ad 35114715168 hQ) (rfm y22_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y23_s : yR [9344909832,2925] 8 [2925,9344909832,1090785345,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y23 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (9344909832 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 9344909832 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 9344909832 (ad 2925 (sdn yx11 hm))) (om 4363141380 (ad 9344909832 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 9344909832 (ad 2925 (sdn yx6 hm))) (om 9344909832 (ad 2925 hQ) (om 2925 (ad 9344909832 hQ) (rfm y23_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y24_s : yR [4362079085,2925] 8 [4362079085,1056964608,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y24 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362079085 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362079085 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 4362079085 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 4362079085 (ad 2925 (sdn yx9 hm))) (om 1090785345 (ad 4362079085 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 4362079085 (ad 2925 (sdn yx4 hm))) (om 4362079085 (ad 2925 hQ) (rfm y24_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y25_s : yR [1090521965,2925] 8 [1090521965,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y25 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090521965 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090521965 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 1090521965 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 1090521965 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 1090521965 (ad 2925 (sdn yx8 hm))) (om 1056964608 (ad 1090521965 (ad 2925 (sdn yx4 hm))) (om 1090521965 (ad 2925 hQ) (rfm y25_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y26_s : yR [1090519149,2925] 8 [2925,1090519149,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,8)]
theorem y26 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090519149 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090519149 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 1090519149 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 1090519149 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 1090519149 (ad 2925 (sdn yx8 hm))) (om 1056964608 (ad 1090519149 (ad 2925 (sdn yx4 hm))) (om 1090519149 (ad 2925 hQ) (om 2925 (ad 1090519149 hQ) (rfm y26_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y27_s : yR [754977600,2925] 8 [2925,754977600,1090785345,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,8),(49073359680,7)]
theorem y27 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (754977600 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 754977600 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 754977600 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 754977600 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 754977600 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 754977600 (ad 2925 (sdn yx6 hm))) (om 754977600 (ad 2925 hQ) (om 2925 (ad 754977600 hQ) (rfm y27_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y28_s : yR [65,2925] 8 [65,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y28 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (65 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 65 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 65 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 65 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 65 (ad 2925 (sdn yx8 hm))) (om 1056964608 (ad 65 (ad 2925 (sdn yx4 hm))) (om 65 (ad 2925 hQ) (rfm y28_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y29_s : yR [8724155245,2925] 8 [8724155245,1056964608,1090785345,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y29 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (8724155245 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8724155245 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 8724155245 (ad 2925 (sdn yx11 hm))) (om 4363141380 (ad 8724155245 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 8724155245 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 8724155245 (ad 2925 (sdn yx4 hm))) (om 8724155245 (ad 2925 hQ) (rfm y29_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y30_s : yR [8724152877,2925] 8 [2925,8724152877,1056964608,1090785345,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,7),(49073359680,8)]
theorem y30 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (8724152877 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8724152877 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 8724152877 (ad 2925 (sdn yx11 hm))) (om 4363141380 (ad 8724152877 (ad 2925 (sdn yx8 hm))) (om 1090785345 (ad 8724152877 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 8724152877 (ad 2925 (sdn yx4 hm))) (om 8724152877 (ad 2925 hQ) (om 2925 (ad 8724152877 hQ) (rfm y30_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y31_s : yR [4362079044,2925] 8 [2925,4362079044,1056964608,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,6),(49073356845,8),(49073359680,7)]
theorem y31 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362079044 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362079044 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 4362079044 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 4362079044 (ad 2925 (sdn yx9 hm))) (om 1090785345 (ad 4362079044 (ad 2925 (sdn yx6 hm))) (om 1056964608 (ad 4362079044 (ad 2925 (sdn yx4 hm))) (om 4362079044 (ad 2925 hQ) (om 2925 (ad 4362079044 hQ) (rfm y31_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y32_s : yR [5049942276,2925] 8 [2925,5049942276,1090785345,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,6),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y32 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (5049942276 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 5049942276 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 5049942276 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 5049942276 (ad 2925 (sdn yx9 hm))) (om 1090785345 (ad 5049942276 (ad 2925 (sdn yx6 hm))) (om 5049942276 (ad 2925 hQ) (om 2925 (ad 5049942276 hQ) (rfm y32_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y33_s : yR [1828716609,2925] 8 [2925,1828716609,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,7),(49073359680,7)]
theorem y33 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716609 :: 2925 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716609 (ad 2925 (sdn yx5 hm))) (om 34905131040 (ad 1828716609 (ad 2925 (sdn yx11 hm))) (om 8726282760 (ad 1828716609 (ad 2925 (sdn yx9 hm))) (om 4363141380 (ad 1828716609 (ad 2925 (sdn yx8 hm))) (om 1828716609 (ad 2925 hQ) (om 2925 (ad 1828716609 hQ) (rfm y33_s (by omega))))))))
theorem y15_b : SubRefuteFrom 49073359725 (2925 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y15_c : cvC yA 49073359725 (2925 :: yS) [(5452595525 :: 2925 :: yS, [(5452595525,0),(35987130465,2)]), (13086229260 :: 2925 :: yS, [(13086229260,0),(43620764200,2)]), (49073356800 :: 2925 :: yS, [(49073356800,0)]), (260 :: 2925 :: yS, [(260,0),(2080,2)]), (4362076461 :: 2925 :: yS, [(4362076461,0),(34896612192,2)]), (520 :: 2925 :: yS, [(520,0)]), (35114715168 :: 2925 :: yS, [(35114715168,0),(48385491204,2)]), (9344909832 :: 2925 :: yS, [(9344909832,0),(48452600328,2)]), (4362079085 :: 2925 :: yS, [(4362079085,0),(34896612205,2)]), (1090521965 :: 2925 :: yS, [(1090521965,0)]), (1090519149 :: 2925 :: yS, [(1090519149,0),(1090521921,2)]), (754977600 :: 2925 :: yS, [(754977600,0),(48318382125,2)]), (65 :: 2925 :: yS, [(65,0)]), (8724155245 :: 2925 :: yS, [(8724155245,0)]), (8724152877 :: 2925 :: yS, [(8724152877,0),(8724155208,2)]), (4362079044 :: 2925 :: yS, [(4362079044,0),(34896611373,2)]), (5049942276 :: 2925 :: yS, [(5049942276,0),(48855255072,2)]), (1828716609 :: 2925 :: yS, [(1828716609,0),(48335159361,2)]), (2925 :: 1 :: yS, [(1,0),(64,2)]), (48318382125 :: 1 :: yS, [(4,1),(2048,6)]), (2925 :: 8 :: yS, [(8,0),(512,2)]), (48318382125 :: 8 :: yS, [(32,1),(256,6)]), (49073356800 :: 8 :: yS, [(16777216,5),(1073741824,7)]), (754977600 :: 8 :: yS, [(67108864,4),(34359738368,3)]), (49073356800 :: 1 :: yS, [(134217728,5),(8589934592,7)]), (754977600 :: 1 :: yS, [(536870912,4),(4294967296,3)]), (2925 :: 754974765 :: yS, [(754974765,0),(48318384960,2)]), (2925 :: 754977645 :: yS, [(754977645,0),(48318385005,2)]), (5452595525 :: 754974765 :: yS, [(9814671945,8)]), (5452595525 :: 754977645 :: yS, [(14176748365,8),(44711283305,10)]), (13086229260 :: 754974765 :: yS, [(39258687780,11)]), (35987130465 :: 754977645 :: yS, [(40349206885,9)]), (13086229260 :: 754977645 :: yS, [(47982840620,11)]), (48318382125 :: 754977645 :: yS, [(49073356845,1),(49073359680,6)])] = true := by decide +kernel
theorem y15 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (2925 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y15_b
  | m + 1, hm, hQ => cv (ad 2925 hQ) (c2 (y16 m (by omega) hQ) (c2 (y17 m (by omega) hQ) (c2 (y18 m (by omega) hQ) (c2 (y19 m (by omega) hQ) (c2 (y20 m (by omega) hQ) (c2 (y21 m (by omega) hQ) (c2 (y22 m (by omega) hQ) (c2 (y23 m (by omega) hQ) (c2 (y24 m (by omega) hQ) (c2 (y25 m (by omega) hQ) (c2 (y26 m (by omega) hQ) (c2 (y27 m (by omega) hQ) (c2 (y28 m (by omega) hQ) (c2 (y29 m (by omega) hQ) (c2 (y30 m (by omega) hQ) (c2 (y31 m (by omega) hQ) (c2 (y32 m (by omega) hQ) (c2 (y33 m (by omega) hQ) (c2 (ad 2925 (y1 (m + 1) (by omega) hQ)) (c2 (ad 48318382125 (y1 (m + 1) (by omega) hQ)) (c2 (ad 2925 (y0 (m + 1) (by omega) hQ)) (c2 (ad 48318382125 (y0 (m + 1) (by omega) hQ)) (c2 (ad 49073356800 (y0 (m + 1) (by omega) hQ)) (c2 (ad 754977600 (y0 (m + 1) (by omega) hQ)) (c2 (ad 49073356800 (y1 (m + 1) (by omega) hQ)) (c2 (ad 754977600 (y1 (m + 1) (by omega) hQ)) (c2 (y12 m (by omega) hQ) (c2 (ad 2925 (y2 (m + 1) (by omega) hQ)) (c2 (y4 m (by omega) hQ) (c2 (ad 5452595525 (y2 (m + 1) (by omega) hQ)) (c2 (y6 m (by omega) hQ) (c2 (ad 35987130465 (y2 (m + 1) (by omega) hQ)) (c2 (ad 13086229260 (y2 (m + 1) (by omega) hQ)) (c2 (ad 48318382125 (y2 (m + 1) (by omega) hQ)) c0)))))))))))))))))))))))))))))))))) y15_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y35_s : yR [1828716653,1090519149] 8 [1828716653,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y35 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716653 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716653 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 1828716653 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 1828716653 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 1828716653 (ad 1090519149 (sdn yx8 hm))) (om 4032 (ad 1828716653 (ad 1090519149 (sdn yx1 hm))) (om 1828716653 (ad 1090519149 hQ) (rfm y35_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y36_s : yR [35987130477,1090519149] 8 [35987130477,4032,1056964608,4363141380,8726282760,67645734912] := gs (yL) [(754977645,6),(14176748365,7),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,6),(49073359680,7)]
theorem y36 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (35987130477 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 35987130477 (ad 1090519149 (sdn yx5 hm))) (om 8726282760 (ad 35987130477 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 35987130477 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 35987130477 (ad 1090519149 (sdn yx4 hm))) (om 4032 (ad 35987130477 (ad 1090519149 (sdn yx1 hm))) (om 35987130477 (ad 1090519149 hQ) (rfm y36_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y37_s : yR [1090521965,1090519149] 8 [1090521965,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y37 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090521965 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090521965 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 1090521965 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 1090521965 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 1090521965 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 1090521965 (ad 1090519149 (sdn yx4 hm))) (om 1090521965 (ad 1090519149 hQ) (rfm y37_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y38_s : yR [1090521921,1090519149] 8 [1090519149,1090521921,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,8),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y38 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1090521921 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1090521921 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 1090521921 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 1090521921 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 1090521921 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 1090521921 (ad 1090519149 (sdn yx4 hm))) (om 1090521921 (ad 1090519149 hQ) (om 1090519149 (ad 1090521921 hQ) (rfm y38_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y39_s : yR [5049942276,1090519149] 8 [1090519149,5049942276,4032,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y39 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (5049942276 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 5049942276 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 5049942276 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 5049942276 (ad 1090519149 (sdn yx9 hm))) (om 4032 (ad 5049942276 (ad 1090519149 (sdn yx1 hm))) (om 5049942276 (ad 1090519149 hQ) (om 1090519149 (ad 5049942276 hQ) (rfm y39_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y40_s : yR [1828716609,1090519149] 8 [1090519149,1828716609,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,8),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y40 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716609 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716609 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 1828716609 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 1828716609 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 1828716609 (ad 1090519149 (sdn yx8 hm))) (om 4032 (ad 1828716609 (ad 1090519149 (sdn yx1 hm))) (om 1828716609 (ad 1090519149 hQ) (om 1090519149 (ad 1828716609 hQ) (rfm y40_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y41_s : yR [34896611373,1090519149] 8 [1090519149,34896611373,4032,1056964608,4363141380,8726282760,67645734912] := gs (yL) [(754977645,6),(14176748365,7),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,6),(49073359680,8)]
theorem y41 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (34896611373 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 34896611373 (ad 1090519149 (sdn yx5 hm))) (om 8726282760 (ad 34896611373 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 34896611373 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 34896611373 (ad 1090519149 (sdn yx4 hm))) (om 4032 (ad 34896611373 (ad 1090519149 (sdn yx1 hm))) (om 34896611373 (ad 1090519149 hQ) (om 1090519149 (ad 34896611373 hQ) (rfm y41_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y42_s : yR [47982840576,1090519149] 8 [47982840576,4032,1056964608,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,6),(49073359680,7)]
theorem y42 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (47982840576 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 47982840576 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 47982840576 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 47982840576 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 47982840576 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 47982840576 (ad 1090519149 (sdn yx4 hm))) (om 4032 (ad 47982840576 (ad 1090519149 (sdn yx1 hm))) (om 47982840576 (ad 1090519149 hQ) (rfm y42_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y43_s : yR [48855255072,1090519149] 8 [1090519149,48855255072,4032,1056964608,4363141380,8726282760] := gs (yL) [(754977645,7),(14176748365,7),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,6),(49073359680,7)]
theorem y43 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (48855255072 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 8726282760 (ad 48855255072 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 48855255072 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 48855255072 (ad 1090519149 (sdn yx4 hm))) (om 4032 (ad 48855255072 (ad 1090519149 (sdn yx1 hm))) (om 48855255072 (ad 1090519149 hQ) (om 1090519149 (ad 48855255072 hQ) (rfm y43_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y44_s : yR [34896612192,1090519149] 8 [1090519149,34896612192,1056964608,4363141380,8726282760,67645734912] := gs (yL) [(754977645,6),(14176748365,7),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y44 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (34896612192 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 34896612192 (ad 1090519149 (sdn yx5 hm))) (om 8726282760 (ad 34896612192 (ad 1090519149 (sdn yx9 hm))) (om 4363141380 (ad 34896612192 (ad 1090519149 (sdn yx8 hm))) (om 1056964608 (ad 34896612192 (ad 1090519149 (sdn yx4 hm))) (om 34896612192 (ad 1090519149 hQ) (om 1090519149 (ad 34896612192 hQ) (rfm y44_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y45_s : yR [4362079044,1090519149] 8 [1090519149,4362079044,1056964608,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,7),(48318385005,6),(49073356845,7),(49073359680,7)]
theorem y45 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362079044 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362079044 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 4362079044 (ad 1090519149 (sdn yx11 hm))) (om 8726282760 (ad 4362079044 (ad 1090519149 (sdn yx9 hm))) (om 1056964608 (ad 4362079044 (ad 1090519149 (sdn yx4 hm))) (om 4362079044 (ad 1090519149 hQ) (om 1090519149 (ad 4362079044 hQ) (rfm y45_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y46_s : yR [9344909832,1090519149] 8 [1090519149,9344909832,4032,4363141380,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,7),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y46 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (9344909832 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 9344909832 (ad 1090519149 (sdn yx5 hm))) (om 34905131040 (ad 9344909832 (ad 1090519149 (sdn yx11 hm))) (om 4363141380 (ad 9344909832 (ad 1090519149 (sdn yx8 hm))) (om 4032 (ad 9344909832 (ad 1090519149 (sdn yx1 hm))) (om 9344909832 (ad 1090519149 hQ) (om 1090519149 (ad 9344909832 hQ) (rfm y46_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y48_s : yR [36188457069,35114715168,1090519149] 7 [36188457069,4032,4363141380,8726282760,67645734912] := gs (yL) [(754977645,5),(14176748365,6),(40349206885,5),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,5),(49073359680,6)]
theorem y48 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (36188457069 :: 35114715168 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 36188457069 (ad 35114715168 (ad 1090519149 (sdn yx5 hm)))) (om 8726282760 (ad 36188457069 (ad 35114715168 (ad 1090519149 (sdn yx9 hm)))) (om 4363141380 (ad 36188457069 (ad 35114715168 (ad 1090519149 (sdn yx8 hm)))) (om 4032 (ad 36188457069 (ad 35114715168 (ad 1090519149 (sdn yx1 hm)))) (om 36188457069 (ad 35114715168 (ad 1090519149 hQ)) (rfm y48_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y49_s : yR [16777248,35114715168,1090519149] 7 [16777248,4032,4363141380,8726282760,67645734912] := gs (yL) [(754977645,5),(14176748365,6),(40349206885,5),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,5),(49073359680,6)]
theorem y49 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (16777248 :: 35114715168 :: 1090519149 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 16777248 (ad 35114715168 (ad 1090519149 (sdn yx5 hm)))) (om 8726282760 (ad 16777248 (ad 35114715168 (ad 1090519149 (sdn yx9 hm)))) (om 4363141380 (ad 16777248 (ad 35114715168 (ad 1090519149 (sdn yx8 hm)))) (om 4032 (ad 16777248 (ad 35114715168 (ad 1090519149 (sdn yx1 hm)))) (om 16777248 (ad 35114715168 (ad 1090519149 hQ)) (rfm y49_s (by omega)))))))
theorem y47_b : SubRefuteFrom 49073359725 (35114715168 :: 1090519149 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y47_c : cvC yA 49073359725 (35114715168 :: 1090519149 :: yS) [(36188457069 :: 35114715168 :: 1090519149 :: yS, [(36188457069,0)]), (16777248 :: 35114715168 :: 1090519149 :: yS, [(16777248,0)]), (35114715168 :: 1090519149 :: 1 :: yS, [(1,0),(536870912,4)]), (9344909832 :: 4362076461 :: 1 :: yS, [(4,1),(134217728,5)]), (35114715168 :: 1090519149 :: 8 :: yS, [(8,0),(67108864,4)]), (9344909832 :: 4362076461 :: 8 :: yS, [(32,1),(16777216,5)]), (48385491204 :: 1090521921 :: 1 :: yS, [(64,2),(2048,6)]), (1090521921 :: 48385491204 :: 8 :: yS, [(256,6),(512,2)]), (1090519149 :: 35114715168 :: 2925 :: yS, [(2925,0),(754977600,4)]), (35114715168 :: 1090519149 :: 754974765 :: yS, [(754974765,0)]), (35114715168 :: 1090519149 :: 754977645 :: yS, [(754977645,0)]), (34896612192 :: 48452600328 :: 8 :: yS, [(1073741824,7),(34359738368,3)]), (35114715168 :: 1090521921 :: 1090519149 :: yS, [(1090521921,0),(34896612192,4)]), (35114715168 :: 1090521965 :: 1090519149 :: yS, [(1090521965,0),(35114716000,4)]), (35114715168 :: 1828716609 :: 1090519149 :: yS, [(1828716609,0),(34896611373,4)]), (35114715168 :: 1828716653 :: 1090519149 :: yS, [(1828716653,0),(35114715181,4)]), (48452600328 :: 34896612192 :: 1 :: yS, [(4294967296,3),(8589934592,7)]), (48452600328 :: 1090521921 :: 1090519149 :: yS, [(4362076461,8),(9344909832,12)]), (48452600328 :: 5049942276 :: 1090519149 :: yS, [(4362079044,12),(8724155208,8)]), (35114715168 :: 5049942276 :: 1090519149 :: yS, [(5049942276,0),(8724152877,4)]), (1090521921 :: 9344909832 :: 2925 :: yS, [(5452595525,9),(43620764200,13)]), (48452600328 :: 1090521965 :: 1090519149 :: yS, [(5452595565,8),(43704650280,12)]), (48452600328 :: 1090519149 :: 754974765 :: yS, [(9814671945,8),(39258687780,12)]), (48452600328 :: 1828716653 :: 1090519149 :: yS, [(9814671981,8),(39409682724,12)]), (48385491204 :: 35114715168 :: 2925 :: yS, [(13086229260,11)]), (35114715168 :: 47982840576 :: 1090519149 :: yS, [(13958644557,4),(47982840576,0)]), (48452600328 :: 1090519149 :: 754977645 :: yS, [(14176748365,8),(47982840620,12)]), (34896612192 :: 4362076461 :: 2925 :: yS, [(35987130465,10)]), (35114715168 :: 35987130477 :: 1090519149 :: yS, [(35987130477,0),(36188457057,4)]), (9344909832 :: 1090521921 :: 754977645 :: yS, [(40349206885,9),(44711283305,13)]), (9344909832 :: 4362076461 :: 2925 :: yS, [(48318382125,1),(49073356800,5)]), (48385491204 :: 1090521921 :: 754974765 :: yS, [(48318384960,2)]), (48385491204 :: 1090521921 :: 754977645 :: yS, [(48318385005,2),(49073359680,6)]), (48452600328 :: 34896611373 :: 1090519149 :: yS, [(48335159361,8),(48855255072,12)]), (48452600328 :: 35987130477 :: 1090519149 :: yS, [(48335159405,8),(49073358880,12)]), (48452600328 :: 34896612192 :: 1090519149 :: yS, [(48385491204,3),(48452600328,7)]), (9344909832 :: 4362076461 :: 754977645 :: yS, [(49073356845,1)])] = true := by decide +kernel
theorem y47 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (35114715168 :: 1090519149 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y47_b
  | m + 1, hm, hQ => cv (ad 35114715168 (ad 1090519149 hQ)) (c2 (y48 m (by omega) hQ) (c2 (y49 m (by omega) hQ) (c2 (ad 35114715168 (ad 1090519149 (y1 (m + 2) (by omega) hQ))) (c2 (ad 9344909832 (ad 4362076461 (y1 (m + 2) (by omega) hQ))) (c2 (ad 35114715168 (ad 1090519149 (y0 (m + 2) (by omega) hQ))) (c2 (ad 9344909832 (ad 4362076461 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48385491204 (ad 1090521921 (y1 (m + 2) (by omega) hQ))) (c2 (ad 1090521921 (ad 48385491204 (y0 (m + 2) (by omega) hQ))) (c2 (ad 1090519149 (y22 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y9 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (ad 1090519149 (y2 (m + 2) (by omega) hQ))) (c2 (ad 34896612192 (ad 48452600328 (y0 (m + 2) (by omega) hQ))) (c2 (ad 35114715168 (y38 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y37 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y40 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y35 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (ad 34896612192 (y1 (m + 2) (by omega) hQ))) (c2 (ad 48452600328 (y38 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y39 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y39 (m + 1) (by omega) hQ)) (c2 (ad 1090521921 (y23 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y37 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y9 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y35 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (y22 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y42 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (ad 1090519149 (y2 (m + 2) (by omega) hQ))) (c2 (ad 34896612192 (y20 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y36 (m + 1) (by omega) hQ)) (c2 (ad 9344909832 (ad 1090521921 (y2 (m + 2) (by omega) hQ))) (c2 (ad 9344909832 (y20 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (y11 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (ad 1090521921 (y2 (m + 2) (by omega) hQ))) (c2 (ad 48452600328 (y41 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y36 (m + 1) (by omega) hQ)) (c2 (ad 48452600328 (y44 (m + 1) (by omega) hQ)) (c2 (ad 9344909832 (ad 4362076461 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))) y47_c
theorem y34_b : SubRefuteFrom 49073359725 (1090519149 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y34_c : cvC yA 49073359725 (1090519149 :: yS) [(1828716653 :: 1090519149 :: yS, [(1828716653,0),(9814671981,8)]), (35987130477 :: 1090519149 :: yS, [(35987130477,0),(48335159405,8)]), (1090521965 :: 1090519149 :: yS, [(1090521965,0),(5452595565,8)]), (1090521921 :: 1090519149 :: yS, [(1090521921,0),(4362076461,8)]), (5049942276 :: 1090519149 :: yS, [(5049942276,0),(8724155208,8)]), (1828716609 :: 1090519149 :: yS, [(1828716609,0),(8724152877,8)]), (34896611373 :: 1090519149 :: yS, [(34896611373,0),(48335159361,8)]), (47982840576 :: 1090519149 :: yS, [(47982840576,0)]), (48855255072 :: 1090519149 :: yS, [(48855255072,0)]), (34896612192 :: 1090519149 :: yS, [(34896612192,0),(48385491204,3)]), (4362079044 :: 1090519149 :: yS, [(4362079044,0)]), (9344909832 :: 1090519149 :: yS, [(9344909832,0)]), (35114715168 :: 1090519149 :: yS, [(35114715168,0),(48452600328,8)]), (1090519149 :: 1 :: yS, [(1,0)]), (4362076461 :: 1 :: yS, [(4,1),(64,10)]), (1090519149 :: 8 :: yS, [(8,0),(16777216,8)]), (4362076461 :: 8 :: yS, [(32,1),(1073741824,10)]), (48385491204 :: 8 :: yS, [(256,6)]), (1090521921 :: 8 :: yS, [(512,2),(67108864,9)]), (48385491204 :: 1 :: yS, [(2048,6),(4294967296,11)]), (1090519149 :: 2925 :: yS, [(2925,0),(5452595525,8)]), (9344909832 :: 1 :: yS, [(134217728,5)]), (35114715168 :: 1 :: yS, [(536870912,4),(8589934592,15)]), (1090519149 :: 754974765 :: yS, [(754974765,0),(9814671945,8)]), (35114715168 :: 2925 :: yS, [(754977600,4),(13086229260,15)]), (1090519149 :: 754977645 :: yS, [(754977645,0),(14176748365,8)]), (34896612192 :: 8 :: yS, [(34359738368,3)]), (4362076461 :: 2925 :: yS, [(35987130465,10),(48318382125,1)]), (1090521921 :: 754974765 :: yS, [(39258687780,9),(48318384960,2)]), (1090521921 :: 754977645 :: yS, [(40349206885,9),(48318385005,2)]), (9344909832 :: 2925 :: yS, [(43620764200,13),(49073356800,5)]), (4362076461 :: 754977645 :: yS, [(44711283305,10),(49073356845,1)]), (48385491204 :: 754977645 :: yS, [(47982840620,11),(49073359680,6)])] = true := by decide +kernel
theorem y34 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (1090519149 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y34_b
  | m + 1, hm, hQ => cv (ad 1090519149 hQ) (c2 (y35 m (by omega) hQ) (c2 (y36 m (by omega) hQ) (c2 (y37 m (by omega) hQ) (c2 (y38 m (by omega) hQ) (c2 (y39 m (by omega) hQ) (c2 (y40 m (by omega) hQ) (c2 (y41 m (by omega) hQ) (c2 (y42 m (by omega) hQ) (c2 (y43 m (by omega) hQ) (c2 (y44 m (by omega) hQ) (c2 (y45 m (by omega) hQ) (c2 (y46 m (by omega) hQ) (c2 (y47 m (by omega) hQ) (c2 (ad 1090519149 (y1 (m + 1) (by omega) hQ)) (c2 (ad 4362076461 (y1 (m + 1) (by omega) hQ)) (c2 (ad 1090519149 (y0 (m + 1) (by omega) hQ)) (c2 (ad 4362076461 (y0 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (y0 (m + 1) (by omega) hQ)) (c2 (ad 1090521921 (y0 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (y1 (m + 1) (by omega) hQ)) (c2 (y26 m (by omega) hQ) (c2 (ad 9344909832 (y1 (m + 1) (by omega) hQ)) (c2 (ad 35114715168 (y1 (m + 1) (by omega) hQ)) (c2 (y9 m (by omega) hQ) (c2 (y22 m (by omega) hQ) (c2 (ad 1090519149 (y2 (m + 1) (by omega) hQ)) (c2 (ad 34896612192 (y0 (m + 1) (by omega) hQ)) (c2 (y20 m (by omega) hQ) (c2 (y11 m (by omega) hQ) (c2 (ad 1090521921 (y2 (m + 1) (by omega) hQ)) (c2 (y23 m (by omega) hQ) (c2 (ad 4362076461 (y2 (m + 1) (by omega) hQ)) (c2 (ad 48385491204 (y2 (m + 1) (by omega) hQ)) c0))))))))))))))))))))))))))))))))) y34_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y51_s : yR [1828716653,1828716609] 8 [1828716653,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,7)]
theorem y51 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828716653 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828716653 (ad 1828716609 (sdn yx5 hm))) (om 34905131040 (ad 1828716653 (ad 1828716609 (sdn yx11 hm))) (om 8726282760 (ad 1828716653 (ad 1828716609 (sdn yx9 hm))) (om 4363141380 (ad 1828716653 (ad 1828716609 (sdn yx8 hm))) (om 4032 (ad 1828716653 (ad 1828716609 (sdn yx1 hm))) (om 1828716653 (ad 1828716609 hQ) (rfm y51_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y52_s : yR [1828719425,1828716609] 8 [1828719425,63,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,7),(49073359680,6)]
theorem y52 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (1828719425 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 1828719425 (ad 1828716609 (sdn yx5 hm))) (om 34905131040 (ad 1828719425 (ad 1828716609 (sdn yx11 hm))) (om 8726282760 (ad 1828719425 (ad 1828716609 (sdn yx9 hm))) (om 4363141380 (ad 1828719425 (ad 1828716609 (sdn yx8 hm))) (om 63 (ad 1828719425 (ad 1828716609 (sdn yx0 hm))) (om 1828719425 (ad 1828716609 hQ) (rfm y52_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y53_s : yR [6123684165,1828716609] 8 [6123684165,63,4032,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,7),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,6)]
theorem y53 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (6123684165 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 6123684165 (ad 1828716609 (sdn yx5 hm))) (om 34905131040 (ad 6123684165 (ad 1828716609 (sdn yx11 hm))) (om 8726282760 (ad 6123684165 (ad 1828716609 (sdn yx9 hm))) (om 4032 (ad 6123684165 (ad 1828716609 (sdn yx1 hm))) (om 63 (ad 6123684165 (ad 1828716609 (sdn yx0 hm))) (om 6123684165 (ad 1828716609 hQ) (rfm y53_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y54_s : yR [47244643116,1828716609] 8 [47244643116,63,4032,4363141380,8726282760,34905131040,67645734912] := gs (yL) [(754977645,6),(14176748365,6),(40349206885,6),(44711283305,6),(47982840620,7),(48318385005,7),(49073356845,6),(49073359680,6)]
theorem y54 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (47244643116 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 47244643116 (ad 1828716609 (sdn yx5 hm))) (om 34905131040 (ad 47244643116 (ad 1828716609 (sdn yx11 hm))) (om 8726282760 (ad 47244643116 (ad 1828716609 (sdn yx9 hm))) (om 4363141380 (ad 47244643116 (ad 1828716609 (sdn yx8 hm))) (om 4032 (ad 47244643116 (ad 1828716609 (sdn yx1 hm))) (om 63 (ad 47244643116 (ad 1828716609 (sdn yx0 hm))) (om 47244643116 (ad 1828716609 hQ) (rfm y54_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y56_s : yR [4362079044,5049942276,1828716609] 7 [1828716609,5049942276,4362079044,63,8726282760,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,5),(44711283305,7),(47982840620,6),(48318385005,7),(49073356845,6),(49073359680,5)]
theorem y56 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (4362079044 :: 5049942276 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 4362079044 (ad 5049942276 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 4362079044 (ad 5049942276 (ad 1828716609 (sdn yx11 hm)))) (om 8726282760 (ad 4362079044 (ad 5049942276 (ad 1828716609 (sdn yx9 hm)))) (om 63 (ad 4362079044 (ad 5049942276 (ad 1828716609 (sdn yx0 hm)))) (om 4362079044 (ad 5049942276 (ad 1828716609 hQ)) (om 5049942276 (ad 4362079044 (ad 1828716609 hQ)) (om 1828716609 (ad 4362079044 (ad 5049942276 hQ)) (rfm y56_s (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y57_s : yR [8724152877,5049942276,1828716609] 7 [1828716609,5049942276,8724152877,4032,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,5),(49073359680,6)]
theorem y57 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (8724152877 :: 5049942276 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8724152877 (ad 5049942276 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 8724152877 (ad 5049942276 (ad 1828716609 (sdn yx11 hm)))) (om 4032 (ad 8724152877 (ad 5049942276 (ad 1828716609 (sdn yx1 hm)))) (om 8724152877 (ad 5049942276 (ad 1828716609 hQ)) (om 5049942276 (ad 8724152877 (ad 1828716609 hQ)) (om 1828716609 (ad 8724152877 (ad 5049942276 hQ)) (rfm y57_s (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y58_s : yR [8724155208,5049942276,1828716609] 7 [1828716609,5049942276,8724155208,63,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,7),(49073356845,6),(49073359680,5)]
theorem y58 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (8724155208 :: 5049942276 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8724155208 (ad 5049942276 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 8724155208 (ad 5049942276 (ad 1828716609 (sdn yx11 hm)))) (om 63 (ad 8724155208 (ad 5049942276 (ad 1828716609 (sdn yx0 hm)))) (om 8724155208 (ad 5049942276 (ad 1828716609 hQ)) (om 5049942276 (ad 8724155208 (ad 1828716609 hQ)) (om 1828716609 (ad 8724155208 (ad 5049942276 hQ)) (rfm y58_s (by omega))))))))
theorem y55_b : SubRefuteFrom 49073359725 (5049942276 :: 1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y55_c : cvC yA 49073359725 (5049942276 :: 1828716609 :: yS) [(4362079044 :: 5049942276 :: 1828716609 :: yS, [(4362079044,0),(48335159361,1)]), (8724152877 :: 5049942276 :: 1828716609 :: yS, [(8724152877,0),(34896611373,1)]), (8724155208 :: 5049942276 :: 1828716609 :: yS, [(8724155208,0),(48855255072,1)]), (5049942276 :: 1828716609 :: 1 :: yS, [(1,0),(4,1)]), (5049942276 :: 1828716609 :: 8 :: yS, [(8,0),(32,1)]), (48855255072 :: 48335159361 :: 1 :: yS, [(64,2),(4294967296,3)]), (8724155208 :: 4362079044 :: 8 :: yS, [(256,6),(1073741824,7)]), (48855255072 :: 48335159361 :: 8 :: yS, [(512,2),(34359738368,3)]), (8724155208 :: 4362079044 :: 1 :: yS, [(2048,6),(8589934592,7)]), (1828716609 :: 5049942276 :: 2925 :: yS, [(2925,0),(48318382125,1)]), (34896611373 :: 8724152877 :: 8 :: yS, [(16777216,5),(67108864,4)]), (34896611373 :: 8724152877 :: 1 :: yS, [(134217728,5),(536870912,4)]), (5049942276 :: 1828716609 :: 754974765 :: yS, [(754974765,0)]), (34896611373 :: 8724152877 :: 2925 :: yS, [(754977600,4),(49073356800,5)]), (5049942276 :: 1828716609 :: 754977645 :: yS, [(754977645,0),(49073356845,1)]), (1828716609 :: 5049942276 :: 1090519149 :: yS, [(1090519149,0),(4362076461,1)]), (48855255072 :: 34896611373 :: 1090519149 :: yS, [(1090521921,10),(48385491204,11)]), (5049942276 :: 1828716653 :: 1828716609 :: yS, [(1828716653,0),(5049942317,1)]), (5049942276 :: 1828719425 :: 1828716609 :: yS, [(1828719425,0),(49073357060,1)]), (48335159361 :: 6123684165 :: 1828716609 :: yS, [(5049944900,12),(49073356865,13)]), (8724155208 :: 8724152877 :: 2925 :: yS, [(5452595525,8)]), (5049942276 :: 6123684165 :: 1828716609 :: yS, [(6123684165,0)]), (48335159361 :: 1828716609 :: 1090519149 :: yS, [(9344909832,13),(35114715168,12)]), (48335159361 :: 1828716609 :: 754974765 :: yS, [(9814671945,13),(39258687780,12)]), (48335159361 :: 1828716653 :: 1828716609 :: yS, [(10418651721,13),(39409682724,12)]), (5049942276 :: 4362079044 :: 2925 :: yS, [(13086229260,15),(35987130465,14)]), (48335159361 :: 1828719425 :: 1828716609 :: yS, [(13639877388,12),(36188457057,13)]), (8724155208 :: 8724152877 :: 754977645 :: yS, [(14176748365,8),(40349206885,9)]), (4362079044 :: 5049942276 :: 1090519149 :: yS, [(34896612192,14),(48452600328,15)]), (48335159361 :: 1828716609 :: 2925 :: yS, [(43620764200,12)]), (5049942276 :: 47244643116 :: 1828716609 :: yS, [(44023417449,1),(47244643116,0)]), (48855255072 :: 34896611373 :: 754977645 :: yS, [(44711283305,10),(47982840620,11)]), (8724155208 :: 4362079044 :: 754974765 :: yS, [(48318384960,6)]), (48855255072 :: 48335159361 :: 754977645 :: yS, [(48318385005,2)]), (8724155208 :: 4362079044 :: 754977645 :: yS, [(49073359680,6)])] = true := by decide +kernel
theorem y55 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (5049942276 :: 1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y55_b
  | m + 1, hm, hQ => cv (ad 5049942276 (ad 1828716609 hQ)) (c2 (y56 m (by omega) hQ) (c2 (y57 m (by omega) hQ) (c2 (y58 m (by omega) hQ) (c2 (ad 5049942276 (ad 1828716609 (y1 (m + 2) (by omega) hQ))) (c2 (ad 5049942276 (ad 1828716609 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 48335159361 (y1 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 4362079044 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 48335159361 (y0 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 4362079044 (y1 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (y32 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (ad 8724152877 (y0 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 8724152877 (y1 (m + 2) (by omega) hQ))) (c2 (ad 5049942276 (y13 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y30 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (ad 1828716609 (y2 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (y39 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y41 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y51 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y52 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y53 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y30 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y53 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y40 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y13 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y51 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y31 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y52 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (ad 8724152877 (y2 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (y39 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y33 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y54 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (ad 34896611373 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (y14 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (ad 48335159361 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 4362079044 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))) y55_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y60_s : yR [67108928,4362079044,1828716609] 7 [67108928,63,8726282760,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,5),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,6),(49073359680,5)]
theorem y60 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (67108928 :: 4362079044 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 67108928 (ad 4362079044 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 67108928 (ad 4362079044 (ad 1828716609 (sdn yx11 hm)))) (om 8726282760 (ad 67108928 (ad 4362079044 (ad 1828716609 (sdn yx9 hm)))) (om 63 (ad 67108928 (ad 4362079044 (ad 1828716609 (sdn yx0 hm)))) (om 67108928 (ad 4362079044 (ad 1828716609 hQ)) (rfm y60_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y61_s : yR [6123686725,4362079044,1828716609] 7 [6123686725,63,8726282760,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,5),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,6),(49073359680,5)]
theorem y61 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (6123686725 :: 4362079044 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 6123686725 (ad 4362079044 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 6123686725 (ad 4362079044 (ad 1828716609 (sdn yx11 hm)))) (om 8726282760 (ad 6123686725 (ad 4362079044 (ad 1828716609 (sdn yx9 hm)))) (om 63 (ad 6123686725 (ad 4362079044 (ad 1828716609 (sdn yx0 hm)))) (om 6123686725 (ad 4362079044 (ad 1828716609 hQ)) (rfm y61_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y62_s : yR [8724152877,4362079044,1828716609] 7 [1828716609,4362079044,8724152877,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,6),(47982840620,6),(48318385005,6),(49073356845,6),(49073359680,6)]
theorem y62 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (8724152877 :: 4362079044 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 8724152877 (ad 4362079044 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 8724152877 (ad 4362079044 (ad 1828716609 (sdn yx11 hm)))) (om 8724152877 (ad 4362079044 (ad 1828716609 hQ)) (om 4362079044 (ad 8724152877 (ad 1828716609 hQ)) (om 1828716609 (ad 8724152877 (ad 4362079044 hQ)) (rfm y62_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y64_s : yR [36188457069,34896611373,4362079044,1828716609] 6 [4362079044,36188457069,8726282760,67645734912] := gs (yL) [(754977645,4),(14176748365,5),(40349206885,4),(44711283305,5),(47982840620,5),(48318385005,5),(49073356845,5),(49073359680,5)]
theorem y64 (m : ℕ) (hm : m + 4 ≤ 10) (hQ : yQ (m + 3)) : SubRefuteFrom 49073359725 (36188457069 :: 34896611373 :: 4362079044 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 36188457069 (ad 34896611373 (ad 4362079044 (ad 1828716609 (sdn yx5 hm))))) (om 8726282760 (ad 36188457069 (ad 34896611373 (ad 4362079044 (ad 1828716609 (sdn yx9 hm))))) (om 36188457069 (ad 34896611373 (ad 4362079044 (ad 1828716609 hQ))) (om 4362079044 (ad 36188457069 (ad 34896611373 (ad 1828716609 hQ))) (rfm y64_s (by omega))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y65_s : yR [2052,34896611373,4362079044,1828716609] 6 [1828716609,2052,8726282760,67645734912] := gs (yL) [(754977645,4),(14176748365,5),(40349206885,4),(44711283305,5),(47982840620,5),(48318385005,5),(49073356845,5),(49073359680,5)]
theorem y65 (m : ℕ) (hm : m + 4 ≤ 10) (hQ : yQ (m + 3)) : SubRefuteFrom 49073359725 (2052 :: 34896611373 :: 4362079044 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 2052 (ad 34896611373 (ad 4362079044 (ad 1828716609 (sdn yx5 hm))))) (om 8726282760 (ad 2052 (ad 34896611373 (ad 4362079044 (ad 1828716609 (sdn yx9 hm))))) (om 2052 (ad 34896611373 (ad 4362079044 (ad 1828716609 hQ))) (om 1828716609 (ad 2052 (ad 34896611373 (ad 4362079044 hQ))) (rfm y65_s (by omega))))))
theorem y63_b : SubRefuteFrom 49073359725 (34896611373 :: 4362079044 :: 1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y63_c : cvC yA 49073359725 (34896611373 :: 4362079044 :: 1828716609 :: yS) [(36188457069 :: 34896611373 :: 4362079044 :: 1828716609 :: yS, [(36188457069,0),(39258688365,14)]), (2052 :: 34896611373 :: 4362079044 :: 1828716609 :: yS, [(2052,0),(536870913,14)]), (34896611373 :: 4362079044 :: 1828716609 :: 1 :: yS, [(1,0),(2048,14)]), (8724152877 :: 48335159361 :: 5049942276 :: 1 :: yS, [(4,1),(536870912,12)]), (34896611373 :: 4362079044 :: 1828716609 :: 8 :: yS, [(8,0),(34359738368,14)]), (8724152877 :: 48335159361 :: 5049942276 :: 8 :: yS, [(32,1)]), (4362079044 :: 34896611373 :: 48335159361 :: 1 :: yS, [(64,2)]), (48335159361 :: 8724152877 :: 4362079044 :: 8 :: yS, [(256,6),(16777216,8)]), (4362079044 :: 34896611373 :: 48335159361 :: 8 :: yS, [(512,2),(1073741824,10)]), (34896611373 :: 1828716609 :: 4362079044 :: 2925 :: yS, [(2925,0),(35987130465,14)]), (1828716609 :: 8724155208 :: 34896611373 :: 8 :: yS, [(67108864,4)]), (34896611373 :: 67108928 :: 4362079044 :: 1828716609 :: yS, [(67108928,0)]), (5049942276 :: 48855255072 :: 8724152877 :: 1 :: yS, [(134217728,5),(4294967296,11)]), (34896611373 :: 4362079044 :: 1828716609 :: 754974765 :: yS, [(754974765,0),(39258687780,14)]), (48335159361 :: 4362079044 :: 8724152877 :: 2925 :: yS, [(754977600,6),(5452595525,8)]), (34896611373 :: 4362079044 :: 1828716609 :: 754977645 :: yS, [(754977645,0),(40349206885,14)]), (34896611373 :: 4362079044 :: 1828716609 :: 1090519149 :: yS, [(1090519149,0),(34896612192,14)]), (4362079044 :: 48335159361 :: 34896611373 :: 1090519149 :: yS, [(1090521921,2)]), (34896611373 :: 4362079044 :: 1828716653 :: 1828716609 :: yS, [(1828716653,0),(39258688356,14)]), (34896611373 :: 4362079044 :: 1828719425 :: 1828716609 :: yS, [(1828719425,0),(5452598085,14)]), (8724152877 :: 48335159361 :: 5049942276 :: 1090519149 :: yS, [(4362076461,1),(35114715168,12)]), (8724155208 :: 48855255072 :: 1828719425 :: 1828716609 :: yS, [(4362079085,3),(36188457057,13)]), (34896611373 :: 4362079044 :: 5049942276 :: 1828716609 :: yS, [(5049942276,0)]), (34896611373 :: 4362079044 :: 6123684165 :: 1828716609 :: yS, [(5049944900,14),(6123684165,0)]), (34896611373 :: 6123686725 :: 4362079044 :: 1828716609 :: yS, [(6123686725,0)]), (48855255072 :: 5049942276 :: 8724155208 :: 1 :: yS, [(8589934592,7)]), (48855255072 :: 8724152877 :: 5049942276 :: 1828716609 :: yS, [(8724152877,5),(48855255072,11)]), (48855255072 :: 8724155208 :: 5049942276 :: 1828716609 :: yS, [(8724155208,3),(48335159361,13)]), (48855255072 :: 8724152877 :: 5049942276 :: 1090519149 :: yS, [(9344909832,5),(48385491204,11)]), (8724155208 :: 48855255072 :: 1828716609 :: 754974765 :: yS, [(9814671945,13),(48318384960,3)]), (8724155208 :: 48855255072 :: 1828716653 :: 1828716609 :: yS, [(10418651721,13),(48385493828,3)]), (5049942276 :: 48855255072 :: 8724152877 :: 2925 :: yS, [(13086229260,11),(49073356800,5)]), (8724155208 :: 48855255072 :: 6123684165 :: 1828716609 :: yS, [(13086231372,3),(49073356865,13)]), (8724155208 :: 34896611373 :: 47244643116 :: 1828716609 :: yS, [(14176748352,4)]), (48335159361 :: 4362079044 :: 8724152877 :: 754977645 :: yS, [(14176748365,8),(49073359680,6)]), (8724155208 :: 34896611373 :: 1828719425 :: 1828716609 :: yS, [(34896612205,4),(35987130477,9)]), (8724155208 :: 34896611373 :: 1828716653 :: 1828716609 :: yS, [(35114715181,4),(39258687789,9)]), (5049942276 :: 48335159361 :: 8724152877 :: 2925 :: yS, [(43620764200,12),(48318382125,1)]), (8724155208 :: 34896611373 :: 6123684165 :: 1828716609 :: yS, [(43620764205,4),(48855255085,9)]), (8724155208 :: 48855255072 :: 47244643116 :: 1828716609 :: yS, [(44711280681,3),(47244643116,13)]), (4362079044 :: 48335159361 :: 34896611373 :: 754977645 :: yS, [(44711283305,10),(48318385005,2)]), (5049942276 :: 8724152877 :: 48855255072 :: 754977645 :: yS, [(47982840620,11),(49073356845,5)]), (48855255072 :: 8724155208 :: 5049942276 :: 1090519149 :: yS, [(48452600328,7)])] = true := by decide +kernel
theorem y63 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (34896611373 :: 4362079044 :: 1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y63_b
  | m + 1, hm, hQ => cv (ad 34896611373 (ad 4362079044 (ad 1828716609 hQ))) (c2 (y64 m (by omega) hQ) (c2 (y65 m (by omega) hQ) (c2 (ad 34896611373 (ad 4362079044 (ad 1828716609 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 8724152877 (ad 48335159361 (ad 5049942276 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 34896611373 (ad 4362079044 (ad 1828716609 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 8724152877 (ad 48335159361 (ad 5049942276 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 4362079044 (ad 34896611373 (ad 48335159361 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 48335159361 (ad 8724152877 (ad 4362079044 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 4362079044 (ad 34896611373 (ad 48335159361 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 34896611373 (ad 1828716609 (y31 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (ad 8724155208 (ad 34896611373 (y0 (m + 3) (by omega) hQ)))) (c2 (ad 34896611373 (y60 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (ad 48855255072 (ad 8724152877 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 34896611373 (ad 4362079044 (y13 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (ad 4362079044 (y30 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 4362079044 (ad 1828716609 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 34896611373 (ad 4362079044 (y40 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (ad 48335159361 (y41 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 4362079044 (y51 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 4362079044 (y52 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 48335159361 (y39 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 48855255072 (y52 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (y56 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (ad 4362079044 (y53 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (y61 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (ad 5049942276 (ad 8724155208 (y1 (m + 3) (by omega) hQ)))) (c2 (ad 48855255072 (y57 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y58 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (ad 8724152877 (y39 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 48855255072 (y13 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 48855255072 (y51 (m + 2) (by omega) hQ))) (c2 (ad 5049942276 (ad 48855255072 (y30 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 48855255072 (y53 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 34896611373 (y54 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (ad 4362079044 (ad 8724152877 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 8724155208 (ad 34896611373 (y52 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 34896611373 (y51 (m + 2) (by omega) hQ))) (c2 (ad 5049942276 (ad 48335159361 (y30 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 34896611373 (y53 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 48855255072 (y54 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (ad 48335159361 (ad 34896611373 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 5049942276 (ad 8724152877 (ad 48855255072 (y2 (m + 3) (by omega) hQ)))) (c2 (ad 48855255072 (ad 8724155208 (y39 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))))))))) y63_c
theorem y59_b : SubRefuteFrom 49073359725 (4362079044 :: 1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y59_c : cvC yA 49073359725 (4362079044 :: 1828716609 :: yS) [(67108928 :: 4362079044 :: 1828716609 :: yS, [(67108928,0)]), (6123686725 :: 4362079044 :: 1828716609 :: yS, [(6123686725,0)]), (8724152877 :: 4362079044 :: 1828716609 :: yS, [(8724152877,0),(48855255072,6)]), (34896611373 :: 4362079044 :: 1828716609 :: yS, [(34896611373,0)]), (4362079044 :: 1828716609 :: 1 :: yS, [(1,0),(2048,14)]), (48335159361 :: 5049942276 :: 1 :: yS, [(4,1),(536870912,12)]), (4362079044 :: 1828716609 :: 8 :: yS, [(8,0),(34359738368,14)]), (48335159361 :: 5049942276 :: 8 :: yS, [(32,1)]), (34896611373 :: 48335159361 :: 1 :: yS, [(64,2)]), (8724152877 :: 4362079044 :: 8 :: yS, [(256,6),(16777216,8)]), (34896611373 :: 48335159361 :: 8 :: yS, [(512,2),(1073741824,10)]), (1828716609 :: 4362079044 :: 2925 :: yS, [(2925,0),(35987130465,14)]), (8724155208 :: 34896611373 :: 8 :: yS, [(67108864,4)]), (48855255072 :: 8724152877 :: 1 :: yS, [(134217728,5),(4294967296,11)]), (4362079044 :: 1828716609 :: 754974765 :: yS, [(754974765,0),(39258687780,14)]), (4362079044 :: 8724152877 :: 2925 :: yS, [(754977600,6),(5452595525,8)]), (4362079044 :: 1828716609 :: 754977645 :: yS, [(754977645,0),(40349206885,14)]), (4362079044 :: 1828716609 :: 1090519149 :: yS, [(1090519149,0),(34896612192,14)]), (48335159361 :: 34896611373 :: 1090519149 :: yS, [(1090521921,2)]), (4362079044 :: 1828716653 :: 1828716609 :: yS, [(1828716653,0),(39258688356,14)]), (4362079044 :: 1828719425 :: 1828716609 :: yS, [(1828719425,0),(5452598085,14)]), (48335159361 :: 5049942276 :: 1090519149 :: yS, [(4362076461,1),(35114715168,12)]), (48855255072 :: 1828719425 :: 1828716609 :: yS, [(4362079085,3),(36188457057,13)]), (4362079044 :: 5049942276 :: 1828716609 :: yS, [(5049942276,0)]), (4362079044 :: 6123684165 :: 1828716609 :: yS, [(5049944900,14),(6123684165,0)]), (5049942276 :: 8724155208 :: 1 :: yS, [(8589934592,7)]), (8724155208 :: 5049942276 :: 1828716609 :: yS, [(8724155208,7),(48335159361,15)]), (48855255072 :: 1828716609 :: 1090519149 :: yS, [(9344909832,13),(48385491204,3)]), (48855255072 :: 1828716609 :: 754974765 :: yS, [(9814671945,13),(48318384960,3)]), (48855255072 :: 1828716653 :: 1828716609 :: yS, [(10418651721,13),(48385493828,3)]), (48855255072 :: 8724152877 :: 2925 :: yS, [(13086229260,11),(49073356800,5)]), (48855255072 :: 6123684165 :: 1828716609 :: yS, [(13086231372,3),(49073356865,13)]), (4362079044 :: 8724152877 :: 754977645 :: yS, [(14176748365,8),(49073359680,6)]), (48335159361 :: 5049942276 :: 2925 :: yS, [(43620764200,12),(48318382125,1)]), (48855255072 :: 47244643116 :: 1828716609 :: yS, [(44711280681,3),(47244643116,13)]), (48335159361 :: 34896611373 :: 754977645 :: yS, [(44711283305,10),(48318385005,2)]), (8724152877 :: 48855255072 :: 754977645 :: yS, [(47982840620,11),(49073356845,5)]), (8724155208 :: 5049942276 :: 1090519149 :: yS, [(48452600328,7)])] = true := by decide +kernel
theorem y59 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (4362079044 :: 1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y59_b
  | m + 1, hm, hQ => cv (ad 4362079044 (ad 1828716609 hQ)) (c2 (y60 m (by omega) hQ) (c2 (y61 m (by omega) hQ) (c2 (y62 m (by omega) hQ) (c2 (y63 m (by omega) hQ) (c2 (ad 4362079044 (ad 1828716609 (y1 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (ad 5049942276 (y1 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (ad 1828716609 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (ad 5049942276 (y0 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 48335159361 (y1 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 4362079044 (y0 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 48335159361 (y0 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (y31 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (ad 34896611373 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 8724152877 (y1 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (y13 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y30 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (ad 1828716609 (y2 (m + 2) (by omega) hQ))) (c2 (ad 4362079044 (y40 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y41 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y51 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y52 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y39 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y52 (m + 1) (by omega) hQ)) (c2 (y56 m (by omega) hQ) (c2 (ad 4362079044 (y53 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (ad 8724155208 (y1 (m + 2) (by omega) hQ))) (c2 (y58 m (by omega) hQ) (c2 (ad 48855255072 (y40 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y13 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y51 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y30 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y53 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (ad 8724152877 (y2 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (y32 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y54 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (ad 34896611373 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 48855255072 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (y39 (m + 1) (by omega) hQ)) c0)))))))))))))))))))))))))))))))))))))) y59_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y67_s : yR [10418651757,8724152877,1828716609] 7 [10418651757,4032,4363141380,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,5),(49073359680,6)]
theorem y67 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (10418651757 :: 8724152877 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 10418651757 (ad 8724152877 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 10418651757 (ad 8724152877 (ad 1828716609 (sdn yx11 hm)))) (om 4363141380 (ad 10418651757 (ad 8724152877 (ad 1828716609 (sdn yx8 hm)))) (om 4032 (ad 10418651757 (ad 8724152877 (ad 1828716609 (sdn yx1 hm)))) (om 10418651757 (ad 8724152877 (ad 1828716609 hQ)) (rfm y67_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y68_s : yR [134217729,8724152877,1828716609] 7 [134217729,4032,4363141380,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,5),(49073359680,6)]
theorem y68 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (134217729 :: 8724152877 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 134217729 (ad 8724152877 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 134217729 (ad 8724152877 (ad 1828716609 (sdn yx11 hm)))) (om 4363141380 (ad 134217729 (ad 8724152877 (ad 1828716609 (sdn yx8 hm)))) (om 4032 (ad 134217729 (ad 8724152877 (ad 1828716609 (sdn yx1 hm)))) (om 134217729 (ad 8724152877 (ad 1828716609 hQ)) (rfm y68_s (by omega)))))))
theorem y66_b : SubRefuteFrom 49073359725 (8724152877 :: 1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y66_c : cvC yA 49073359725 (8724152877 :: 1828716609 :: yS) [(10418651757 :: 8724152877 :: 1828716609 :: yS, [(10418651757,0)]), (134217729 :: 8724152877 :: 1828716609 :: yS, [(134217729,0)]), (8724152877 :: 1828716609 :: 1 :: yS, [(1,0),(134217728,5)]), (34896611373 :: 5049942276 :: 1 :: yS, [(4,1),(64,10),(536870912,4),(8589934592,15)]), (8724152877 :: 1828716609 :: 8 :: yS, [(8,0),(16777216,5)]), (34896611373 :: 5049942276 :: 8 :: yS, [(32,1),(512,15),(67108864,4),(1073741824,10)]), (48855255072 :: 4362079044 :: 8 :: yS, [(256,6),(34359738368,3)]), (48855255072 :: 4362079044 :: 1 :: yS, [(2048,6),(4294967296,3)]), (1828716609 :: 8724152877 :: 2925 :: yS, [(2925,0),(5452595525,8),(43620764200,13),(49073356800,5)]), (8724152877 :: 1828716609 :: 754974765 :: yS, [(754974765,0),(9814671945,8)]), (48855255072 :: 4362079044 :: 2925 :: yS, [(754977600,6),(13086229260,11),(35987130465,14),(48318382125,3)]), (8724152877 :: 1828716609 :: 754977645 :: yS, [(754977645,0),(14176748365,8),(44711283305,13),(49073356845,5)]), (8724152877 :: 1828716609 :: 1090519149 :: yS, [(1090519149,0),(9344909832,5)]), (34896611373 :: 5049942276 :: 1090519149 :: yS, [(1090521921,10),(4362076461,1),(35114715168,4),(48452600328,15)]), (8724152877 :: 1828716653 :: 1828716609 :: yS, [(1828716653,0),(9344909869,5),(9814671981,8),(10418651721,13)]), (8724152877 :: 1828719425 :: 1828716609 :: yS, [(1828719425,0),(13086229293,8),(36188457057,13),(48452600365,5)]), (8724152877 :: 4362079044 :: 1828716609 :: yS, [(4362079044,0),(48855255072,5)]), (8724152877 :: 5049942276 :: 1828716609 :: yS, [(5049942276,0),(8724155208,8),(34896611373,5),(48335159361,13)]), (8724152877 :: 6123684165 :: 1828716609 :: yS, [(6123684165,0),(8724155245,8),(43620764205,5),(49073356865,13)]), (4362079044 :: 48855255072 :: 1090519149 :: yS, [(34896612192,6),(48385491204,3)]), (48855255072 :: 4362079044 :: 754974765 :: yS, [(39258687780,11),(48318384960,3)]), (8724152877 :: 47244643116 :: 1828716609 :: yS, [(40349206848,5),(47244643116,0)]), (48335159361 :: 8724155208 :: 754977645 :: yS, [(40349206885,9),(47982840620,12),(48318385005,2),(49073359680,7)])] = true := by decide +kernel
theorem y66 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (8724152877 :: 1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y66_b
  | m + 1, hm, hQ => cv (ad 8724152877 (ad 1828716609 hQ)) (c2 (y67 m (by omega) hQ) (c2 (y68 m (by omega) hQ) (c2 (ad 8724152877 (ad 1828716609 (y1 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 5049942276 (y1 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 1828716609 (y0 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 5049942276 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 4362079044 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 4362079044 (y1 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (y30 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (y13 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y31 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (ad 1828716609 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (y40 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y39 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (y51 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (y52 (m + 1) (by omega) hQ)) (c2 (y62 m (by omega) hQ) (c2 (y57 m (by omega) hQ) (c2 (ad 8724152877 (y53 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y43 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y14 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (y54 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (ad 8724155208 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))) y66_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y70_s : yR [10418654025,8724155208,1828716609] 7 [10418654025,63,4363141380,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,6),(49073359680,5)]
theorem y70 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (10418654025 :: 8724155208 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 10418654025 (ad 8724155208 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 10418654025 (ad 8724155208 (ad 1828716609 (sdn yx11 hm)))) (om 4363141380 (ad 10418654025 (ad 8724155208 (ad 1828716609 (sdn yx8 hm)))) (om 63 (ad 10418654025 (ad 8724155208 (ad 1828716609 (sdn yx0 hm)))) (om 10418654025 (ad 8724155208 (ad 1828716609 hQ)) (rfm y70_s (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y71_s : yR [134217792,8724155208,1828716609] 7 [134217792,63,4363141380,34905131040,67645734912] := gs (yL) [(754977645,5),(14176748365,5),(40349206885,6),(44711283305,5),(47982840620,6),(48318385005,6),(49073356845,6),(49073359680,5)]
theorem y71 (m : ℕ) (hm : m + 3 ≤ 10) (hQ : yQ (m + 2)) : SubRefuteFrom 49073359725 (134217792 :: 8724155208 :: 1828716609 :: yS) m := subRefuteFrom_of_rootFree (om 67645734912 (ad 134217792 (ad 8724155208 (ad 1828716609 (sdn yx5 hm)))) (om 34905131040 (ad 134217792 (ad 8724155208 (ad 1828716609 (sdn yx11 hm)))) (om 4363141380 (ad 134217792 (ad 8724155208 (ad 1828716609 (sdn yx8 hm)))) (om 63 (ad 134217792 (ad 8724155208 (ad 1828716609 (sdn yx0 hm)))) (om 134217792 (ad 8724155208 (ad 1828716609 hQ)) (rfm y71_s (by omega)))))))
theorem y69_b : SubRefuteFrom 49073359725 (8724155208 :: 1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y69_c : cvC yA 49073359725 (8724155208 :: 1828716609 :: yS) [(10418654025 :: 8724155208 :: 1828716609 :: yS, [(10418654025,0)]), (134217792 :: 8724155208 :: 1828716609 :: yS, [(134217792,0)]), (8724155208 :: 1828716609 :: 1 :: yS, [(1,0),(8589934592,7)]), (48855255072 :: 5049942276 :: 1 :: yS, [(4,1),(4294967296,3)]), (8724155208 :: 1828716609 :: 8 :: yS, [(8,0),(1073741824,7)]), (48855255072 :: 5049942276 :: 8 :: yS, [(32,1),(34359738368,3)]), (8724152877 :: 48335159361 :: 1 :: yS, [(64,2),(134217728,5)]), (34896611373 :: 4362079044 :: 8 :: yS, [(256,6),(67108864,4)]), (8724152877 :: 48335159361 :: 8 :: yS, [(512,2),(16777216,5)]), (34896611373 :: 4362079044 :: 1 :: yS, [(2048,6),(536870912,4)]), (48335159361 :: 8724152877 :: 2925 :: yS, [(2925,2),(49073356800,5)]), (8724155208 :: 1828716609 :: 754974765 :: yS, [(754974765,0),(48318384960,7)]), (34896611373 :: 4362079044 :: 2925 :: yS, [(754977600,4)]), (8724155208 :: 1828716609 :: 754977645 :: yS, [(754977645,0),(49073359680,7)]), (8724152877 :: 5049942276 :: 1090519149 :: yS, [(1090519149,8),(48452600328,15)]), (34896611373 :: 1828716609 :: 1090519149 :: yS, [(1090521921,10),(9344909832,13)]), (8724155208 :: 1828716653 :: 1828716609 :: yS, [(1828716653,0),(48452602696,7)]), (8724155208 :: 1828719425 :: 1828716609 :: yS, [(1828719425,0),(9344912200,7)]), (48855255072 :: 5049942276 :: 1090519149 :: yS, [(4362076461,1),(48385491204,3)]), (8724155208 :: 5049942276 :: 1828716609 :: yS, [(4362079044,7),(5049942276,0)]), (5049942276 :: 8724152877 :: 2925 :: yS, [(5452595525,8),(13086229260,15)]), (8724155208 :: 6123684165 :: 1828716609 :: yS, [(6123684165,0),(13086231372,7)]), (8724152877 :: 5049942276 :: 1828716609 :: yS, [(8724152877,8),(48335159361,15)]), (34896611373 :: 6123684165 :: 1828716609 :: yS, [(8724155245,10),(49073356865,13)]), (34896611373 :: 1828716609 :: 754974765 :: yS, [(9814671945,10)]), (34896611373 :: 1828716653 :: 1828716609 :: yS, [(9814674249,10),(10418651721,13)]), (5049942276 :: 8724152877 :: 754977645 :: yS, [(14176748365,8)]), (34896611373 :: 4362079044 :: 1828716609 :: yS, [(34896611373,4),(48855255072,6)]), (4362079044 :: 34896611373 :: 1090519149 :: yS, [(34896612192,6),(35114715168,4)]), (48335159361 :: 4362079044 :: 2925 :: yS, [(35987130465,14),(43620764200,12)]), (34896611373 :: 1828719425 :: 1828716609 :: yS, [(36188457057,13),(43620764520,10)]), (48335159361 :: 4362079044 :: 754974765 :: yS, [(39258687780,12)]), (8724155208 :: 47244643116 :: 1828716609 :: yS, [(40349204517,7),(47244643116,0)]), (48855255072 :: 8724155208 :: 754977645 :: yS, [(40349206885,9),(47982840620,11)]), (1828716609 :: 34896611373 :: 754977645 :: yS, [(44711283305,10)]), (48855255072 :: 5049942276 :: 2925 :: yS, [(48318382125,1)]), (8724152877 :: 48335159361 :: 754977645 :: yS, [(48318385005,2),(49073356845,5)])] = true := by decide +kernel
theorem y69 (m : ℕ) (hm : m + 2 ≤ 10) (hQ : yQ (m + 1)) : SubRefuteFrom 49073359725 (8724155208 :: 1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y69_b
  | m + 1, hm, hQ => cv (ad 8724155208 (ad 1828716609 hQ)) (c2 (y70 m (by omega) hQ) (c2 (y71 m (by omega) hQ) (c2 (ad 8724155208 (ad 1828716609 (y1 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 5049942276 (y1 (m + 2) (by omega) hQ))) (c2 (ad 8724155208 (ad 1828716609 (y0 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (ad 5049942276 (y0 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 48335159361 (y1 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 4362079044 (y0 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (ad 48335159361 (y0 (m + 2) (by omega) hQ))) (c2 (ad 34896611373 (ad 4362079044 (y1 (m + 2) (by omega) hQ))) (c2 (ad 48335159361 (y30 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y13 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y31 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (ad 1828716609 (y2 (m + 2) (by omega) hQ))) (c2 (ad 8724152877 (y39 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y40 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y51 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y52 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y39 (m + 1) (by omega) hQ)) (c2 (y58 m (by omega) hQ) (c2 (ad 5049942276 (y30 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y53 (m + 1) (by omega) hQ)) (c2 (y57 m (by omega) hQ) (c2 (ad 34896611373 (y53 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y13 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y51 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (ad 8724152877 (y2 (m + 2) (by omega) hQ))) (c2 (y63 m (by omega) hQ) (c2 (ad 4362079044 (y41 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y31 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y52 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y14 (m + 1) (by omega) hQ)) (c2 (ad 8724155208 (y54 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (ad 8724155208 (y2 (m + 2) (by omega) hQ))) (c2 (ad 1828716609 (ad 34896611373 (y2 (m + 2) (by omega) hQ))) (c2 (ad 48855255072 (y32 (m + 1) (by omega) hQ)) (c2 (ad 8724152877 (ad 48335159361 (y2 (m + 2) (by omega) hQ))) c0))))))))))))))))))))))))))))))))))))) y69_c
theorem y50_b : SubRefuteFrom 49073359725 (1828716609 :: yS) 0 := g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y50_c : cvC yA 49073359725 (1828716609 :: yS) [(1828716653 :: 1828716609 :: yS, [(1828716653,0),(10418651721,13)]), (1828719425 :: 1828716609 :: yS, [(1828719425,0),(36188457057,13)]), (6123684165 :: 1828716609 :: yS, [(6123684165,0),(49073356865,13)]), (47244643116 :: 1828716609 :: yS, [(47244643116,0)]), (5049942276 :: 1828716609 :: yS, [(5049942276,0),(48335159361,13)]), (4362079044 :: 1828716609 :: yS, [(4362079044,0),(48855255072,6)]), (8724152877 :: 1828716609 :: yS, [(8724152877,0)]), (8724155208 :: 1828716609 :: yS, [(8724155208,0),(34896611373,9)]), (1828716609 :: 1 :: yS, [(1,0),(134217728,13)]), (5049942276 :: 1 :: yS, [(4,1),(8589934592,15)]), (1828716609 :: 8 :: yS, [(8,0)]), (5049942276 :: 8 :: yS, [(32,1),(512,15)]), (48335159361 :: 1 :: yS, [(64,2),(536870912,12)]), (4362079044 :: 8 :: yS, [(256,6),(34359738368,14)]), (4362079044 :: 1 :: yS, [(2048,6)]), (1828716609 :: 2925 :: yS, [(2925,0),(43620764200,13)]), (8724152877 :: 8 :: yS, [(16777216,5)]), (34896611373 :: 8 :: yS, [(67108864,4),(1073741824,10)]), (1828716609 :: 754974765 :: yS, [(754974765,0),(9814671945,13)]), (4362079044 :: 2925 :: yS, [(754977600,6),(35987130465,14)]), (1828716609 :: 754977645 :: yS, [(754977645,0),(44711283305,13)]), (1828716609 :: 1090519149 :: yS, [(1090519149,0),(9344909832,13)]), (34896611373 :: 1090519149 :: yS, [(1090521921,10),(35114715168,4)]), (48855255072 :: 1 :: yS, [(4294967296,3)]), (5049942276 :: 1090519149 :: yS, [(4362076461,1),(48452600328,15)]), (8724152877 :: 2925 :: yS, [(5452595525,8),(49073356800,5)]), (5049942276 :: 2925 :: yS, [(13086229260,15),(48318382125,1)]), (8724152877 :: 754977645 :: yS, [(14176748365,8),(49073356845,5)]), (4362079044 :: 1090519149 :: yS, [(34896612192,6)]), (4362079044 :: 754974765 :: yS, [(39258687780,14),(48318384960,6)]), (8724155208 :: 754977645 :: yS, [(40349206885,9),(49073359680,7)]), (48855255072 :: 754977645 :: yS, [(47982840620,11),(48318385005,3)]), (48855255072 :: 1090519149 :: yS, [(48385491204,3)])] = true := by decide +kernel
theorem y50 (m : ℕ) (hm : m + 1 ≤ 10) (hQ : yQ (m + 0)) : SubRefuteFrom 49073359725 (1828716609 :: yS) m := match m, hm, hQ with
  | 0, _, _ => y50_b
  | m + 1, hm, hQ => cv (ad 1828716609 hQ) (c2 (y51 m (by omega) hQ) (c2 (y52 m (by omega) hQ) (c2 (y53 m (by omega) hQ) (c2 (y54 m (by omega) hQ) (c2 (y55 m (by omega) hQ) (c2 (y59 m (by omega) hQ) (c2 (y66 m (by omega) hQ) (c2 (y69 m (by omega) hQ) (c2 (ad 1828716609 (y1 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y1 (m + 1) (by omega) hQ)) (c2 (ad 1828716609 (y0 (m + 1) (by omega) hQ)) (c2 (ad 5049942276 (y0 (m + 1) (by omega) hQ)) (c2 (ad 48335159361 (y1 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y0 (m + 1) (by omega) hQ)) (c2 (ad 4362079044 (y1 (m + 1) (by omega) hQ)) (c2 (y33 m (by omega) hQ) (c2 (ad 8724152877 (y0 (m + 1) (by omega) hQ)) (c2 (ad 34896611373 (y0 (m + 1) (by omega) hQ)) (c2 (y13 m (by omega) hQ) (c2 (y31 m (by omega) hQ) (c2 (ad 1828716609 (y2 (m + 1) (by omega) hQ)) (c2 (y40 m (by omega) hQ) (c2 (y41 m (by omega) hQ) (c2 (ad 48855255072 (y1 (m + 1) (by omega) hQ)) (c2 (y39 m (by omega) hQ) (c2 (y30 m (by omega) hQ) (c2 (y32 m (by omega) hQ) (c2 (ad 8724152877 (y2 (m + 1) (by omega) hQ)) (c2 (y45 m (by omega) hQ) (c2 (y14 m (by omega) hQ) (c2 (ad 8724155208 (y2 (m + 1) (by omega) hQ)) (c2 (ad 48855255072 (y2 (m + 1) (by omega) hQ)) (c2 (y43 m (by omega) hQ) c0))))))))))))))))))))))))))))))))) y50_c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y_c : cvC yA 49073359725 (yS) [(8 :: yS, [(8,0),(32,1),(256,6),(512,2),(16777216,5),(67108864,4),(1073741824,7),(34359738368,3)]), (1 :: yS, [(1,0),(4,1),(64,2),(2048,6),(134217728,5),(536870912,4),(4294967296,3),(8589934592,7)]), (754977645 :: yS, [(754977645,0),(14176748365,8),(40349206885,9),(44711283305,10),(47982840620,11),(48318385005,2),(49073356845,1),(49073359680,6)]), (754974765 :: yS, [(754974765,0),(9814671945,8),(39258687780,9),(48318384960,2)]), (2925 :: yS, [(2925,0),(754977600,4),(5452595525,8),(13086229260,11),(35987130465,10),(43620764200,12),(48318382125,1),(49073356800,5)]), (1090519149 :: yS, [(1090519149,0),(1090521921,2),(4362076461,1),(9344909832,5),(34896612192,6),(35114715168,4),(48385491204,3),(48452600328,7)]), (1828716609 :: yS, [(1828716609,0),(4362079044,3),(5049942276,1),(8724152877,5),(8724155208,7),(34896611373,4),(48335159361,2),(48855255072,6)])] = true := by decide +kernel
theorem y_q : X 49073359725 2931 10 := indQ yB fun m hm hQ => cv hQ (c2 (y0 m (by omega) hQ) (c2 (y1 m (by omega) hQ) (c2 (y2 m (by omega) hQ) (c2 (y3 m (by omega) hQ) (c2 (y15 m (by omega) hQ) (c2 (y34 m (by omega) hQ) (c2 (y50 m (by omega) hQ) c0))))))) y_c
def f19 : X 49073359725 4095 10 := tP 0 y_q
def f20 : X 426086400 3579 7 := xx ee
def f21 : X 15175737 3579 7 := xx ee
def t38 : X 44023582761 3579 7 := tP 0x100d215541145649655661e6e1723 f20
def t39 : X 14176800781 3579 7 := tP 0x20840ce12015a30e39a42145b4a055a59e5d862169b6e07a0 f21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f22 : X 49073541165 3579 10 := xx (sm t38 (sm f9 (sm t39 ee)))
def f23 : X 49073544045 3577 11 := xx ee
def f24 : X 49073544045 3579 11 := fin (sp 4032 f23 (zz (sm f22 ee)))
def f25 : X 49073544045 3583 11 := fin (sp 258048 f24 (zz (sm t36 ee)))
def f26 : X 59978776055 4089 12 := xx ee
def t40 : X 59978772535 4091 11 := tP 0x1f0430990cd10614d1a021a24e2d931e35a3983de41845f62269c6e271e7607a37e2862 f25
def f27 : X 59978776055 4091 12 := fin (sp 4032 f26 (zz (sm t40 ee)))
def t41 : X 58888031670 4095 10 := tP 0x40440c418a1ca24a61c65c6dc7a27e2862 f19
def t42 : X 59978776055 4031 12 := tP 0x1106309d10b1901e221c35e398660 f27
def f28 : X 59978776055 4095 12 := fin (sp 258048 f27 (sp 1090785345 t42 (zz (sm t41 ee))))
def f29 : X 44034330665 3579 8 := xx ee
def f30 : X 57811619840 3983 9 := xx ee
def t43 : X 56922427392 3999 8 := tP 0x100e21563903de42245251656359e7a28238638a3 f29
def f31 : X 57811619840 3999 9 := fin (sp 1056964608 f30 (zz (sm t43 ee)))
def f32 : X 60144451640 3543 8 := xx ee
def t44 : X 60129771576 3551 7 := tP 0xc610914b19024f2d13d24154577a2 f12
def f33 : X 60144451640 3551 8 := fin (sp 16515072 f32 (zz (sm t44 ee)))
def f34 : X 57811619840 3799 9 := xx ee
def t45 : X 57797726208 3807 8 := tP 0xe211015c3223903e341145d55e5a25d861c6a371e762821 f33
def f35 : X 57811619840 3807 9 := fin (sp 16515072 f34 (zz (sm t45 ee)))
def f36 : X 494260224 3319 8 := xx ee
def t46 : X 426086400 3575 7 := tP 0x3163d541261c f20
def f37 : X 494260224 3575 8 := fin (sp 4363141380 f36 (zz (sm t46 ee)))
def f38 : X 31632773120 3983 9 := xx ee
def t47 : X 494260224 4015 8 := tP 0x30f49b51a55859c f37
def f39 : X 31632773120 4015 9 := fin (sp 67645734912 f38 (zz (sm t47 ee)))
def t48 : X 38654853120 4063 3 := tP 0x38f3e34116e0723 f5
def t49 : X 39258685440 4063 3 := tP 0x3e341d6a36e0723 f5
def t50 : X 57811619840 3039 9 := tP 0x31e3983de41245e4a051a55859a5d862269c6e07607a3863 f39
def f40 : X 57811619840 4063 9 := fin (sp 17452565520 t50 (sp 4363141380 f35 (sp 1090785345 f31 (zz (sm t48 (sm t49 (sm f3 ee)))))))
def t51 : X 150995520 3583 3 := tP 0x18f2503d061c f5
def t52 : X 153354240 3583 3 := tP 0x3d541249561c f5
def t53 : X 402654720 3583 3 := tP 0x24f290 f5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f41 : X 426088000 3583 8 := xx (sm t51 (sm t52 (sm t53 (sm f5 ee))))
def f42 : X 42949836800 3551 3 := xx ee
def t54 : X 4526080 4023 3 := tP 0x30f4114a15a3 f42
def t55 : X 8785920 4023 3 := tP 0x30f4a15e3 f42
def t56 : X 51118080 4023 3 := tP 0x3d84594984d9621663 f42
def t57 : X 3222011904 4023 3 := tP 0x3de45f49e4df7a17e3 f42
def t58 : X 5370019840 4023 3 := tP 0x3de46049e5207a1823 f42
def t59 : X 664694784 4023 8 := tP 0xd311914d3133593993d741d4974dd51559a5d961a6616a2763 f33
def t60 : X 55629840384 4023 8 := tP 0xd711d1633d341945f4974dd55659c5e262365d71d75f79f7e18628a3 f33
def t61 : X 25088061440 4023 9 := tP 0x32235139e42045f4a04d752259e5df61c65d69c7e3 f35
def t62 : X 57811619840 4023 9 := tP 0x30e4a051e5a25e361a f35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f43 : X 59993190400 4023 11 := xx (sm t54 (sm t55 (sm t56 (sm t57 (sm t58 (sm t59 (sm t60 (sm t61 (sm t62 ee)))))))))
def f44 : X 425985600 3581 6 := xx ee
def t63 : X 26850201600 3579 7 := tP 0x61e6e1722 f20
def t64 : X 60129771576 3579 6 := tP 0xc610914a19024f2913d24154566226e1723862 f44
def f45 : X 61218459705 3579 10 := xx (sm t63 (sm t38 (sm t64 ee)))
def f46 : X 66537902080 3319 11 := xx ee
def t65 : X 62174760960 3575 10 := tP 0x110d711d16330f3d541b46149b55659c5e26216e271d7637a3862 f45
def f47 : X 66537902080 3575 11 := fin (sp 4363141380 f46 (zz (sm t65 ee)))
def t66 : X 22554169344 3999 7 := tP 0x32238f3de4204a051556259e61e6e0722 f20
def t67 : X 39738298368 3999 7 := tP 0x32338f3de4204604a051556359e5de61e6e0723 f20
def t68 : X 40358903808 3999 7 := tP 0x3233de42049d52355859a5de61e6a06dd72375e7a0 f20
def f48 : X 57811619840 3999 10 := xx (sm t66 (sm t67 (sm t68 ee)))
def t69 : X 31632773120 3063 10 := tP 0x32239e3d14204614a052255759e5e161c69c6dd863 f48
def t70 : X 66537902080 1015 11 := tP 0x31e3a23e342046151655769c6dd f46
def f49 : X 66537902080 3063 11 := fin (sp 34905131040 t70 (zz (sm t69 ee)))
def t71 : X 4526080 4087 3 := tP 0x30f3d649b59c f5
def t72 : X 8785920 4087 3 := tP 0x30f3d741149b5dc f5
def t73 : X 51118080 4087 3 := tP 0x3d34194934d961b65c6dc f5
def t74 : X 5370019840 4087 3 := tP 0x3d44204945206e071e7a0 f5
def t75 : X 596520960 4087 6 := tP 0x30e35039841945d49a4dc5e06226636a27238228a3 f3
def t76 : X 38177341440 4087 6 := tP 0x39841d4594984dd5d961a65c69e72375f7a07e28a3 f3
def t77 : X 869216256 4087 8 := tP 0x19125729d30d3513d34194574994dd55659c5dd61d65c6dc71d f41
def t78 : X 42540466176 4087 8 := tP 0x19925329f31a3d442049d4d95195575a35df65a6dd71e76079f7e3 f41
def t79 : X 25088061440 4087 9 := tP 0x32235139e42045f4a04d752259e5df61c65d69c7e3 f40
def t80 : X 57811619840 4087 9 := tP 0x30e4a051e5a25e361a f40
def t81 : X 59993190400 3959 11 := tP 0x34f4d565b7e1 f47
def t82 : X 59993190400 3831 11 := tP 0x31e34f3a23e342045f4d551655765b69c6dd7e1 f49
def t83 : X 59993190400 3063 11 := tP 0x34f4d565b7e1 f49
def t84 : X 59993190400 2039 11 := tP 0x31e34f3a23e342045f4d551655765b69c6dd7e1 f47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f50 : X 59993190400 4087 11 := fin (sp 34905131040 t84 (sp 17452565520 t83 (sp 4363141380 t82 (sp 2181570690 t81 (sp 1090785345 f43 (zz (sm t71 (sm t72 (sm t73 (sm t74 (sm t75 (sm t76 (sm t77 (sm t78 (sm t79 (sm t80 ee))))))))))))))))
def f51 : X 59993193920 4085 12 := xx ee
def f52 : X 59993193920 4087 12 := fin (sp 4032 f51 (zz (sm f50 ee)))
def f53 : X 68719476735 4086 14 := xx ee
def f54 : X 66537905984 3573 12 := xx ee
def f55 : X 66537905984 3575 12 := fin (sp 4032 f54 (zz (sm f47 ee)))
def f56 : X 68719476735 3574 14 := xx ee
def f57 : X 15175737 3575 6 := xx ee
def f58 : X 402654720 3581 3 := xx ee
def t85 : X 153354240 3575 3 := tP 0x25529249561c f58
def t86 : X 425984025 3575 6 := tP 0x60c810b1922182d249a55d59e61e69c6e07237637a3 f10
def t87 : X 698781696 3575 6 := tP 0x19b2182dd31b3d845d49a55e5e069b6e3823 f10
def t88 : X 954433592 3575 6 := tP 0x1d0d711131c3d649b6dd f57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f59 : X 971477049 3575 10 := xx (sm t85 (sm t46 (sm t86 (sm t87 (sm f57 (sm t88 ee))))))
def f60 : X 971480697 3573 11 := xx ee
def f61 : X 971480697 3575 11 := fin (sp 4032 f60 (zz (sm f59 ee)))
def t89 : X 26850201600 3575 7 := tP 0x3163d54126226e171e7a2 f20
def t90 : X 44034330624 3575 7 := tP 0x3173d54124525976236e171e7a3 f20
def t91 : X 26850099225 3575 6 := tP 0x60c810b19221e2d249855a59d61d6a27a28218a3 f10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f62 : X 61218459705 3575 10 := xx (sm t89 (sm t90 (sm t91 ee)))
def f63 : X 61218463353 3573 11 := xx ee
def f64 : X 61218463353 3575 11 := fin (sp 4032 f63 (zz (sm f62 ee)))
def t92 : X 26850100800 3575 6 := tP 0x19221e25e28b2d249855a59d61d6a27a28218a3 f10
def t93 : X 30072112924 3575 6 := tP 0x200a00d412014824c28f3223d64204564a15205a05e2 f57
def f65 : X 31146116957 3575 9 := xx (sm t91 (sm t92 (sm t93 ee)))
def t94 : X 39728601408 3999 6 := tP 0x31839a45d f10
def f66 : X 57797729600 3999 9 := xx (sm t94 (sm f10 ee))
def t95 : X 14180155392 3575 6 := tP 0x1a125529b4a052156159a61e6a16e071e7a0821 f44
def f67 : X 31632656192 3575 9 := xx (sm t95 (sm t92 ee))
def t96 : X 425985600 3575 6 := tP 0x19221825828b2d249a55d59e61e69c6e07237637a3 f10
def t97 : X 44034165312 3575 6 := tP 0x19221e25e2d249855a5dd61d6a37a3821 f10
def t98 : X 44722028544 3575 6 := tP 0x19b2552a149d5575a35db6dd71e7a1863 f44
def t99 : X 61083749888 3575 7 := tP 0xb0d711d16324b2972dd31d3d541b46149755659c5e26e371d8638a3 f21
def t100 : X 971247225 3575 9 := tP 0x608b0c910a14b20b51761e6e0721762822862 f65
def t101 : X 61218229881 3575 9 := tP 0x80cc10e15019221e25129e2d23163a242245e49855a59c5dd61d6a37227a3821 f66
def t102 : X 62174527545 3575 9 := tP 0x60c810914a20a24a51761e6a36e1722763823 f67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f68 : X 62174531193 3575 11 := xx (sm t85 (sm t96 (sm t97 (sm t98 (sm t99 (sm t100 (sm t101 (sm t102 ee))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f69 : X 44722199104 3575 10 := xx (sm t85 (sm t90 (sm t87 (sm t97 (sm t98 ee)))))
def t103 : X 61083975680 3575 7 := tP 0x110d711d16330f3d541b46149b55659c5e26e1722863 f21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f70 : X 62174764665 3575 13 := xx (sm t46 (sm t103 (sm f69 (sm t65 (sm f61 (sm f64 (sm f68 ee)))))))
def f71 : X 64356335355 3447 13 := xx (sm f70 ee)
def f72 : X 68719476735 3191 14 := xx ee
def f73 : X 68719476735 3447 14 := fin (sp 4363141380 f72 (zz (sm f71 ee)))
def f74 : X 68719476735 3575 14 := fin (sp 63 f56 (sp 2181570690 f73 (zz (sm f55 ee))))
def t104 : X 66537905984 4087 12 := tP 0x1c934f4d565b7e1 f52
def t105 : X 68719476735 3959 14 := tP 0x431c934f4d565b7e1 f74
def f75 : X 68719476735 4087 14 := fin (sp 63 f53 (sp 2181570690 t105 (zz (sm t104 ee))))
def f76 : X 44711451200 3577 8 := xx ee
def t106 : X 44711283264 3581 7 := tP 0x18a61c7a2 f6
def f77 : X 44711451200 3581 8 := fin (sp 258048 f76 (zz (sm t106 ee)))
def t107 : X 419534400 3581 6 := tP 0x18a3123d541649661c f44
def t108 : X 26843649600 3581 6 := tP 0x18a3123d54164966226e171e7a2 f44
def f78 : X 62159822400 3581 10 := xx (sm f6 (sm t107 (sm t108 (sm f77 ee))))
def t109 : X 61069295616 3579 7 := tP 0x24f2902d1 f6
def t110 : X 419534400 3579 6 := tP 0x19021c25c28b31a3dd41e61a6e072375e f10
def t111 : X 26843649600 3579 6 := tP 0x19022226228b3183da41d69e8218a3 f10
def t112 : X 44023585344 3579 6 := tP 0x1912232633183da45d69e821 f10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f79 : X 62159822400 3579 10 := xx (sm t109 (sm t110 (sm t111 (sm t112 ee))))
def f80 : X 47982837760 3551 4 := xx ee
def t113 : X 150995520 3567 3 := tP 0x18f2513d16216e3863 f42
def t114 : X 43620925440 3567 4 := tP 0x3da4606a36dd760821 f80
def f81 : X 44711451200 3567 8 := xx (sm t113 (sm t114 ee))
def t115 : X 419534400 3567 7 := tP 0x18a28b3123d541749761e6e17237a3 f12
def t116 : X 61069069824 3567 6 := tP 0x24e28f2d13a23dc45c6a36dd7237638218638a3 f15
def t117 : X 61069295616 3567 6 := tP 0x3a23dc4224626a36dd723762821862 f15
def f82 : X 62159822400 3567 10 := xx (sm t115 (sm t116 (sm t117 (sm f81 ee))))
def f83 : X 44711451200 3535 8 := xx ee
def t118 : X 44023585344 3551 7 := tP 0x18b3123d54574977a3 f12
def f84 : X 44711451200 3551 8 := fin (sp 1056964608 f83 (zz (sm t118 ee)))
def f85 : X 61069295616 3551 6 := xx ee
def t119 : X 26843649600 3551 7 := tP 0x18a28b3123d54174977a28a3 f12
def t120 : X 61069069824 3551 6 := tP 0x24f2902d1 f85
def f86 : X 62159822400 3551 10 := xx (sm t119 (sm t120 (sm f85 (sm f84 ee))))
def t121 : X 25769805312 3583 3 := tP 0x24f2906e1722 f5
def t122 : X 419534400 3583 6 := tP 0x18e25129a31d39c3e045a6226a26e371d8238a3 f3
def t123 : X 26843649600 3583 6 := tP 0x18e25129a31c3a23dd45a69e7627a0821863 f3
def t124 : X 44023585344 3583 6 := tP 0x18e2502da31c3a33dd41145a69e7637a08218628a3 f3
def t125 : X 44711283264 3583 6 := tP 0xb11d16318b25d2e331d41b4614a35985de61d7617a3 f4
def t126 : X 61069069824 3583 6 := tP 0xb11d16324b29d2e332341b46149d59c5e26e37237618a3 f4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f87 : X 62159822400 3583 10 := fin (sp 67645734912 f86 (sp 1056964608 f82 (sp 258048 f79 (sp 4032 f78 (zz (sm t51 (sm f5 (sm t121 (sm t15 (sm t122 (sm t123 (sm t124 (sm t125 (sm t126 (sm t19 ee)))))))))))))))
def t127 : X 44023582761 3582 7 := tP 0x100d21553153d24564965566236e171e7a3 f20
def t128 : X 419532825 3582 6 := tP 0x60c910a18a3123d541649661c f44
def t129 : X 61069066296 3582 6 := tP 0xc610914a19b25b2a149d5615a361c7228a3 f44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f88 : X 62159818809 3582 10 := xx (sm t127 (sm t128 (sm t129 ee)))
def f89 : X 62159822457 3580 11 := xx ee
def f90 : X 62159822457 3582 11 := fin (sp 4032 f89 (zz (sm f88 ee)))
def f91 : X 62159822457 3583 11 := fin (sp 63 f90 (zz (sm f87 ee)))
def f92 : X 62174761017 3574 11 := xx ee
def f93 : X 62174761017 3575 11 := fin (sp 63 f92 (zz (sm t65 ee)))
def f94 : X 62174764665 3573 12 := xx ee
def f95 : X 62174764665 3575 12 := fin (sp 4032 f94 (zz (sm f93 ee)))
def f96 : X 62174764665 3583 12 := fin (sp 16515072 f95 (zz (sm f91 ee)))
def f97 : X 66521915200 3327 11 := xx ee
def f98 : X 66521915200 3583 11 := fin (sp 4363141380 f97 (zz (sm f87 ee)))
def t130 : X 22548665664 4063 6 := tP 0x19121a29c31d39a41145c71d7a38a3 f3
def t131 : X 40349206848 4063 6 := tP 0x18e2102d139061c7a2 f3
def f99 : X 57797729600 4063 9 := xx (sm t130 (sm t131 (sm f3 ee)))
def t132 : X 14176747533 3583 6 := tP 0x20840c512015a31a42145b4a059e5d861a6a17a0 f4
def t133 : X 26843648025 3583 6 := tP 0xe0d111a31c3a23dd45a69e7627a0821863 f3
def f100 : X 31625170973 3583 9 := xx (sm t16 (sm t132 (sm t133 ee)))
def f101 : X 62174527545 3535 9 := xx ee
def t134 : X 61218226233 3551 8 := tP 0xf0e21563de41e45249e563 f33
def f102 : X 62174527545 3551 9 := fin (sp 1056964608 f101 (zz (sm t134 ee)))
def t135 : X 26850100800 3551 7 := tP 0x28b5978a3 f12
def f103 : X 31632656192 3551 9 := xx (sm t135 ee)
def t136 : X 9663676992 3583 3 := tP 0x18f2503d06e171e7a1 f5
def t137 : X 31625172800 3567 9 := tP 0xa0c910614818a20924a3123953d641749755659762269d6e171e760823 f102
def t138 : X 31625172800 3551 9 := tP 0x18a3123943d541649661c7a2 f103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f104 : X 31625172800 3583 9 := fin (sp 67645734912 t138 (sp 1056964608 t137 (zz (sm t136 (sm t14 (sm t122 ee))))))
def t139 : X 5370019840 4063 3 := tP 0x3de41249e51e6e071e7a0 f5
def t140 : X 38654707968 4063 3 := tP 0x20f2d03e36e0723 f5
def f105 : X 40358906176 4063 8 := xx (sm t139 (sm t140 ee))
def t141 : X 402653208 3582 3 := tP 0xc910a f58
def t142 : X 688033833 3582 6 := tP 0x60c814b19b2182dd31a3de46061e6e3760823 f10
def f106 : X 956538489 3582 9 := xx (sm t141 (sm t142 ee))
def t143 : X 218104653 3582 6 := tP 0xa0920d518a21625529269c f44
def t144 : X 469876764 3582 6 := tP 0x860c910a18a3923d541649661c69c f44
def t145 : X 738200364 3582 6 := tP 0x860d815e19b21a2602dd6206e37a0823 f10
def t146 : X 187245 3582 7 := tP 0xb0840c91061481902122552d63123973d5416456496 f21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f107 : X 1023663997 3582 11 := xx (sm t143 (sm t128 (sm t144 (sm t145 (sm t3 (sm t146 (sm f106 ee)))))))
def t147 : X 26850100800 3581 6 := tP 0x61e6e1722 f44
def t148 : X 44722031168 3581 8 := tP 0x1882152a12db4a155a5dc62069c7237a2821863 f8
def f108 : X 62174531136 3581 10 := xx (sm f6 (sm f44 (sm t147 (sm t148 ee))))
def t149 : X 31625170973 3582 10 := tP 0x60890ca10b18b24a28b3123953d641749755659762269d6e171e760823 f108
def t150 : X 48318569325 3582 10 := tP 0x1108b0c516319821a25b2dd30f39b3e346161b6dd7607a3 f22
def t151 : X 65431146300 3582 10 := tP 0x20e24f2902d1 f11
def f109 : X 66521915261 3582 13 := xx (sm t149 (sm t150 (sm t151 (sm f107 (sm f90 ee)))))
def t152 : X 22548665664 3039 6 := tP 0x18a20926229031239541649655e6226e071e7a2 f44
def t153 : X 56707203072 3039 6 := tP 0x19020e2d139061c7a2 f10
def f110 : X 57797729600 3039 9 := xx (sm t152 (sm t153 ee))
def f111 : X 755161965 3577 9 := xx ee
def t154 : X 754977645 3581 8 := tP 0xe0c815a18f2112602e13913e045b6236e1821 f9
def f112 : X 755161965 3581 9 := fin (sp 258048 f111 (zz (sm t154 ee)))
def t155 : X 150995520 3581 3 := tP 0x18a61c f58
def t156 : X 1006636860 3581 8 := tP 0xc810e15a20f2512a02e138f3d145b6e1723821 f9
def t157 : X 486659933 3581 9 := tP 0xb0910dd11e19021c2602de3983e245e6e375e7a28238a3 f110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f113 : X 1023663997 3581 11 := xx (sm t155 (sm f58 (sm t107 (sm t156 (sm t157 (sm f112 ee))))))
def f114 : X 426088000 3581 8 := xx (sm f58 ee)
def t158 : X 218104653 3581 6 := tP 0xb09d0de2182606e37a0823 f10
def t159 : X 14176748352 3581 6 := tP 0x1a120a29b4a055b59a61e6a06e171e7a1 f44
def t160 : X 30534534912 3581 6 := tP 0x1a122129b4a056159a6226a0821 f44
def t161 : X 44023585344 3581 6 := tP 0x18b28b3123d54564966236e171e7a3 f44
def t162 : X 60129545784 3581 6 := tP 0xc611215518a28b2d65566226e1723862 f44
def t163 : X 44023585385 3581 8 := tP 0xa0d015218b28b2d53123d04154564966236e171e7a3 f114
def t164 : X 44711283305 3581 8 := tP 0x80ca15a19c20a2a12db6207237a2821863 f8
def t165 : X 47982840620 3581 8 := tP 0x20e24f2d1 f9
def t166 : X 49073359680 3581 8 := tP 0x18a61c7a2 f8
def t167 : X 61069069880 3581 8 := tP 0xc811a1602a12db6a0723 f8
def t168 : X 49073359725 3581 10 := tP 0x408b0c910614818e20f2502d138f3d061c6a36e171e7607a2 f11
def t169 : X 65431146300 3581 10 := tP 0x8b0c910a14820e24f2902d16a36e1722760 f11
abbrev n115_f (k : ℕ) (s : St) : Bool := !noptF 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820 k s.ls s.pz s.ws
abbrev n115_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 66521915261 13556190293 [(44711283264,8),(61069069824,8),(218104653,7),(419534400,7),(14176748352,7),(26843649600,7),(30534534912,7),(44023585344,7),(60129545784,7),(754977645,9),(1006636860,9),(44023585385,9),(44711283305,9),(44711451200,9),(47982840620,9),(49073359680,9),(61069069880,9),(65431146240,9),(49073359725,11),(62159822400,11),(65431146300,11),(65431388220,11),(486659933,10),(755161965,10),(31625170973,10),(1023663997,12)] (inpA 3581)) (fun l => reqIn 66521915261 [] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820 0x8638e38a28a29249249249249269a69a69a6965 13 l)).map (fun l => (⟨0, Nat.sub 0x8638e38a28a29249249249249269a69a69a6965 (sumC l), l⟩ : St)))
abbrev n115_I : List W := [⟨61, 0x7fffffffff1212109084842421, 0x1800c006003001800c006003001800c00600339000400008c2423, 0x7ff3ff9ffc0212109084000000, 0x1800c006003001800c006003001fff3ff9ffc2b12149084080002, 0x40040040040000000041041040041, 0, 0x40040040040000000041041040041⟩, ⟨249856, 0xffffffc00000000000000000000109080840420210, 0x3801c00e007003801c00e007003801c00e0070000810281c420310, 0xfc7fe3c00000000000000000000101080040000000, 0x3801c00e0070fc7fe3c0e007003801c00e0070010118205c000100, 0x1001041041001001041001001001041, 0, 0x1001041041001001041001001001041⟩, ⟨1023410176, 0x3ffffff000000000000000000000000002420210108084842, 0x1c00e007003801c00e007003801c00e007003800624239340000040, 0x38ffc7f000000000000000000000000002000000008084802, 0x1c00e038ffc7f1c00e007003801c00e007003802204029248084802, 0x40001040040000000, 0, 0x40001040040000000⟩, ⟨65498251264, 0xffffffc000000000000000000000000000000008084842421210108, 0xe007003801c00e007003801c00e007003801c008053c84420210808, 0x1ff8ffc000000000000000000000000000000000084042001000100, 0x1ff8fff801c00e007003801c00e007003801c0000d74c6001000900, 0x40041000000000000000001040000000041000, 0, 0x40041000000000000000001040000000041000⟩, ⟨1090523201, 0xfff8000001fff505002801400a005, 0x2481240920490248124092049024812409204908058038114200208, 0xdb78000001b6f500000000000a005, 0x24812409204902481240920490db79240921b6fd00801010020a20d, 0x41000041001000001001001000000040, 0, 0x41000041001000001001001000000040⟩, ⟨4362092804, 0x7ffc00000000000000000000000003ffe00082041020a1050028, 0x920490248124092049024812409204902481244224302081401094, 0x7b6c00000000000000000000000003db60008000000020050028, 0x927b6c24812409204902481240920493db6124c0202000204510bc, 0x40001000041040001040040040041, 0, 0x40001000041040001040040040041⟩, ⟨17448371216, 0x7ffc001fff0007ffc000000000a481240920490, 0x5002801400a005002801400a005002801400a000402481640010040, 0x57fc0015ff00057fc0000000008000000920490, 0x5002801400a0050057fd4015ff50057fd400a0004080004009304d0, 0x40000001000041041040040040001001001, 0, 0x40000001000041041040040040001001001⟩, ⟨34896742432, 0x3ffe000fff8003ffe00000000000000000d01204902481a00, 0x801400a005002801400a005002801400a00500209018040208c2800, 0x1ffa0007fe8001ffa00000000000000000400200902401200, 0x8014009ffb0027fec009ffb002801400a0050020400a00922c43200, 0x1001000000000000000000000001041041000, 0, 0x1001000000000000000000000001041041000⟩]
abbrev n115_R : List St := [255].map (rootM 0x8638e38a28a29249249249249269a69a69a6965 n115_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n115_e : n115_L = n115_R := by decide +kernel
abbrev n115_Y1 : List St := (n115_R).flatMap (kidsL 66521915261 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820 12)
def n115_h2 : (n115_Y1.take 2).all (n115_f 12) = true := by decide +kernel
def n115_h3 : ((n115_Y1.drop 2).take 8).all (n115_f 12) = true := by decide +kernel
def n115_h4 : (n115_Y1.drop 10).all (n115_f 12) = true := by decide +kernel
def n115_h1 : (n115_R).all (n115_f 13) = true := expand_refute 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820 10 (n115_R) (by decide +kernel) (all_first n115_Y1 (n115_f 12) 2 n115_h2 (all_next n115_Y1 (n115_f 12) 2 8 n115_h3 n115_h4))
def n115_h0 : (n115_L).all (n115_f 13) = true := all_of_eq n115_e n115_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n115_c : checkNodeS 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820 0x8638e38a28a29249249249249269a69a69a6965 13 [(44711283264,8),(61069069824,8),(218104653,7),(419534400,7),(14176748352,7),(26843649600,7),(30534534912,7),(44023585344,7),(60129545784,7),(754977645,9),(1006636860,9),(44023585385,9),(44711283305,9),(44711451200,9),(47982840620,9),(49073359680,9),(61069069880,9),(65431146240,9),(49073359725,11),(62159822400,11),(65431146300,11),(65431388220,11),(486659933,10),(755161965,10),(31625170973,10),(1023663997,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n115_u : E 66521915261 3581 13 [] := prove_rootFreeF n115_c (sm t106 (sm f6 (sm t158 (sm t107 (sm t159 (sm t108 (sm t160 (sm t161 (sm t162 (sm t154 (sm t156 (sm t163 (sm t164 (sm f77 (sm t165 (sm t166 (sm t167 (sm f8 (sm t168 (sm f78 (sm t169 (sm f18 (sm t157 (sm f112 (sm f100 (sm f113 ee)))))))))))))))))))))))))) (rootsQ_all n115_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f115 : X 66521915261 3581 13 := fin n115_u
def f116 : X 65498505085 3577 11 := xx ee
def t170 : X 65498501181 3579 10 := tP 0x60890cb1121551a024e2ce31e3973de4184604a155e6226e27617a3822862 f69
def f117 : X 65498505085 3579 11 := fin (sp 4032 f116 (zz (sm t170 ee)))
def f118 : X 66521915200 3323 11 := xx ee
def f119 : X 66521915200 3579 11 := fin (sp 4363141380 f118 (zz (sm f79 ee)))
def t171 : X 14176747533 3582 7 := tP 0x908a0cb24b28b61c69d6e171e7607a2823 f6
def f120 : X 49073541165 3582 10 := xx (sm t171 (sm t127 (sm t3 ee)))
def t172 : X 26843648025 3579 6 := tP 0x60c810b1902223183da41d69e8218a3 f10
def t173 : X 956534841 3579 8 := tP 0x20cc10e15831a39a42045b6216a1723821 f9
def t174 : X 62159818809 3579 10 := tP 0x2109b0cf11b14f31e3983de41846162269c6e27627a3822 f120
def t175 : X 31138633565 3579 9 := tP 0x418a3123943d54164967a2 f65
def t176 : X 31625172829 3579 11 := tP 0xa0850c910614820b3123953d641749755659762269d6e171e760823 f68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f121 : X 66521915261 3579 13 := xx (sm t110 (sm t172 (sm t173 (sm t174 (sm t20 (sm t175 (sm t176 (sm f24 (sm f117 (sm f119 ee))))))))))
def f122 : X 49073544045 3563 11 := xx ee
def t177 : X 49073359725 3567 10 := tP 0x408b0c910614818e20f2502d138f3d061c6a36e171e7607a2 f17
def f123 : X 49073544045 3567 11 := fin (sp 258048 f122 (zz (sm t177 ee)))
def t178 : X 687868521 3567 6 := tP 0xf0d015119c2612e23d841845c6236dd7628628a3 f85
def t179 : X 939527736 3567 6 := tP 0xcf1101512612a22e33dc4626dd722763863 f85
def t180 : X 956534841 3567 8 := tP 0x60c910b15218b25c2d03153d741e46149e5585d861e6dd7237617a3 f14
def f124 : X 956538489 3567 10 := xx (sm t115 (sm t178 (sm t179 (sm t180 ee))))
def f125 : X 62159822457 3535 11 := xx ee
def f126 : X 62159822457 3567 11 := fin (sp 67645734912 f125 (zz (sm f124 ee)))
def f127 : X 65431392060 3565 11 := xx ee
def f128 : X 65431392060 3567 11 := fin (sp 4032 f127 (zz (sm t21 ee)))
def f129 : X 66521665405 3487 11 := xx ee
def t181 : X 65431146300 3551 10 := tP 0x20e24f2902d1 f17
def f130 : X 66521665405 3551 11 := fin (sp 1090785345 f129 (zz (sm t181 ee)))
def f131 : X 49085156205 3543 11 := xx ee
def t182 : X 49073359725 3551 10 := tP 0x418e20f2502d138f3d061c7a2 f17
def f132 : X 49085156205 3551 11 := fin (sp 16515072 f131 (zz (sm t182 ee)))
def f133 : X 66521915200 3311 11 := xx ee
def f134 : X 66521915200 3567 11 := fin (sp 4363141380 f133 (zz (sm f82 ee)))
def f135 : X 61218229824 2527 8 := xx ee
def f136 : X 61218229824 3551 8 := fin (sp 17452565520 f135 (zz (sm f12 ee)))
def t183 : X 60129545784 3551 7 := tP 0xc611215518a2975577a2 f12
def t184 : X 44034165353 3551 8 := tP 0xa0d616225e2d25635a2 f136
def f137 : X 61218229881 3551 10 := xx (sm t135 (sm t183 (sm t184 (sm t134 ee))))
def t185 : X 1006636860 3567 8 := tP 0x860d211515719521825c29e2de49555a5d86a16dd72375e7a1 f14
def t186 : X 486659933 3567 10 := tP 0xa0850c910614820b3123953d641749755659761e6a16e27237a38628a3 f137
def t187 : X 66521665405 3567 11 := tP 0x608b0c910a14861e6a36e1722760 f130
def t188 : X 66521911357 3567 11 := tP 0x20a00da10614e22225c2d032239c3d04124544a051e5585e261c6a36dd75e7a3821863 f132
def f138 : X 66521915261 3567 13 := xx (sm t185 (sm t186 (sm f123 (sm f126 (sm f128 (sm t187 (sm t188 (sm f134 ee))))))))
def t189 : X 26843648025 3551 7 := tP 0x60c910b18b3123d54174977a28a3 f12
def t190 : X 44023417449 3551 7 := tP 0x120d5157 f12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f139 : X 61203521145 3551 11 := xx (sm t189 (sm t119 (sm t190 (sm t118 (sm t183 (sm t44 ee))))))
def f140 : X 66521915261 3535 13 := xx ee
def t191 : X 66521915261 3295 13 := tP 0x1109d0e310b19021c2623983de6e0 f140
def f141 : X 66521915261 3551 13 := fin (sp 1056964608 f140 (sp 4363141380 t191 (zz (sm f139 ee))))
def t192 : X 218104653 3583 6 := tP 0xe0900d119c21d26039841c4586226e371d8238a3 f3
def t193 : X 419532825 3583 6 := tP 0xe0d111a31d39c3e045a6226a26e371d8238a3 f3
def t194 : X 469763868 3583 6 := tP 0x8e0d011121d2602a239c4226e371d8238a3 f3
def t195 : X 44023417449 3583 6 := tP 0xe0d015119a25c2dd39e41e45a6a37237a0821862 f3
def t196 : X 60129545784 3583 6 := tP 0xce11015125a29c2dd3a245c6a3821 f3
def t197 : X 44023585385 3583 8 := tP 0xa0d015218b28b2d53123d04154564966236e171e7a3 f41
def t198 : X 61203517497 3583 8 := tP 0x60c810b15218b2222d03143d741845a49851e5de6a37637a28218638a3 f105
def t199 : X 65431146300 3583 10 := tP 0x20e24f2902d1 f18
def t200 : X 486659933 3583 9 := tP 0xb0910dd11e19021c2602de3983e245e6e375e7a28238a3 f99
abbrev n142_f (k : ℕ) (s : St) : Bool := !noptF 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 k s.ls s.pz s.ws
abbrev n142_L : List St := ((rootsQ 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff (mkInpwF 66521915261 13556190293 [(218104653,7),(419532825,7),(419534400,7),(469763868,7),(469876764,7),(14176747533,7),(26843648025,7),(26843649600,7),(44023417449,7),(60129545784,7),(61069069824,7),(44023585385,9),(61203517497,9),(65431146300,11),(65431388220,11),(486659933,10),(31625170973,10),(31625172800,10),(49073544045,12),(62159822457,12),(66521915200,12)] (inpA 3583)) (fun l => reqIn 66521915261 [63,4032,258048,1056964608,67645734912] l && okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x218618e38e28a49269a69a69a69a69a6 13 l)).map (fun l => (⟨0, Nat.sub 0x218618e38e28a49269a69a69a69a69a6 (sumC l), l⟩ : St)))
abbrev n142_I : List W := [⟨61, 0x7fffffffff1212109084842421, 0x1800c006003001800c006003001800c00600339000400008c2423, 0x7ff3ff9ffc0212109084000000, 0x1800c006003001800c006003001fff3ff9ffc2b12149084080002, 0x1000040000000001000040000001000, 0, 0x1000040000000001000040000001000⟩, ⟨3904, 0x3fffffffff80000000004840424212109084, 0x6003001800c006003001800c006003001800c408000008310d084, 0x3fe7ff3ff980000000000840424210000000, 0x6003001800c0060033fe7ff3ff9803001800c08c0424291004000, 0x1001001000000001041000040, 0, 0x1001001000000001041000040⟩, ⟨249856, 0xffffffc00000000000000000000109080840420210, 0x3801c00e007003801c00e007003801c00e0070000810281c420310, 0xfc7fe3c00000000000000000000101080040000000, 0x3801c00e0070fc7fe3c0e007003801c00e0070010118205c000100, 0x40001041000040040001, 0, 0x40001041000040040001⟩, ⟨1023410176, 0x3ffffff000000000000000000000000002420210108084842, 0x1c00e007003801c00e007003801c00e007003800624239340000040, 0x38ffc7f000000000000000000000000002000000008084802, 0x1c00e038ffc7f1c00e007003801c00e007003802204029248084802, 0x1040041041000000000, 0, 0x1040041041000000000⟩, ⟨65498251264, 0xffffffc000000000000000000000000000000008084842421210108, 0xe007003801c00e007003801c00e007003801c008053c84420210808, 0x1ff8ffc000000000000000000000000000000000084042001000100, 0x1ff8fff801c00e007003801c00e007003801c0000d74c6001000900, 0x40000000000000001041041, 0, 0x40000000000000001041041⟩, ⟨1090523201, 0xfff8000001fff505002801400a005, 0x2481240920490248124092049024812409204908058038114200208, 0xdb78000001b6f500000000000a005, 0x24812409204902481240920490db79240921b6fd00801010020a20d, 0x1040001040000001040000, 0, 0x1040001040000001040000⟩, ⟨4362092804, 0x7ffc00000000000000000000000003ffe00082041020a1050028, 0x920490248124092049024812409204902481244224302081401094, 0x7b6c00000000000000000000000003db60008000000020050028, 0x927b6c24812409204902481240920493db6124c0202000204510bc, 0x40000000001041041041000001040, 0, 0x40000000001041041041000001040⟩, ⟨17448371216, 0x7ffc001fff0007ffc000000000a481240920490, 0x5002801400a005002801400a005002801400a000402481640010040, 0x57fc0015ff00057fc0000000008000000920490, 0x5002801400a0050057fd4015ff50057fd400a0004080004009304d0, 0x1000000000040001000040000001, 0, 0x1000000000040001000040000001⟩, ⟨34896742432, 0x3ffe000fff8003ffe00000000000000000d01204902481a00, 0x801400a005002801400a005002801400a00500209018040208c2800, 0x1ffa0007fe8001ffa00000000000000000400200902401200, 0x8014009ffb0027fec009ffb002801400a0050020400a00922c43200, 0x41040000000000041041041041, 0, 0x41040000000000041041041041⟩]
abbrev n142_R : List St := [511].map (rootM 0x218618e38e28a49269a69a69a69a69a6 n142_I)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n142_e : n142_L = n142_R := by decide +kernel
abbrev n142_Y1 : List St := (n142_R).flatMap (kidsL 66521915261 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 12)
def n142_h2 : (n142_Y1.take 2).all (n142_f 12) = true := by decide +kernel
def n142_h3 : ((n142_Y1.drop 2).take 4).all (n142_f 12) = true := by decide +kernel
def n142_h4 : ((n142_Y1.drop 6).take 2).all (n142_f 12) = true := by decide +kernel
def n142_h5 : ((n142_Y1.drop 8).take 3).all (n142_f 12) = true := by decide +kernel
def n142_h6 : ((n142_Y1.drop 11).take 1).all (n142_f 12) = true := by decide +kernel
def n142_h7 : ((n142_Y1.drop 12).take 9).all (n142_f 12) = true := by decide +kernel
def n142_h8 : (n142_Y1.drop 21).all (n142_f 12) = true := by decide +kernel
def n142_h1 : (n142_R).all (n142_f 13) = true := expand_refute 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 10 (n142_R) (by decide +kernel) (all_first n142_Y1 (n142_f 12) 2 n142_h2 (all_next n142_Y1 (n142_f 12) 2 4 n142_h3 (all_next n142_Y1 (n142_f 12) 6 2 n142_h4 (all_next n142_Y1 (n142_f 12) 8 3 n142_h5 (all_next n142_Y1 (n142_f 12) 11 1 n142_h6 (all_next n142_Y1 (n142_f 12) 12 9 n142_h7 n142_h8))))))
def n142_h0 : (n142_L).all (n142_f 13) = true := all_of_eq n142_e n142_h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n142_c : checkNodeS 66521915261 13556190293 52965724968 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820 0x218618e38e28a49269a69a69a69a69a6 13 [(218104653,7),(419532825,7),(419534400,7),(469763868,7),(469876764,7),(14176747533,7),(26843648025,7),(26843649600,7),(44023417449,7),(60129545784,7),(61069069824,7),(44023585385,9),(61203517497,9),(65431146300,11),(65431388220,11),(486659933,10),(31625170973,10),(31625172800,10),(49073544045,12),(62159822457,12),(66521915200,12)] = true := by decide +kernel
set_option maxRecDepth 20000 in
def n142_u : E 66521915261 3583 13 [63,4032,258048,1056964608,67645734912] := prove_rootFreeF n142_c (sm t192 (sm t193 (sm t122 (sm t194 (sm t16 (sm t132 (sm t133 (sm t123 (sm t195 (sm t196 (sm t126 (sm t197 (sm t198 (sm t199 (sm f18 (sm t200 (sm f100 (sm f104 (sm f25 (sm f91 (sm f98 ee))))))))))))))))))))) (rootsQ_all n142_h0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f142 : X 66521915261 3583 13 := fin (sp 67645734912 f141 (sp 1056964608 f138 (sp 258048 f121 (sp 4032 f115 (sp 63 f109 n142_u)))))
def f143 : X 68702961663 3455 13 := xx (sm f142 ee)
def f144 : X 68719476735 3455 14 := fin (sp 16515072 f73 (zz (sm f143 ee)))
def f145 : X 68719476735 3327 14 := xx ee
def f146 : X 68719476735 3583 14 := fin (sp 2181570690 f144 (sp 4363141380 f145 (zz (sm f96 ee))))
def t201 : X 66521915261 4095 12 := tP 0x431c934f65b7e1 f28
def t202 : X 68719476735 3967 14 := tP 0x431c934f4d565b7e1 f146
def f147 : X 68719476735 4095 14 := fin (sp 16515072 f75 (sp 2181570690 t202 (zz (sm t201 ee))))
lemma main_refute : SubRefute CELL_FULL 14 := subRefute_of_all (subRefuteFrom_mono (by decide +kernel) f147)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (15737490517 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
section Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [5, 11]⟩,
      ⟨GateOp.or, [4, 13]⟩,
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [10, 14]⟩,
      ⟨GateOp.or, [9, 12]⟩,
      ⟨GateOp.or, [14, 17]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.and, [13, 20]⟩,
      ⟨GateOp.or, [17, 21]⟩,
      ⟨GateOp.or, [1, 22]⟩,
      ⟨GateOp.and, [15, 19]⟩,
      ⟨GateOp.and, [16, 23]⟩,
      ⟨GateOp.or, [24, 25]⟩], 26⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end Wit
theorem engine_credit_davidmacro_V_meta_125261_k14_Apache2 : True := trivial
end PEqualNP.Outside.V_meta_125447__k15_aux
theorem PEqualNP.Outside.V_meta_125447__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15737490517 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15737490517 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125447__k15_aux.wit, PEqualNP.Outside.V_meta_125447__k15_aux.legal, PEqualNP.Outside.V_meta_125447__k15_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125447__k15_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
