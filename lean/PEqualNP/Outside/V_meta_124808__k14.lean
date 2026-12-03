import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044, Junko Tambo), Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075, Uwe Schwarz), Apache-2.0,
extended to exact notBudget <= 1 (ONE-NOT-POR-SWAR-COVER).
-/

namespace PEqualNP.Outside.V_meta_124808__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def buildN : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => buildN k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildN k nu (insert z av)) ∨
      (0 < nu ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildN k (nu - 1) (insert z av))

def reachAvN : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, un, av0, av => reachAvN u un av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvN u un (insert z av0) av) ∨
      (0 < un ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvN u (un - 1) (insert z av0) av)

def stepOkN (isU : Bool) (A : Finset α) (z : α) : Prop :=
  match isU with
  | false => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true => ∃ a, A = {a} ∧ z ∈ uop a

def liveStepN (isU : Bool) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkN bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTraceN : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s',
      (liveStepN bop uop false s z s' ∧ liveTraceN nu zs s') ∨
      (0 < nu ∧ liveStepN bop uop true s z s' ∧ liveTraceN (nu - 1) zs s')

variable {bop uop goal}

theorem buildN_mono_nu {k nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av) (hle : nu1 ≤ nu2) :
    buildN bop uop goal k nu2 av := by
  induction k generalizing nu1 nu2 av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)

theorem buildN_mono {k n nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av)
    (hle : k ≤ n) (hnu : nu1 ≤ nu2) : buildN bop uop goal n nu2 av := by
  have h1 : buildN bop uop goal k nu2 av := buildN_mono_nu h hnu
  induction hle with
  | refl => exact h1
  | step _ ih => exact Or.inl ih

theorem buildN_subset {k nu : ℕ} {av1 av2 : Finset α} (h : buildN bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    buildN bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAvN_mono_un {u un1 un2 : ℕ} {av0 av : Finset α}
    (h : reachAvN bop uop u un1 av0 av) (hle : un1 ≤ un2) : reachAvN bop uop u un2 av0 av := by
  induction u generalizing un1 un2 av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)

theorem reachAvN_subset_right {u un : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvN bop uop u un av0 av1) (hsub : av2 ⊆ av1) : reachAvN bop uop u un av0 av2 := by
  induction u generalizing un av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, ha, z, hz, ih tail⟩)

theorem reachAvN_buildN {u un m mn : ℕ} {av0 av : Finset α}
    (hr : reachAvN bop uop u un av0 av) (hb : buildN bop uop goal m mn av) :
    buildN bop uop goal (u + m) (un + mn) av0 := by
  induction u generalizing un av0 with
  | zero => simpa using buildN_mono_nu (buildN_subset hb hr) (Nat.le_add_left mn un)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · have hsub : un - 1 + mn = un + mn - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)

theorem reachAvN_snoc_noop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av) :
    reachAvN bop uop (u + 1) un av0 av := Or.inl h

theorem reachAvN_snoc_bop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvN bop uop (u + 1) un av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, x, hx, w, hw, ih tail⟩)

theorem reachAvN_snoc_uop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvN bop uop (u + 1) (un + 1) av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · have heq : (un - 1) + 1 = un := by omega
      exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, x, hx, w, hw, by simpa [heq] using ih tail⟩)

theorem liveStepN_reachAvN {u un : ℕ} {av0 s s' : Finset α} {z : α} {isU : Bool}
    (hr : reachAvN bop uop u un av0 s) (hs : liveStepN bop uop isU s z s') :
    reachAvN bop uop (u + 1) (un + isU.toNat) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU with
  | false =>
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  | true =>
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTraceN_mono_nu {nu1 nu2 : ℕ} {zs : List α} {s : Finset α}
    (h : liveTraceN bop uop goal nu1 zs s) (hle : nu1 ≤ nu2) :
    liveTraceN bop uop goal nu2 zs s := by
  induction zs generalizing nu1 nu2 s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
    · exact ⟨s', Or.inl ⟨hst, ih htl hle⟩⟩
    · exact ⟨s', Or.inr ⟨by omega, hst, ih htl (by omega)⟩⟩

theorem compress_traceN {k nu : ℕ} {av : Finset α} (h : buildN bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceN bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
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
          Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTraceN_mono_nu htr (by omega)⟩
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
          Or.inr ⟨hpos, ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTraceN_to_buildN {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    buildN bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hseq, rfl⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩⟩
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildN_subset hb hsub⟩)
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, rfl, hz⟩
      exact Or.inr (Or.inr ⟨hpos, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildN_subset hb hsub⟩)

theorem liveTraceN_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, _⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTraceN_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, _, rfl, rfl⟩, htl⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTraceN_zero_mono (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ | ⟨hpos, _, _⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · exact absurd hpos (Nat.not_lt_zero 0)

theorem liveTraceN_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPorN (isU : Bool) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkN bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePorN : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s',
      (liveStepPorN bop uop false ls s z s' ∧ livePorN nu z zs s') ∨
      (0 < nu ∧ liveStepPorN bop uop true ls s z s' ∧ livePorN (nu - 1) z zs s')

variable {bop uop goal}

theorem livePorN_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePorN bop uop goal nu ls zs s) :
    liveTraceN bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩⟩
    · exact ⟨s', Or.inl ⟨⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩
    · exact ⟨s', Or.inr ⟨hpos, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩

theorem livePorN_tight_zero {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorN bop uop goal nu ls zs s) (hc : s.card = zs.length + 1) :
    livePorN bop uop goal 0 ls zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, hpc, hout, hs, rfl⟩, htl⟩ | ⟨_, ⟨A, rest, hok, _, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      exact ⟨insert z rest, Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, hpc, hout, hs, rfl⟩, ih htl hcard'⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, rfl, _⟩
      have hu := Finset.card_union_le ({a} : Finset ℕ) rest
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

lemma swap_or_shortenN {isU1 isU2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStepN bop uop isU1 s0 z1 s1) (h2 : liveStepN bop uop isU2 s1 z2 s2)
    (hnot : ¬ liveStepPorN bop uop isU2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepN bop uop isU1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepN bop uop isU2 s0 z2 sm ∧ liveStepN bop uop isU1 sm z1 s2) := by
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

def traceReachN (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : ℕ → List ℕ → Finset ℕ → Finset ℕ → Prop
  | un, [], s0, s => un = 0 ∧ s = s0
  | un, z :: zs, s0, s => ∃ sm,
      (liveStepN bop uop false s0 z sm ∧ traceReachN bop uop un zs sm s) ∨
      (0 < un ∧ liveStepN bop uop true s0 z sm ∧ traceReachN bop uop (un - 1) zs sm s)

lemma traceReachN_append {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : traceReachN bop uop u2 q s1 s2) :
    traceReachN bop uop (u1 + u2) (p ++ q) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩

lemma traceReachN_snoc {un : ℕ} {isU : Bool} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReachN bop uop un p s0 s1) (h2 : liveStepN bop uop isU s1 z s2) :
    traceReachN bop uop (un + isU.toNat) (p ++ [z]) s0 s2 := by
  apply traceReachN_append h1
  cases isU with
  | false => exact ⟨s2, Or.inl ⟨h2, rfl, rfl⟩⟩
  | true => exact ⟨s2, Or.inr ⟨Nat.zero_lt_one, h2, rfl, rfl⟩⟩

lemma traceReachN_to_liveTraceN {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : liveTraceN bop uop goal u2 q s1) :
    liveTraceN bop uop goal (u1 + u2) (p ++ q) s0 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩

lemma traceReachN_reachAvN {un : ℕ} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachN bop uop un p s0 s) :
    reachAvN bop uop p.length un av0 s := by
  have go : ∀ (p : List ℕ) (u un0 un1 : ℕ) (s1 s2 : Finset ℕ),
      reachAvN bop uop u un0 av0 s1 → traceReachN bop uop un1 p s1 s2 →
      reachAvN bop uop (u + p.length) (un0 + un1) av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨rfl, rfl⟩; simpa using hr
    | cons z p ih =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨sm, ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) un0 un1 sm s2 (by simpa using hr') htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) (un0 + 1) (un1 - 1) sm s2 (by simpa using hr') htl
        have heq : (un0 + 1) + (un1 - 1) = un0 + un1 := by omega
        rw [heq] at res
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 0 un s0 s hsub h

lemma traceReachN_split_snoc : ∀ (L : List ℕ) (un : ℕ) (z1 : ℕ) (s_cur s : Finset ℕ),
    traceReachN bop uop un (L ++ [z1]) s_cur s →
    ∃ (isU1 : Bool) (u_prev : ℕ) (s_prev : Finset ℕ),
      u_prev + isU1.toNat = un ∧ traceReachN bop uop u_prev L s_cur s_prev ∧ liveStepN bop uop isU1 s_prev z1 s := by
  intro L; induction L with
  | nil =>
    intro un z1 s_cur s hr
    simp only [List.nil_append] at hr
    rcases hr with ⟨sm, ⟨hs1, rfl, rfl⟩ | ⟨hpos, hs1, h0, rfl⟩⟩
    · exact ⟨false, 0, s_cur, rfl, ⟨rfl, rfl⟩, hs1⟩
    · exact ⟨true, 0, s_cur, by simp only [Bool.toNat_true]; omega, ⟨rfl, rfl⟩, hs1⟩
  | cons u us ihp =>
    intro un z1 s_cur s hr
    rcases hr with ⟨sm, ⟨hsu, htr_u⟩ | ⟨hpos, hsu, htr_u⟩⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp un z1 sm s htr_u
      exact ⟨isU1, u_prev, s_prev, hu_eq, ⟨sm, Or.inl ⟨hsu, htr_p⟩⟩, hst1⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp (un - 1) z1 sm s htr_u
      exact ⟨isU1, u_prev + 1, s_prev, by omega, ⟨sm, Or.inr ⟨Nat.zero_lt_succ _, hsu, by simpa using htr_p⟩⟩, hst1⟩

lemma suffix_por_of_minN {nu_tot t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu_tot zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTraceN bop uop goal nu_tot ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (un_pfx nu_sfx : ℕ) (s : Finset ℕ),
      un_pfx + nu_sfx ≤ nu_tot →
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReachN bop uop un_pfx pfx s0 s →
      liveTraceN bop uop goal nu_sfx sfx s →
      livePorN bop uop goal nu_sfx (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx un_pfx nu_sfx s _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
    have mk_step : ∀ (isU2 : Bool) (nu_tl : ℕ) (s_next : Finset ℕ),
        isU2.toNat + nu_tl ≤ nu_sfx →
        liveStepN bop uop isU2 s z2 s_next →
        liveTraceN bop uop goal nu_tl sfx s_next →
        liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next ∧
        livePorN bop uop goal nu_tl z2 sfx s_next := by
      intro isU2 nu_tl s_next hnu2 hst2 htr_tl
      have hpor2 : liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next := by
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
          obtain ⟨isU1, u_prev, s_prev, hu_eq, hr_prev, hst1⟩ :=
            traceReachN_split_snoc prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
          rcases swap_or_shortenN hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
          · have hr_av : reachAvN bop uop prev_rev.reverse.length u_prev av0 s' :=
              reachAvN_subset_right (traceReachN_reachAvN hs0 hr_prev) hs'sub
            have htr_short : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) s' := by
              cases isU1 with
              | false => exact ⟨s_next, Or.inl ⟨hst_short, by simpa using htr_tl⟩⟩
              | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_short, by simpa using htr_tl⟩⟩
            have hb_tl : buildN bop uop goal (1 + sfx.length) (isU1.toNat + nu_tl) s' := by
              simpa [Nat.add_comm] using liveTraceN_to_buildN htr_short
            have hb_all : buildN bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu_tot av0 :=
              buildN_mono_nu (reachAvN_buildN hr_av hb_tl) (by omega)
            obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceN hb_all
            have hlt_t : zs'.length < t := by
              rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
            exact hmin_len zs' hlt_t s_w hs_w htr_w
          · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
            have htr_tail : liveTraceN bop uop goal (isU2.toNat + (isU1.toNat + nu_tl)) (z2 :: z1 :: sfx) s_prev := by
              have h1 : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) sm := by
                cases isU1 with
                | false => exact ⟨s_next, Or.inl ⟨hst_b, by simpa using htr_tl⟩⟩
                | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_b, by simpa using htr_tl⟩⟩
              cases isU2 with
              | false => exact ⟨sm, Or.inl ⟨hst_a, by simpa using h1⟩⟩
              | true => exact ⟨sm, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_a, by simpa using h1⟩⟩
            have htr_ys : liveTraceN bop uop goal nu_tot ys s0 :=
              liveTraceN_mono_nu (traceReachN_to_liveTraceN hr_prev htr_tail) (by omega)
            have hlen_ys : ys.length = t := by
              rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hlex : listLex ys full_zs := by
              have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
              rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
            exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
      have hreach' : traceReachN bop uop (un_pfx + isU2.toNat) (pfx ++ [z2]) s0 s_next := traceReachN_snoc hreach hst2
      have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
      have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
      have htl_por := ih (pfx ++ [z2]) (un_pfx + isU2.toNat) nu_tl s_next (by omega) heq' hlen hreach' htr_tl
      rw [hlast'] at htl_por
      exact ⟨hpor2, htl_por⟩
    rcases htr with ⟨s_next, ⟨hst2, htr_tl⟩ | ⟨hpos, hst2, htr_tl⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step false nu_sfx s_next (by simp) hst2 htr_tl
      exact ⟨s_next, Or.inl ⟨hp2, htlp⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step true (nu_sfx - 1) s_next (by simp; omega) hst2 htr_tl
      exact ⟨s_next, Or.inr ⟨hpos, hp2, htlp⟩⟩

theorem exists_min_porN {k nu : ℕ} {av0 : Finset ℕ} (h : buildN bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePorN bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceN h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceN bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_minN hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl, rfl⟩ htr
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


theorem liveTraceN_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceN (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildN (bopM M') (uopM M') (target &&& M') m nu av := by
  intro zs; induction zs with
  | nil =>
    intro nu s av htr hinv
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
    intro nu s av htr hinv
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih nu (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨hpos, a', ha', z &&& M', hz', hb'⟩)⟩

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


def reach1W (nb : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (nb : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nbw =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nbw) target)
                         (Nat.beq (Nat.lor a.tt nbw) target))))))
               nb)))))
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

def mkSufL (d : Bool) : List W → List ℕ
  | [] => []
  | _ :: tl =>
    let rest := mkSufL d tl
    match tl, rest with
    | [], _ => [0]
    | w2 :: _, s2 :: _ => Nat.lor (wsep d w2) s2 :: rest
    | _, [] => [0]

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  st (Nat.xor zlo zhi) fun zs1 =>
  st (Nat.land zlo zs1) fun zs0 =>
  st (Nat.lor (Nat.lor pmCut sufPost) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (revK mid post fun m => revK pre m fun r =>
          callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
        (Nat.beq baseZ m60))
      (Nat.ble (Nat.sub sz 1) maxNext))
    (st (Nat.sub pz0 a.c) fun pza =>
     st (Nat.sub pz0 b.c) fun pzb =>
     st (Nat.sub pza b.c) fun pzab =>
     (fun (ok0 okA okB okAB : Bool) =>
       Bool.rec (motive := fun _ => Bool) false
         (revK mid post fun m => revK pre m fun r =>
          (fun (nw : W) =>
           orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (nw :: r)) ok0)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (nw :: a :: r)) okA)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (nw :: b :: r)) okB)
                (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (nw :: a :: b :: r)) okAB))))
           ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩)
         (orB ok0 (orB okA (orB okB okAB))))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ m60) (Nat.ble (Nat.sub sz 1) maxNext))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sa) m60) (Nat.beq (Nat.land pza guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sb) m60) (Nat.beq (Nat.land pzb guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land pzab guard) guard) (Nat.ble (Nat.succ sz) maxNext)))
    (Nat.ble sz maxNext)

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
     st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
     st (Nat.lor x y) fun zc =>
     st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
       Bool.rec (motive := fun _ => Bool) false
         (bOneG m60 guard d maxNext sz next a b sa sb pmCut sufPost pre mid post isOr tt x y zc pz0)
         (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut sufPost pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem : List W) (sufs : List ℕ) (mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun b post ih sufs mid pmCut =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost sufsTl _ =>
          st (wsep d b) fun sb =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih sufsTl (b :: mid) (Nat.lor pmCut sb)) true
                (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post true))
              true
              (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post false))
        sufs)
    rem sufs mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a rest ih sufs pre preCut =>
      List.rec (motive := fun _ => Bool) false
        (fun _ sufsTl _ =>
          st (wsep d a) fun sa =>
            Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut sa)) true
              (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest sufsTl [] preCut))
        sufs)
    rem sufs pre preCut

def uOneG1 (m60 guard : ℕ) (maxNext sz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  st (Nat.xor m60 a.lo) fun zlo =>
  st (Nat.xor m60 a.hi) fun zhi =>
  st (Nat.land a.hi a.s1) fun zs0 =>
  st (Nat.lor (Nat.lor preCut0 sufPost0) zs0) fun baseZ0 =>
  st (Nat.sub pz0 a.c) fun pza =>
  (fun (ok0 okA : Bool) =>
    Bool.rec (motive := fun _ => Bool) false
      (revK pre post fun r =>
       (fun (nw : W) =>
         orB (Bool.rec (motive := fun _ => Bool) false (next0 tt pz0 (nw :: r)) ok0)
             (Bool.rec (motive := fun _ => Bool) false (next0 tt pza (nw :: a :: r)) okA))
         ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩)
      (orB ok0 okA))
    (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ0 m60) (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ0 a.s0) m60) (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))

def uOneL1 (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub pz a.c) fun pz0 =>
      Bool.rec (motive := fun _ => Bool) false
        (uOneG1 m60 guard maxNext sz next0 a preCut0 sufPost0 pre post tt pz0)
        (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)

def uOne1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL1 cell m60 guard maxNext sz pz next0 ws a preCut0 sufPost0 pre post tt)
      (porOk1 ls a.tt tt)

def uAux1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a post ih sufs pre preCut0 =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost0 sufsTl _ =>
          Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut0 a.s0)) true
            (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 sufPost0 pre post))
        sufs)
    rem sufs pre preCut0

def step1F (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls pz next1 ws ws (mkSufL true ws) [] 0)
                 (uAux1 cell m60 guard maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0))
            (Bool.rec (motive := fun _ => Bool) false
              (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          nb)

def nopt1F (cell target ngoal m60 guard : ℕ) : ℕ → Bool → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
        (fun nb _ _ ws => reach1W nb target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
            (fun nb _ _ ws => reach2W nb cell target ngoal ws)
            (fun k2 _ => step1F cell target m60 guard (Nat.succ (Nat.succ k2)) (ih false) (ih true))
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


def kidsU1One (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ0 := Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60 then [⟨tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨tt, pza, nw :: a :: r⟩] else [])

def kidsU1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU1 cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)


lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem mkSufL_spec (d : Bool) : ∀ ws : List W,
    mkSufL d ws = match ws with | [] => [] | _ :: tl => ncuts d tl :: mkSufL d tl := by
  intro ws; induction ws with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons w2 tl2 =>
      conv_lhs => unfold mkSufL
      simp only [ih]; rfl

lemma bool_guard4 (c0 c1 c2 c3 r0 r1 r2 r3 : Bool) :
    ((c0 || (c1 || (c2 || c3))) && ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3))))) =
    ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3)))) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp

lemma bool_guard2 (c0 c1 r0 r1 : Bool) :
    ((c0 || c1) && ((c0 && r0) || (c1 && r1))) = ((c0 && r0) || (c1 && r1)) := by
  cases c0 <;> cases c1 <;> simp

lemma ble_succ_of_false {a b : ℕ} (h : Nat.ble a b = false) : Nat.ble (Nat.succ a) b = false := by
  cases h2 : Nat.ble (Nat.succ a) b
  · rfl
  · exfalso
    have h1 := Nat.ble_eq.mp h2
    have h0 : a ≤ b := by omega
    rw [Nat.ble_eq.mpr h0] at h
    exact Bool.noConfusion h

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post isOr =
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
      cases isFreshW cell (Nat.land a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.lor a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem (mkSufL d rem) mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    rw [mkSufL_spec d (b :: post)]
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (mkSufL d post) (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem (mkSufL d rem) pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    rw [mkSufL_spec d (a :: rest)]
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (mkSufL d rest) (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest (mkSufL d rest) [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post =
      (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next0 s.ls s.pz s.ws) := by
  unfold uOne1 uOneL1 uOneG1 kidsU1One
  simp only [st_eq, brec, revK_eq, orB_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases isFreshW cell (Nat.xor cell a.tt) ws
    · cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard <;> simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, List.any_cons, List.any_nil, Bool.or_false]
        rw [bool_guard2]; simp only [Bool.and_assoc]

theorem uAux1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux1 cell m60 guard maxNext sz ls pz next0 ws rem (mkSufL false rem) pre preCut0 =
        (kidsU1 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next0 s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    rw [mkSufL_spec false (a :: post)]
    change Bool.rec (motive := fun _ => Bool)
      (uAux1 cell m60 guard maxNext sz ls pz next0 ws post (mkSufL false post) (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post) = _
    rw [brec, ih, uOne1_eq]
    simp only [kidsU1, List.any_append]
    cases (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next0 s.ls s.pz s.ws) <;> simp

theorem step1F_eq (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (st0 : St) :
    step1F cell target m60 guard nk next0 next1 nb st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws ||
        if !nb || Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk)) then
          if Nat.beq (ncuts false st0.ws) m60 then
            (kidsBOuter cell m60 guard false (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)
          else false
        else
          (kidsBOuter cell m60 guard true (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next1 s.ls s.pz s.ws) ||
          (kidsU1 cell m60 guard (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)) := by
  unfold step1F
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux1_eq]
  congr 1
  cases nb
  · simp
  · cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

def kids1St (cell m60 guard nk : ℕ) (p : Bool × St) : List (Bool × St) :=
  let sz := lenW p.2.ws
  let maxNext := Nat.succ nk
  if !p.1 || Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false p.2.ws) m60 then
      (kidsBOuter cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))
    else []
  else
    (kidsBOuter cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (true, s)) ++
    (kidsU1 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))

theorem nopt1F_step_expandP (cell target ngoal m60 guard k2 : ℕ) (ps : List (Bool × St))
    (hgoal : ps.all (fun p => !isGoalW target p.2.ws) = true)
    (hkids : (ps.flatMap (kids1St cell m60 guard (Nat.succ (Nat.succ k2)))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    ps.all (fun p => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws) = true := by
  rw [List.all_eq_true] at hgoal hkids ⊢
  intro p hp
  have hg := hgoal p hp
  simp only [Bool.not_eq_true'] at hg ⊢
  change step1F cell target m60 guard (Nat.succ (Nat.succ k2))
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) false)
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) true)
    p.1 p.2.ls p.2.pz p.2.ws = false
  rw [step1F_eq, hg, Bool.false_or]
  have hall : ∀ q ∈ kids1St cell m60 guard (Nat.succ (Nat.succ k2)) p,
      nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws = false := by
    intro q hq
    have h1 := hkids q (List.mem_flatMap.mpr ⟨p, hp, hq⟩)
    simpa [Bool.not_eq_true'] using h1
  unfold kids1St at hall
  by_cases hc : (!p.1 || Nat.beq (lenW p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))) = true
  · simp only [hc, ↓reduceIte] at hall ⊢
    by_cases hm : Nat.beq (ncuts false p.2.ws) m60 = true
    · simp only [hm, ↓reduceIte] at hall ⊢
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_map.mpr ⟨s, hs, rfl⟩)) (by rw [htrue]; decide)
    · simp [hm]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hall ⊢
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (true, s) (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)

theorem nopt1F_step_expand (cell target ngoal m60 guard k2 : ℕ) (rs : List St)
    (hgoal : rs.all (fun s => !isGoalW target s.ws) = true)
    (hkids : (rs.flatMap (fun s => kids1St cell m60 guard (Nat.succ (Nat.succ k2)) (true, s))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    rs.all (fun s => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws) = true := by
  have h1 := nopt1F_step_expandP cell target ngoal m60 guard k2 (rs.map (fun s => (true, s)))
    (by simpa [List.all_map, Function.comp] using hgoal)
    (by simpa [List.flatMap_map, Function.comp] using hkids)
  simpa [List.all_map, Function.comp] using h1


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


lemma ncuts1_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTraceN_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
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

lemma ncuts0_of_liveN0 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_zero_mono (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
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

lemma ncuts0_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTraceN_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

theorem liveTraceN_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ), liveTraceN (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro nu s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro nu s htr hc
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
        obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih nu (insert z rest) htl ht_eq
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
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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


lemma disjPair_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_liveN hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTraceN_slack1_split hp zs nu (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W nb target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    · cases nb with
      | false => simp at hpos
      | true =>
        change insert z rest = {target} at htl
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have hr0 : rest = ∅ := by
          have hc := congrArg Finset.card htl
          rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
          exact Finset.card_eq_zero.mp (by omega)
        subst hr0
        have hzg : z = target := Finset.singleton_injective (by simpa using htl)
        subst hzg
        have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
        obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
        have hae : a = M ^^^ z := by
          have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
        simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W nb M target (M ^^^ target) ws = true := by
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
    have hcard_ws := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      have hex2 : ∃ isU1 isU2 s1 s2,
          isU1.toNat + isU2.toNat ≤ nb.toNat ∧
          liveStepN (bopM M) (uopM M) isU1 (ws.map W.tt).toFinset z1 s1 ∧
          liveStepN (bopM M) (uopM M) isU2 s1 z2 s2 ∧ s2 = {target} := by
        rcases h with ⟨s1, ⟨hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩ | ⟨hp1, hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩⟩
        · exact ⟨false, false, s1, s2, by simp, hs1, hs2, htl⟩
        · exact ⟨false, true, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, false, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, true, s1, s2, by cases nb <;> simp at hp1 hp2, hs1, hs2, htl⟩
      obtain ⟨isU1, isU2, s1, s2, hnu12, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩ := hex2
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
        cases isU1
        · rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases isU1 with
        | false =>
          exfalso; rcases hok1 with ⟨a, b, hab, rfl, _⟩
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        | true =>
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := (Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := fun u hu => by
            have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases isU2 with
          | false =>
            exfalso; rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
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
          | true =>
            cases nb <;> simp at hnu12
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases isU1 with
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          cases isU2 with
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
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
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          | true =>
            cases nb with
            | false => simp at hnu12
            | true =>
              rcases hok2 with ⟨u, rfl, hz2⟩
              have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
              have hz2_eq : z1 = M ^^^ target := by
                have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
                rw [← hu_eq] at h1
                have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases hz1_op with he | he
              · right; right; right; right; left; exact he.symm.trans hz2_eq
              · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        | true =>
          cases nb with
          | false => simp at hnu12
          | true =>
            cases isU2 with
            | true => simp at hnu12
            | false =>
              rcases hok1 with ⟨a, rfl, hz1⟩
              rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
              have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
              have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
              have hz1_uv : z1 = u ∨ z1 = v := by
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
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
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
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases isU1 with
        | true =>
          exfalso; rcases hok1 with ⟨a, rfl, _⟩
          have hrcard : rest1.card ≤ 1 := by
            cases isU2
            · rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases isU2 with
          | true =>
            exfalso; rcases hok2 with ⟨u, rfl, _⟩
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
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


def LaneInvN (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k nu pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u un : ℕ, ∃ av : Finset ℕ,
      un + nu ≤ 1 ∧
      reachAvN (bopM M_l) (uopM M_l) u un (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInvN_mono_nu {avM_fn : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {k nu1 nu2 pz : ℕ} {ws : List W}
    (h : LaneInvN avM_fn lanes k nu2 pz ws) (hle : nu1 ≤ nu2) :
    LaneInvN avM_fn lanes k nu1 pz ws := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨h62, u, un, av, hun, hr, hav, heq⟩ := h.2 l hl
  exact ⟨h62, u, un, av, by omega, hr, hav, heq⟩

lemma laneInvN_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k nu pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes k nu pz ws)
    (htr : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceN_proj_submat hsub_l ht0_l ht1_l zs nu (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvN_buildN hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildN_mono hb_all (by omega) hun)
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


lemma mem_kidsU1_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsU1One cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU1 cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU1, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU1, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInvN_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k nu pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) nu pz ws)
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
    LaneInvN avM_fn lanes k nu pz' cws ∧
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
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + nu ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, un, av, hun, reachAvN_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, un, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hun, reachAvN_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, un, av, hun, hr_av, ?_, ?_⟩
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
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInvN_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) 1 pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvN avM_fn lanes k 0 pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + 0 ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, un, av, by omega, reachAvN_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, un + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAvN_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, un, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', un', av', hun', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL1 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k ls pz : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes (k + 3) nb.toNat pz ws)
    (hpor : livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ (c : St) (nb' : Bool),
      (if !nb || Nat.beq ws.length (k + 4) then
         ncuts false ws = 2 ^ pairs.length - 1 ∧ nb' = false ∧
         c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) false (k + 3) ws.length ls pz ws ws [] 0
       else
         (nb' = true ∧ c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) true (k + 3) ws.length ls pz ws ws [] 0) ∨
         (nb' = false ∧ c ∈ kidsU1 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 3) ws.length ls pz ws ws [] 0)) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvN avM_fn lanes (k + 2) nb'.toNat c.pz c.ws ∧
        livePorN (bopM M) (uopM M) target nb'.toNat c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePorN_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvN_guard hL_ok hnd hwf hinv htr hle)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have hmem_chk : ∀ (nu_c : ℕ) (rest : Finset ℕ) (htl_tr : liveTraceN (bopM M) (uopM M) target nu_c zs' (insert z rest))
        (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hpor with ⟨s', ⟨⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩⟩
    · have htl_tr := livePorN_to_trace htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceN_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {nu_out : ℕ} {a b : W} {l0 l1 post : List W},
          nu_out ≤ nb.toNat →
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          livePorN (bopM M) (uopM M) target nu_out z zs' (insert z rest) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvN avM_fn lanes (k + 2) nu_out c.pz c.ws ∧
              livePorN (bopM M) (uopM M) target nu_out c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
        have htl_tr_out := livePorN_to_trace htl_por_out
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
        have hli := laneInvN_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (laneInvN_mono_nu hinv hnu_le) hge32 keepA keepB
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
        have hstep_inv' : LaneInvN avM_fn lanes (k + 2) nu_out cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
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
            exact hmem_chk nu_out rest htl_tr_out false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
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
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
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
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por_out⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
      · have hcut_ws : ncuts false ws = m60 := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => exact ncuts0_of_liveN0 hp hwf htr
            | true => simp at hnb0
          · exact ncuts0_of_liveN hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => simpa using htl_por
            | true => simp at hnb0
          · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : (insert z rest).card = zs'.length + 1 := by
              rw [Finset.card_insert_of_notMem hzr]; omega
            exact livePorN_tight_zero htl_por hclen
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun cws _ hwfc hfc =>
          ncuts0_of_liveN0 hp hwfc (hfc ▸ livePorN_to_trace htl_por0)
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
      · have hnb1 : nb = true := by
          cases nb with
          | false => simp at hmono
          | true => rfl
        subst hnb1
        have hne_len : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · exfalso; exact hmono (by simp [hb])
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
    · cases nb with
      | false => simp at hpos
      | true =>
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by simpa using htl_por
        have htl_tr0 := livePorN_to_trace htl_por0
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have htr_card := liveTraceN_card htl_tr0
        rw [Finset.card_insert_of_notMem hzr] at htr_card
        have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
        have hli := laneInvN_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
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
        have hcut0 : ncuts false cws = m60 := ncuts0_of_liveN0 hp hwfc (hfc ▸ htl_tr0)
        have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
          simp [r, ncuts_append]
        have hun : ⟨z, cpz, cws⟩ ∈ kidsU1One M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
          unfold kidsU1One
          have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
          have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
          have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
            simp [nw, hzeq]
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) =
              wsep false nw ||| ncuts false r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
          rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
          cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
          · left
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
            have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut0
            simp [hle_b, hcut_b]
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut0, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              change ((wsep false nw).testBit i || (ncuts false r).testBit i || (wsep false a).testBit i) =
                     ((wsep false nw).testBit i || ((wsep false a).testBit i || (ncuts false r).testBit i))
              cases (wsep false nw).testBit i <;> cases (ncuts false r).testBit i <;> cases (wsep false a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
            apply mem_kidsU1_app l0 [] 0 post ⟨z, cpz, cws⟩
            simpa [r] using hun
          rwa [← hws] at htmp
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        exact ⟨⟨z, cpz, cws⟩, false, by simp [hne_cap, hmem_un, m60, gd], zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por0⟩

theorem nopt1F_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1)) :
    ∀ (k : ℕ) (nb : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes k nb.toNat pz ws →
      livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nb ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nb ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [nopt1F, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nb ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nb ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePorN_to_trace hpor) hle
      | succ k =>
        intro nb ls pz zs ws hnd hwf hinv hpor hle
        change step1F M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ls pz ws = true
        have hst := step1F_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right
          obtain ⟨c, nb', hmem, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL1 hp hL_ok hnd hwf hinv hpor hle hg
          simp only [lenW_eq]
          by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
          · simp only [hmono, ↓reduceIte] at hmem ⊢
            obtain ⟨hcut_ws, rfl, hcb⟩ := hmem
            have hcb_eq : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true := Nat.beq_eq.mpr hcut_ws
            simp only [hcb_eq, ↓reduceIte, List.any_eq_true]
            exact ⟨c, hcb, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
          · simp only [hmono, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at hmem ⊢
            rcases hmem with ⟨rfl, hcb⟩ | ⟨rfl, hcu⟩
            · left; exact ⟨c, hcb, ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · right; exact ⟨c, hcu, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩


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
def TARGET_FULL : ℕ := 6594475654

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)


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
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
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


def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def notCountL (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length

lemma notCountL_eq_notCount (C : Circuit) : notCountL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountL PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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

theorem to_buildNM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (notCountL gs) av := by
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
    have hnc_le : notCountL gs ≤ notCountL (g :: gs) := by
      unfold notCountL; rw [List.filter_cons]; split_ifs <;> simp
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) hnc_le)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have hnc_succ : notCountL (g :: gs) = notCountL gs + 1 := by
        unfold notCountL; rw [List.filter_cons, if_pos (by simp [isNotOp, hnot])]; simp
      have hsub : notCountL (g :: gs) - 1 = notCountL gs := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz,
        hsub.symm ▸ ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (6594475654 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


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


theorem permGateWord_buildN (xs : List (Nat × Nat)) (m g : Nat) (k nu : Nat) (s : Finset Nat) :
    buildN (bopM m) (uopM m) g k nu s →
    buildN (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k nu (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing nu s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hpos,a,ha,z,hz,next⟩)
    · exact Or.inl (ih nu s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih nu _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨hpos, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih (nu - 1) _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avMA M A)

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
  fun hb => h' (buildN_subset hb (avMA_mono h))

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
    ¬ livePorN (bopM M) (uopM M) (TARGET_FULL &&& M) 1 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_porN hb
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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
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
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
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
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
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
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))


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
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem subRefuteFrom_mono_k {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2)
    (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 :=
  fun hb => h (buildN_mono hb hle (le_refl 1))

theorem rootFree_req_mono {M K : ℕ} {A req req' : List ℕ}
    (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req :=
  fun zs S hle hS hreq hpor =>
    h zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (buildN_subset (buildN_mono (liveTraceN_to_buildN (livePorN_to_trace hpor)) hle (le_refl 1)) hS)

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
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
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'

theorem prove_exactRootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hSingle : okRoot m60 guard binit K inpw = true →
      !nopt1F M target ngoal m60 guard K true 0 (Nat.sub binit (sumC inpw)) inpw = true) :
    RootFree M A K A := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_eq : l = inpw := by
    apply List.filter_eq_self.mpr
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hru := hreq u hu_in
    rw [hu_eq] at hru
    exact decide_eq_true hru
  have hwf_l : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have hl_fs : (inpw.map W.tt).toFinset = S := by
    rw [← hl_eq]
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
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (inpw.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : inpw.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hnd_inpw, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC inpw) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC inpw) inpw := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC inpw) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
  have hne : inpw.isEmpty = false := by
    cases hl : inpw
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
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
  have hok : okRoot m60 guard binit K inpw = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq inpw.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le h
      · rfl
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := hSingle hok
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC inpw) inpw = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem prove_exactRootKillS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hKill : !okRoot m60 guard binit K (mkInpwA M target lanes A) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun h => by rw [h] at hKill; exact Bool.noConfusion hKill)

theorem prove_exactRootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoot : ([⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩] : List St).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun _ => by simpa using hRoot)

theorem fullRootImpossible {K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (h : RootFree CELL_FULL (inpA m) K (inpA m)) (zs : List ℕ) (hk : zs.length ≤ K) :
    ¬ livePorN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  rw [← ht]
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

theorem fullRefute {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : ((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter
      (fun l => reqIn CELL_FULL [] l && okRoot m60 0 0 K l)).all
      (fun l => masks.any (fun m => l.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) hchk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp hcov l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp

theorem srM {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true) (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h h'
theorem srF (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k := subRefuteFrom_of_full am h
theorem srK {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2) (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 := subRefuteFrom_mono_k hle h
theorem srA {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem sOfA {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem trA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M') (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A') (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := transportA xs hM hT hA h
theorem rSp (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true) (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := rootFree_split w hA h1 h2
theorem rRm {M K : ℕ} {A req req' : List ℕ} (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req := rootFree_req_mono hsub h
theorem rSub {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) : RootFree M A K req := rootFree_of_subRefuteFrom req h
theorem sRF {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) : SubRefuteFrom M A K := subRefuteFrom_of_rootFree h

theorem bL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b ▸ h).1
theorem bR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b ▸ h).2
theorem bLL {a b c : Bool} (h : ((a && b) && c) = true) : a = true := bL (bL h)
theorem bLR {a b c : Bool} (h : ((a && b) && c) = true) : b = true := bR (bL h)
theorem bRL {a b c : Bool} (h : (a && (b && c)) = true) : b = true := bL (bR h)
theorem bRR {a b c : Bool} (h : (a && (b && c)) = true) : c = true := bR (bR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun a => Nat.land a M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

lemma mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, fun h => by simp [h] at h0, fun h => by simp [h] at h1⟩
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h)), Bool.eq_false_iff.mpr (fun h => h1 (Nat.beq_eq.mp h))⟩

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  (avList M A).all (fun x => (avList M' A').contains (permGateWord xs x))

theorem trAF {xs : List (ℕ × ℕ)} {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12⟩ := hchk
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT] at hb'
  apply h
  apply buildN_subset hb'
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_avList_iff_mem_avMA.mp (h12 x (mem_avList_iff_mem_avMA.mpr hx))

lemma maskList_nodup : ∀ (xs : List ℕ) (m : ℕ), xs.Nodup → (maskList xs m).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd
    unfold maskList
    split_ifs
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (maskList_sub xs (m / 2) x hmem), maskList_nodup xs (m / 2) hnd.2⟩
    · exact maskList_nodup xs (m / 2) hnd.2

def checkSingleKill (M_sub K_sub K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land M_sub CELL_FULL) M_sub &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) 0 &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) M_sub &&
  Nat.ble K ((A.filter (fun u => isFlatOn M_sub u)).length + K_sub)

theorem prove_exactRootSingleKill {M_sub K_sub K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hnd : INP_ALL.Nodup)
    (hKill : checkSingleKill M_sub K_sub K (inpA m) = true)
    (hL : SubRefuteFrom M_sub (inpA m) K_sub) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold checkSingleKill at hKill
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq] at hKill
  obtain ⟨⟨⟨hM_sub, ht0_b⟩, ht1_b⟩, hlen_ge⟩ := hKill
  have ht0 : TARGET_FULL &&& M_sub ≠ 0 := fun h => by simp [h] at ht0_b
  have ht1 : TARGET_FULL &&& M_sub ≠ M_sub := fun h => by simp [h] at ht1_b
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  intro zs S hzs_le hS_sub hreq hpor
  rw [ht] at hpor
  have hS_eq : S = (inpA m).toFinset := by
    ext x
    constructor
    · intro hx
      have hav := hS_sub hx
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
      rcases hav with ⟨⟨u, hu, rfl⟩, _, _⟩
      rw [(valid hu).1]; exact List.mem_toFinset.mpr hu
    · intro hx
      have hu := List.mem_toFinset.mp hx
      have hr := hreq x hu
      rwa [(valid hu).1] at hr
  subst hS_eq
  have htr := livePorN_to_trace hpor
  have hav_fs : ∀ t ∈ (inpA m).toFinset, inAvailM M_sub (avMA M_sub (inpA m)) (t &&& M_sub) := by
    intro t ht_in
    have hu := List.mem_toFinset.mp ht_in
    by_cases h0 : t &&& M_sub = 0
    · exact Or.inl h0
    · by_cases h1 : t &&& M_sub = M_sub
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc_le, hbm⟩ := liveTraceN_proj_submat hM_sub ht0 ht1 zs 1 (inpA m).toFinset (avMA M_sub (inpA m)) htr hav_fs
  have hnd_m : (inpA m).Nodup := maskList_nodup INP_ALL m hnd
  have hflt_eq : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)) =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).toFinset := by
    ext x; simp
  have hflt_card : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)).card =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).length := by
    rw [hflt_eq, List.toFinset_card_of_nodup (hnd_m.filter _)]
  have hmc_le_k : mc ≤ K_sub := by omega
  exact hL (buildN_mono hbm hmc_le_k (le_refl 1))

def genRootsGo (m60 guard K : ℕ) (req : List ℕ) (M : ℕ) :
    List W → List ℕ → ℕ → ℕ → ℕ → List W → List St
  | [], _, len, pz, cut1, acc =>
      Bool.rec (motive := fun _ => List St) []
        (let l := acc.reverse
         Bool.rec (motive := fun _ => List St) [] [⟨0, pz, l⟩]
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) true (disjPair m60 l) (Nat.beq len K))
             (Nat.beq (ncuts false l) m60)
             (Nat.beq len (K + 1))))
        (!acc.isEmpty && Nat.beq cut1 m60)
  | w :: ws, sufs, len, pz, cut1, acc =>
      List.rec (motive := fun _ => List St) []
        (fun suf sufsTl _ =>
          let om :=
            Bool.rec (motive := fun _ => List St)
              (Bool.rec (motive := fun _ => List St) []
                (genRootsGo m60 guard K req M ws sufsTl len pz cut1 acc)
                (Nat.beq (Nat.lor cut1 suf) m60))
              []
              (req.any (fun r => Nat.beq (Nat.land r M) w.tt))
          let incl :=
            Bool.rec (motive := fun _ => List St) []
              (stT (Nat.sub pz w.c) fun pz' =>
                Bool.rec (motive := fun _ => List St) []
                  (stT (Nat.lor cut1 w.s1) fun cut1' =>
                    Bool.rec (motive := fun _ => List St) []
                      (genRootsGo m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w :: acc))
                      (Nat.beq (Nat.lor cut1' suf) m60))
                  (Nat.beq (Nat.land pz' guard) guard))
              (Nat.ble (Nat.succ len) (K + 1))
          om ++ incl)
        sufs

def genRoots (m60 guard binit K : ℕ) (req : List ℕ) (M : ℕ) (inpw : List W) : List St :=
  genRootsGo m60 guard K req M inpw (mkSufL true inpw) 0 binit 0 []

lemma sumC_append (l1 l2 : List W) : sumC (l1 ++ l2) = sumC l1 + sumC l2 := by
  induction l1 with
  | nil => simp [sumC]
  | cons w ws ih => change w.c + sumC (ws ++ l2) = (w.c + sumC ws) + sumC l2; omega

lemma sumC_reverse (l : List W) : sumC l.reverse = sumC l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, sumC_append, ih]
    change sumC ws + (w.c + 0) = w.c + sumC ws; omega

lemma testBit_m60 (n r : ℕ) : (2 ^ n - 1).testBit r = decide (r < n) := by
  have h1 := Nat.testBit_two_pow_sub_one n r
  exact h1

lemma WWF_s1_lt {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) : w.s1.testBit r = false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  have hn : ¬ r < pairs.length := by omega
  simp [hn]

lemma ncuts_testBit_false_ge {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {d : Bool}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) :
    (ncuts d ws).testBit r = false := by
  rw [testBit_ncuts]
  simp only [List.any_eq_false]
  intro w hw
  have h1 := WWF_s1_lt (hwf w hw) r hr
  cases d
  · change ¬ (w.s0.testBit r = true)
    rw [(hwf w hw).hs0, Nat.testBit_land, h1, Bool.and_false]; decide
  · change ¬ (w.s1.testBit r = true)
    rw [h1]; decide

lemma ncuts_true_of_false {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (h : ncuts false ws = 2 ^ pairs.length - 1) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) h
    rw [hm, testBit_ncuts, List.any_eq_true] at hf
    obtain ⟨w, hw, hws0⟩ := hf
    rw [testBit_ncuts, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true at hws0
    rw [(hwf w hw).hs0, Nat.testBit_land, Bool.and_eq_true] at hws0
    exact hws0.2
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]

lemma lor_ncuts_sublist_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {l1 l2 ws : List W} (hsub : l2.Sublist ws)
    (hwf1 : ∀ w ∈ l1, WWF M pairs lanes w) (hwfw : ∀ w ∈ ws, WWF M pairs lanes w)
    (hfull : ncuts true (l1 ++ l2) = 2 ^ pairs.length - 1) :
    Nat.lor (ncuts true l1) (ncuts true ws) = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  change ((ncuts true l1) ||| (ncuts true ws)).testBit r = _
  rw [Nat.testBit_lor]
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) hfull
    rw [hm, ncuts_append, Nat.testBit_lor, Bool.or_eq_true] at hf
    rcases hf with h1 | h2
    · rw [h1, Bool.true_or]
    · rw [testBit_ncuts, List.any_eq_true] at h2
      obtain ⟨w, hw, hwr⟩ := h2
      have hws : (ncuts true ws).testBit r = true := by
        rw [testBit_ncuts, List.any_eq_true]
        exact ⟨w, hsub.subset hw, hwr⟩
      rw [hws, Bool.or_true]
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf1 r hge, ncuts_testBit_false_ge hwfw r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]

lemma guard_prefix_mono {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K)
    {p q : List W} (hwf_p : ∀ w ∈ p, WWF M pairs lanes w) (hwf_q : ∀ w ∈ q, WWF M pairs lanes w)
    (hlen : (p ++ q).length ≤ K + 1)
    (hg : (packedBInit K lanes - sumC (p ++ q)) &&& packedGuard lanes.length = packedGuard lanes.length) :
    (packedBInit K lanes - sumC p) &&& packedGuard lanes.length = packedGuard lanes.length := by
  have hbi := packedBInit_props K lanes (by omega)
    (fun r hr => ⟨(hL_bnd r hr).1, by have := (hL_bnd r hr).2; omega⟩)
  have hwf_pq : ∀ w ∈ p ++ q, WWF M pairs lanes w := fun w hw => by
    rcases List.mem_append.mp hw with hp | hq
    · exact hwf_p w hp
    · exact hwf_q w hq
  have hsc_pq := sumC_props hwf_pq (by omega)
  have hsc_p := sumC_props hwf_p (by simp at hlen; omega)
  have hsub_pq := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC (p ++ q)) hbi.1 hsc_pq.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_pq.2 idx hidx).1]; have := (hsc_pq.2 idx hidx).2; omega)
  have hsub_p := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC p) hbi.1 hsc_p.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_p.2 idx hidx).1]; have := (hsc_p.2 idx hidx).2; simp at hlen; omega)
  rw [laneVal_guard_iff lanes.length _ hsub_pq.1] at hg
  rw [laneVal_guard_iff lanes.length _ hsub_p.1]
  intro idx hidx
  have h1 := hg idx hidx
  rw [hsub_pq.2 idx hidx, (hsc_pq.2 idx hidx).1] at h1
  rw [hsub_p.2 idx hidx, (hsc_p.2 idx hidx).1]
  have hle_sl : sumLaneC p idx ≤ sumLaneC (p ++ q) idx := by
    clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
    induction p with
    | nil => simp [sumLaneC]
    | cons w ws ih => simp only [List.cons_append, sumLaneC]; exact Nat.add_le_add_left ih _
  omega

lemma mem_genRootsGo_of_okRoot {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {req : List ℕ}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K) :
    ∀ (ws acc l2 : List W),
      l2.Sublist ws →
      ((acc.reverse ++ ws).map W.tt).Nodup →
      (∀ w ∈ acc.reverse ++ ws, WWF M pairs lanes w) →
      reqIn M req (acc.reverse ++ l2) = true →
      okRoot (2 ^ pairs.length - 1) (packedGuard lanes.length) (packedBInit K lanes) K (acc.reverse ++ l2) = true →
      (⟨0, packedBInit K lanes - sumC (acc.reverse ++ l2), acc.reverse ++ l2⟩ : St) ∈
        genRootsGo (2 ^ pairs.length - 1) (packedGuard lanes.length) K req M ws (mkSufL true ws)
          acc.length (packedBInit K lanes - sumC acc.reverse) (ncuts true acc.reverse) acc := by
  intro ws; induction ws with
  | nil =>
    intro acc l2 hsub _ hwf _ hok
    cases hsub
    simp only [List.append_nil] at hwf hok ⊢
    unfold okRoot at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok
    obtain ⟨⟨⟨⟨hne, hlen⟩, hgd⟩, hnc⟩, hdj⟩ := hok
    have hacc_ne : (!acc.isEmpty) = true := by
      cases acc with
      | nil => simp at hne
      | cons _ _ => rfl
    have hcut1 : ncuts true acc.reverse = 2 ^ pairs.length - 1 := by
      cases hlen_eq : acc.length.beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf hnc
    unfold genRootsGo
    have hcond1 : (!acc.isEmpty && Nat.beq (ncuts true acc.reverse) (2 ^ pairs.length - 1)) = true := by
      simp [hacc_ne, hcut1]
    have hcond2 : Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
        (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
        (Nat.beq acc.length (K + 1)) = true := by
      cases h1 : acc.length.beq (K + 1)
      · simp only [brec, Bool.false_eq_true, ↓reduceIte]
        cases h2 : acc.length.beq K
        · rfl
        · simp only [brec, ↓reduceIte]
          have hKeq : acc.length = K := Nat.beq_eq.mp h2
          simp [hKeq] at hdj; exact hdj
      · simp only [brec, ↓reduceIte]; simp [h1] at hnc; exact Nat.beq_eq.mpr hnc
    rw [hcond1]
    change (⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩ : St) ∈
      Bool.rec (motive := fun _ => List St) [] [⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩]
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
          (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
          (Nat.beq acc.length (K + 1)))
    rw [hcond2]
    exact List.mem_singleton_self _
  | cons w ws ih =>
    intro acc l2 hsub hnd hwf hreq hok
    have hwf_acc : ∀ x ∈ acc.reverse, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_left _ hx)
    have hwf_w : WWF M pairs lanes w := hwf w (List.mem_append_right _ (List.mem_cons_self))
    have hwf_ws : ∀ x ∈ ws, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hwf_l : ∀ x ∈ acc.reverse ++ l2, WWF M pairs lanes x := fun x hx => by
      rcases List.mem_append.mp hx with ha | hl
      · exact hwf_acc x ha
      · exact hwf x (List.mem_append_right _ (hsub.subset hl))
    have hok_u := hok
    unfold okRoot at hok_u
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok_u
    have hcut_full : ncuts true (acc.reverse ++ l2) = 2 ^ pairs.length - 1 := by
      have hnc := hok_u.1.2
      cases hlen_eq : (acc.length + l2.length).beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf_l hnc
    rw [mkSufL_spec true (w :: ws)]
    unfold genRootsGo
    simp only [List.mem_append]
    cases hsub with
    | cons _ hsub' =>
      left
      have hnot_req : req.any (fun r => Nat.beq (Nat.land r M) w.tt) = false := by
        cases hr_any : req.any (fun r => Nat.beq (Nat.land r M) w.tt)
        · rfl
        · exfalso
          obtain ⟨r, hr_in, hr_eq⟩ := List.any_eq_true.mp hr_any
          have hreq_all := List.all_eq_true.mp hreq r hr_in
          rw [List.contains_iff_mem] at hreq_all
          have hwt_eq : Nat.land r M = w.tt := Nat.beq_eq.mp hr_eq
          rw [hwt_eq] at hreq_all
          rw [List.map_append, List.nodup_append] at hnd
          obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
          rw [List.map_cons, List.nodup_cons] at hnd2
          rw [List.map_append, List.mem_append] at hreq_all
          rcases hreq_all with h_in_acc | h_in_l2
          · exact hdisj w.tt h_in_acc w.tt (List.mem_cons_self) rfl
          · exact hnd2.1 ((List.Sublist.map W.tt hsub').subset h_in_l2)
      have hsuf_ok : Nat.lor (ncuts true acc.reverse) (ncuts true ws) = 2 ^ pairs.length - 1 :=
        lor_ncuts_sublist_eq_m60 hsub' hwf_acc hwf_ws hcut_full
      simp only [hnot_req, hsuf_ok, Nat.beq_refl, brec, Bool.false_eq_true, ↓reduceIte]
      have hnd' : ((acc.reverse ++ ws).map W.tt).Nodup := by
        have hsub_all : (acc.reverse ++ ws).Sublist (acc.reverse ++ (w :: ws)) :=
          List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
        exact hnd.sublist (hsub_all.map W.tt)
      have hwf' : ∀ x ∈ acc.reverse ++ ws, WWF M pairs lanes x := fun x hx => by
        rcases List.mem_append.mp hx with ha | hw2
        · exact hwf_acc x ha
        · exact hwf_ws x hw2
      exact ih acc l2 hsub' hnd' hwf' hreq hok
    | cons_cons _ hsub' =>
      rename_i l2'
      right
      have hlen_succ : Nat.ble (Nat.succ acc.length) (K + 1) = true := by
        apply Nat.ble_eq.mpr
        have hl := hok_u.1.1.1.2
        simp only [List.length_append, List.length_reverse, List.length_cons] at hl
        omega
      have happ : (w :: acc).reverse ++ l2' = acc.reverse ++ (w :: l2') := by simp
      have hsum_w : sumC (w :: acc).reverse = sumC acc.reverse + w.c := by
        rw [List.reverse_cons, sumC_append]; change sumC acc.reverse + (w.c + 0) = _; omega
      have hpz_eq : Nat.sub (packedBInit K lanes - sumC acc.reverse) w.c =
          packedBInit K lanes - sumC (w :: acc).reverse := by
        rw [hsum_w]; exact Nat.sub_sub _ _ _
      have hwf_wacc : ∀ x ∈ (w :: acc).reverse, WWF M pairs lanes x := fun x hx => by
        rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
        rcases hx with ha | rfl
        · exact hwf_acc x ha
        · exact hwf_w
      have hwf_l2' : ∀ x ∈ l2', WWF M pairs lanes x := fun x hx => hwf_ws x (hsub'.subset hx)
      have hgd_pref : (packedBInit K lanes - sumC (w :: acc).reverse) &&& packedGuard lanes.length =
          packedGuard lanes.length := by
        apply guard_prefix_mono hK15 hL_bnd hwf_wacc hwf_l2'
        · rw [happ]; exact hok_u.1.1.1.2
        · rw [happ]; exact hok_u.1.1.2
      have hcut1_eq : Nat.lor (ncuts true acc.reverse) w.s1 = ncuts true (w :: acc).reverse := by
        rw [List.reverse_cons, ncuts_append]
        change (ncuts true acc.reverse) ||| w.s1 = (ncuts true acc.reverse) ||| (w.s1 ||| 0)
        simp
      have hsuf_ok : Nat.lor (ncuts true (w :: acc).reverse) (ncuts true ws) = 2 ^ pairs.length - 1 := by
        apply lor_ncuts_sublist_eq_m60 hsub' hwf_wacc hwf_ws
        rw [happ]; exact hcut_full
      simp only [hlen_succ, brec, ↓reduceIte, stT_eq, hpz_eq, land_eq, hgd_pref, Nat.beq_refl, hcut1_eq, hsuf_ok]
      have hnd' : (((w :: acc).reverse ++ ws).map W.tt).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using hnd
      have hwf' : ∀ x ∈ (w :: acc).reverse ++ ws, WWF M pairs lanes x := by
        simpa [List.reverse_cons, List.append_assoc] using hwf
      have hres := ih (w :: acc) l2' hsub' hnd' hwf' (by rw [happ]; exact hreq) (by rw [happ]; exact hok)
      simpa [happ] using hres

theorem prove_rootFreeG {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M inpw).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  have hchk0 := hchk
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := fun p hp => ⟨(hL_chk p hp).1.2, (hL_chk p hp).2⟩
  have hwf_all : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  apply coverByRoots hchk0 hL
  intro l hl zs hzs_le hpor'
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist inpw := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, binit - sumC l, l⟩ : St) ∈ genRoots m60 guard binit K req M inpw := by
    unfold genRoots
    rw [hm60, hguard, hbinit]
    have h1 := mem_genRootsGo_of_okRoot hK15 hL_bnd inpw [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, hguard, hbinit] using hok_l)
    simpa [sumC, ncuts] using h1
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => hwf_all w (hl_sub.subset hw)
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw.sublist (hl_sub.map W.tt)
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w (hl_sub.subset hw))
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, binit - sumC l, l⟩ hmem_gen
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem prove_rootFreeGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeG (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  subRefuteFrom_of_rootFree (prove_rootFreeGS hchk hL hRoots)

theorem prove_submatGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes INP_ALL)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  subRefute_of_all (prove_submatAGS hchk (fun p hp => subRefuteFrom_all (hL p hp)) hRoots)

theorem fullRefuteG {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : (genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL)).all
      (fun s => masks.any (fun m => s.ws.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  have hchkA := checkNodeA_mk (A := INP_ALL) hchk
  have hchk0 := hchkA
  unfold checkNodeA at hchkA
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchkA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, _⟩,
    hnd_inpw⟩, hwf_inpw⟩, _⟩, _⟩ := hchkA
  let pairs := mkPairs CELL_FULL TARGET_FULL (List.range NM)
  have hwf_all : ∀ w ∈ mkInpwA CELL_FULL TARGET_FULL [] INP_ALL, WWF CELL_FULL pairs [] w :=
    fun w hw => checkW_WWF (hwf_inpw w hw)
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots hchk0 ball_nil
  intro l hl zs hz hp
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, 0 - sumC l, l⟩ : St) ∈
      genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := by
    unfold genRoots
    have h1 := mem_genRootsGo_of_okRoot (lanes := []) hK15 (fun _ h => by cases h)
      (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, packedGuard, packedBInit] using hok_l)
    rw [hm60]
    simpa [sumC, ncuts, packedGuard, packedBInit] using h1
  have h := List.all_eq_true.mp hcov ⟨0, 0 - sumC l, l⟩ hmem_gen
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp

lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true := by decide +kernel
lemma fullInputNodup : INP_ALL.Nodup := by decide +kernel
abbrev L0 : List (ℕ × ℕ) := []
abbrev L2 := [(167772810,4)]
abbrev L4 := [(318844947,6)]
abbrev L7 : List (ℕ × ℕ) := []
abbrev L10 : List (ℕ × ℕ) := []
abbrev L12 := [(3194892,5),(20805,5),(49932,4)]
abbrev L15 := [(49932,4)]
abbrev L17 := [(318844947,6),(318846144,5)]
abbrev L20 := [(318846163,8),(822287424,6),(587345955,6)]
abbrev L26 := [(335545620,5),(5244180,5),(3146508,5),(443025024,6),(436209306,6)]
abbrev L28 := [(698784320,8),(596520995,8),(352408917,8),(5592405,8),(55616683200,9),(50176122880,9)]
abbrev L29 : List (ℕ × ℕ) := []
abbrev L31 := [(20805,5)]
abbrev L33 : List (ℕ × ℕ) := []
abbrev L35 : List (ℕ × ℕ) := []
abbrev L44 := [(119275527,7),(117440967,7),(184550080,5),(153354816,5),(117440960,5),(51118083,5),(3408704,5),(3407885,5),(2884288,5),(1835015,5),(51118272,5)]
abbrev L51 := [(1820,4)]
abbrev L53 := [(469763868,7),(218104653,7),(335545620,5),(83886405,5),(1820,4),(486539293,5)]
abbrev L55 := [(221512525,9)]
abbrev L65 := [(425985600,7),(323749056,7),(419432000,5),(184550080,5),(153354816,5),(51118272,5),(4981952,5),(2884288,5),(443025024,6)]
abbrev L67 := [(187433675,9)]
abbrev L78 := [(187432971,7),(184550091,7),(187432960,5),(184550080,5),(170394240,5),(167772810,5),(51118272,5),(51118083,5)]
abbrev L82 := [(187433675,9),(238551054,7),(117440967,7),(221512525,8)]
abbrev L85 := [(83906565,4)]
abbrev L87 := [(49932,4)]
abbrev L91 := [(234881934,6),(218104653,6),(184550091,6),(117440967,6)]
abbrev L94 := [(251659215,8),(184550080,5),(153354816,5),(51118272,5),(3146508,5),(2884288,5),(2359881,5),(910,5),(218104653,6)]
abbrev L100 := [(3461133,7),(54093,7),(3194892,5),(3146508,5),(1311045,5),(20805,5)]
abbrev L107 := [(221512525,9),(234881934,7),(119275527,7),(167772810,5),(51118083,5),(1835015,5),(910,5)]
abbrev L112 : List (ℕ × ℕ) := []
abbrev L114 := [(187433664,6)]
abbrev L116 := [(2396736,4)]
abbrev L120 := [(255590415,8),(251659215,8),(238551054,6),(221511693,6),(187433664,6),(187432971,6),(184550091,6),(117440967,6),(255591360,7),(119275968,5),(238551936,5),(221512512,5)]
abbrev L140 : List (ℕ × ℕ) := []
abbrev L142 := [(3408717,8)]
abbrev L144 := [(486541149,9)]
abbrev L145 := [(5506389,8)]
abbrev L146 := [(460064448,9)]
abbrev L147 := [(486541149,9)]
abbrev L148 := [(167772810,5),(51118083,5),(187432971,6),(184550091,6)]
abbrev L154 := [(119275527,6),(323747859,5)]
abbrev L159 := [(469763868,6),(425985600,6),(221511693,6),(218104653,6),(425985625,7),(289670208,4),(85196805,4),(6555200,4),(1820,4)]
abbrev L165 := [(117469191,6),(117440967,6)]
abbrev L167 := [(460064448,8),(494143325,9),(419432000,5),(352322880,5),(5506368,5),(4981952,5),(1365,5),(503318430,7),(391905303,7)]
abbrev L173 := [(528222175,11)]
abbrev L175 := [(119275527,7)]
abbrev L179 := [(187433675,9),(732692523,8),(721423083,8),(732695232,7)]
abbrev L180 := [(732695275,10)]
abbrev L181 := [(732871403,11)]
abbrev L183 := [(51118083,4)]
abbrev L185 := [(596379840,6)]
abbrev L187 := [(732695232,9)]
abbrev L189 := [(732871360,10)]
abbrev L197 := [(3461965,8),(9584676,5),(149796,5),(10918464,6)]
abbrev L201 := [(3461965,8),(57358,5),(28679,5)]
abbrev L205 : List (ℕ × ℕ) := []
abbrev L206 : List (ℕ × ℕ) := []
abbrev L208 := [(323825683,8),(443129856,6),(436314138,6),(426086425,6),(6656025,4)]
abbrev L210 := [(715827840,8),(704817834,8),(596520995,8),(352408917,8),(323825683,8),(318846163,8),(3461965,8),(783999022,9),(511303710,9),(14114165,9),(6125015,9),(971480640,9)]
abbrev L213 := [(732871360,10)]
abbrev L218 := [(469876764,7),(352407573,7),(221511693,7),(5591061,7),(3461133,7)]
abbrev L220 := [(1006882620,10)]
abbrev L221 := [(1022611260,11)]
abbrev L223 := [(54093,6)]
abbrev L225 := [(54093,6)]
abbrev L229 := [(318768339,6),(721423083,7)]
abbrev L231 : List (ℕ × ℕ) := []
abbrev L234 := [(374867328,4),(374865942,4)]
abbrev L236 := [(973082298,7)]
abbrev L243 := [(216372,6),(224694,7),(637689894,5),(369100182,5),(838864050,4),(637692288,4)]
abbrev L244 := [(771940398,7),(249660,7),(191406,7),(1040191422,8),(973319866,8),(906194358,8)]
abbrev L247 := [(184550091,6),(184594443,5)]
abbrev L249 := [(251659215,8),(234938382,6),(117469191,6),(54093,6),(184595147,7),(62415,7),(201375756,4),(184594443,5)]
abbrev L255 := [(255651855,9),(469876764,6),(352407573,6),(5591061,6),(460062747,7),(391905303,7)]
abbrev L259 := [(221511693,6),(54093,6),(201375756,4),(83906565,4),(221512512,5)]
abbrev L261 := [(494143325,9),(469876764,6),(5591061,6),(54093,6),(426088000,7),(221565773,8),(114716,4)]
abbrev L267 := [(460062747,7),(187478027,7)]
abbrev L269 := [(494143325,9),(494262109,10),(738377772,6),(620908581,6),(9850917,6),(216372,6),(183084,6),(971480640,8)]
abbrev L276 := [(255591375,10),(1040445374,10),(801042479,10),(788724719,10),(1039654781,11),(155686,5),(988286592,7),(971247168,7),(869010624,7),(771940398,7),(732695232,7),(732692523,7),(721423083,7),(654471207,7),(249660,7),(224694,7),(494143325,9)]
abbrev L286 : List (ℕ × ℕ) := []
abbrev L288 := [(486541149,9),(352408917,9),(5592405,9),(3461965,9),(494260253,10),(469876764,7),(54093,7),(335545620,5),(83886405,5),(3194892,5),(201375756,5)]
abbrev L330 := [(15032386432,5),(7516221440,5)]
abbrev L334 := [(2884288,5),(1835015,5)]
abbrev L338 := [(16110120960,9),(16110060480,9),(16106189760,9),(15036112896,6),(7516221888,6)]
abbrev L347 := [(3146508,5),(1311045,5)]
abbrev L348 := [(3461965,9),(9850917,7),(183084,7),(9584676,5),(149796,5),(11799405,7)]
abbrev L354 := [(486541149,9),(221512525,9),(469763868,7),(221511693,7),(218104653,7),(13897077,7),(11799405,7),(889195893,7)]
abbrev L355 := [(9850917,7)]
abbrev L357 := [(889412981,10),(766955565,10),(755161965,10),(11983725,10),(1039404925,11),(1022611260,11),(749912108,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb0 : ((((((checkTransportA [(33,34),(32,33),(31,33),(29,34),(27,28),(25,26),(23,32),(22,27),(21,26),(20,27),(19,25),(18,24),(17,30),(16,18),(15,24),(14,15),(13,15),(11,33),(10,21),(9,27),(8,25),(7,9),(6,15),(5,31),(4,19),(3,25),(2,7),(1,7),(0,13)] 167772810 910 INP_ALL INP_ALL) && (checkTransportA [(32,33),(31,32),(30,32),(25,26),(24,27),(20,21),(19,20),(18,20),(13,14),(12,15),(11,17),(10,16),(9,13),(8,15),(7,12),(6,14),(5,29),(4,28),(3,25),(2,27),(1,24),(0,26)] 318844947 436209306 (inpA 4091) (inpA 4093))) && ((checkTransportA [(34,35),(32,33),(31,33),(26,27),(25,26),(23,28),(22,29),(21,26),(20,25),(19,27),(18,24),(16,17),(14,15),(13,15),(8,9),(7,8),(5,10),(4,11),(3,8),(2,7),(1,9),(0,6)] 698784320 323825683 (inpA 4091) (inpA 4091)) && (checkTransportA [(34,35),(28,29),(22,23),(16,17),(10,11),(4,5)] 596520995 323825683 (inpA 4091) (inpA 4091)))) && (((checkTransportA [(32,33),(31,32),(30,32),(26,27),(25,26),(24,26),(19,20),(18,21),(13,14),(12,15),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,17),(4,16),(3,13),(2,15),(1,12),(0,14)] 3194892 20805 (inpA 4091) (inpA 4094)) && (checkTransportA [(30,32),(24,26),(18,20),(6,8),(5,17),(4,16),(3,15),(2,12),(1,13),(0,14)] 20805 20805 (inpA 4091) (inpA 4094))) && ((checkTransportA [(31,34),(30,31),(29,34),(25,28),(23,31),(22,24),(21,27),(20,26),(19,25),(18,19),(17,30),(16,18),(15,21),(14,20),(13,24),(12,18),(11,33),(10,15),(7,27),(6,21),(5,32),(4,14),(3,8),(1,26),(0,20)] 49932 1820 INP_ALL INP_ALL) && (checkTransportA [(33,34),(23,29),(22,27),(21,28),(20,26),(19,25),(18,24),(15,16),(9,10),(3,4)] 352408917 3461965 (inpA 4091) (inpA 4091))))) && ((((checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 5592405 3461965 (inpA 4091) (inpA 4091)) && (checkTransportA [(33,34),(32,33),(31,34),(29,33),(26,27),(25,28),(23,32),(22,26),(21,25),(20,26),(19,28),(18,24),(17,34),(16,22),(15,19),(14,28),(13,16),(12,18),(11,31),(10,19),(9,13),(8,25),(7,13),(6,12),(5,30),(4,18),(3,6),(2,24),(1,12)] 318846144 58254 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(33,34),(30,31),(28,29),(27,28),(22,23),(21,22),(18,19),(17,28),(16,27),(15,29),(14,26),(13,25),(12,24),(11,15),(10,17),(9,16),(8,14),(7,12),(6,13),(5,27),(4,29),(3,28),(2,26),(1,24),(0,25)] 822287424 436209306 (inpA 4091) (inpA 4093)) && (checkTransportA [(34,35),(32,33),(31,32),(30,32),(25,26),(24,27),(22,23),(20,21),(19,20),(18,20),(13,14),(12,15),(11,16),(10,17),(9,13),(8,15),(7,12),(6,14),(5,28),(4,29),(3,25),(2,27),(1,24),(0,26)] 587345955 436209306 (inpA 4091) (inpA 4093)))) && (((checkTransportA [(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)] 55616683200 855850227 (inpA 4091) (inpA 4091)) && (checkTransportA [(33,34),(32,34),(31,32),(30,32),(23,29),(22,26),(21,28),(20,24),(19,27),(18,25),(17,29),(16,24),(15,26),(14,25),(13,28),(12,27),(11,29),(10,27),(9,25),(8,28),(7,24),(6,26),(5,11),(4,9),(3,7),(2,10),(1,6),(0,8)] 335545620 20805 (inpA 4093) (inpA 4094))) && ((checkTransportA [(33,34),(32,34),(31,32),(30,32),(27,28),(26,28),(25,26),(24,26),(21,22),(20,21),(19,21),(18,19),(17,23),(16,18),(15,20),(14,19),(13,22),(12,21),(11,23),(10,21),(9,19),(8,22),(7,18),(6,20),(5,11),(4,9),(3,7),(2,10),(1,6),(0,8)] 5244180 20805 (inpA 4093) (inpA 4094)) && (checkTransportA [(32,33),(31,32),(30,32),(26,27),(25,26),(24,26),(17,23),(16,22),(15,20),(14,18),(13,21),(12,19),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,11),(4,10),(3,7),(2,9),(1,6),(0,8)] 3146508 20805 (inpA 4093) (inpA 4094)))))) && (((((checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(5,23),(4,22),(3,21),(2,20),(1,19),(0,18)] 443025024 436209306 (inpA 4093) (inpA 4093)) && (checkTransportA [(28,29),(22,23),(17,35),(16,34),(15,33),(14,32),(13,31),(12,30),(11,16),(10,17),(9,15),(8,14),(7,13),(6,12),(5,34),(4,35),(3,33),(2,32),(1,31),(0,30)] 50176122880 511182750 (inpA 4091) (inpA 4093))) && ((checkTransportA [(31,34),(29,32),(25,28),(23,34),(20,28),(19,22),(17,31),(16,19),(15,21),(14,25),(13,19),(12,18),(11,33),(10,15),(8,27),(7,21),(5,30),(4,12),(3,6),(2,24),(1,18)] 119275527 117469191 (inpA 4031) (inpA 4094)) && (checkTransportA [(33,34),(32,34),(30,32),(29,34),(26,28),(24,27),(23,33),(22,26),(21,26),(20,27),(19,25),(18,24),(17,31),(16,19),(15,25),(14,25),(12,14),(11,32),(10,20),(9,24),(8,26),(7,14),(6,8),(5,30),(4,18),(3,6),(2,24),(1,12),(0,6)] 117440967 54093 (inpA 4031) (inpA 4094)))) && (((checkTransportA [(30,32),(29,31),(24,26),(23,34),(19,28),(18,20),(17,33),(16,21),(13,27),(12,14),(11,32),(10,20),(9,14),(7,26),(6,8),(5,30),(4,18),(3,12),(2,6),(1,24),(0,6)] 184550080 50343939 (inpA 4031) (inpA 4094)) && (checkTransportA [(31,34),(29,34),(25,28),(23,32),(22,26),(19,26),(17,31),(16,25),(15,27),(14,19),(13,25),(12,24),(11,33),(10,15),(8,21),(7,27),(5,30),(4,12),(3,6),(2,18),(1,24)] 153354816 910 (inpA 4031) (inpA 4094))) && ((checkTransportA [(33,34),(32,34),(31,32),(30,32),(29,34),(26,28),(24,27),(23,33),(22,26),(21,26),(20,27),(19,24),(18,25),(17,31),(16,19),(15,26),(14,25),(13,26),(12,24),(11,32),(10,20),(9,14),(8,26),(7,24),(6,8),(5,30),(4,18),(3,12),(2,24),(1,6),(0,6)] 117440960 20805 (inpA 4031) (inpA 4094)) && (checkTransportA [(32,34),(31,33),(30,31),(29,34),(26,28),(25,27),(24,27),(23,33),(22,24),(20,27),(19,21),(17,32),(16,26),(15,24),(14,26),(13,20),(12,25),(11,31),(10,13),(9,18),(8,25),(7,19),(6,7),(5,30),(4,12),(3,6),(2,24),(1,18),(0,6)] 51118083 910 (inpA 4031) (inpA 4094))))) && ((((checkTransportA [(31,32),(30,32),(29,34),(25,26),(24,26),(23,31),(22,25),(19,20),(17,33),(16,27),(14,21),(13,14),(12,14),(11,32),(10,26),(9,14),(8,20),(7,18),(6,8),(5,30),(4,24),(3,12),(2,18),(1,6),(0,6)] 3408704 20805 (inpA 4031) (inpA 4094)) && (checkTransportA [(32,33),(31,33),(29,34),(26,27),(25,27),(23,31),(22,25),(19,20),(17,32),(16,26),(15,20),(14,20),(13,21),(12,18),(11,33),(10,27),(9,15),(8,21),(7,9),(6,12),(5,30),(4,24),(3,12),(2,18),(1,6)] 3407885 20805 (inpA 4031) (inpA 4094))) && ((checkTransportA [(33,34),(31,34),(30,32),(29,33),(27,28),(24,26),(23,34),(22,28),(21,25),(20,24),(19,22),(18,26),(17,31),(16,25),(15,19),(14,18),(13,19),(12,20),(11,32),(10,26),(9,14),(7,20),(6,8),(5,30),(4,24),(3,12),(2,6),(1,18),(0,6)] 2884288 50343939 (inpA 4031) (inpA 4094)) && (checkTransportA [(33,34),(32,33),(31,34),(29,32),(26,28),(25,27),(23,34),(22,28),(21,25),(20,27),(19,22),(18,24),(17,31),(16,25),(15,19),(14,21),(13,19),(12,18),(11,33),(10,27),(9,15),(8,9),(7,21),(6,12),(5,30),(4,24),(3,12),(2,6),(1,18)] 1835015 50343939 (inpA 4031) (inpA 4094)))) && (((checkTransportA [(32,34),(31,33),(29,34),(26,28),(23,33),(22,25),(20,27),(19,21),(17,32),(16,26),(15,25),(14,26),(13,20),(12,24),(11,31),(10,13),(9,19),(8,25),(7,19),(6,18),(5,30),(4,12),(3,6),(2,24),(1,18)] 51118272 910 (inpA 4031) (inpA 4094)) && (checkTransportA [(30,33),(24,27),(12,15),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 255591375 255591375 (inpA 3583) (inpA 4031))) && ((checkTransportA [(31,34),(30,34),(25,28),(24,28),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,24),(15,27),(14,26),(13,28),(12,25),(11,29),(10,25),(9,27),(8,26),(7,24),(6,28),(1,4),(0,4)] 469763868 54093 (inpA 4094) (inpA 4094)) && (checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 218104653 54093 (inpA 4094) (inpA 4094))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb1 : ((((((checkTransportA [(33,34),(31,34),(30,34),(23,29),(22,24),(21,28),(20,26),(19,27),(18,25),(17,29),(16,25),(15,24),(14,26),(13,28),(12,27),(11,29),(10,27),(9,25),(8,26),(7,24),(6,28),(3,4),(1,4),(0,4)] 335545620 20805 (inpA 4094) (inpA 4094)) && (checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 83886405 20805 (inpA 4094) (inpA 4094))) && ((checkTransportA [(33,34),(30,34),(27,28),(24,28),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,24),(15,28),(14,26),(13,25),(12,27),(11,29),(10,27),(9,24),(8,26),(7,25),(6,28),(3,4),(0,4)] 486539293 1885 (inpA 4094) (inpA 4094)) && (checkTransportA [(29,33),(23,34),(21,28),(17,31),(16,19),(15,25),(11,30),(10,18),(9,24),(7,12),(5,32),(4,20),(3,26),(1,14),(0,8)] 221512525 486541149 (inpA 3839) (inpA 4094)))) && (((checkTransportA [(32,34),(31,33),(26,28),(25,27),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,26),(15,25),(14,28),(13,27),(12,24),(5,11),(4,8),(3,7),(2,10),(1,9),(0,6)] 425985600 117469191 (inpA 4093) (inpA 4094)) && (checkTransportA [(33,34),(32,34),(27,28),(26,28),(21,22),(20,21),(17,23),(16,21),(15,20),(14,22),(13,19),(12,18),(9,10),(8,9),(5,11),(4,9),(3,8),(2,10),(1,7),(0,6)] 323749056 117469191 (inpA 4093) (inpA 4094))) && ((checkTransportA [(32,34),(31,33),(30,31),(26,28),(25,27),(24,27),(23,29),(22,28),(21,24),(20,26),(19,27),(18,25),(17,29),(16,26),(15,27),(14,28),(13,25),(12,24),(11,29),(10,26),(9,24),(8,28),(7,27),(6,25),(5,11),(4,8),(3,6),(2,10),(1,9),(0,7)] 419432000 910 (inpA 4093) (inpA 4094)) && (checkTransportA [(32,33),(31,33),(30,32),(26,27),(25,27),(24,26),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,25),(14,24),(13,26),(12,27),(11,29),(10,28),(9,24),(8,25),(7,27),(6,26),(5,11),(4,10),(3,6),(2,7),(1,9),(0,8)] 184550080 910 (inpA 4093) (inpA 4094))))) && ((((checkTransportA [(32,33),(31,33),(23,29),(22,28),(21,25),(20,27),(19,26),(18,24),(17,29),(16,28),(15,26),(14,25),(13,27),(12,24),(8,9),(7,8),(5,11),(4,10),(3,8),(2,7),(1,9),(0,6)] 153354816 50343939 (inpA 4093) (inpA 4094)) && (checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(5,11),(4,10),(3,9),(2,8),(1,7),(0,6)] 51118272 50343939 (inpA 4093) (inpA 4094))) && ((checkTransportA [(33,34),(32,34),(30,32),(27,28),(26,28),(24,26),(17,23),(16,20),(15,22),(14,18),(13,19),(12,21),(11,23),(10,21),(9,18),(8,22),(7,19),(6,20),(5,11),(4,9),(3,6),(2,10),(1,7),(0,8)] 4981952 910 (inpA 4093) (inpA 4094)) && (checkTransportA [(32,33),(30,32),(26,27),(24,26),(20,21),(18,20),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,23),(10,22),(9,18),(8,21),(7,19),(6,20),(5,11),(4,10),(3,6),(2,9),(1,7),(0,8)] 2884288 910 (inpA 4093) (inpA 4094)))) && (((checkTransportA [(32,34),(31,33),(30,33),(29,33),(26,28),(24,27),(23,30),(22,26),(21,25),(20,28),(19,24),(18,24),(17,34),(15,20),(14,16),(13,22),(12,28),(11,31),(10,20),(9,19),(8,13),(7,19),(6,25),(5,32),(4,14),(3,8),(2,14),(1,20),(0,26)] 187433675 460064448 (inpA 3967) (inpA 4093)) && (checkTransportA [(32,33),(30,31),(17,23),(16,22),(15,20),(14,21),(13,18),(12,19),(8,9),(6,7),(5,29),(4,28),(3,26),(2,27),(1,24),(0,25)] 187432971 117469191 (inpA 4079) (inpA 4094))) && ((checkTransportA [(32,33),(31,33),(30,31),(25,26),(24,27),(20,21),(19,21),(18,19),(13,14),(12,15),(11,17),(10,16),(9,14),(8,12),(7,15),(6,13),(5,29),(4,28),(3,26),(2,24),(1,27),(0,25)] 184550091 117469191 (inpA 4079) (inpA 4094)) && (checkTransportA [(32,33),(31,32),(30,32),(26,27),(25,27),(24,25),(19,20),(18,21),(17,29),(16,28),(15,24),(14,25),(13,26),(12,27),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,29),(4,28),(3,25),(2,27),(1,24),(0,26)] 187432960 910 (inpA 4079) (inpA 4094)))))) && (((((checkTransportA [(31,33),(30,32),(23,29),(22,28),(21,25),(20,24),(19,27),(18,26),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(7,9),(6,8),(5,29),(4,28),(3,25),(2,24),(1,27),(0,26)] 184550080 910 (inpA 4079) (inpA 4094)) && (checkTransportA [(32,33),(31,33),(30,31),(26,27),(25,27),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,25),(14,27),(13,24),(12,26),(11,29),(10,28),(9,24),(8,25),(7,26),(6,27),(5,29),(4,28),(3,26),(2,24),(1,27),(0,25)] 170394240 50343939 (inpA 4079) (inpA 4094))) && ((checkTransportA [(32,33),(31,33),(30,31),(25,26),(24,27),(20,21),(19,21),(18,19),(13,14),(12,15),(11,17),(10,16),(9,14),(8,12),(7,15),(6,13),(5,29),(4,28),(3,26),(2,24),(1,27),(0,25)] 167772810 50343939 (inpA 4079) (inpA 4094)) && (checkTransportA [(30,31),(24,25),(17,23),(16,22),(15,21),(14,20),(13,18),(12,19),(11,29),(10,28),(9,27),(8,26),(7,25),(6,24),(5,29),(4,28),(3,27),(2,26),(1,24),(0,25)] 51118272 50343939 (inpA 4079) (inpA 4094)))) && (((checkTransportA [(30,31),(17,23),(16,22),(15,21),(14,20),(13,18),(12,19),(6,7),(5,29),(4,28),(3,27),(2,26),(1,24),(0,25)] 51118083 50343939 (inpA 4079) (inpA 4094)) && (checkTransportA [(32,33),(31,32),(30,32),(26,27),(25,27),(24,25),(19,20),(18,21),(17,29),(16,28),(15,24),(14,25),(13,26),(12,27),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,29),(4,28),(3,25),(2,27),(1,24),(0,26)] 238551054 54093 (inpA 4079) (inpA 4094))) && ((checkTransportA [(31,33),(30,32),(23,29),(22,28),(21,25),(20,24),(19,27),(18,26),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(7,9),(6,8),(5,29),(4,28),(3,25),(2,24),(1,27),(0,26)] 117440967 54093 (inpA 4079) (inpA 4094)) && (checkTransportA [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 221512525 3461965 (inpA 4079) (inpA 4091))))) && ((((checkTransportA [(31,33),(29,34),(25,27),(23,33),(22,27),(19,21),(17,31),(16,25),(15,19),(14,20),(13,19),(12,18),(11,30),(10,24),(9,12),(7,18),(5,32),(4,26),(3,14),(1,20),(0,8)] 83906565 1820 INP_ALL INP_ALL) && (checkTransportA [(30,33),(24,27),(18,21),(11,17),(10,16),(9,12),(8,14),(7,13),(6,15),(0,3)] 234881934 117469191 INP_ALL INP_ALL)) && ((checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 218104653 54093 INP_ALL INP_ALL) && (checkTransportA [(32,33),(31,33),(30,31),(25,26),(24,27),(20,21),(19,21),(18,19),(13,14),(12,15),(11,17),(10,16),(9,14),(8,12),(7,15),(6,13),(5,29),(4,28),(3,26),(2,24),(1,27),(0,25)] 184550091 117469191 INP_ALL INP_ALL))) && (((checkTransportA [(31,33),(30,32),(23,29),(22,28),(21,25),(20,24),(19,27),(18,26),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(7,9),(6,8),(5,29),(4,28),(3,25),(2,24),(1,27),(0,26)] 117440967 54093 INP_ALL INP_ALL) && (checkTransportA [(32,33),(26,27),(17,23),(16,22),(15,20),(14,21),(13,19),(12,18),(5,11),(4,10),(3,8),(2,9),(1,7),(0,6)] 2359881 20805 (inpA 4093) (inpA 4094))) && ((checkTransportA [(32,33),(26,27),(20,21),(14,15),(5,11),(4,10),(3,8),(2,9),(1,7),(0,6)] 910 910 (inpA 4093) (inpA 4094)) && (checkTransportA [(30,33),(24,27),(12,15),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 3461133 54093 (inpA 4094) (inpA 4094))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb2 : ((((((checkTransportA [(31,33),(30,33),(25,27),(24,27),(19,21),(18,19),(13,15),(12,15),(11,23),(10,22),(9,19),(8,20),(7,18),(6,21),(1,3),(0,3)] 3194892 20805 (inpA 4094) (inpA 4094)) && (checkTransportA [(31,33),(30,33),(25,27),(24,27),(17,23),(16,22),(15,18),(14,20),(13,21),(12,19),(11,23),(10,22),(9,19),(8,20),(7,18),(6,21),(1,3),(0,3)] 3146508 20805 (inpA 4094) (inpA 4094))) && ((checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18)] 1311045 20805 (inpA 4094) (inpA 4094)) && (checkTransportA [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 221512525 3461965 (inpA 4094) (inpA 4094)))) && (((checkTransportA [(30,33),(24,27),(18,21),(11,17),(10,16),(9,12),(8,14),(7,13),(6,15),(0,3)] 234881934 117469191 (inpA 4094) (inpA 4094)) && (checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18)] 119275527 117469191 (inpA 4094) (inpA 4094))) && ((checkTransportA [(32,33),(30,33),(26,27),(24,27),(20,21),(18,21),(14,15),(12,14),(11,17),(10,16),(9,14),(8,12),(7,13),(6,15),(2,3),(0,3)] 167772810 50343939 (inpA 4094) (inpA 4094)) && (checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18)] 51118083 50343939 (inpA 4094) (inpA 4094))))) && ((((checkTransportA [(30,33),(24,27),(18,21),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 1835015 910 (inpA 4094) (inpA 4094)) && (checkTransportA [(32,33),(31,32),(30,32),(25,26),(24,27),(20,21),(19,21),(18,19),(17,23),(16,22),(15,18),(14,19),(13,20),(12,21),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,29),(4,28),(3,25),(2,27),(1,24),(0,26)] 255590415 251659215 INP_ALL INP_ALL)) && ((checkTransportA [(32,33),(31,32),(30,32),(26,27),(25,27),(24,25),(19,20),(18,21),(17,29),(16,28),(15,24),(14,25),(13,26),(12,27),(11,23),(10,22),(9,19),(8,21),(7,18),(6,20),(5,29),(4,28),(3,25),(2,27),(1,24),(0,26)] 238551054 54093 INP_ALL INP_ALL) && (checkTransportA [(30,33),(17,29),(16,28),(15,24),(14,26),(13,25),(12,27),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 221511693 54093 INP_ALL INP_ALL))) && (((checkTransportA [(32,33),(30,31),(17,23),(16,22),(15,20),(14,21),(13,18),(12,19),(8,9),(6,7),(5,29),(4,28),(3,26),(2,27),(1,24),(0,25)] 187432971 117469191 INP_ALL INP_ALL) && (checkTransportA [(29,34),(23,32),(22,26),(17,31),(16,25),(14,19),(11,33),(10,27),(8,21),(7,15),(5,30),(4,24),(3,6),(2,18),(1,12)] 2396736 910 INP_ALL INP_ALL)) && ((checkTransportA [(31,33),(25,27),(23,29),(22,28),(21,25),(20,26),(19,27),(18,24),(17,23),(16,22),(15,19),(14,20),(13,21),(12,18),(7,9),(1,3)] 119275968 3461952 INP_ALL INP_ALL) && (checkTransportA [(30,31),(24,25),(18,19),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,29),(10,28),(9,27),(8,26),(7,24),(6,25),(0,1)] 238551936 3461952 INP_ALL INP_ALL))))) && (((((checkTransportA [(17,29),(16,28),(15,27),(14,26),(13,25),(12,24)] 221512512 3461952 INP_ALL INP_ALL) && (INP_ALL.all (fun a => a == 63 || (inpA 4094).contains a))) && (([63,4032,1056964608,1090785345,2181570690,4363141380,8726282760].all (fun r => (63 :: [4032,1056964608,1090785345,2181570690,4363141380,8726282760]).contains r)) && (INP_ALL.all (fun a => a == 4032 || (inpA 4093).contains a)))) && ((([4032,1056964608,1090785345,2181570690,4363141380,8726282760].all (fun r => (4032 :: [1056964608,1090785345,2181570690,4363141380,8726282760]).contains r)) && (INP_ALL.all (fun a => a == 1056964608 || (inpA 4079).contains a))) && (([1056964608,1090785345,2181570690,4363141380,8726282760].all (fun r => (1056964608 :: [1090785345,2181570690,4363141380,8726282760]).contains r)) && (INP_ALL.all (fun a => a == 1090785345 || (inpA 4031).contains a))))) && (((([1090785345,2181570690,4363141380,8726282760].all (fun r => (1090785345 :: [2181570690,4363141380,8726282760]).contains r)) && (INP_ALL.all (fun a => a == 2181570690 || (inpA 3967).contains a))) && (([2181570690,4363141380,8726282760].all (fun r => (2181570690 :: [4363141380,8726282760]).contains r)) && (INP_ALL.all (fun a => a == 4363141380 || (inpA 3839).contains a)))) && ((([4363141380,8726282760].all (fun r => (4363141380 :: [8726282760]).contains r)) && (INP_ALL.all (fun a => a == 8726282760 || (inpA 3583).contains a))) && (([8726282760].all (fun r => (8726282760 :: []).contains r)) && (checkSingleKill 255591375 9 13 (inpA 4095))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb3 : ((((((checkSingleKill 3461965 8 13 (inpA 4094)) && (checkSingleKill 460064448 8 13 (inpA 4093))) && ((checkSingleKill 255591375 9 13 (inpA 4087)) && (checkSingleKill 187433675 8 13 (inpA 4079)))) && (((checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)] 13962105664 3461965 (inpA 4063) (inpA 4094)) && (checkSingleKill 13962105664 8 13 (inpA 4063))) && ((checkSingleKill 255591375 9 13 (inpA 4031)) && (checkSingleKill 187433675 8 13 (inpA 3967))))) && ((((checkSingleKill 221512525 8 13 (inpA 3839)) && (checkSingleKill 255591375 9 13 (inpA 3583))) && ((checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 3408717 5506389 (inpA 3575) (inpA 3063)) && (checkTransportA [(29,33),(23,34),(21,28),(17,31),(16,19),(15,25),(11,30),(10,18),(9,24),(7,12),(5,32),(4,20),(3,26),(1,14),(0,8)] 486541149 221512525 (inpA 3055) (inpA 3575)))) && ((((inpA 3069).all (fun a => (inpA 4093).contains a)) && ((inpA 3070).all (fun a => (inpA 4094).contains a))) && ((checkTransportA [(32,34),(29,30),(26,28),(23,33),(20,22),(18,27),(17,32),(15,20),(14,16),(12,26),(11,31),(10,13),(9,19),(8,10),(6,25),(5,34),(4,16),(3,22),(2,4),(1,10),(0,28)] 460064448 187433675 (inpA 3071) (inpA 4094)) && (checkTransportA [(31,34),(30,34),(25,28),(24,28),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,24),(15,27),(14,26),(13,28),(12,25),(11,29),(10,25),(9,27),(8,26),(7,24),(6,28),(1,4),(0,4)] 469763868 54093 INP_ALL INP_ALL))))) && (((((checkTransportA [(32,34),(31,33),(26,28),(25,27),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,26),(15,25),(14,28),(13,27),(12,24),(5,11),(4,8),(3,7),(2,10),(1,9),(0,6)] 425985600 117469191 INP_ALL INP_ALL) && (checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18)] 119275527 117469191 INP_ALL INP_ALL)) && ((checkTransportA [(33,34),(32,34),(31,32),(27,28),(26,27),(25,27),(23,29),(22,27),(21,25),(20,28),(19,26),(18,24),(17,23),(16,21),(15,19),(14,22),(13,20),(12,18),(8,9),(7,10),(5,11),(4,9),(3,7),(2,10),(1,8),(0,6)] 323747859 3461952 INP_ALL INP_ALL) && (checkTransportA [(32,33),(31,34),(30,31),(29,34),(26,27),(25,28),(23,33),(22,27),(20,21),(19,27),(18,26),(17,32),(16,18),(15,20),(14,20),(13,26),(12,19),(11,31),(10,24),(9,13),(8,19),(7,25),(6,7),(5,30),(4,6),(3,12),(2,18),(1,24),(0,6)] 425985625 391905303 INP_ALL INP_ALL))) && (((checkTransportA [(33,34),(32,34),(30,34),(29,33),(27,28),(24,26),(23,32),(22,26),(21,28),(20,28),(19,25),(18,24),(17,31),(16,25),(15,19),(14,16),(12,16),(11,30),(10,24),(9,18),(8,28),(7,12),(6,28),(5,34),(4,28),(3,22),(2,10),(1,16),(0,4)] 289670208 1820 INP_ALL INP_ALL) && (checkTransportA [(29,34),(23,33),(22,27),(17,31),(16,25),(15,19),(11,30),(10,24),(9,18),(7,12),(5,32),(4,26),(3,20),(1,14),(0,8)] 85196805 1820 INP_ALL INP_ALL)) && ((checkTransportA [(31,32),(30,31),(25,26),(24,25),(17,23),(16,22),(15,21),(14,19),(13,18),(12,20),(7,8),(6,7),(5,23),(4,22),(3,21),(2,18),(1,20),(0,19)] 6555200 1820 INP_ALL INP_ALL) && (checkTransportA [(32,34),(29,30),(26,28),(23,32),(20,22),(18,26),(17,33),(16,21),(14,16),(12,27),(11,31),(10,19),(9,13),(8,10),(6,25),(5,34),(4,22),(3,16),(2,4),(1,10),(0,28)] 419432000 50343939 (inpA 3071) (inpA 4094))))) && ((((checkTransportA [(31,34),(30,33),(29,33),(24,27),(23,31),(21,28),(19,22),(18,25),(17,30),(16,18),(15,24),(14,26),(13,28),(12,24),(11,32),(10,20),(9,14),(7,10),(6,26),(5,34),(4,22),(3,16),(2,10),(1,4),(0,28)] 352322880 20805 (inpA 3071) (inpA 4094)) && (checkTransportA [(33,34),(31,34),(30,31),(29,33),(27,28),(24,25),(23,31),(22,25),(21,22),(20,26),(19,28),(18,19),(17,30),(16,24),(15,18),(14,20),(13,22),(12,18),(11,32),(10,26),(9,14),(7,10),(6,20),(5,34),(4,28),(3,16),(2,10),(1,4),(0,22)] 5506368 20805 (inpA 3071) (inpA 4094))) && ((checkTransportA [(33,34),(32,34),(31,32),(30,33),(29,30),(26,27),(24,28),(23,33),(22,27),(21,28),(20,25),(19,26),(18,21),(17,31),(16,25),(15,28),(14,26),(13,28),(12,19),(11,32),(10,26),(9,14),(8,28),(7,8),(6,20),(5,34),(4,28),(3,16),(2,4),(1,10),(0,22)] 4981952 50343939 (inpA 3071) (inpA 4094)) && (checkTransportA [(33,34),(32,34),(31,32),(30,34),(29,33),(27,28),(24,25),(23,31),(22,25),(21,28),(20,24),(19,28),(18,26),(17,32),(16,26),(15,20),(14,28),(13,14),(12,24),(11,30),(10,24),(9,18),(8,28),(7,12),(6,28),(5,34),(4,28),(3,22),(2,10),(1,16),(0,4)] 1365 20805 (inpA 3071) (inpA 4094)))) && (((checkTransportA [(33,34),(31,34),(30,33),(29,32),(27,28),(25,28),(24,27),(23,30),(20,24),(19,21),(18,22),(17,31),(16,19),(15,22),(14,25),(13,22),(12,16),(11,34),(10,22),(9,16),(8,28),(7,10),(6,21),(5,33),(4,21),(3,15),(2,27),(1,9),(0,3)] 503318430 117469639 INP_ALL INP_ALL) && ((inpA 3071).all (fun a => a == 63 || (inpA 3070).contains a))) && (([63,4032,16515072,1056964608].all (fun r => (63 :: [4032,16515072,1056964608]).contains r)) && ((inpA 3071).all (fun a => a == 4032 || (inpA 3069).contains a))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb4 : (((((([4032,16515072,1056964608].all (fun r => (4032 :: [16515072,1056964608]).contains r)) && ((inpA 3071).all (fun a => a == 16515072 || (inpA 3063).contains a))) && (([16515072,1056964608].all (fun r => (16515072 :: [1056964608]).contains r)) && ((inpA 3071).all (fun a => a == 1056964608 || (inpA 3055).contains a)))) && ((([1056964608].all (fun r => (1056964608 :: []).contains r)) && (checkSingleKill 1073483775 11 13 (inpA 3071))) && ((checkTransportA [(34,35),(32,33),(30,31),(22,23),(20,21),(18,19),(16,17),(14,15),(12,13),(10,11),(8,9),(6,7),(5,28),(4,29),(3,26),(2,27),(1,24),(0,25)] 732692523 391905303 (inpA 4079) (inpA 4094)) && (checkTransportA [(34,35),(32,33),(31,33),(30,31),(25,26),(24,27),(22,23),(20,21),(19,20),(18,20),(17,22),(16,23),(15,20),(14,18),(13,21),(12,19),(11,16),(10,17),(9,14),(8,12),(7,15),(6,13),(5,28),(4,29),(3,26),(2,24),(1,27),(0,25)] 721423083 391905303 (inpA 4079) (inpA 4094))))) && ((((checkTransportA [(34,35),(32,35),(28,29),(26,29),(22,23),(20,23),(16,17),(14,17),(10,11),(8,11),(4,5),(2,5)] 732695232 255591360 INP_ALL INP_ALL) && ((inpA 2031).all (fun a => (inpA 4079).contains a))) && ((checkTransportA [(32,34),(31,33),(30,31),(29,34),(26,28),(25,27),(24,27),(23,33),(22,24),(20,27),(19,21),(17,32),(16,26),(15,24),(14,26),(13,20),(12,25),(11,31),(10,13),(9,18),(8,25),(7,19),(6,7),(5,30),(4,12),(3,6),(2,24),(1,18),(0,6)] 51118083 910 INP_ALL INP_ALL) && (checkTransportA [(5,11),(4,10),(3,9),(2,8),(1,7),(0,6)] 596379840 596377635 (inpA 2039) (inpA 2039)))) && (((checkTransportA [(31,33),(23,29),(22,28),(21,25),(20,26),(19,27),(18,24),(13,15),(7,9),(1,3)] 732695232 732695232 (inpA 2031) (inpA 2039)) && (checkTransportA [(31,33),(23,29),(22,28),(21,25),(20,26),(19,27),(18,24),(13,15),(7,9),(1,3)] 732871360 732871360 (inpA 2039) (inpA 2031))) && ((checkTransportA [(34,35),(32,33),(31,33),(30,31),(23,28),(22,29),(21,25),(20,27),(19,24),(18,26),(16,17),(14,15),(13,15),(12,13),(11,29),(10,28),(9,24),(8,25),(7,26),(6,27),(5,28),(4,29),(3,26),(2,24),(1,27),(0,25)] 715827840 323825683 (inpA 4091) (inpA 4091)) && (checkTransportA [(34,35),(32,33),(31,33),(30,31),(25,26),(24,27),(19,20),(18,21),(16,17),(14,15),(13,15),(12,13),(11,22),(10,23),(9,20),(8,18),(7,21),(6,19),(5,28),(4,29),(3,26),(2,24),(1,27),(0,25)] 704817834 323825683 (inpA 4091) (inpA 4091)))))) && (((((checkTransportA [(34,35),(28,29),(22,23),(11,16),(10,17),(9,15),(8,14),(7,13),(6,12),(4,5)] 783999022 511182750 (inpA 4091) (inpA 4093)) && (checkTransportA [(11,17),(10,16),(9,15),(8,14),(7,13),(6,12)] 511303710 511182750 (inpA 4091) (inpA 4093))) && ((checkTransportA [(34,35),(33,35),(32,35),(31,32),(30,32),(28,29),(27,29),(26,29),(25,26),(24,26),(21,23),(20,22),(19,20),(18,23),(15,17),(14,16),(13,14),(12,17),(11,22),(10,21),(9,19),(8,23),(7,18),(6,20),(5,16),(4,15),(3,13),(2,17),(1,12),(0,14)] 9584676 20805 (inpA 4091) (inpA 4094)) && (checkTransportA [(34,35),(33,35),(32,35),(31,32),(30,32),(28,29),(27,29),(26,29),(25,26),(24,26),(22,23),(21,23),(20,23),(19,20),(18,20),(15,17),(14,16),(13,14),(12,17),(10,11),(9,11),(8,11),(7,8),(6,8),(5,16),(4,15),(3,13),(2,17),(1,12),(0,14)] 149796 20805 (inpA 4091) (inpA 4094)))) && (((checkTransportA [(34,35),(30,31),(28,29),(24,25),(23,28),(22,29),(21,27),(20,26),(19,24),(18,25),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,17),(9,15),(8,14),(7,12),(6,13),(5,22),(4,23),(3,21),(2,20),(1,18),(0,19)] 10918464 436209306 (inpA 4091) (inpA 4093)) && (checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 14114165 11983725 (inpA 4091) (inpA 4091))) && ((checkTransportA [(32,33),(26,27),(20,21),(14,15),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,17),(4,16),(3,14),(2,15),(1,13),(0,12)] 57358 910 (inpA 4091) (inpA 4094)) && (checkTransportA [(32,33),(30,33),(26,27),(24,27),(20,21),(18,21),(11,17),(10,16),(9,12),(8,15),(7,13),(6,14),(5,17),(4,16),(3,14),(2,12),(1,13),(0,15)] 28679 910 (inpA 4091) (inpA 4094))))) && ((((checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 6125015 3994575 (inpA 4091) (inpA 4091)) && (checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,23),(4,22),(3,21),(2,20),(1,19),(0,18)] 443129856 436209306 (inpA 4091) (inpA 4093))) && ((checkTransportA [(11,17),(10,16),(9,15),(8,14),(7,13),(6,12)] 436314138 436209306 (inpA 4091) (inpA 4093)) && (checkTransportA [(34,35),(30,33),(28,29),(24,27),(16,17),(12,15),(11,22),(10,23),(9,18),(8,20),(7,19),(6,21),(4,5),(0,3)] 6656025 170601 (inpA 4091) (inpA 4091)))) && (((checkTransportA [(34,35),(33,34),(32,33),(31,33),(30,33),(27,29),(26,28),(25,29),(24,26),(23,26),(22,29),(21,28),(20,25),(19,24),(18,27),(16,17),(15,16),(14,15),(13,15),(12,15),(11,19),(10,20),(9,23),(8,18),(7,21),(6,22),(5,20),(4,23),(3,22),(2,19),(1,18),(0,21)] 971480640 460173339 (inpA 4091) (inpA 4091)) && ((inpA 2043).all (fun a => (inpA 4091).contains a))) && ((checkTransportA [(30,31),(18,19),(12,13),(11,29),(10,28),(9,27),(8,26),(7,24),(6,25),(0,1)] 732871360 732871360 (inpA 2045) (inpA 2031)) && (checkTransportA [(31,34),(30,34),(23,29),(22,24),(21,27),(20,26),(19,28),(18,25),(13,16),(12,16),(11,29),(10,25),(9,27),(8,26),(7,24),(6,28),(1,4),(0,4)] 469876764 54093 (inpA 4094) (inpA 4094))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb5 : ((((((checkTransportA [(33,34),(30,34),(23,29),(22,24),(21,28),(20,26),(19,25),(18,27),(15,16),(12,16),(11,29),(10,27),(9,24),(8,26),(7,25),(6,28),(3,4),(0,4)] 352407573 54093 (inpA 4094) (inpA 4094)) && (checkTransportA [(30,33),(17,29),(16,28),(15,24),(14,26),(13,25),(12,27),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 221511693 54093 (inpA 4094) (inpA 4094))) && ((checkTransportA [(33,34),(30,34),(27,28),(24,28),(21,22),(18,21),(15,16),(12,16),(11,23),(10,21),(9,18),(8,20),(7,19),(6,22),(3,4),(0,4)] 5591061 54093 (inpA 4094) (inpA 4094)) && (checkTransportA [(34,35),(33,34),(31,33),(30,33),(28,29),(27,28),(25,28),(24,29),(23,25),(22,29),(21,28),(20,26),(19,24),(18,27),(16,17),(15,16),(13,15),(12,15),(11,19),(10,23),(9,22),(8,20),(7,18),(6,21),(4,5),(3,4),(1,3),(0,3)] 1006882620 494260253 (inpA 4094) (inpA 4094)))) && ((((inpA 2046).all (fun a => (inpA 4094).contains a)) && (checkTransportA [(34,35),(30,33),(29,32),(28,29),(27,29),(24,27),(23,30),(22,35),(21,33),(20,24),(19,31),(18,35),(17,31),(16,19),(15,17),(14,25),(12,15),(11,35),(10,23),(9,11),(8,29),(7,17),(6,33),(5,33),(4,21),(3,9),(2,27),(1,15),(0,3)] 771940398 117469639 INP_ALL INP_ALL)) && ((checkTransportA [(31,35),(29,34),(25,29),(24,29),(23,30),(22,24),(21,33),(20,32),(19,35),(18,35),(17,33),(16,27),(13,21),(12,17),(11,35),(10,29),(9,17),(8,32),(7,23),(6,11),(5,32),(4,26),(3,14),(1,20),(0,8)] 249660 218157901 (inpA 2047) (inpA 4093)) && (checkTransportA [(34,35),(30,35),(28,29),(24,29),(22,23),(18,23),(16,17),(12,17),(10,11),(6,11),(4,5),(0,5)] 191406 62415 INP_ALL INP_ALL)))) && ((((checkTransportA [(33,34),(32,34),(31,32),(30,34),(23,29),(22,24),(21,28),(20,25),(19,27),(18,26),(17,29),(16,26),(15,24),(14,27),(13,28),(12,25),(11,29),(10,25),(9,26),(8,28),(7,24),(6,27),(5,29),(4,27),(3,25),(2,24),(1,26),(0,28)] 318768339 54093 INP_ALL INP_ALL) && (checkTransportA [(34,35),(32,33),(31,33),(30,31),(25,26),(24,27),(22,23),(20,21),(19,20),(18,20),(17,22),(16,23),(15,20),(14,18),(13,21),(12,19),(11,16),(10,17),(9,14),(8,12),(7,15),(6,13),(5,28),(4,29),(3,26),(2,24),(1,27),(0,25)] 721423083 391905303 INP_ALL INP_ALL)) && ((checkTransportA [(31,33),(30,32),(19,21),(18,20),(13,15),(12,14),(7,9),(6,8),(5,29),(4,28),(3,25),(2,24),(1,27),(0,26)] 1040191422 989859579 INP_ALL INP_ALL) && (checkTransportA [(34,35),(30,31),(28,29),(24,25),(22,23),(18,19),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,28),(10,29),(9,27),(8,26),(7,24),(6,25),(4,5),(0,1)] 374867328 9853248 INP_ALL INP_ALL))) && (((checkTransportA [(34,35),(32,34),(30,31),(28,29),(26,28),(22,23),(20,22),(18,19),(17,29),(16,28),(15,27),(14,26),(13,24),(12,25),(11,26),(10,29),(9,27),(8,28),(7,24),(6,25),(5,8),(4,11),(3,9),(2,10),(1,6),(0,7)] 374865942 9853248 INP_ALL INP_ALL) && (checkTransportA [(32,35),(31,34),(29,35),(28,29),(27,34),(26,31),(25,33),(24,30),(23,34),(22,28),(21,22),(20,25),(19,27),(18,24),(17,30),(16,24),(15,18),(14,15),(13,15),(11,33),(10,27),(9,21),(8,19),(7,9),(6,15),(5,31),(4,25),(3,19),(2,7),(1,7),(0,13)] 973082298 374867350 (inpA 2047) (inpA 4079))) && ((checkTransportA [(34,35),(33,34),(31,35),(30,35),(28,29),(27,28),(25,29),(24,29),(22,23),(21,22),(19,23),(18,23),(16,17),(15,16),(13,17),(12,17),(10,11),(9,10),(7,11),(6,11),(4,5),(3,4),(1,5),(0,5)] 216372 54093 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(30,35),(28,29),(27,28),(24,29),(22,23),(21,22),(18,23),(16,17),(15,16),(12,17),(10,11),(9,10),(6,11),(4,5),(3,4),(0,5)] 224694 62415 INP_ALL INP_ALL))))) && (((((checkTransportA [(34,35),(31,33),(30,32),(29,33),(28,30),(26,27),(24,25),(23,35),(22,23),(21,30),(20,29),(19,32),(18,31),(17,31),(16,19),(15,25),(14,25),(13,26),(12,13),(11,32),(10,20),(9,24),(8,26),(7,8),(6,14),(5,30),(4,18),(3,12),(2,24),(1,6),(0,12)] 637689894 3461952 INP_ALL INP_ALL) && (checkTransportA [(32,33),(30,32),(29,33),(26,27),(23,34),(21,28),(20,28),(18,20),(17,31),(16,19),(15,25),(14,25),(12,14),(11,32),(10,20),(9,24),(8,26),(7,14),(6,8),(5,30),(4,18),(3,6),(2,24),(1,12),(0,6)] 369100182 3461952 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(33,35),(32,35),(30,31),(28,29),(27,29),(26,29),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,27),(16,26),(15,29),(14,28),(13,25),(12,24),(11,28),(10,27),(9,26),(8,29),(7,24),(6,25),(5,16),(4,15),(3,14),(2,17),(1,12),(0,13)] 838864050 9853248 INP_ALL INP_ALL) && (checkTransportA [(30,31),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(12,13),(11,29),(10,28),(9,27),(8,26),(7,24),(6,25),(0,1)] 637692288 9853248 INP_ALL INP_ALL))) && (((checkTransportA [(30,33),(24,27),(18,21),(12,15),(6,9),(0,3)] 234938382 117469191 INP_ALL INP_ALL) && (checkTransportA [(33,34),(32,33),(31,33),(29,34),(27,28),(25,26),(23,32),(22,27),(21,26),(20,27),(19,25),(18,24),(17,33),(16,21),(15,27),(14,25),(13,15),(12,24),(11,30),(10,18),(9,24),(8,12),(7,12),(5,31),(4,19),(3,25),(2,13),(1,13),(0,7)] 184594443 58254 INP_ALL INP_ALL)) && ((checkTransportA [(30,33),(29,34),(24,27),(23,31),(22,25),(18,21),(17,30),(16,24),(13,18),(12,15),(11,33),(10,27),(9,15),(8,14),(7,21),(6,9),(5,32),(4,26),(3,14),(1,20),(0,8)] 201375756 1820 INP_ALL INP_ALL) && (checkTransportA [(30,33),(24,27),(12,15),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 255651855 251720655 INP_ALL INP_ALL)))) && ((((checkTransportA [(31,34),(30,34),(23,29),(22,24),(21,27),(20,26),(19,28),(18,25),(13,16),(12,16),(11,29),(10,25),(9,27),(8,26),(7,24),(6,28),(1,4),(0,4)] 469876764 54093 INP_ALL INP_ALL) && (checkTransportA [(33,34),(30,34),(23,29),(22,24),(21,28),(20,26),(19,25),(18,27),(15,16),(12,16),(11,29),(10,27),(9,24),(8,26),(7,25),(6,28),(3,4),(0,4)] 352407573 54093 INP_ALL INP_ALL)) && ((checkTransportA [(33,34),(30,34),(27,28),(24,28),(21,22),(18,21),(15,16),(12,16),(11,23),(10,21),(9,18),(8,20),(7,19),(6,22),(3,4),(0,4)] 5591061 54093 INP_ALL INP_ALL) && (checkTransportA [(32,33),(30,31),(20,21),(18,19),(14,15),(12,13),(8,9),(6,7),(5,29),(4,28),(3,26),(2,27),(1,24),(0,25)] 460062747 391905303 INP_ALL INP_ALL))) && (((checkTransportA [(34,35),(28,29),(22,23),(16,17),(10,11),(4,5)] 801042479 528347167 INP_ALL INP_ALL) && (checkTransportA [(34,35),(30,33),(28,29),(24,27),(16,17),(12,15),(11,22),(10,23),(9,18),(8,20),(7,19),(6,21),(4,5),(0,3)] 788724719 528347167 INP_ALL INP_ALL)) && ((checkTransportA [(32,34),(31,34),(30,34),(25,28),(24,26),(19,22),(18,20),(14,16),(13,16),(12,16),(11,29),(10,26),(9,27),(8,25),(7,24),(6,28),(5,23),(4,20),(3,21),(2,19),(1,18),(0,22)] 426088000 184595147 INP_ALL INP_ALL) && (checkTransportA [(11,17),(10,16),(9,15),(8,14),(7,13),(6,12)] 114716 1820 INP_ALL INP_ALL)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb6 : ((((((checkTransportA [(34,35),(31,35),(30,35),(28,29),(25,28),(24,25),(23,25),(22,24),(21,27),(20,26),(19,29),(18,28),(16,17),(13,17),(12,17),(11,28),(10,25),(9,27),(8,26),(7,24),(6,29),(4,5),(1,5),(0,5)] 738377772 54093 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,35),(30,35),(28,29),(27,28),(24,27),(23,27),(22,24),(21,29),(20,26),(19,25),(18,28),(16,17),(15,17),(12,17),(11,28),(10,27),(9,24),(8,26),(7,25),(6,29),(4,5),(3,5),(0,5)] 620908581 54093 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(33,35),(30,35),(28,29),(27,29),(24,29),(21,23),(18,22),(16,17),(15,17),(12,17),(11,22),(10,21),(9,18),(8,20),(7,19),(6,23),(4,5),(3,5),(0,5)] 9850917 54093 INP_ALL INP_ALL) && (checkTransportA [(34,35),(31,35),(30,35),(28,29),(25,29),(24,29),(22,23),(19,23),(18,23),(16,17),(13,17),(12,17),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 183084 54093 INP_ALL INP_ALL))) && (((checkTransportA [(30,33),(24,27),(12,15),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 187478027 184595147 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(32,33),(31,33),(30,33),(27,29),(26,28),(25,29),(24,26),(23,26),(22,29),(21,28),(20,25),(19,24),(18,27),(16,17),(15,16),(14,15),(13,15),(12,15),(11,19),(10,20),(9,23),(8,18),(7,21),(6,22),(5,20),(4,23),(3,22),(2,19),(1,18),(0,21)] 971480640 460173339 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(30,32),(29,32),(28,35),(27,33),(26,35),(25,31),(24,30),(23,33),(22,27),(20,23),(18,23),(17,31),(16,25),(15,19),(14,17),(12,17),(11,30),(10,24),(9,18),(8,35),(7,12),(6,35),(5,35),(4,29),(3,23),(2,11),(1,17),(0,5)] 155686 50343939 (inpA 2047) (inpA 4094)) && (checkTransportA [(32,35),(29,35),(28,29),(27,30),(26,34),(25,33),(24,31),(23,34),(22,28),(21,24),(20,22),(19,27),(18,25),(17,30),(16,24),(14,18),(12,15),(11,33),(10,27),(9,15),(8,21),(7,9),(6,13),(5,31),(4,25),(3,13),(2,19),(1,7),(0,1)] 988286592 374867350 (inpA 2047) (inpA 4079))))) && ((((checkTransportA [(34,35),(32,34),(31,33),(28,29),(26,29),(23,26),(22,29),(21,25),(20,28),(19,27),(18,24),(16,17),(14,16),(13,15),(10,11),(8,11),(5,8),(4,11),(3,7),(2,10),(1,9),(0,6)] 971247168 391905303 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(32,34),(28,29),(27,28),(26,28),(22,23),(21,22),(20,22),(16,17),(15,16),(14,16),(9,10),(8,11),(5,9),(4,11),(3,8),(2,10),(1,7),(0,6)] 869010624 391905303 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(32,33),(30,31),(22,23),(20,21),(18,19),(16,17),(14,15),(12,13),(10,11),(8,9),(6,7),(5,28),(4,29),(3,26),(2,27),(1,24),(0,25)] 732692523 391905303 INP_ALL INP_ALL) && (checkTransportA [(34,35),(29,32),(28,29),(27,29),(23,33),(22,35),(21,35),(20,27),(19,31),(18,30),(17,31),(16,19),(15,17),(14,25),(11,35),(10,23),(9,11),(8,29),(7,17),(6,30),(5,30),(4,18),(3,6),(2,24),(1,12)] 654471207 117469639 INP_ALL INP_ALL))) && ((((inpA 2047).all (fun a => a == 63 || (inpA 2046).contains a)) && ([63,4032,258048,16515072,1056964608].all (fun r => (63 :: [4032,258048,16515072,1056964608]).contains r))) && (((inpA 2047).all (fun a => a == 4032 || (inpA 2045).contains a)) && ([4032,258048,16515072,1056964608].all (fun r => (4032 :: [258048,16515072,1056964608]).contains r)))))) && ((((((inpA 2047).all (fun a => a == 258048 || (inpA 2043).contains a)) && ([258048,16515072,1056964608].all (fun r => (258048 :: [16515072,1056964608]).contains r))) && (((inpA 2047).all (fun a => a == 16515072 || (inpA 2039).contains a)) && ((inpA 2047).all (fun a => a == 1056964608 || (inpA 2031).contains a)))) && (((checkSingleKill 1073741823 12 13 (inpA 2047)) && (checkTransportA [(33,34),(23,29),(22,27),(21,28),(20,26),(19,25),(18,24),(15,16),(9,10),(3,4)] 352408917 3461965 (inpA 4094) (inpA 4094))) && ((checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 5592405 3461965 (inpA 4094) (inpA 4094)) && (checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12)] 201375756 49932 (inpA 4094) (inpA 4094))))) && ((((checkSingleKill 494262109 11 13 (inpA 4062)) && ((inpA 4062).all (fun a => (inpA 4094).contains a))) && ((checkSingleKill 3461965 8 13 (inpA 4030)) && ((inpA 4030).all (fun a => (inpA 4094).contains a)))) && (((checkSingleKill 460064448 8 13 (inpA 4029)) && ((inpA 4029).all (fun a => (inpA 4093).contains a))) && ((checkSingleKill 1073741823 12 13 (inpA 4027)) && ((inpA 4027).all (fun a => (inpA 4091).contains a))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb7 : ((((((checkSingleKill 255591375 9 13 (inpA 4023)) && ((inpA 4023).all (fun a => (inpA 4031).contains a))) && ((checkSingleKill 187433675 8 13 (inpA 4015)) && ((inpA 4015).all (fun a => (inpA 4079).contains a)))) && (((checkSingleKill 13962105664 8 13 (inpA 3999)) && ((inpA 3999).all (fun a => (inpA 4063).contains a))) && ((checkSingleKill 187433675 8 13 (inpA 3966)) && ((inpA 3966).all (fun a => (inpA 3967).contains a))))) && ((((checkSingleKill 187433675 8 13 (inpA 3965)) && ((inpA 3965).all (fun a => (inpA 3967).contains a))) && ((checkSingleKill 1073741823 12 13 (inpA 3963)) && ((inpA 3963).all (fun a => (inpA 4091).contains a)))) && (((checkSingleKill 187433675 8 13 (inpA 3959)) && ((inpA 3959).all (fun a => (inpA 3967).contains a))) && ((checkSingleKill 187433675 8 13 (inpA 3951)) && ((inpA 3951).all (fun a => (inpA 3967).contains a)))))) && (((((checkTransportA [(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)] 31632774976 494262109 (inpA 4063) (inpA 4094)) && (checkSingleKill 31632774976 11 13 (inpA 3935))) && (((inpA 3935).all (fun a => (inpA 4063).contains a)) && (checkSingleKill 3461965 8 13 (inpA 3838)))) && ((((inpA 3838).all (fun a => (inpA 4094).contains a)) && (checkSingleKill 221512525 8 13 (inpA 3837))) && (((inpA 3837).all (fun a => (inpA 3839).contains a)) && (checkSingleKill 1073741823 12 13 (inpA 3835))))) && (((((inpA 3835).all (fun a => (inpA 4091).contains a)) && (checkSingleKill 221512525 8 13 (inpA 3831))) && (((inpA 3831).all (fun a => (inpA 3839).contains a)) && (checkSingleKill 221512525 8 13 (inpA 3823)))) && ((((inpA 3823).all (fun a => (inpA 3839).contains a)) && (checkSingleKill 13962105664 8 13 (inpA 3807))) && (((inpA 3807).all (fun a => (inpA 4063).contains a)) && (checkSingleKill 3461965 8 13 (inpA 3582))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb8 : (((((((inpA 3582).all (fun a => (inpA 4094).contains a)) && (checkSingleKill 460064448 8 13 (inpA 3581))) && (((inpA 3581).all (fun a => (inpA 4093).contains a)) && (checkSingleKill 1073741823 12 13 (inpA 3579)))) && ((((inpA 3579).all (fun a => (inpA 4091).contains a)) && (checkSingleKill 3408717 7 13 (inpA 3575))) && ((checkSingleKill 187433675 8 13 (inpA 3567)) && ((inpA 3567).all (fun a => (inpA 4079).contains a))))) && ((((checkSingleKill 13962105664 8 13 (inpA 3551)) && ((inpA 3551).all (fun a => (inpA 4063).contains a))) && ((checkSingleKill 5592405 8 13 (inpA 3070)) && (checkSingleKill 460064448 8 13 (inpA 3069)))) && (((checkSingleKill 1073741823 12 13 (inpA 3067)) && ((inpA 3067).all (fun a => (inpA 4091).contains a))) && ((checkSingleKill 5506389 7 13 (inpA 3063)) && (checkSingleKill 486541149 8 13 (inpA 3055)))))) && (((((checkSingleKill 31632774976 10 13 (inpA 3039)) && ((inpA 3039).all (fun a => (inpA 4063).contains a))) && ((checkSingleKill 1006882620 9 13 (inpA 2046)) && (checkSingleKill 732871360 9 13 (inpA 2045)))) && (((checkSingleKill 1073741823 12 13 (inpA 2043)) && (checkSingleKill 732695232 8 13 (inpA 2039))) && ((checkSingleKill 732695232 8 13 (inpA 2031)) && (checkSingleKill 31632774976 11 13 (inpA 2015))))) && (((((inpA 2015).all (fun a => (inpA 4063).contains a)) && (checkSingleKill 494262109 11 13 (inpA 3998))) && (((inpA 3998).all (fun a => (inpA 4094).contains a)) && (checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(17,35),(16,34),(15,33),(14,32),(13,31),(12,30),(5,35),(4,34),(3,33),(2,32),(1,31),(0,30)] 15032386432 910 (inpA 4063) (inpA 4094)))) && (((checkTransportA [(29,35),(28,34),(27,30),(26,32),(25,31),(24,33),(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(17,35),(16,34),(15,33),(14,32),(13,31),(12,30),(11,17),(10,16),(9,12),(8,14),(7,13),(6,15),(5,35),(4,34),(3,30),(2,32),(1,31),(0,33)] 7516221440 910 (inpA 4063) (inpA 4094)) && (checkTransportA [(30,33),(24,27),(12,15),(11,23),(10,22),(9,18),(8,20),(7,19),(6,21),(0,3)] 16110120960 16106189760 (inpA 3935) (inpA 3935))) && ((checkTransportA [(30,32),(24,26),(18,20),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(6,8),(5,23),(4,22),(3,21),(2,18),(1,19),(0,20)] 2884288 910 (inpA 4087) (inpA 4094)) && (checkTransportA [(32,33),(30,33),(26,27),(24,27),(20,21),(18,21),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,23),(10,22),(9,18),(8,21),(7,19),(6,20),(5,23),(4,22),(3,20),(2,18),(1,19),(0,21)] 1835015 910 (inpA 4087) (inpA 4094))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb9 : ((((((inpA 3959).all (fun a => (inpA 4087).contains a)) && ((checkTransportA [(30,32),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,35),(22,34),(21,33),(20,30),(19,31),(18,32),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(6,8),(5,23),(4,22),(3,21),(2,18),(1,19),(0,20)] 16110060480 3933135 (inpA 3935) (inpA 3959)) && (checkTransportA [(32,33),(31,35),(29,31),(28,34),(27,31),(26,30),(25,33),(24,32),(23,28),(21,34),(20,34),(19,34),(18,20),(17,24),(16,18),(15,31),(14,32),(13,30),(12,31),(11,25),(10,19),(9,13),(8,31),(7,31),(6,32),(5,26),(4,20),(3,14),(2,8),(1,32),(0,2)] 15036112896 436209306 (inpA 3967) (inpA 4093)))) && ((checkTransportA [(33,35),(31,32),(29,33),(28,31),(27,32),(26,33),(25,34),(24,30),(23,28),(22,33),(21,34),(20,22),(19,31),(18,30),(17,27),(16,31),(15,33),(14,21),(13,15),(12,30),(11,25),(10,13),(9,31),(8,19),(7,13),(6,12),(5,24),(4,6),(3,30),(2,18),(1,12)] 7516221888 436209306 (inpA 3967) (inpA 4093)) && (((inpA 3935).all (fun a => (inpA 3967).contains a)) && (checkSingleKill 16110121920 10 13 (inpA 3934))))) && ((((inpA 3934).all (fun a => (inpA 3935).contains a)) && ((checkSingleKill 494262109 11 13 (inpA 3806)) && ((inpA 3806).all (fun a => (inpA 4094).contains a)))) && ((checkSingleKill 494262109 11 13 (inpA 3550)) && (((inpA 3550).all (fun a => (inpA 4094).contains a)) && (checkSingleKill 494262109 11 13 (inpA 3038)))))) && (((((inpA 3038).all (fun a => (inpA 4094).contains a)) && ((checkTransportA [(34,35),(33,35),(30,35),(28,29),(27,29),(24,29),(21,23),(18,22),(16,17),(15,17),(12,17),(11,22),(10,21),(9,18),(8,20),(7,19),(6,23),(4,5),(3,5),(0,5)] 9850917 54093 (inpA 4094) (inpA 4094)) && (checkTransportA [(34,35),(31,35),(30,35),(28,29),(25,29),(24,29),(22,23),(19,23),(18,23),(16,17),(13,17),(12,17),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 183084 54093 (inpA 4094) (inpA 4094)))) && ((checkTransportA [(34,35),(33,35),(31,35),(30,35),(28,29),(27,29),(25,29),(24,29),(22,23),(21,22),(19,23),(18,22),(16,17),(15,17),(13,17),(12,17),(11,22),(10,21),(9,19),(8,20),(7,18),(6,23),(4,5),(3,5),(1,5),(0,5)] 9584676 20805 (inpA 4094) (inpA 4094)) && ((checkTransportA [(34,35),(33,35),(31,35),(30,35),(28,29),(27,29),(25,29),(24,29),(22,23),(21,23),(19,23),(18,23),(16,17),(15,17),(13,17),(12,17),(10,11),(9,11),(7,11),(6,11),(4,5),(3,5),(1,5),(0,5)] 149796 20805 (inpA 4094) (inpA 4094)) && (checkTransportA [(33,34),(23,29),(22,27),(21,28),(20,26),(19,25),(18,24),(15,16),(9,10),(3,4)] 889412981 11983725 (inpA 4094) (inpA 4094))))) && (((checkTransportA [(34,35),(28,29),(22,23),(16,17),(10,11),(4,5)] 766955565 494260253 (inpA 4094) (inpA 4094)) && ((checkTransportA [(34,35),(30,33),(28,29),(24,27),(16,17),(12,15),(11,22),(10,23),(9,18),(8,20),(7,19),(6,21),(4,5),(0,3)] 755161965 494260253 (inpA 4094) (inpA 4094)) && (checkTransportA [(33,34),(27,28),(21,22),(15,16),(9,10),(3,4)] 13897077 11799405 (inpA 4094) (inpA 4094)))) && (((checkTransportA [(33,34),(23,29),(22,27),(21,28),(20,26),(19,25),(18,24),(15,16),(9,10),(3,4)] 889195893 11799405 (inpA 4094) (inpA 4094)) && (checkTransportA [(31,33),(30,33),(23,29),(22,28),(21,25),(20,26),(19,24),(18,27),(13,15),(12,15),(11,23),(10,22),(9,19),(8,20),(7,18),(6,21),(1,3),(0,3)] 749912108 9853285 (inpA 4094) (inpA 4094))) && ((checkSingleKill 1039654781 12 13 (inpA 2014)) && ((inpA 2014).all (fun a => (inpA 2046).contains a))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc0 : (((((checkNodeS 910 646 264 255 0 0 3 L0) && (checkNodeS 436209306 134219394 301989912 0xfffff 32 33 5 L2)) && ((checkNodeS 323825683 17641474 306184209 0x7ffffffff 32 33 7 L4) && (checkNodeS 20805 4100 16705 255 0 0 4 L7))) && (((checkNodeS 1820 1540 280 511 0 0 3 L10) && (checkNodeS 3461965 299524 3162441 0x7ffffffff 0x20820 0x238a2 7 L12)) && ((checkNodeS 58254 41606 16648 0x3ffff 32 32 4 L15) && (checkNodeS 318846163 16856194 301989969 0x7ffffffff 2080 2209 7 L17)))) && ((((checkNodeS 855850227 16987266 838862961 0xffffffffffffffff 0x20820 0x228a0 8 L20) && (checkNodeS 511182750 134743686 376439064 0x7fffffffffffffff 0x20820820 0x228a38e3 8 L26)) && ((checkNodeS CELL_FULL 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 0x924965965 13 L28) && (checkNodeS 117469191 16789510 100679681 0xfffff 0 0 6 L29))) && (((checkNodeS 54093 37380 16713 0xfffff 32 33 6 L31) && (checkNodeS 50343939 16789506 33554433 255 0 0 4 L33)) && ((checkNodeS 910 646 264 255 0 0 4 L35) && (checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820820 0x249249249249248a2 9 L44))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc1 : (((((checkNodeS 1885 1540 345 32767 32 32 4 L51) && (checkNodeS 486541149 150996484 335544665 0x7ffffffff 0x820820820 0x8e48e3861 8 L53)) && ((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 32 32 9 L55) && (checkNodeS 460064448 151783040 308281408 0x7ffffffff 0x20820820820820 0x228e38e38e3861 8 L65))) && (((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 32 32 9 L67) && (checkNodeS 187433675 151782018 35651657 0x7ffffffff 0x820820820820 0x8e38e38e3861 8 L78)) && ((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 0x820820 0x8628a0 9 L82) && (checkNodeS 117469191 16789510 100679681 0xfffff 32 33 5 L85)))) && ((((checkNodeS 54093 37380 16713 0xfffff 32 33 5 L87) && (checkNodeS 251659215 150995590 100663625 0xfffffffff 0x820820 0x861861 7 L91)) && ((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820 0x23924924924921 9 L94) && (checkNodeS 3461965 299524 3162441 0x7ffffffff 0x820820820 0x8e38e3861 8 L100))) && (((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820 0x249249228a0 9 L107) && (checkNodeS 187433664 151782016 35651648 0x3ffff 0 0 5 L112)) && ((checkNodeS 255591360 151782016 103809344 0xfffffffff 32 32 6 L114) && (checkNodeS 3461952 299520 3162432 0xfffff 32 32 4 L116))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc2 : (((((checkNodeS 255591375 151782022 103809353 0xffffffffffffffff 0x820820820820820820 0x9249228e38e38e3861 9 L120) && (checkNodeS 5506389 263172 5243217 0x3ffff 0 0 7 L140)) && ((checkNodeS 221512525 151257604 70254921 0x7ffffffff 32 32 8 L142) && (checkNodeS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 33 10 L144))) && (((checkNodeS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 34 10 L145) && (checkNodeS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 33 10 L146)) && ((checkNodeS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 33 10 L147) && (checkNodeS 187433675 151782018 35651657 0x7ffffffff 0x820820 0x8618a2 7 L148)))) && ((((checkNodeS 391905303 17563654 374341649 0x7ffffffff 2080 2144 6 L154) && (checkNodeS 494143325 151258628 342884697 0xfffffffffffffff 0x20820820820820 0x249249218a28a2 8 L159)) && ((checkNodeS 117469639 16789638 100680001 0xfffffffff 2080 2080 6 L165) && (checkNodeS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 0x238e5965965862 10 L167))) && (((checkNodeS 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 32 32 11 L173) && (checkNodeS 391905303 17563654 374341649 0x7ffffffff 32 32 7 L175)) && ((checkNodeS 732695275 151782018 580913257 0x7fffffffffffffff 0x820820 0x8a1860 9 L179) && (checkNodeS 732871403 151958146 580913257 0x7ffffffffffffffffffffffff 32 32 10 L180))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc3 : (((((checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12 L181) && (checkNodeS 596377635 17563650 578813985 0xfffff 32 33 5 L183)) && ((checkNodeS 732695232 151782016 580913216 0xfffffffff 32 34 8 L185) && (checkNodeS 732871360 151958144 580913216 0xfffffffffffffff 32 32 9 L187))) && (((checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 L189) && (checkNodeS 11983725 430596 11553129 0xfffffffffffffff 0x820820 0x8a38e0 8 L197)) && ((checkNodeS 3994575 832134 3162441 0x7fffffffffffffff 0x20820 0x238e0 8 L201) && (checkNodeS 426086425 151359488 274726937 0xfffffffff 0 0 5 L205)))) && ((((checkNodeS 170601 168448 2153 0xfffff 0 0 3 L206) && (checkNodeS 460173339 151891970 308281369 0x7fffffffffffffff 0x20820820 0x248a28a0 8 L208)) && ((checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38e4924924924 12 L210) && (checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 L213))) && (((checkNodeS 494260253 151359492 342900761 0x7fffffffffffffff 0x20820820 0x228a28a2 9 L218) && (checkNodeS 1022611260 134448644 888162616 0x7ffffffffffffffffffffff 32 32 10 L220)) && ((checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12 L221) && (checkNodeS 218157901 151032324 67125577 0xfffffffff 32 32 6 L223))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc4 : (((((checkNodeS 62415 45702 16713 0x7ffffffff 32 32 6 L225) && (checkNodeS 989859579 150996610 838862969 0x3fffffffffffff 2080 2081 7 L229)) && ((checkNodeS 9853248 397312 9455936 0x3ffff 0 0 3 L231) && (checkNodeS 374867350 525446 374341904 0x7ffffffff 2080 2210 6 L234))) && (((checkNodeS 973319866 134456962 838862904 0x7fffffffffffffff 32 32 7 L236) && (checkNodeS 906194358 205958 905988400 0x7fffffffffffffff 0x820820820 0x8e38a2821 7 L243)) && ((checkNodeS 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 0x820820820 0x8618628a2 9 L244) && (checkNodeS 184595147 151040642 33554505 0xffffffff 2080 2144 6 L247)))) && ((((checkNodeS 251720655 151040646 100680009 0x7fffffffffffffff 0x820820820820 0x8e48618a28a0 8 L249) && (checkNodeS 528347167 151891974 376455193 0xfffffffffffffffffffffffff 0x820820820 0x8a28e38e0 9 L255)) && ((checkNodeS 221565773 151294468 70271305 0xffffffffffffff 0x20820820 0x228e3861 7 L259) && (checkNodeS 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 0x20820820820 0x258628e38e0 9 L261))) && (((checkNodeS 460173339 151891970 308281369 0x7fffffffffffffff 2080 2080 7 L267) && (checkNodeS 1039654781 151492100 888162681 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a4924924821 10 L269)) && ((checkNodeS 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x239659659659659659e18a28a2 12 L276) && (checkNodeS 49932 33284 16648 511 0 0 4 L286))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc5 : ((((checkNodeS 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 0x20820820820820820 0x269a69a49218a28a2 11 L288) && (checkNodeS 16106189760 6442496640 9663693120 0x7ffffffff 2080 2275 8 L330)) && ((checkNodeS 3933135 787078 3146057 0xfffffffff 2080 2275 8 L334) && (checkNodeS 16110121920 6443283072 9666838848 0x7fffffffffffffff 0x20820820 0x24921861 10 L338))) && (((checkNodeS 11799405 262660 11536745 0x7ffffff 2080 2145 6 L347) && (checkNodeS 11983725 430596 11553129 0xfffffffffffffff 0x820820820 0x8a49228a0 9 L348)) && ((checkNodeS 1039404925 151258628 888146297 0xfffffffffffffffffffff 0x820820820820 0x8e38e38e3861 10 L354) && ((checkNodeS 9853285 397316 9455969 0xffffffff 32 32 7 L355) && (checkNodeS 1039654781 151492100 888162681 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x248618a28a2 12 L357))))) = true := by decide +kernel
abbrev I0 := mkInpwA 910 646 L0 INP_ALL
abbrev f0 (k : ℕ) (s : St) := !nopt1F 910 646 264 255 0 k true s.ls s.pz s.ws
abbrev r0 : List St := genRoots 255 0 0 3 [] 910 I0
lemma o0 : r0.all (f0 3) = true := by decide +kernel
lemma s0 : SubRefute 910 3 := prove_submatGS (bL (bL (bL (bL mc0)))) ball_nil o0
lemma s1 : SubRefute 167772810 3 := sOfA (trAF (bL (bL (bL (bL (bL mb0))))) (srA s0))
abbrev I2 := mkInpwA 436209306 134219394 L2 (inpA 4093)
abbrev f2 (k : ℕ) (s : St) := !nopt1F 436209306 134219394 301989912 0xfffff 32 k true s.ls s.pz s.ws
abbrev r2 : List St := genRoots 0xfffff 32 33 5 [] 436209306 I2
lemma o2 : r2.all (f2 5) = true := by decide +kernel
lemma s2 : SubRefuteFrom 436209306 (inpA 4093) 5 := prove_submatAGS (bR (bL (bL (bL mc0)))) (bc (srF 4093 s1) ball_nil) o2
lemma s3 : SubRefuteFrom 318844947 (inpA 4091) 5 := trAF (bR (bL (bL (bL (bL mb0))))) (s2)
abbrev I4 := mkInpwA 323825683 17641474 L4 (inpA 4091)
abbrev f4 (k : ℕ) (s : St) := !nopt1F 323825683 17641474 306184209 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r4 : List St := genRoots 0x7ffffffff 32 33 7 [] 323825683 I4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4 : r4.all (f4 7) = true := by decide +kernel
lemma s4 : SubRefuteFrom 323825683 (inpA 4091) 7 := prove_submatAGS (bL (bR (bL (bL mc0)))) (bc (s3) ball_nil) o4
lemma s5 : SubRefuteFrom 698784320 (inpA 4091) 7 := trAF (bL (bR (bL (bL (bL mb0))))) (s4)
lemma s6 : SubRefuteFrom 596520995 (inpA 4091) 7 := trAF (bR (bR (bL (bL (bL mb0))))) (s4)
abbrev I7 := mkInpwA 20805 4100 L7 (inpA 4094)
abbrev f7 (k : ℕ) (s : St) := !nopt1F 20805 4100 16705 255 0 k true s.ls s.pz s.ws
abbrev r7 : List St := genRoots 255 0 0 4 [] 20805 I7
lemma o7 : r7.all (f7 4) = true := by decide +kernel
lemma s7 : SubRefuteFrom 20805 (inpA 4094) 4 := prove_submatAGS (bR (bR (bL (bL mc0)))) ball_nil o7
lemma s8 : SubRefuteFrom 3194892 (inpA 4091) 4 := trAF (bL (bL (bR (bL (bL mb0))))) (s7)
lemma s9 : SubRefuteFrom 20805 (inpA 4091) 4 := trAF (bR (bL (bR (bL (bL mb0))))) (s7)
abbrev I10 := mkInpwA 1820 1540 L10 INP_ALL
abbrev f10 (k : ℕ) (s : St) := !nopt1F 1820 1540 280 511 0 k true s.ls s.pz s.ws
abbrev r10 : List St := genRoots 511 0 0 3 [] 1820 I10
lemma o10 : r10.all (f10 3) = true := by decide +kernel
lemma s10 : SubRefute 1820 3 := prove_submatGS (bL (bL (bR (bL mc0)))) ball_nil o10
lemma s11 : SubRefute 49932 3 := sOfA (trAF (bL (bR (bR (bL (bL mb0))))) (srA s10))
abbrev I12 := mkInpwA 3461965 299524 L12 (inpA 4091)
abbrev f12 (k : ℕ) (s : St) := !nopt1F 3461965 299524 3162441 0x7ffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r12 : List St := genRoots 0x7ffffffff 0x20820 0x238a2 7 [] 3461965 I12
lemma o12 : r12.all (f12 7) = true := by decide +kernel
lemma s12 : SubRefuteFrom 3461965 (inpA 4091) 7 := prove_submatAGS (bR (bL (bR (bL mc0)))) (bc (s8) (bc (s9) (bc (srF 4091 s11) ball_nil))) o12
lemma s13 : SubRefuteFrom 352408917 (inpA 4091) 7 := trAF (bR (bR (bR (bL (bL mb0))))) (s12)
lemma s14 : SubRefuteFrom 5592405 (inpA 4091) 7 := trAF (bL (bL (bL (bR (bL mb0))))) (s12)
abbrev I15 := mkInpwA 58254 41606 L15 INP_ALL
abbrev f15 (k : ℕ) (s : St) := !nopt1F 58254 41606 16648 0x3ffff 32 k true s.ls s.pz s.ws
abbrev r15 : List St := genRoots 0x3ffff 32 32 4 [] 58254 I15
lemma o15 : r15.all (f15 4) = true := by decide +kernel
lemma s15 : SubRefute 58254 4 := prove_submatGS (bL (bR (bR (bL mc0)))) (bc (s11) ball_nil) o15
lemma s16 : SubRefute 318846144 4 := sOfA (trAF (bR (bL (bL (bR (bL mb0))))) (srA s15))
abbrev I17 := mkInpwA 318846163 16856194 L17 (inpA 4091)
abbrev f17 (k : ℕ) (s : St) := !nopt1F 318846163 16856194 301989969 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r17 : List St := genRoots 0x7ffffffff 2080 2209 7 [] 318846163 I17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o17 : r17.all (f17 7) = true := by decide +kernel
lemma s17 : SubRefuteFrom 318846163 (inpA 4091) 7 := prove_submatAGS (bR (bR (bR (bL mc0)))) (bc (s3) (bc (srF 4091 s16) ball_nil)) o17
lemma s18 : SubRefuteFrom 822287424 (inpA 4091) 5 := trAF (bL (bR (bL (bR (bL mb0))))) (s2)
lemma s19 : SubRefuteFrom 587345955 (inpA 4091) 5 := trAF (bR (bR (bL (bR (bL mb0))))) (s2)
abbrev I20 := mkInpwA 855850227 16987266 L20 (inpA 4091)
abbrev f20 (k : ℕ) (s : St) := !nopt1F 855850227 16987266 838862961 0xffffffffffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r20 : List St := genRoots 0xffffffffffffffff 0x20820 0x228a0 8 [] 855850227 I20
lemma o20 : r20.all (f20 8) = true := by decide +kernel
lemma s20 : SubRefuteFrom 855850227 (inpA 4091) 8 := prove_submatAGS (bL (bL (bL (bR mc0)))) (bc (s17) (bc (s18) (bc (s19) ball_nil))) o20
lemma s21 : SubRefuteFrom 55616683200 (inpA 4091) 8 := trAF (bL (bL (bR (bR (bL mb0))))) (s20)
lemma s22 : SubRefuteFrom 335545620 (inpA 4093) 4 := trAF (bR (bL (bR (bR (bL mb0))))) (s7)
lemma s23 : SubRefuteFrom 5244180 (inpA 4093) 4 := trAF (bL (bR (bR (bR (bL mb0))))) (s7)
lemma s24 : SubRefuteFrom 3146508 (inpA 4093) 4 := trAF (bR (bR (bR (bR (bL mb0))))) (s7)
lemma s25 : SubRefuteFrom 443025024 (inpA 4093) 5 := trAF (bL (bL (bL (bL (bR mb0))))) (s2)
abbrev I26 := mkInpwA 511182750 134743686 L26 (inpA 4093)
abbrev f26 (k : ℕ) (s : St) := !nopt1F 511182750 134743686 376439064 0x7fffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r26 : List St := genRoots 0x7fffffffffffffff 0x20820820 0x228a38e3 8 [] 511182750 I26
lemma o26 : r26.all (f26 8) = true := by decide +kernel
lemma s26 : SubRefuteFrom 511182750 (inpA 4093) 8 := prove_submatAGS (bR (bL (bL (bR mc0)))) (bc (s22) (bc (s23) (bc (s24) (bc (s25) (bc (s2) ball_nil))))) o26
lemma s27 : SubRefuteFrom 50176122880 (inpA 4091) 8 := trAF (bR (bL (bL (bL (bR mb0))))) (s26)
abbrev I28 := mkInpwA CELL_FULL 6594475654 L28 (inpA 4091)
abbrev f28 (k : ℕ) (s : St) := !nopt1F CELL_FULL 6594475654 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r28 : List St := [⟨0, Nat.sub 0x924965965 (sumC I28), I28⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o28 : r28.all (f28 13) = true := by decide +kernel
lemma s28 : RootFree CELL_FULL (inpA 4091) 13 (inpA 4091) := prove_exactRootFreeS (bL (bR (bL (bR mc0)))) (bc (s5) (bc (s6) (bc (s13) (bc (s14) (bc (s21) (bc (s27) ball_nil)))))) o28
abbrev I29 := mkInpwA 117469191 16789510 L29 (inpA 4094)
abbrev f29 (k : ℕ) (s : St) := !nopt1F 117469191 16789510 100679681 0xfffff 0 k true s.ls s.pz s.ws
abbrev r29 : List St := genRoots 0xfffff 0 0 6 [] 117469191 I29
lemma o29 : r29.all (f29 6) = true := by decide +kernel
lemma s29 : SubRefuteFrom 117469191 (inpA 4094) 6 := prove_submatAGS (bR (bR (bL (bR mc0)))) ball_nil o29
lemma s30 : SubRefuteFrom 119275527 (inpA 4031) 6 := trAF (bL (bR (bL (bL (bR mb0))))) (s29)
abbrev I31 := mkInpwA 54093 37380 L31 (inpA 4094)
abbrev f31 (k : ℕ) (s : St) := !nopt1F 54093 37380 16713 0xfffff 32 k true s.ls s.pz s.ws
abbrev r31 : List St := genRoots 0xfffff 32 33 6 [] 54093 I31
lemma o31 : r31.all (f31 6) = true := by decide +kernel
lemma s31 : SubRefuteFrom 54093 (inpA 4094) 6 := prove_submatAGS (bL (bL (bR (bR mc0)))) (bc (s7) ball_nil) o31
lemma s32 : SubRefuteFrom 117440967 (inpA 4031) 6 := trAF (bR (bR (bL (bL (bR mb0))))) (s31)
abbrev I33 := mkInpwA 50343939 16789506 L33 (inpA 4094)
abbrev f33 (k : ℕ) (s : St) := !nopt1F 50343939 16789506 33554433 255 0 k true s.ls s.pz s.ws
abbrev r33 : List St := genRoots 255 0 0 4 [] 50343939 I33
lemma o33 : r33.all (f33 4) = true := by decide +kernel
lemma s33 : SubRefuteFrom 50343939 (inpA 4094) 4 := prove_submatAGS (bR (bL (bR (bR mc0)))) ball_nil o33
lemma s34 : SubRefuteFrom 184550080 (inpA 4031) 4 := trAF (bL (bL (bR (bL (bR mb0))))) (s33)
abbrev I35 := mkInpwA 910 646 L35 (inpA 4094)
abbrev f35 (k : ℕ) (s : St) := !nopt1F 910 646 264 255 0 k true s.ls s.pz s.ws
abbrev r35 : List St := genRoots 255 0 0 4 [] 910 I35
lemma o35 : r35.all (f35 4) = true := by decide +kernel
lemma s35 : SubRefuteFrom 910 (inpA 4094) 4 := prove_submatAGS (bL (bR (bR (bR mc0)))) ball_nil o35
lemma s36 : SubRefuteFrom 153354816 (inpA 4031) 4 := trAF (bR (bL (bR (bL (bR mb0))))) (s35)
lemma s37 : SubRefuteFrom 117440960 (inpA 4031) 4 := trAF (bL (bR (bR (bL (bR mb0))))) (s7)
lemma s38 : SubRefuteFrom 51118083 (inpA 4031) 4 := trAF (bR (bR (bR (bL (bR mb0))))) (s35)
lemma s39 : SubRefuteFrom 3408704 (inpA 4031) 4 := trAF (bL (bL (bL (bR (bR mb0))))) (s7)
lemma s40 : SubRefuteFrom 3407885 (inpA 4031) 4 := trAF (bR (bL (bL (bR (bR mb0))))) (s7)
lemma s41 : SubRefuteFrom 2884288 (inpA 4031) 4 := trAF (bL (bR (bL (bR (bR mb0))))) (s33)
lemma s42 : SubRefuteFrom 1835015 (inpA 4031) 4 := trAF (bR (bR (bL (bR (bR mb0))))) (s33)
lemma s43 : SubRefuteFrom 51118272 (inpA 4031) 4 := trAF (bL (bL (bR (bR (bR mb0))))) (s35)
abbrev I44 := mkInpwA 255591375 151782022 L44 (inpA 4031)
abbrev f44 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev r44 : List St := genRoots 0xffffffffffffffff 0x20820820820820820 0x249249249249248a2 9 [] 255591375 I44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o44 : r44.all (f44 9) = true := by decide +kernel
lemma s44 : SubRefuteFrom 255591375 (inpA 4031) 9 := prove_submatAGS (bR (bR (bR (bR mc0)))) (bc (s30) (bc (s32) (bc (s34) (bc (s36) (bc (s37) (bc (s38) (bc (s39) (bc (s40) (bc (s41) (bc (s42) (bc (s43) ball_nil))))))))))) o44
lemma s45 : SubRefuteFrom 255591375 (inpA 3583) 9 := trAF (bR (bL (bR (bR (bR mb0))))) (s44)
lemma s46 : RootFree 255591375 (inpA 3583) 9 [] := rSub [] (s45)
lemma s47 : SubRefuteFrom 469763868 (inpA 4094) 6 := trAF (bL (bR (bR (bR (bR mb0))))) (s31)
lemma s48 : SubRefuteFrom 218104653 (inpA 4094) 6 := trAF (bR (bR (bR (bR (bR mb0))))) (s31)
lemma s49 : SubRefuteFrom 335545620 (inpA 4094) 4 := trAF (bL (bL (bL (bL (bL mb1))))) (s7)
lemma s50 : SubRefuteFrom 83886405 (inpA 4094) 4 := trAF (bR (bL (bL (bL (bL mb1))))) (s7)
abbrev I51 := mkInpwA 1885 1540 L51 (inpA 4094)
abbrev f51 (k : ℕ) (s : St) := !nopt1F 1885 1540 345 32767 32 k true s.ls s.pz s.ws
abbrev r51 : List St := genRoots 32767 32 32 4 [] 1885 I51
lemma o51 : r51.all (f51 4) = true := by decide +kernel
lemma s51 : SubRefuteFrom 1885 (inpA 4094) 4 := prove_submatAGS (bL (bL (bL (bL mc1)))) (bc (srF 4094 s10) ball_nil) o51
lemma s52 : SubRefuteFrom 486539293 (inpA 4094) 4 := trAF (bL (bR (bL (bL (bL mb1))))) (s51)
abbrev I53 := mkInpwA 486541149 150996484 L53 (inpA 4094)
abbrev f53 (k : ℕ) (s : St) := !nopt1F 486541149 150996484 335544665 0x7ffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r53 : List St := genRoots 0x7ffffffff 0x820820820 0x8e48e3861 8 [] 486541149 I53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o53 : r53.all (f53 8) = true := by decide +kernel
lemma s53 : SubRefuteFrom 486541149 (inpA 4094) 8 := prove_submatAGS (bR (bL (bL (bL mc1)))) (bc (s47) (bc (s48) (bc (s49) (bc (s50) (bc (srF 4094 s10) (bc (s52) ball_nil)))))) o53
lemma s54 : SubRefuteFrom 221512525 (inpA 3839) 8 := trAF (bR (bR (bL (bL (bL mb1))))) (s53)
abbrev I55 := mkInpwA 255591375 151782022 L55 (inpA 3839)
abbrev f55 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r55 : List St := genRoots 0xffffffffffffffff 32 32 9 [] 255591375 I55
lemma o55 : r55.all (f55 9) = true := by decide +kernel
lemma s55 : SubRefuteFrom 255591375 (inpA 3839) 9 := prove_submatAGS (bL (bR (bL (bL mc1)))) (bc (s54) ball_nil) o55
lemma s56 : RootFree 255591375 (inpA 3839) 9 [8726282760] := rSub [8726282760] (s55)
lemma s57 : SubRefuteFrom 425985600 (inpA 4093) 6 := trAF (bL (bL (bR (bL (bL mb1))))) (s29)
lemma s58 : SubRefuteFrom 323749056 (inpA 4093) 6 := trAF (bR (bL (bR (bL (bL mb1))))) (s29)
lemma s59 : SubRefuteFrom 419432000 (inpA 4093) 4 := trAF (bL (bR (bR (bL (bL mb1))))) (s35)
lemma s60 : SubRefuteFrom 184550080 (inpA 4093) 4 := trAF (bR (bR (bR (bL (bL mb1))))) (s35)
lemma s61 : SubRefuteFrom 153354816 (inpA 4093) 4 := trAF (bL (bL (bL (bR (bL mb1))))) (s33)
lemma s62 : SubRefuteFrom 51118272 (inpA 4093) 4 := trAF (bR (bL (bL (bR (bL mb1))))) (s33)
lemma s63 : SubRefuteFrom 4981952 (inpA 4093) 4 := trAF (bL (bR (bL (bR (bL mb1))))) (s35)
lemma s64 : SubRefuteFrom 2884288 (inpA 4093) 4 := trAF (bR (bR (bL (bR (bL mb1))))) (s35)
abbrev I65 := mkInpwA 460064448 151783040 L65 (inpA 4093)
abbrev f65 (k : ℕ) (s : St) := !nopt1F 460064448 151783040 308281408 0x7ffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r65 : List St := genRoots 0x7ffffffff 0x20820820820820 0x228e38e38e3861 8 [] 460064448 I65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o65 : r65.all (f65 8) = true := by decide +kernel
lemma s65 : SubRefuteFrom 460064448 (inpA 4093) 8 := prove_submatAGS (bR (bR (bL (bL mc1)))) (bc (s57) (bc (s58) (bc (s59) (bc (s60) (bc (s61) (bc (s62) (bc (s63) (bc (s64) (bc (s25) ball_nil))))))))) o65
lemma s66 : SubRefuteFrom 187433675 (inpA 3967) 8 := trAF (bL (bL (bR (bR (bL mb1))))) (s65)
abbrev I67 := mkInpwA 255591375 151782022 L67 (inpA 3967)
abbrev f67 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r67 : List St := genRoots 0xffffffffffffffff 32 32 9 [] 255591375 I67
lemma o67 : r67.all (f67 9) = true := by decide +kernel
lemma s67 : SubRefuteFrom 255591375 (inpA 3967) 9 := prove_submatAGS (bL (bL (bR (bL mc1)))) (bc (s66) ball_nil) o67
lemma s68 : RootFree 255591375 (inpA 3967) 9 [4363141380,8726282760] := rSub [4363141380,8726282760] (s67)
lemma s69 : RootFree 255591375 (inpA 4031) 9 [2181570690,4363141380,8726282760] := rSub [2181570690,4363141380,8726282760] (s44)
lemma s70 : SubRefuteFrom 187432971 (inpA 4079) 6 := trAF (bR (bL (bR (bR (bL mb1))))) (s29)
lemma s71 : SubRefuteFrom 184550091 (inpA 4079) 6 := trAF (bL (bR (bR (bR (bL mb1))))) (s29)
lemma s72 : SubRefuteFrom 187432960 (inpA 4079) 4 := trAF (bR (bR (bR (bR (bL mb1))))) (s35)
lemma s73 : SubRefuteFrom 184550080 (inpA 4079) 4 := trAF (bL (bL (bL (bL (bR mb1))))) (s35)
lemma s74 : SubRefuteFrom 170394240 (inpA 4079) 4 := trAF (bR (bL (bL (bL (bR mb1))))) (s33)
lemma s75 : SubRefuteFrom 167772810 (inpA 4079) 4 := trAF (bL (bR (bL (bL (bR mb1))))) (s33)
lemma s76 : SubRefuteFrom 51118272 (inpA 4079) 4 := trAF (bR (bR (bL (bL (bR mb1))))) (s33)
lemma s77 : SubRefuteFrom 51118083 (inpA 4079) 4 := trAF (bL (bL (bR (bL (bR mb1))))) (s33)
abbrev I78 := mkInpwA 187433675 151782018 L78 (inpA 4079)
abbrev f78 (k : ℕ) (s : St) := !nopt1F 187433675 151782018 35651657 0x7ffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev r78 : List St := genRoots 0x7ffffffff 0x820820820820 0x8e38e38e3861 8 [] 187433675 I78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o78 : r78.all (f78 8) = true := by decide +kernel
lemma s78 : SubRefuteFrom 187433675 (inpA 4079) 8 := prove_submatAGS (bR (bL (bR (bL mc1)))) (bc (s70) (bc (s71) (bc (s72) (bc (s73) (bc (s74) (bc (s75) (bc (s76) (bc (s77) ball_nil)))))))) o78
lemma s79 : SubRefuteFrom 238551054 (inpA 4079) 6 := trAF (bR (bL (bR (bL (bR mb1))))) (s31)
lemma s80 : SubRefuteFrom 117440967 (inpA 4079) 6 := trAF (bL (bR (bR (bL (bR mb1))))) (s31)
lemma s81 : SubRefuteFrom 221512525 (inpA 4079) 7 := trAF (bR (bR (bR (bL (bR mb1))))) (s12)
abbrev I82 := mkInpwA 255591375 151782022 L82 (inpA 4079)
abbrev f82 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r82 : List St := genRoots 0xffffffffffffffff 0x820820 0x8628a0 9 [] 255591375 I82
lemma o82 : r82.all (f82 9) = true := by decide +kernel
lemma s82 : SubRefuteFrom 255591375 (inpA 4079) 9 := prove_submatAGS (bL (bR (bR (bL mc1)))) (bc (s78) (bc (s79) (bc (s80) (bc (s81) ball_nil)))) o82
lemma s83 : RootFree 255591375 (inpA 4079) 9 [1090785345,2181570690,4363141380,8726282760] := rSub [1090785345,2181570690,4363141380,8726282760] (s82)
lemma s84 : SubRefute 83906565 3 := sOfA (trAF (bL (bL (bL (bR (bR mb1))))) (srA s10))
abbrev I85 := mkInpwA 117469191 16789510 L85 INP_ALL
abbrev f85 (k : ℕ) (s : St) := !nopt1F 117469191 16789510 100679681 0xfffff 32 k true s.ls s.pz s.ws
abbrev r85 : List St := genRoots 0xfffff 32 33 5 [] 117469191 I85
lemma o85 : r85.all (f85 5) = true := by decide +kernel
lemma s85 : SubRefute 117469191 5 := prove_submatGS (bR (bR (bR (bL mc1)))) (bc (s84) ball_nil) o85
lemma s86 : SubRefute 234881934 5 := sOfA (trAF (bR (bL (bL (bR (bR mb1))))) (srA s85))
abbrev I87 := mkInpwA 54093 37380 L87 INP_ALL
abbrev f87 (k : ℕ) (s : St) := !nopt1F 54093 37380 16713 0xfffff 32 k true s.ls s.pz s.ws
abbrev r87 : List St := genRoots 0xfffff 32 33 5 [] 54093 I87
lemma o87 : r87.all (f87 5) = true := by decide +kernel
lemma s87 : SubRefute 54093 5 := prove_submatGS (bL (bL (bL (bR mc1)))) (bc (s11) ball_nil) o87
lemma s88 : SubRefute 218104653 5 := sOfA (trAF (bL (bR (bL (bR (bR mb1))))) (srA s87))
lemma s89 : SubRefute 184550091 5 := sOfA (trAF (bR (bR (bL (bR (bR mb1))))) (srA s85))
lemma s90 : SubRefute 117440967 5 := sOfA (trAF (bL (bL (bR (bR (bR mb1))))) (srA s87))
abbrev I91 := mkInpwA 251659215 150995590 L91 INP_ALL
abbrev f91 (k : ℕ) (s : St) := !nopt1F 251659215 150995590 100663625 0xfffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r91 : List St := genRoots 0xfffffffff 0x820820 0x861861 7 [] 251659215 I91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o91 : r91.all (f91 7) = true := by decide +kernel
lemma s91 : SubRefute 251659215 7 := prove_submatGS (bR (bL (bL (bR mc1)))) (bc (s86) (bc (s88) (bc (s89) (bc (s90) ball_nil)))) o91
lemma s92 : SubRefuteFrom 2359881 (inpA 4093) 4 := trAF (bR (bL (bR (bR (bR mb1))))) (s7)
lemma s93 : SubRefuteFrom 910 (inpA 4093) 4 := trAF (bL (bR (bR (bR (bR mb1))))) (s35)
abbrev I94 := mkInpwA 255591375 151782022 L94 (inpA 4093)
abbrev f94 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r94 : List St := genRoots 0xffffffffffffffff 0x20820820820820 0x23924924924921 9 [] 255591375 I94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o94 : r94.all (f94 9) = true := by decide +kernel
lemma s94 : SubRefuteFrom 255591375 (inpA 4093) 9 := prove_submatAGS (bL (bR (bL (bR mc1)))) (bc (srF 4093 s91) (bc (s60) (bc (s61) (bc (s62) (bc (s24) (bc (s64) (bc (s92) (bc (s93) (bc (srF 4093 s88) ball_nil))))))))) o94
lemma s95 : RootFree 255591375 (inpA 4093) 9 [1056964608,1090785345,2181570690,4363141380,8726282760] := rSub [1056964608,1090785345,2181570690,4363141380,8726282760] (s94)
lemma s96 : SubRefuteFrom 3461133 (inpA 4094) 6 := trAF (bR (bR (bR (bR (bR mb1))))) (s31)
lemma s97 : SubRefuteFrom 3194892 (inpA 4094) 4 := trAF (bL (bL (bL (bL (bL mb2))))) (s7)
lemma s98 : SubRefuteFrom 3146508 (inpA 4094) 4 := trAF (bR (bL (bL (bL (bL mb2))))) (s7)
lemma s99 : SubRefuteFrom 1311045 (inpA 4094) 4 := trAF (bL (bR (bL (bL (bL mb2))))) (s7)
abbrev I100 := mkInpwA 3461965 299524 L100 (inpA 4094)
abbrev f100 (k : ℕ) (s : St) := !nopt1F 3461965 299524 3162441 0x7ffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r100 : List St := genRoots 0x7ffffffff 0x820820820 0x8e38e3861 8 [] 3461965 I100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 8) = true := by decide +kernel
lemma s100 : SubRefuteFrom 3461965 (inpA 4094) 8 := prove_submatAGS (bR (bR (bL (bR mc1)))) (bc (s96) (bc (s31) (bc (s97) (bc (s98) (bc (s99) (bc (s7) ball_nil)))))) o100
lemma s101 : SubRefuteFrom 221512525 (inpA 4094) 8 := trAF (bR (bR (bL (bL (bL mb2))))) (s100)
lemma s102 : SubRefuteFrom 234881934 (inpA 4094) 6 := trAF (bL (bL (bR (bL (bL mb2))))) (s29)
lemma s103 : SubRefuteFrom 119275527 (inpA 4094) 6 := trAF (bR (bL (bR (bL (bL mb2))))) (s29)
lemma s104 : SubRefuteFrom 167772810 (inpA 4094) 4 := trAF (bL (bR (bR (bL (bL mb2))))) (s33)
lemma s105 : SubRefuteFrom 51118083 (inpA 4094) 4 := trAF (bR (bR (bR (bL (bL mb2))))) (s33)
lemma s106 : SubRefuteFrom 1835015 (inpA 4094) 4 := trAF (bL (bL (bL (bR (bL mb2))))) (s35)
abbrev I107 := mkInpwA 255591375 151782022 L107 (inpA 4094)
abbrev f107 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r107 : List St := genRoots 0xffffffffffffffff 0x20820820820 0x249249228a0 9 [] 255591375 I107
lemma o107 : r107.all (f107 9) = true := by decide +kernel
lemma s107 : SubRefuteFrom 255591375 (inpA 4094) 9 := prove_submatAGS (bL (bL (bR (bR mc1)))) (bc (s101) (bc (s102) (bc (s103) (bc (s104) (bc (s105) (bc (s106) (bc (s35) ball_nil))))))) o107
lemma s108 : RootFree 255591375 (inpA 4094) 9 [4032,1056964608,1090785345,2181570690,4363141380,8726282760] := rSub [4032,1056964608,1090785345,2181570690,4363141380,8726282760] (s107)
lemma s109 : SubRefute 255590415 7 := sOfA (trAF (bR (bL (bL (bR (bL mb2))))) (srA s91))
lemma s110 : SubRefute 238551054 5 := sOfA (trAF (bL (bR (bL (bR (bL mb2))))) (srA s87))
lemma s111 : SubRefute 221511693 5 := sOfA (trAF (bR (bR (bL (bR (bL mb2))))) (srA s87))
abbrev I112 := mkInpwA 187433664 151782016 L112 INP_ALL
abbrev f112 (k : ℕ) (s : St) := !nopt1F 187433664 151782016 35651648 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r112 : List St := genRoots 0x3ffff 0 0 5 [] 187433664 I112
lemma o112 : r112.all (f112 5) = true := by decide +kernel
lemma s112 : SubRefute 187433664 5 := prove_submatGS (bR (bL (bR (bR mc1)))) ball_nil o112
lemma s113 : SubRefute 187432971 5 := sOfA (trAF (bL (bL (bR (bR (bL mb2))))) (srA s85))
abbrev I114 := mkInpwA 255591360 151782016 L114 INP_ALL
abbrev f114 (k : ℕ) (s : St) := !nopt1F 255591360 151782016 103809344 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r114 : List St := genRoots 0xfffffffff 32 32 6 [] 255591360 I114
lemma o114 : r114.all (f114 6) = true := by decide +kernel
lemma s114 : SubRefute 255591360 6 := prove_submatGS (bL (bR (bR (bR mc1)))) (bc (s112) ball_nil) o114
lemma s115 : SubRefute 2396736 3 := sOfA (trAF (bR (bL (bR (bR (bL mb2))))) (srA s0))
abbrev I116 := mkInpwA 3461952 299520 L116 INP_ALL
abbrev f116 (k : ℕ) (s : St) := !nopt1F 3461952 299520 3162432 0xfffff 32 k true s.ls s.pz s.ws
abbrev r116 : List St := genRoots 0xfffff 32 32 4 [] 3461952 I116
lemma o116 : r116.all (f116 4) = true := by decide +kernel
lemma s116 : SubRefute 3461952 4 := prove_submatGS (bR (bR (bR (bR mc1)))) (bc (s115) ball_nil) o116
lemma s117 : SubRefute 119275968 4 := sOfA (trAF (bL (bR (bR (bR (bL mb2))))) (srA s116))
lemma s118 : SubRefute 238551936 4 := sOfA (trAF (bR (bR (bR (bR (bL mb2))))) (srA s116))
lemma s119 : SubRefute 221512512 4 := sOfA (trAF (bL (bL (bL (bL (bR mb2))))) (srA s116))
abbrev I120 := mkInpwA 255591375 151782022 L120 INP_ALL
abbrev f120 (k : ℕ) (s : St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x820820820820820820 k true s.ls s.pz s.ws
abbrev r120 : List St := genRoots 0xffffffffffffffff 0x820820820820820820 0x9249228e38e38e3861 9 [63,4032,1056964608,1090785345,2181570690,4363141380,8726282760] 255591375 I120
abbrev k120 := r120.flatMap (fun s => kids1St 255591375 0xffffffffffffffff 0x820820820820820820 8 (true, s))
abbrev fp120 (q : Bool × St) := !nopt1F 255591375 151782022 103809353 0xffffffffffffffff 0x820820820820820820 8 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j120_0 : (k120.take 61).all (fp120) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j120_1 : (k120.drop 61).all (fp120) = true := by decide +kernel
lemma ok120 : k120.all (fp120) = true := all_first k120 (fp120) 61 j120_0 j120_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : r120.all (f120 9) = true := nopt1F_step_expand 255591375 151782022 103809353 0xffffffffffffffff 0x820820820820820820 6 r120 (by decide +kernel) ok120
lemma s120 : RootFree 255591375 INP_ALL 9 [63,4032,1056964608,1090785345,2181570690,4363141380,8726282760] := prove_rootFreeGS (bL (bL (bL (bL mc2)))) (bc (srA s109) (bc (srA s91) (bc (srA s110) (bc (srA s111) (bc (srA s112) (bc (srA s113) (bc (srA s89) (bc (srA s90) (bc (srA s114) (bc (srA s117) (bc (srA s118) (bc (srA s119) ball_nil)))))))))))) o120
lemma s121 : RootFree 255591375 INP_ALL 9 [4032,1056964608,1090785345,2181570690,4363141380,8726282760] := rSp 63 (bR (bL (bL (bL (bR mb2))))) s108 (rRm (bL (bR (bL (bL (bR mb2))))) s120)
lemma s122 : RootFree 255591375 INP_ALL 9 [1056964608,1090785345,2181570690,4363141380,8726282760] := rSp 4032 (bR (bR (bL (bL (bR mb2))))) s95 (rRm (bL (bL (bR (bL (bR mb2))))) s121)
lemma s123 : RootFree 255591375 INP_ALL 9 [1090785345,2181570690,4363141380,8726282760] := rSp 1056964608 (bR (bL (bR (bL (bR mb2))))) s83 (rRm (bL (bR (bR (bL (bR mb2))))) s122)
lemma s124 : RootFree 255591375 INP_ALL 9 [2181570690,4363141380,8726282760] := rSp 1090785345 (bR (bR (bR (bL (bR mb2))))) s69 (rRm (bL (bL (bL (bR (bR mb2))))) s123)
lemma s125 : RootFree 255591375 INP_ALL 9 [4363141380,8726282760] := rSp 2181570690 (bR (bL (bL (bR (bR mb2))))) s68 (rRm (bL (bR (bL (bR (bR mb2))))) s124)
lemma s126 : RootFree 255591375 INP_ALL 9 [8726282760] := rSp 4363141380 (bR (bR (bL (bR (bR mb2))))) s56 (rRm (bL (bL (bR (bR (bR mb2))))) s125)
lemma s127 : RootFree 255591375 INP_ALL 9 [] := rSp 8726282760 (bR (bL (bR (bR (bR mb2))))) s46 (rRm (bL (bR (bR (bR (bR mb2))))) s126)
lemma s128 : SubRefute 255591375 9 := sOfA (sRF s127)
lemma s129 : RootFree CELL_FULL (inpA 4095) 13 (inpA 4095) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bR mb2))))) (srF 4095 s128)
lemma s130 : RootFree CELL_FULL (inpA 4094) 13 (inpA 4094) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bL mb3))))) (s100)
lemma s131 : RootFree CELL_FULL (inpA 4093) 13 (inpA 4093) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bL (bL mb3))))) (s65)
lemma s132 : RootFree CELL_FULL (inpA 4087) 13 (inpA 4087) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bL mb3))))) (srF 4087 s128)
lemma s133 : RootFree CELL_FULL (inpA 4079) 13 (inpA 4079) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bL mb3))))) (s78)
lemma s134 : SubRefuteFrom 13962105664 (inpA 4063) 8 := trAF (bL (bL (bR (bL (bL mb3))))) (s100)
lemma s135 : RootFree CELL_FULL (inpA 4063) 13 (inpA 4063) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bL (bL mb3))))) (s134)
lemma s136 : RootFree CELL_FULL (inpA 4031) 13 (inpA 4031) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bL mb3))))) (s44)
lemma s137 : RootFree CELL_FULL (inpA 3967) 13 (inpA 3967) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bL (bL mb3))))) (s66)
lemma s138 : RootFree CELL_FULL (inpA 3839) 13 (inpA 3839) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bL mb3))))) (s54)
lemma s139 : RootFree CELL_FULL (inpA 3583) 13 (inpA 3583) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bR (bL mb3))))) (s45)
abbrev I140 := mkInpwA 5506389 263172 L140 (inpA 3063)
abbrev f140 (k : ℕ) (s : St) := !nopt1F 5506389 263172 5243217 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r140 : List St := genRoots 0x3ffff 0 0 7 [] 5506389 I140
lemma o140 : r140.all (f140 7) = true := by decide +kernel
lemma s140 : SubRefuteFrom 5506389 (inpA 3063) 7 := prove_submatAGS (bR (bL (bL (bL mc2)))) ball_nil o140
lemma s141 : SubRefuteFrom 3408717 (inpA 3575) 7 := trAF (bL (bR (bL (bR (bL mb3))))) (s140)
abbrev I142 := mkInpwA 221512525 151257604 L142 (inpA 3575)
abbrev f142 (k : ℕ) (s : St) := !nopt1F 221512525 151257604 70254921 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r142 : List St := genRoots 0x7ffffffff 32 32 8 [] 221512525 I142
lemma o142 : r142.all (f142 8) = true := by decide +kernel
lemma s142 : SubRefuteFrom 221512525 (inpA 3575) 8 := prove_submatAGS (bL (bR (bL (bL mc2)))) (bc (s141) ball_nil) o142
lemma s143 : SubRefuteFrom 486541149 (inpA 3055) 8 := trAF (bR (bR (bL (bR (bL mb3))))) (s142)
abbrev I144 := mkInpwA 528222175 151783046 L144 (inpA 3055)
abbrev f144 (k : ℕ) (s : St) := !nopt1F 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r144 : List St := genRoots 0x7ffffffffffffffffffffffff 32 33 10 [] 528222175 I144
lemma o144 : r144.all (f144 10) = true := by decide +kernel
lemma s144 : RootFree 528222175 (inpA 3055) 10 [] := prove_rootFreeGS (bR (bR (bL (bL mc2)))) (bc (s143) ball_nil) o144
abbrev I145 := mkInpwA 528222175 151783046 L145 (inpA 3063)
abbrev f145 (k : ℕ) (s : St) := !nopt1F 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r145 : List St := genRoots 0x7ffffffffffffffffffffffff 32 34 10 [1056964608] 528222175 I145
lemma o145 : r145.all (f145 10) = true := by decide +kernel
lemma s145 : RootFree 528222175 (inpA 3063) 10 [1056964608] := prove_rootFreeGS (bL (bL (bR (bL mc2)))) (bc (s140) ball_nil) o145
abbrev I146 := mkInpwA 528222175 151783046 L146 (inpA 3069)
abbrev f146 (k : ℕ) (s : St) := !nopt1F 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r146 : List St := genRoots 0x7ffffffffffffffffffffffff 32 33 10 [16515072,1056964608] 528222175 I146
lemma o146 : r146.all (f146 10) = true := by decide +kernel
lemma s146 : RootFree 528222175 (inpA 3069) 10 [16515072,1056964608] := prove_rootFreeGS (bR (bL (bR (bL mc2)))) (bc (srM (bL (bL (bR (bR (bL mb3))))) s65) ball_nil) o146
abbrev I147 := mkInpwA 528222175 151783046 L147 (inpA 3070)
abbrev f147 (k : ℕ) (s : St) := !nopt1F 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r147 : List St := genRoots 0x7ffffffffffffffffffffffff 32 33 10 [4032,16515072,1056964608] 528222175 I147
lemma o147 : r147.all (f147 10) = true := by decide +kernel
lemma s147 : RootFree 528222175 (inpA 3070) 10 [4032,16515072,1056964608] := prove_rootFreeGS (bL (bR (bR (bL mc2)))) (bc (srM (bR (bL (bR (bR (bL mb3))))) s53) ball_nil) o147
abbrev I148 := mkInpwA 187433675 151782018 L148 (inpA 4094)
abbrev f148 (k : ℕ) (s : St) := !nopt1F 187433675 151782018 35651657 0x7ffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r148 : List St := genRoots 0x7ffffffff 0x820820 0x8618a2 7 [] 187433675 I148
lemma o148 : r148.all (f148 7) = true := by decide +kernel
lemma s148 : SubRefuteFrom 187433675 (inpA 4094) 7 := prove_submatAGS (bR (bR (bR (bL mc2)))) (bc (s104) (bc (s105) (bc (srF 4094 s113) (bc (srF 4094 s89) ball_nil)))) o148
lemma s149 : SubRefuteFrom 460064448 (inpA 3071) 7 := trAF (bL (bR (bR (bR (bL mb3))))) (s148)
lemma s150 : SubRefute 469763868 5 := sOfA (trAF (bR (bR (bR (bR (bL mb3))))) (srA s87))
lemma s151 : SubRefute 425985600 5 := sOfA (trAF (bL (bL (bL (bL (bR mb3))))) (srA s85))
lemma s152 : SubRefute 119275527 5 := sOfA (trAF (bR (bL (bL (bL (bR mb3))))) (srA s85))
lemma s153 : SubRefute 323747859 4 := sOfA (trAF (bL (bR (bL (bL (bR mb3))))) (srA s116))
abbrev I154 := mkInpwA 391905303 17563654 L154 INP_ALL
abbrev f154 (k : ℕ) (s : St) := !nopt1F 391905303 17563654 374341649 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r154 : List St := genRoots 0x7ffffffff 2080 2144 6 [] 391905303 I154
lemma o154 : r154.all (f154 6) = true := by decide +kernel
lemma s154 : SubRefute 391905303 6 := prove_submatGS (bL (bL (bL (bR mc2)))) (bc (s152) (bc (s153) ball_nil)) o154
lemma s155 : SubRefute 425985625 6 := sOfA (trAF (bR (bR (bL (bL (bR mb3))))) (srA s154))
lemma s156 : SubRefute 289670208 3 := sOfA (trAF (bL (bL (bR (bL (bR mb3))))) (srA s10))
lemma s157 : SubRefute 85196805 3 := sOfA (trAF (bR (bL (bR (bL (bR mb3))))) (srA s10))
lemma s158 : SubRefute 6555200 3 := sOfA (trAF (bL (bR (bR (bL (bR mb3))))) (srA s10))
abbrev I159 := mkInpwA 494143325 151258628 L159 INP_ALL
abbrev f159 (k : ℕ) (s : St) := !nopt1F 494143325 151258628 342884697 0xfffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r159 : List St := genRoots 0xfffffffffffffff 0x20820820820820 0x249249218a28a2 8 [] 494143325 I159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o159 : r159.all (f159 8) = true := by decide +kernel
lemma s159 : SubRefute 494143325 8 := prove_submatGS (bR (bL (bL (bR mc2)))) (bc (s150) (bc (s151) (bc (s111) (bc (s88) (bc (s155) (bc (s156) (bc (s157) (bc (s158) (bc (s10) ball_nil))))))))) o159
lemma s160 : SubRefuteFrom 419432000 (inpA 3071) 4 := trAF (bR (bR (bR (bL (bR mb3))))) (s33)
lemma s161 : SubRefuteFrom 352322880 (inpA 3071) 4 := trAF (bL (bL (bL (bR (bR mb3))))) (s7)
lemma s162 : SubRefuteFrom 5506368 (inpA 3071) 4 := trAF (bR (bL (bL (bR (bR mb3))))) (s7)
lemma s163 : SubRefuteFrom 4981952 (inpA 3071) 4 := trAF (bL (bR (bL (bR (bR mb3))))) (s33)
lemma s164 : SubRefuteFrom 1365 (inpA 3071) 4 := trAF (bR (bR (bL (bR (bR mb3))))) (s7)
abbrev I165 := mkInpwA 117469639 16789638 L165 INP_ALL
abbrev f165 (k : ℕ) (s : St) := !nopt1F 117469639 16789638 100680001 0xfffffffff 2080 k true s.ls s.pz s.ws
abbrev r165 : List St := genRoots 0xfffffffff 2080 2080 6 [] 117469639 I165
lemma o165 : r165.all (f165 6) = true := by decide +kernel
lemma s165 : SubRefute 117469639 6 := prove_submatGS (bL (bR (bL (bR mc2)))) (bc (s85) (bc (s90) ball_nil)) o165
lemma s166 : SubRefute 503318430 6 := sOfA (trAF (bL (bL (bR (bR (bR mb3))))) (srA s165))
abbrev I167 := mkInpwA 528222175 151783046 L167 (inpA 3071)
abbrev f167 (k : ℕ) (s : St) := !nopt1F 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r167 : List St := genRoots 0x7ffffffffffffffffffffffff 0x20820820820820 0x238e5965965862 10 [63,4032,16515072,1056964608] 528222175 I167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o167 : r167.all (f167 10) = true := by decide +kernel
lemma s167 : RootFree 528222175 (inpA 3071) 10 [63,4032,16515072,1056964608] := prove_rootFreeGS (bR (bR (bL (bR mc2)))) (bc (s149) (bc (srF 3071 s159) (bc (s160) (bc (s161) (bc (s162) (bc (s163) (bc (s164) (bc (srF 3071 s166) (bc (srF 3071 s154) ball_nil))))))))) o167
lemma s168 : RootFree 528222175 (inpA 3071) 10 [4032,16515072,1056964608] := rSp 63 (bR (bL (bR (bR (bR mb3))))) s147 (rRm (bL (bR (bR (bR (bR mb3))))) s167)
lemma s169 : RootFree 528222175 (inpA 3071) 10 [16515072,1056964608] := rSp 4032 (bR (bR (bR (bR (bR mb3))))) s146 (rRm (bL (bL (bL (bL (bL mb4))))) s168)
lemma s170 : RootFree 528222175 (inpA 3071) 10 [1056964608] := rSp 16515072 (bR (bL (bL (bL (bL mb4))))) s145 (rRm (bL (bR (bL (bL (bL mb4))))) s169)
lemma s171 : RootFree 528222175 (inpA 3071) 10 [] := rSp 1056964608 (bR (bR (bL (bL (bL mb4))))) s144 (rRm (bL (bL (bR (bL (bL mb4))))) s170)
lemma s172 : SubRefuteFrom 528222175 (inpA 3071) 10 := sRF s171
abbrev I173 := mkInpwA 1073483775 151783046 L173 (inpA 3071)
abbrev f173 (k : ℕ) (s : St) := !nopt1F 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r173 : List St := genRoots 0x7fffffffffffffffffffffffffffffffff 32 32 11 [] 1073483775 I173
lemma o173 : r173.all (f173 11) = true := by decide +kernel
lemma s173 : SubRefuteFrom 1073483775 (inpA 3071) 11 := prove_submatAGS (bL (bL (bR (bR mc2)))) (bc (s172) ball_nil) o173
lemma s174 : RootFree CELL_FULL (inpA 3071) 13 (inpA 3071) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bL (bL mb4))))) (s173)
abbrev I175 := mkInpwA 391905303 17563654 L175 (inpA 4094)
abbrev f175 (k : ℕ) (s : St) := !nopt1F 391905303 17563654 374341649 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r175 : List St := genRoots 0x7ffffffff 32 32 7 [] 391905303 I175
lemma o175 : r175.all (f175 7) = true := by decide +kernel
lemma s175 : SubRefuteFrom 391905303 (inpA 4094) 7 := prove_submatAGS (bR (bL (bR (bR mc2)))) (bc (s103) ball_nil) o175
lemma s176 : SubRefuteFrom 732692523 (inpA 4079) 7 := trAF (bL (bR (bR (bL (bL mb4))))) (s175)
lemma s177 : SubRefuteFrom 721423083 (inpA 4079) 7 := trAF (bR (bR (bR (bL (bL mb4))))) (s175)
lemma s178 : SubRefute 732695232 6 := sOfA (trAF (bL (bL (bL (bR (bL mb4))))) (srA s114))
abbrev I179 := mkInpwA 732695275 151782018 L179 (inpA 4079)
abbrev f179 (k : ℕ) (s : St) := !nopt1F 732695275 151782018 580913257 0x7fffffffffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r179 : List St := genRoots 0x7fffffffffffffff 0x820820 0x8a1860 9 [] 732695275 I179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o179 : r179.all (f179 9) = true := by decide +kernel
lemma s179 : SubRefuteFrom 732695275 (inpA 4079) 9 := prove_submatAGS (bL (bR (bR (bR mc2)))) (bc (s78) (bc (s176) (bc (s177) (bc (srF 4079 s178) ball_nil)))) o179
abbrev I180 := mkInpwA 732871403 151958146 L180 (inpA 4079)
abbrev f180 (k : ℕ) (s : St) := !nopt1F 732871403 151958146 580913257 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r180 : List St := genRoots 0x7ffffffffffffffffffffffff 32 32 10 [] 732871403 I180
lemma o180 : r180.all (f180 10) = true := by decide +kernel
lemma s180 : SubRefuteFrom 732871403 (inpA 4079) 10 := prove_submatAGS (bR (bR (bR (bR mc2)))) (bc (s179) ball_nil) o180
abbrev I181 := mkInpwA 1073741823 152024710 L181 (inpA 2031)
abbrev f181 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r181 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12 [] 1073741823 I181
lemma o181 : r181.all (f181 12) = true := by decide +kernel
lemma s181 : RootFree 1073741823 (inpA 2031) 12 [] := prove_rootFreeGS (bL (bL (bL (bL mc3)))) (bc (srM (bR (bL (bL (bR (bL mb4))))) s180) ball_nil) o181
lemma s182 : SubRefute 51118083 3 := sOfA (trAF (bL (bR (bL (bR (bL mb4))))) (srA s0))
abbrev I183 := mkInpwA 596377635 17563650 L183 (inpA 2039)
abbrev f183 (k : ℕ) (s : St) := !nopt1F 596377635 17563650 578813985 0xfffff 32 k true s.ls s.pz s.ws
abbrev r183 : List St := genRoots 0xfffff 32 33 5 [] 596377635 I183
lemma o183 : r183.all (f183 5) = true := by decide +kernel
lemma s183 : SubRefuteFrom 596377635 (inpA 2039) 5 := prove_submatAGS (bR (bL (bL (bL mc3)))) (bc (srF 2039 s182) ball_nil) o183
lemma s184 : SubRefuteFrom 596379840 (inpA 2039) 5 := trAF (bR (bR (bL (bR (bL mb4))))) (s183)
abbrev I185 := mkInpwA 732695232 151782016 L185 (inpA 2039)
abbrev f185 (k : ℕ) (s : St) := !nopt1F 732695232 151782016 580913216 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r185 : List St := genRoots 0xfffffffff 32 34 8 [] 732695232 I185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o185 : r185.all (f185 8) = true := by decide +kernel
lemma s185 : SubRefuteFrom 732695232 (inpA 2039) 8 := prove_submatAGS (bL (bR (bL (bL mc3)))) (bc (s184) ball_nil) o185
lemma s186 : SubRefuteFrom 732695232 (inpA 2031) 8 := trAF (bL (bL (bR (bR (bL mb4))))) (s185)
abbrev I187 := mkInpwA 732871360 151958144 L187 (inpA 2031)
abbrev f187 (k : ℕ) (s : St) := !nopt1F 732871360 151958144 580913216 0xfffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r187 : List St := genRoots 0xfffffffffffffff 32 32 9 [] 732871360 I187
lemma o187 : r187.all (f187 9) = true := by decide +kernel
lemma s187 : SubRefuteFrom 732871360 (inpA 2031) 9 := prove_submatAGS (bR (bR (bL (bL mc3)))) (bc (s186) ball_nil) o187
lemma s188 : SubRefuteFrom 732871360 (inpA 2039) 9 := trAF (bR (bL (bR (bR (bL mb4))))) (s187)
abbrev I189 := mkInpwA 1073741823 152024710 L189 (inpA 2039)
abbrev f189 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r189 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 [1056964608] 1073741823 I189
lemma o189 : r189.all (f189 12) = true := by decide +kernel
lemma s189 : RootFree 1073741823 (inpA 2039) 12 [1056964608] := prove_rootFreeGS (bL (bL (bR (bL mc3)))) (bc (s188) ball_nil) o189
lemma s190 : SubRefuteFrom 715827840 (inpA 4091) 7 := trAF (bL (bR (bR (bR (bL mb4))))) (s4)
lemma s191 : SubRefuteFrom 704817834 (inpA 4091) 7 := trAF (bR (bR (bR (bR (bL mb4))))) (s4)
lemma s192 : SubRefuteFrom 783999022 (inpA 4091) 8 := trAF (bL (bL (bL (bL (bR mb4))))) (s26)
lemma s193 : SubRefuteFrom 511303710 (inpA 4091) 8 := trAF (bR (bL (bL (bL (bR mb4))))) (s26)
lemma s194 : SubRefuteFrom 9584676 (inpA 4091) 4 := trAF (bL (bR (bL (bL (bR mb4))))) (s7)
lemma s195 : SubRefuteFrom 149796 (inpA 4091) 4 := trAF (bR (bR (bL (bL (bR mb4))))) (s7)
lemma s196 : SubRefuteFrom 10918464 (inpA 4091) 5 := trAF (bL (bL (bR (bL (bR mb4))))) (s2)
abbrev I197 := mkInpwA 11983725 430596 L197 (inpA 4091)
abbrev f197 (k : ℕ) (s : St) := !nopt1F 11983725 430596 11553129 0xfffffffffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r197 : List St := genRoots 0xfffffffffffffff 0x820820 0x8a38e0 8 [] 11983725 I197
lemma o197 : r197.all (f197 8) = true := by decide +kernel
lemma s197 : SubRefuteFrom 11983725 (inpA 4091) 8 := prove_submatAGS (bR (bL (bR (bL mc3)))) (bc (s12) (bc (s194) (bc (s195) (bc (s196) ball_nil)))) o197
lemma s198 : SubRefuteFrom 14114165 (inpA 4091) 8 := trAF (bR (bL (bR (bL (bR mb4))))) (s197)
lemma s199 : SubRefuteFrom 57358 (inpA 4091) 4 := trAF (bL (bR (bR (bL (bR mb4))))) (s35)
lemma s200 : SubRefuteFrom 28679 (inpA 4091) 4 := trAF (bR (bR (bR (bL (bR mb4))))) (s35)
abbrev I201 := mkInpwA 3994575 832134 L201 (inpA 4091)
abbrev f201 (k : ℕ) (s : St) := !nopt1F 3994575 832134 3162441 0x7fffffffffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r201 : List St := genRoots 0x7fffffffffffffff 0x20820 0x238e0 8 [] 3994575 I201
lemma o201 : r201.all (f201 8) = true := by decide +kernel
lemma s201 : SubRefuteFrom 3994575 (inpA 4091) 8 := prove_submatAGS (bL (bR (bR (bL mc3)))) (bc (s12) (bc (s199) (bc (s200) ball_nil))) o201
lemma s202 : SubRefuteFrom 6125015 (inpA 4091) 8 := trAF (bL (bL (bL (bR (bR mb4))))) (s201)
lemma s203 : SubRefuteFrom 443129856 (inpA 4091) 5 := trAF (bR (bL (bL (bR (bR mb4))))) (s2)
lemma s204 : SubRefuteFrom 436314138 (inpA 4091) 5 := trAF (bL (bR (bL (bR (bR mb4))))) (s2)
abbrev I205 := mkInpwA 426086425 151359488 L205 (inpA 4091)
abbrev f205 (k : ℕ) (s : St) := !nopt1F 426086425 151359488 274726937 0xfffffffff 0 k true s.ls s.pz s.ws
abbrev r205 : List St := genRoots 0xfffffffff 0 0 5 [] 426086425 I205
lemma o205 : r205.all (f205 5) = true := by decide +kernel
lemma s205 : SubRefuteFrom 426086425 (inpA 4091) 5 := prove_submatAGS (bR (bR (bR (bL mc3)))) ball_nil o205
abbrev I206 := mkInpwA 170601 168448 L206 (inpA 4091)
abbrev f206 (k : ℕ) (s : St) := !nopt1F 170601 168448 2153 0xfffff 0 k true s.ls s.pz s.ws
abbrev r206 : List St := genRoots 0xfffff 0 0 3 [] 170601 I206
lemma o206 : r206.all (f206 3) = true := by decide +kernel
lemma s206 : SubRefuteFrom 170601 (inpA 4091) 3 := prove_submatAGS (bL (bL (bL (bR mc3)))) ball_nil o206
lemma s207 : SubRefuteFrom 6656025 (inpA 4091) 3 := trAF (bR (bR (bL (bR (bR mb4))))) (s206)
abbrev I208 := mkInpwA 460173339 151891970 L208 (inpA 4091)
abbrev f208 (k : ℕ) (s : St) := !nopt1F 460173339 151891970 308281369 0x7fffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r208 : List St := genRoots 0x7fffffffffffffff 0x20820820 0x248a28a0 8 [] 460173339 I208
lemma o208 : r208.all (f208 8) = true := by decide +kernel
lemma s208 : SubRefuteFrom 460173339 (inpA 4091) 8 := prove_submatAGS (bR (bL (bL (bR mc3)))) (bc (s4) (bc (s203) (bc (s204) (bc (s205) (bc (s207) ball_nil))))) o208
lemma s209 : SubRefuteFrom 971480640 (inpA 4091) 8 := trAF (bL (bL (bR (bR (bR mb4))))) (s208)
abbrev I210 := mkInpwA 1073741823 152024710 L210 (inpA 4091)
abbrev f210 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 k true s.ls s.pz s.ws
abbrev r210 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38e4924924924 12 [] 1073741823 I210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o210 : r210.all (f210 12) = true := by decide +kernel
lemma s210 : SubRefuteFrom 1073741823 (inpA 4091) 12 := prove_submatAGS (bL (bR (bL (bR mc3)))) (bc (s190) (bc (s191) (bc (s6) (bc (s13) (bc (s4) (bc (s17) (bc (s12) (bc (s192) (bc (s193) (bc (s198) (bc (s202) (bc (s209) ball_nil)))))))))))) o210
lemma s211 : RootFree 1073741823 (inpA 2043) 12 [16515072,1056964608] := rSub [16515072,1056964608] (srM (bR (bL (bR (bR (bR mb4))))) s210)
lemma s212 : SubRefuteFrom 732871360 (inpA 2045) 9 := trAF (bL (bR (bR (bR (bR mb4))))) (s187)
abbrev I213 := mkInpwA 1073741823 152024710 L213 (inpA 2045)
abbrev f213 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r213 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 12 [258048,16515072,1056964608] 1073741823 I213
lemma o213 : r213.all (f213 12) = true := by decide +kernel
lemma s213 : RootFree 1073741823 (inpA 2045) 12 [258048,16515072,1056964608] := prove_rootFreeGS (bR (bR (bL (bR mc3)))) (bc (s212) ball_nil) o213
lemma s214 : SubRefuteFrom 469876764 (inpA 4094) 6 := trAF (bR (bR (bR (bR (bR mb4))))) (s31)
lemma s215 : SubRefuteFrom 352407573 (inpA 4094) 6 := trAF (bL (bL (bL (bL (bL mb5))))) (s31)
lemma s216 : SubRefuteFrom 221511693 (inpA 4094) 6 := trAF (bR (bL (bL (bL (bL mb5))))) (s31)
lemma s217 : SubRefuteFrom 5591061 (inpA 4094) 6 := trAF (bL (bR (bL (bL (bL mb5))))) (s31)
abbrev I218 := mkInpwA 494260253 151359492 L218 (inpA 4094)
abbrev f218 (k : ℕ) (s : St) := !nopt1F 494260253 151359492 342900761 0x7fffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r218 : List St := genRoots 0x7fffffffffffffff 0x20820820 0x228a28a2 9 [] 494260253 I218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o218 : r218.all (f218 9) = true := by decide +kernel
lemma s218 : SubRefuteFrom 494260253 (inpA 4094) 9 := prove_submatAGS (bL (bL (bR (bR mc3)))) (bc (s214) (bc (s215) (bc (s216) (bc (s217) (bc (s96) ball_nil))))) o218
lemma s219 : SubRefuteFrom 1006882620 (inpA 4094) 9 := trAF (bR (bR (bL (bL (bL mb5))))) (s218)
abbrev I220 := mkInpwA 1022611260 134448644 L220 (inpA 2046)
abbrev f220 (k : ℕ) (s : St) := !nopt1F 1022611260 134448644 888162616 0x7ffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r220 : List St := genRoots 0x7ffffffffffffffffffffff 32 32 10 [] 1022611260 I220
lemma o220 : r220.all (f220 10) = true := by decide +kernel
lemma s220 : SubRefuteFrom 1022611260 (inpA 2046) 10 := prove_submatAGS (bR (bL (bR (bR mc3)))) (bc (srM (bL (bL (bR (bL (bL mb5))))) s219) ball_nil) o220
abbrev I221 := mkInpwA 1073741823 152024710 L221 (inpA 2046)
abbrev f221 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r221 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 12 [4032,258048,16515072,1056964608] 1073741823 I221
lemma o221 : r221.all (f221 12) = true := by decide +kernel
lemma s221 : RootFree 1073741823 (inpA 2046) 12 [4032,258048,16515072,1056964608] := prove_rootFreeGS (bL (bR (bR (bR mc3)))) (bc (s220) ball_nil) o221
lemma s222 : SubRefute 771940398 6 := sOfA (trAF (bR (bL (bR (bL (bL mb5))))) (srA s165))
abbrev I223 := mkInpwA 218157901 151032324 L223 (inpA 4093)
abbrev f223 (k : ℕ) (s : St) := !nopt1F 218157901 151032324 67125577 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r223 : List St := genRoots 0xfffffffff 32 32 6 [] 218157901 I223
lemma o223 : r223.all (f223 6) = true := by decide +kernel
lemma s223 : SubRefuteFrom 218157901 (inpA 4093) 6 := prove_submatAGS (bR (bR (bR (bR mc3)))) (bc (srF 4093 s87) ball_nil) o223
lemma s224 : SubRefuteFrom 249660 (inpA 2047) 6 := trAF (bL (bR (bR (bL (bL mb5))))) (s223)
abbrev I225 := mkInpwA 62415 45702 L225 INP_ALL
abbrev f225 (k : ℕ) (s : St) := !nopt1F 62415 45702 16713 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r225 : List St := genRoots 0x7ffffffff 32 32 6 [] 62415 I225
lemma o225 : r225.all (f225 6) = true := by decide +kernel
lemma s225 : SubRefute 62415 6 := prove_submatGS (bL (bL (bL (bL mc4)))) (bc (s87) ball_nil) o225
lemma s226 : SubRefute 191406 6 := sOfA (trAF (bR (bR (bR (bL (bL mb5))))) (srA s225))
lemma s227 : SubRefute 318768339 5 := sOfA (trAF (bL (bL (bL (bR (bL mb5))))) (srA s87))
lemma s228 : SubRefute 721423083 6 := sOfA (trAF (bR (bL (bL (bR (bL mb5))))) (srA s154))
abbrev I229 := mkInpwA 989859579 150996610 L229 INP_ALL
abbrev f229 (k : ℕ) (s : St) := !nopt1F 989859579 150996610 838862969 0x3fffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r229 : List St := genRoots 0x3fffffffffffff 2080 2081 7 [] 989859579 I229
lemma o229 : r229.all (f229 7) = true := by decide +kernel
lemma s229 : SubRefute 989859579 7 := prove_submatGS (bR (bL (bL (bL mc4)))) (bc (s227) (bc (s228) ball_nil)) o229
lemma s230 : SubRefute 1040191422 7 := sOfA (trAF (bL (bR (bL (bR (bL mb5))))) (srA s229))
abbrev I231 := mkInpwA 9853248 397312 L231 INP_ALL
abbrev f231 (k : ℕ) (s : St) := !nopt1F 9853248 397312 9455936 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r231 : List St := genRoots 0x3ffff 0 0 3 [] 9853248 I231
lemma o231 : r231.all (f231 3) = true := by decide +kernel
lemma s231 : SubRefute 9853248 3 := prove_submatGS (bL (bR (bL (bL mc4)))) ball_nil o231
lemma s232 : SubRefute 374867328 3 := sOfA (trAF (bR (bR (bL (bR (bL mb5))))) (srA s231))
lemma s233 : SubRefute 374865942 3 := sOfA (trAF (bL (bL (bR (bR (bL mb5))))) (srA s231))
abbrev I234 := mkInpwA 374867350 525446 L234 (inpA 4079)
abbrev f234 (k : ℕ) (s : St) := !nopt1F 374867350 525446 374341904 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r234 : List St := genRoots 0x7ffffffff 2080 2210 6 [] 374867350 I234
lemma o234 : r234.all (f234 6) = true := by decide +kernel
lemma s234 : SubRefuteFrom 374867350 (inpA 4079) 6 := prove_submatAGS (bR (bR (bL (bL mc4)))) (bc (srF 4079 s232) (bc (srF 4079 s233) ball_nil)) o234
lemma s235 : SubRefuteFrom 973082298 (inpA 2047) 6 := trAF (bR (bL (bR (bR (bL mb5))))) (s234)
abbrev I236 := mkInpwA 973319866 134456962 L236 (inpA 2047)
abbrev f236 (k : ℕ) (s : St) := !nopt1F 973319866 134456962 838862904 0x7fffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r236 : List St := genRoots 0x7fffffffffffffff 32 32 7 [] 973319866 I236
lemma o236 : r236.all (f236 7) = true := by decide +kernel
lemma s236 : SubRefuteFrom 973319866 (inpA 2047) 7 := prove_submatAGS (bL (bL (bR (bL mc4)))) (bc (s235) ball_nil) o236
lemma s237 : SubRefute 216372 5 := sOfA (trAF (bL (bR (bR (bR (bL mb5))))) (srA s87))
lemma s238 : SubRefute 224694 6 := sOfA (trAF (bR (bR (bR (bR (bL mb5))))) (srA s225))
lemma s239 : SubRefute 637689894 4 := sOfA (trAF (bL (bL (bL (bL (bR mb5))))) (srA s116))
lemma s240 : SubRefute 369100182 4 := sOfA (trAF (bR (bL (bL (bL (bR mb5))))) (srA s116))
lemma s241 : SubRefute 838864050 3 := sOfA (trAF (bL (bR (bL (bL (bR mb5))))) (srA s231))
lemma s242 : SubRefute 637692288 3 := sOfA (trAF (bR (bR (bL (bL (bR mb5))))) (srA s231))
abbrev I243 := mkInpwA 906194358 205958 L243 INP_ALL
abbrev f243 (k : ℕ) (s : St) := !nopt1F 906194358 205958 905988400 0x7fffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r243 : List St := genRoots 0x7fffffffffffffff 0x820820820 0x8e38a2821 7 [] 906194358 I243
lemma o243 : r243.all (f243 7) = true := by decide +kernel
lemma s243 : SubRefute 906194358 7 := prove_submatGS (bR (bL (bR (bL mc4)))) (bc (s237) (bc (s238) (bc (s239) (bc (s240) (bc (s241) (bc (s242) ball_nil)))))) o243
abbrev I244 := mkInpwA 1040445374 134456966 L244 (inpA 2047)
abbrev f244 (k : ℕ) (s : St) := !nopt1F 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r244 : List St := genRoots 0xfffffffffffffffffffffffff 0x820820820 0x8618628a2 9 [] 1040445374 I244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o244 : r244.all (f244 9) = true := by decide +kernel
lemma s244 : SubRefuteFrom 1040445374 (inpA 2047) 9 := prove_submatAGS (bL (bR (bR (bL mc4)))) (bc (srF 2047 s222) (bc (s224) (bc (srF 2047 s226) (bc (srF 2047 s230) (bc (s236) (bc (srF 2047 s243) ball_nil)))))) o244
lemma s245 : SubRefute 234938382 5 := sOfA (trAF (bL (bL (bR (bL (bR mb5))))) (srA s85))
lemma s246 : SubRefute 184594443 4 := sOfA (trAF (bR (bL (bR (bL (bR mb5))))) (srA s15))
abbrev I247 := mkInpwA 184595147 151040642 L247 INP_ALL
abbrev f247 (k : ℕ) (s : St) := !nopt1F 184595147 151040642 33554505 0xffffffff 2080 k true s.ls s.pz s.ws
abbrev r247 : List St := genRoots 0xffffffff 2080 2144 6 [] 184595147 I247
lemma o247 : r247.all (f247 6) = true := by decide +kernel
lemma s247 : SubRefute 184595147 6 := prove_submatGS (bR (bR (bR (bL mc4)))) (bc (s89) (bc (s246) ball_nil)) o247
lemma s248 : SubRefute 201375756 3 := sOfA (trAF (bL (bR (bR (bL (bR mb5))))) (srA s10))
abbrev I249 := mkInpwA 251720655 151040646 L249 INP_ALL
abbrev f249 (k : ℕ) (s : St) := !nopt1F 251720655 151040646 100680009 0x7fffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev r249 : List St := genRoots 0x7fffffffffffffff 0x820820820820 0x8e48618a28a0 8 [] 251720655 I249
lemma o249 : r249.all (f249 8) = true := by decide +kernel
lemma s249 : SubRefute 251720655 8 := prove_submatGS (bL (bL (bL (bR mc4)))) (bc (s91) (bc (s245) (bc (s85) (bc (s87) (bc (s247) (bc (s225) (bc (s248) (bc (s246) ball_nil)))))))) o249
lemma s250 : SubRefute 255651855 8 := sOfA (trAF (bR (bR (bR (bL (bR mb5))))) (srA s249))
lemma s251 : SubRefute 469876764 5 := sOfA (trAF (bL (bL (bL (bR (bR mb5))))) (srA s87))
lemma s252 : SubRefute 352407573 5 := sOfA (trAF (bR (bL (bL (bR (bR mb5))))) (srA s87))
lemma s253 : SubRefute 5591061 5 := sOfA (trAF (bL (bR (bL (bR (bR mb5))))) (srA s87))
lemma s254 : SubRefute 460062747 6 := sOfA (trAF (bR (bR (bL (bR (bR mb5))))) (srA s154))
abbrev I255 := mkInpwA 528347167 151891974 L255 INP_ALL
abbrev f255 (k : ℕ) (s : St) := !nopt1F 528347167 151891974 376455193 0xfffffffffffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r255 : List St := genRoots 0xfffffffffffffffffffffffff 0x820820820 0x8a28e38e0 9 [] 528347167 I255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o255 : r255.all (f255 9) = true := by decide +kernel
lemma s255 : SubRefute 528347167 9 := prove_submatGS (bR (bL (bL (bR mc4)))) (bc (s250) (bc (s251) (bc (s252) (bc (s253) (bc (s254) (bc (s154) ball_nil)))))) o255
lemma s256 : SubRefute 801042479 9 := sOfA (trAF (bL (bL (bR (bR (bR mb5))))) (srA s255))
lemma s257 : SubRefute 788724719 9 := sOfA (trAF (bR (bL (bR (bR (bR mb5))))) (srA s255))
lemma s258 : SubRefute 426088000 6 := sOfA (trAF (bL (bR (bR (bR (bR mb5))))) (srA s247))
abbrev I259 := mkInpwA 221565773 151294468 L259 INP_ALL
abbrev f259 (k : ℕ) (s : St) := !nopt1F 221565773 151294468 70271305 0xffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r259 : List St := genRoots 0xffffffffffffff 0x20820820 0x228e3861 7 [] 221565773 I259
lemma o259 : r259.all (f259 7) = true := by decide +kernel
lemma s259 : SubRefute 221565773 7 := prove_submatGS (bL (bR (bL (bR mc4)))) (bc (s111) (bc (s87) (bc (s248) (bc (s84) (bc (s119) ball_nil))))) o259
lemma s260 : SubRefute 114716 3 := sOfA (trAF (bR (bR (bR (bR (bR mb5))))) (srA s10))
abbrev I261 := mkInpwA 494262109 151361028 L261 INP_ALL
abbrev f261 (k : ℕ) (s : St) := !nopt1F 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r261 : List St := genRoots 0x7ffffffffffffffffffffffff 0x20820820820 0x258628e38e0 9 [] 494262109 I261
lemma o261 : r261.all (f261 9) = true := by decide +kernel
lemma s261 : SubRefute 494262109 9 := prove_submatGS (bR (bR (bL (bR mc4)))) (bc (s159) (bc (s251) (bc (s253) (bc (s87) (bc (s258) (bc (s259) (bc (s260) ball_nil))))))) o261
lemma s262 : SubRefute 738377772 5 := sOfA (trAF (bL (bL (bL (bL (bL mb6))))) (srA s87))
lemma s263 : SubRefute 620908581 5 := sOfA (trAF (bR (bL (bL (bL (bL mb6))))) (srA s87))
lemma s264 : SubRefute 9850917 5 := sOfA (trAF (bL (bR (bL (bL (bL mb6))))) (srA s87))
lemma s265 : SubRefute 183084 5 := sOfA (trAF (bR (bR (bL (bL (bL mb6))))) (srA s87))
lemma s266 : SubRefute 187478027 6 := sOfA (trAF (bL (bL (bR (bL (bL mb6))))) (srA s247))
abbrev I267 := mkInpwA 460173339 151891970 L267 INP_ALL
abbrev f267 (k : ℕ) (s : St) := !nopt1F 460173339 151891970 308281369 0x7fffffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r267 : List St := genRoots 0x7fffffffffffffff 2080 2080 7 [] 460173339 I267
lemma o267 : r267.all (f267 7) = true := by decide +kernel
lemma s267 : SubRefute 460173339 7 := prove_submatGS (bL (bL (bR (bR mc4)))) (bc (s254) (bc (s266) ball_nil)) o267
lemma s268 : SubRefute 971480640 7 := sOfA (trAF (bR (bL (bR (bL (bL mb6))))) (srA s267))
abbrev I269 := mkInpwA 1039654781 151492100 L269 INP_ALL
abbrev f269 (k : ℕ) (s : St) := !nopt1F 1039654781 151492100 888162681 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev r269 : List St := genRoots 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a4924924821 10 [] 1039654781 I269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o269 : r269.all (f269 10) = true := by decide +kernel
lemma s269 : SubRefute 1039654781 10 := prove_submatGS (bR (bL (bR (bR mc4)))) (bc (s159) (bc (s261) (bc (s262) (bc (s263) (bc (s264) (bc (s237) (bc (s265) (bc (s268) ball_nil)))))))) o269
lemma s270 : SubRefuteFrom 155686 (inpA 2047) 4 := trAF (bL (bR (bR (bL (bL mb6))))) (s33)
lemma s271 : SubRefuteFrom 988286592 (inpA 2047) 6 := trAF (bR (bR (bR (bL (bL mb6))))) (s234)
lemma s272 : SubRefute 971247168 6 := sOfA (trAF (bL (bL (bL (bR (bL mb6))))) (srA s154))
lemma s273 : SubRefute 869010624 6 := sOfA (trAF (bR (bL (bL (bR (bL mb6))))) (srA s154))
lemma s274 : SubRefute 732692523 6 := sOfA (trAF (bL (bR (bL (bR (bL mb6))))) (srA s154))
lemma s275 : SubRefute 654471207 6 := sOfA (trAF (bR (bR (bL (bR (bL mb6))))) (srA s165))
abbrev I276 := mkInpwA 1073741823 152024710 L276 (inpA 2047)
abbrev f276 (k : ℕ) (s : St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 k true s.ls s.pz s.ws
abbrev r276 : List St := genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x239659659659659659e18a28a2 12 [63,4032,258048,16515072,1056964608] 1073741823 I276
abbrev k276 := r276.flatMap (fun s => kids1St 1073741823 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11 (true, s))
abbrev fp276 (q : Bool × St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 11 q.1 q.2.ls q.2.pz q.2.ws
abbrev fp2_276 (q : Bool × St) := !nopt1F 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_0 : (k276.take 5).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_1 : ((k276.drop 5).take 1).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_2 : ((k276.drop 6).take 2).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_3 : ((k276.drop 8).take 1).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_4 : ((k276.drop 9).take 5).all (fp276) = true := by decide +kernel
abbrev j276_5_k := ((k276.drop 14).take 1).flatMap (kids1St 1073741823 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_5_s_0 : (j276_5_k.take 16).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_5_s_1 : ((j276_5_k.drop 16).take 7).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_5_s_2 : (j276_5_k.drop 23).all (fp2_276) = true := by decide +kernel
lemma j276_5_ok : j276_5_k.all (fp2_276) = true := all_first j276_5_k (fp2_276) 16 j276_5_s_0 (all_next j276_5_k (fp2_276) 16 7 j276_5_s_1 j276_5_s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_5 : ((k276.drop 14).take 1).all (fp276) = true := nopt1F_step_expandP 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 ((k276.drop 14).take 1) (by decide +kernel) j276_5_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_6 : ((k276.drop 15).take 3).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_7 : ((k276.drop 18).take 2).all (fp276) = true := by decide +kernel
abbrev j276_8_k := ((k276.drop 20).take 1).flatMap (kids1St 1073741823 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_0 : (j276_8_k.take 10).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_1 : ((j276_8_k.drop 10).take 7).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_2 : ((j276_8_k.drop 17).take 2).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_3 : ((j276_8_k.drop 19).take 1).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_4 : ((j276_8_k.drop 20).take 16).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8_s_5 : (j276_8_k.drop 36).all (fp2_276) = true := by decide +kernel
lemma j276_8_ok : j276_8_k.all (fp2_276) = true := all_first j276_8_k (fp2_276) 10 j276_8_s_0 (all_next j276_8_k (fp2_276) 10 7 j276_8_s_1 (all_next j276_8_k (fp2_276) 17 2 j276_8_s_2 (all_next j276_8_k (fp2_276) 19 1 j276_8_s_3 (all_next j276_8_k (fp2_276) 20 16 j276_8_s_4 j276_8_s_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_8 : ((k276.drop 20).take 1).all (fp276) = true := nopt1F_step_expandP 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 ((k276.drop 20).take 1) (by decide +kernel) j276_8_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_9 : ((k276.drop 21).take 5).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_10 : ((k276.drop 26).take 2).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_11 : ((k276.drop 28).take 2).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_12 : ((k276.drop 30).take 1).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_13 : ((k276.drop 31).take 2).all (fp276) = true := by decide +kernel
abbrev j276_14_k := ((k276.drop 33).take 1).flatMap (kids1St 1073741823 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_14_s_0 : (j276_14_k.take 9).all (fp2_276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_14_s_1 : (j276_14_k.drop 9).all (fp2_276) = true := by decide +kernel
lemma j276_14_ok : j276_14_k.all (fp2_276) = true := all_first j276_14_k (fp2_276) 9 j276_14_s_0 j276_14_s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_14 : ((k276.drop 33).take 1).all (fp276) = true := nopt1F_step_expandP 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 8 ((k276.drop 33).take 1) (by decide +kernel) j276_14_ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_15 : ((k276.drop 34).take 1).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_16 : ((k276.drop 35).take 5).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_17 : ((k276.drop 40).take 7).all (fp276) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j276_18 : (k276.drop 47).all (fp276) = true := by decide +kernel
lemma ok276 : k276.all (fp276) = true := all_first k276 (fp276) 5 j276_0 (all_next k276 (fp276) 5 1 j276_1 (all_next k276 (fp276) 6 2 j276_2 (all_next k276 (fp276) 8 1 j276_3 (all_next k276 (fp276) 9 5 j276_4 (all_next k276 (fp276) 14 1 j276_5 (all_next k276 (fp276) 15 3 j276_6 (all_next k276 (fp276) 18 2 j276_7 (all_next k276 (fp276) 20 1 j276_8 (all_next k276 (fp276) 21 5 j276_9 (all_next k276 (fp276) 26 2 j276_10 (all_next k276 (fp276) 28 2 j276_11 (all_next k276 (fp276) 30 1 j276_12 (all_next k276 (fp276) 31 2 j276_13 (all_next k276 (fp276) 33 1 j276_14 (all_next k276 (fp276) 34 1 j276_15 (all_next k276 (fp276) 35 5 j276_16 (all_next k276 (fp276) 40 7 j276_17 j276_18)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o276 : r276.all (f276 12) = true := nopt1F_step_expand 1073741823 152024710 921717113 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 9 r276 (by decide +kernel) ok276
lemma s276 : RootFree 1073741823 (inpA 2047) 12 [63,4032,258048,16515072,1056964608] := prove_rootFreeGS (bL (bR (bR (bR mc4)))) (bc (srF 2047 s128) (bc (s244) (bc (srF 2047 s256) (bc (srF 2047 s257) (bc (srF 2047 s269) (bc (s270) (bc (s271) (bc (srF 2047 s272) (bc (srF 2047 s273) (bc (srF 2047 s222) (bc (srF 2047 s178) (bc (srF 2047 s274) (bc (srF 2047 s228) (bc (srF 2047 s275) (bc (s224) (bc (srF 2047 s238) (bc (srF 2047 s159) ball_nil))))))))))))))))) o276
lemma s277 : RootFree 1073741823 (inpA 2047) 12 [4032,258048,16515072,1056964608] := rSp 63 (bL (bL (bR (bR (bL mb6))))) s221 (rRm (bR (bL (bR (bR (bL mb6))))) s276)
lemma s278 : RootFree 1073741823 (inpA 2047) 12 [258048,16515072,1056964608] := rSp 4032 (bL (bR (bR (bR (bL mb6))))) s213 (rRm (bR (bR (bR (bR (bL mb6))))) s277)
lemma s279 : RootFree 1073741823 (inpA 2047) 12 [16515072,1056964608] := rSp 258048 (bL (bL (bL (bL (bR mb6))))) s211 (rRm (bR (bL (bL (bL (bR mb6))))) s278)
lemma s280 : RootFree 1073741823 (inpA 2047) 12 [1056964608] := rSp 16515072 (bL (bR (bL (bL (bR mb6))))) s189 (rRm (bL (bR (bL (bL (bL mb4))))) s279)
lemma s281 : RootFree 1073741823 (inpA 2047) 12 [] := rSp 1056964608 (bR (bR (bL (bL (bR mb6))))) s181 (rRm (bL (bL (bR (bL (bL mb4))))) s280)
lemma s282 : SubRefuteFrom 1073741823 (inpA 2047) 12 := sRF s281
lemma s283 : RootFree CELL_FULL (inpA 2047) 13 (inpA 2047) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL (bR mb6))))) (s282)
lemma s284 : SubRefuteFrom 352408917 (inpA 4094) 8 := trAF (bR (bL (bR (bL (bR mb6))))) (s100)
lemma s285 : SubRefuteFrom 5592405 (inpA 4094) 8 := trAF (bL (bR (bR (bL (bR mb6))))) (s100)
abbrev I286 := mkInpwA 49932 33284 L286 (inpA 4094)
abbrev f286 (k : ℕ) (s : St) := !nopt1F 49932 33284 16648 511 0 k true s.ls s.pz s.ws
abbrev r286 : List St := genRoots 511 0 0 4 [] 49932 I286
lemma o286 : r286.all (f286 4) = true := by decide +kernel
lemma s286 : SubRefuteFrom 49932 (inpA 4094) 4 := prove_submatAGS (bR (bR (bR (bR mc4)))) ball_nil o286
lemma s287 : SubRefuteFrom 201375756 (inpA 4094) 4 := trAF (bR (bR (bR (bL (bR mb6))))) (s286)
abbrev I288 := mkInpwA 494262109 151361028 L288 (inpA 4094)
abbrev f288 (k : ℕ) (s : St) := !nopt1F 494262109 151361028 342901081 0x7ffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev r288 : List St := genRoots 0x7ffffffffffffffffffffffff 0x20820820820820820 0x269a69a49218a28a2 11 [] 494262109 I288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288 : r288.all (f288 11) = true := by decide +kernel
lemma s288 : SubRefuteFrom 494262109 (inpA 4094) 11 := prove_submatAGS (bL (bL (bL mc5))) (bc (s53) (bc (s284) (bc (s285) (bc (s100) (bc (s218) (bc (s214) (bc (s31) (bc (s49) (bc (s50) (bc (s97) (bc (s287) ball_nil))))))))))) o288
lemma s289 : RootFree CELL_FULL (inpA 4062) 13 (inpA 4062) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bR mb6))))) (srM (bR (bL (bL (bR (bR mb6))))) s288)
lemma s290 : RootFree CELL_FULL (inpA 4030) 13 (inpA 4030) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bR mb6))))) (srM (bR (bR (bL (bR (bR mb6))))) s100)
lemma s291 : RootFree CELL_FULL (inpA 4029) 13 (inpA 4029) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bR mb6))))) (srM (bR (bL (bR (bR (bR mb6))))) s65)
lemma s292 : RootFree CELL_FULL (inpA 4027) 13 (inpA 4027) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bR mb6))))) (srM (bR (bR (bR (bR (bR mb6))))) s210)
lemma s293 : RootFree CELL_FULL (inpA 4023) 13 (inpA 4023) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bL mb7))))) (srM (bR (bL (bL (bL (bL mb7))))) s44)
lemma s294 : RootFree CELL_FULL (inpA 4015) 13 (inpA 4015) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bL mb7))))) (srM (bR (bR (bL (bL (bL mb7))))) s78)
lemma s295 : RootFree CELL_FULL (inpA 3999) 13 (inpA 3999) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL (bL mb7))))) (srM (bR (bL (bR (bL (bL mb7))))) s134)
lemma s296 : RootFree CELL_FULL (inpA 3966) 13 (inpA 3966) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bL mb7))))) (srM (bR (bR (bR (bL (bL mb7))))) s66)
lemma s297 : RootFree CELL_FULL (inpA 3965) 13 (inpA 3965) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bL mb7))))) (srM (bR (bL (bL (bR (bL mb7))))) s66)
lemma s298 : RootFree CELL_FULL (inpA 3963) 13 (inpA 3963) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bL mb7))))) (srM (bR (bR (bL (bR (bL mb7))))) s210)
lemma s299 : RootFree CELL_FULL (inpA 3959) 13 (inpA 3959) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bL mb7))))) (srM (bR (bL (bR (bR (bL mb7))))) s66)
lemma s300 : RootFree CELL_FULL (inpA 3951) 13 (inpA 3951) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bL mb7))))) (srM (bR (bR (bR (bR (bL mb7))))) s66)
lemma s301 : SubRefuteFrom 31632774976 (inpA 4063) 11 := trAF (bL (bL (bL (bL (bR mb7))))) (s288)
lemma s302 : RootFree CELL_FULL (inpA 3935) 13 (inpA 3935) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bL (bR mb7))))) (srM (bL (bR (bL (bL (bR mb7))))) s301)
lemma s303 : RootFree CELL_FULL (inpA 3838) 13 (inpA 3838) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bR mb7))))) (srM (bL (bL (bR (bL (bR mb7))))) s100)
lemma s304 : RootFree CELL_FULL (inpA 3837) 13 (inpA 3837) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bL (bR mb7))))) (srM (bL (bR (bR (bL (bR mb7))))) s54)
lemma s305 : RootFree CELL_FULL (inpA 3835) 13 (inpA 3835) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bL (bR mb7))))) (srM (bL (bL (bL (bR (bR mb7))))) s210)
lemma s306 : RootFree CELL_FULL (inpA 3831) 13 (inpA 3831) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bR (bR mb7))))) (srM (bL (bR (bL (bR (bR mb7))))) s54)
lemma s307 : RootFree CELL_FULL (inpA 3823) 13 (inpA 3823) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bR (bR mb7))))) (srM (bL (bL (bR (bR (bR mb7))))) s54)
lemma s308 : RootFree CELL_FULL (inpA 3807) 13 (inpA 3807) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bR (bR mb7))))) (srM (bL (bR (bR (bR (bR mb7))))) s134)
lemma s309 : RootFree CELL_FULL (inpA 3582) 13 (inpA 3582) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bR mb7))))) (srM (bL (bL (bL (bL (bL mb8))))) s100)
lemma s310 : RootFree CELL_FULL (inpA 3581) 13 (inpA 3581) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bL (bL mb8))))) (srM (bL (bR (bL (bL (bL mb8))))) s65)
lemma s311 : RootFree CELL_FULL (inpA 3579) 13 (inpA 3579) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bL mb8))))) (srM (bL (bL (bR (bL (bL mb8))))) s210)
lemma s312 : RootFree CELL_FULL (inpA 3575) 13 (inpA 3575) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bL (bL mb8))))) (s141)
lemma s313 : RootFree CELL_FULL (inpA 3567) 13 (inpA 3567) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bL mb8))))) (srM (bR (bR (bR (bL (bL mb8))))) s78)
lemma s314 : RootFree CELL_FULL (inpA 3551) 13 (inpA 3551) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bL mb8))))) (srM (bR (bL (bL (bR (bL mb8))))) s134)
lemma s315 : RootFree CELL_FULL (inpA 3070) 13 (inpA 3070) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bL mb8))))) (srM (bR (bL (bR (bR (bL mb3))))) s285)
lemma s316 : RootFree CELL_FULL (inpA 3069) 13 (inpA 3069) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bR (bL mb8))))) (srM (bL (bL (bR (bR (bL mb3))))) s65)
lemma s317 : RootFree CELL_FULL (inpA 3067) 13 (inpA 3067) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bL mb8))))) (srM (bR (bL (bR (bR (bL mb8))))) s210)
lemma s318 : RootFree CELL_FULL (inpA 3063) 13 (inpA 3063) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bL mb8))))) (s140)
lemma s319 : RootFree CELL_FULL (inpA 3055) 13 (inpA 3055) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bL mb8))))) (s143)
lemma s320 : RootFree CELL_FULL (inpA 3039) 13 (inpA 3039) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bR mb8))))) (srK (by decide) (srM (bR (bL (bL (bL (bR mb8))))) s301))
lemma s321 : RootFree CELL_FULL (inpA 2046) 13 (inpA 2046) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bR mb8))))) (srM (bL (bL (bR (bL (bL mb5))))) s219)
lemma s322 : RootFree CELL_FULL (inpA 2045) 13 (inpA 2045) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bR mb8))))) (s212)
lemma s323 : RootFree CELL_FULL (inpA 2043) 13 (inpA 2043) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL (bR mb8))))) (srM (bR (bL (bR (bR (bR mb4))))) s210)
lemma s324 : RootFree CELL_FULL (inpA 2039) 13 (inpA 2039) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bL (bR mb8))))) (s185)
lemma s325 : RootFree CELL_FULL (inpA 2031) 13 (inpA 2031) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bR mb8))))) (s186)
lemma s326 : RootFree CELL_FULL (inpA 2015) 13 (inpA 2015) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bL (bR mb8))))) (srM (bL (bL (bL (bR (bR mb8))))) s301)
lemma s327 : RootFree CELL_FULL (inpA 3998) 13 (inpA 3998) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bR (bR mb8))))) (srM (bL (bR (bL (bR (bR mb8))))) s288)
lemma s328 : SubRefuteFrom 15032386432 (inpA 4063) 4 := trAF (bR (bR (bL (bR (bR mb8))))) (s35)
lemma s329 : SubRefuteFrom 7516221440 (inpA 4063) 4 := trAF (bL (bL (bR (bR (bR mb8))))) (s35)
abbrev I330 := mkInpwA 16106189760 6442496640 L330 (inpA 3935)
abbrev f330 (k : ℕ) (s : St) := !nopt1F 16106189760 6442496640 9663693120 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r330 : List St := genRoots 0x7ffffffff 2080 2275 8 [] 16106189760 I330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o330 : r330.all (f330 8) = true := by decide +kernel
lemma s330 : SubRefuteFrom 16106189760 (inpA 3935) 8 := prove_submatAGS (bR (bL (bL mc5))) (bc (srM (bL (bR (bL (bL (bR mb7))))) s328) (bc (srM (bL (bR (bL (bL (bR mb7))))) s329) ball_nil)) o330
lemma s331 : SubRefuteFrom 16110120960 (inpA 3935) 8 := trAF (bR (bL (bR (bR (bR mb8))))) (s330)
lemma s332 : SubRefuteFrom 2884288 (inpA 4087) 4 := trAF (bL (bR (bR (bR (bR mb8))))) (s35)
lemma s333 : SubRefuteFrom 1835015 (inpA 4087) 4 := trAF (bR (bR (bR (bR (bR mb8))))) (s35)
abbrev I334 := mkInpwA 3933135 787078 L334 (inpA 3959)
abbrev f334 (k : ℕ) (s : St) := !nopt1F 3933135 787078 3146057 0xfffffffff 2080 k true s.ls s.pz s.ws
abbrev r334 : List St := genRoots 0xfffffffff 2080 2275 8 [] 3933135 I334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o334 : r334.all (f334 8) = true := by decide +kernel
lemma s334 : SubRefuteFrom 3933135 (inpA 3959) 8 := prove_submatAGS (bL (bR (bL mc5))) (bc (srM (bL (bL (bL (bL mb9)))) s332) (bc (srM (bL (bL (bL (bL mb9)))) s333) ball_nil)) o334
lemma s335 : SubRefuteFrom 16110060480 (inpA 3935) 8 := trAF (bL (bR (bL (bL (bL mb9))))) (s334)
lemma s336 : SubRefuteFrom 15036112896 (inpA 3967) 5 := trAF (bR (bR (bL (bL (bL mb9))))) (s2)
lemma s337 : SubRefuteFrom 7516221888 (inpA 3967) 5 := trAF (bL (bR (bL (bL mb9)))) (s2)
abbrev I338 := mkInpwA 16110121920 6443283072 L338 (inpA 3935)
abbrev f338 (k : ℕ) (s : St) := !nopt1F 16110121920 6443283072 9666838848 0x7fffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r338 : List St := genRoots 0x7fffffffffffffff 0x20820820 0x24921861 10 [] 16110121920 I338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o338 : r338.all (f338 10) = true := by decide +kernel
lemma s338 : SubRefuteFrom 16110121920 (inpA 3935) 10 := prove_submatAGS (bR (bR (bL mc5))) (bc (s331) (bc (s335) (bc (s330) (bc (srM (bL (bR (bR (bL (bL mb9))))) s336) (bc (srM (bL (bR (bR (bL (bL mb9))))) s337) ball_nil))))) o338
lemma s339 : RootFree CELL_FULL (inpA 3934) 13 (inpA 3934) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bL (bL mb9))))) (srM (bL (bL (bR (bL mb9)))) s338)
lemma s340 : RootFree CELL_FULL (inpA 3806) 13 (inpA 3806) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bL mb9))))) (srM (bR (bR (bL (bR (bL mb9))))) s288)
lemma s341 : RootFree CELL_FULL (inpA 3550) 13 (inpA 3550) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL mb9)))) (srM (bL (bR (bR (bR (bL mb9))))) s288)
lemma s342 : RootFree CELL_FULL (inpA 3038) 13 (inpA 3038) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bL mb9))))) (srM (bL (bL (bL (bR mb9)))) s288)
lemma s343 : SubRefuteFrom 9850917 (inpA 4094) 6 := trAF (bL (bR (bL (bL (bR mb9))))) (s31)
lemma s344 : SubRefuteFrom 183084 (inpA 4094) 6 := trAF (bR (bR (bL (bL (bR mb9))))) (s31)
lemma s345 : SubRefuteFrom 9584676 (inpA 4094) 4 := trAF (bL (bR (bL (bR mb9)))) (s7)
lemma s346 : SubRefuteFrom 149796 (inpA 4094) 4 := trAF (bL (bR (bR (bL (bR mb9))))) (s7)
abbrev I347 := mkInpwA 11799405 262660 L347 (inpA 4094)
abbrev f347 (k : ℕ) (s : St) := !nopt1F 11799405 262660 11536745 0x7ffffff 2080 k true s.ls s.pz s.ws
abbrev r347 : List St := genRoots 0x7ffffff 2080 2145 6 [] 11799405 I347
lemma o347 : r347.all (f347 6) = true := by decide +kernel
lemma s347 : SubRefuteFrom 11799405 (inpA 4094) 6 := prove_submatAGS (bL (bL (bR mc5))) (bc (s98) (bc (s99) ball_nil)) o347
abbrev I348 := mkInpwA 11983725 430596 L348 (inpA 4094)
abbrev f348 (k : ℕ) (s : St) := !nopt1F 11983725 430596 11553129 0xfffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r348 : List St := genRoots 0xfffffffffffffff 0x820820820 0x8a49228a0 9 [] 11983725 I348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o348 : r348.all (f348 9) = true := by decide +kernel
lemma s348 : SubRefuteFrom 11983725 (inpA 4094) 9 := prove_submatAGS (bR (bL (bR mc5))) (bc (s100) (bc (s343) (bc (s344) (bc (s345) (bc (s346) (bc (s347) ball_nil)))))) o348
lemma s349 : SubRefuteFrom 889412981 (inpA 4094) 9 := trAF (bR (bR (bR (bL (bR mb9))))) (s348)
lemma s350 : SubRefuteFrom 766955565 (inpA 4094) 9 := trAF (bL (bL (bR (bR mb9)))) (s218)
lemma s351 : SubRefuteFrom 755161965 (inpA 4094) 9 := trAF (bL (bR (bL (bR (bR mb9))))) (s218)
lemma s352 : SubRefuteFrom 13897077 (inpA 4094) 6 := trAF (bR (bR (bL (bR (bR mb9))))) (s347)
lemma s353 : SubRefuteFrom 889195893 (inpA 4094) 6 := trAF (bL (bL (bR (bR (bR mb9))))) (s347)
abbrev I354 := mkInpwA 1039404925 151258628 L354 (inpA 2046)
abbrev f354 (k : ℕ) (s : St) := !nopt1F 1039404925 151258628 888146297 0xfffffffffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev r354 : List St := genRoots 0xfffffffffffffffffffff 0x820820820820 0x8e38e38e3861 10 [] 1039404925 I354
abbrev k354 := r354.flatMap (fun s => kids1St 1039404925 0xfffffffffffffffffffff 0x820820820820 9 (true, s))
abbrev fp354 (q : Bool × St) := !nopt1F 1039404925 151258628 888146297 0xfffffffffffffffffffff 0x820820820820 9 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j354_0 : (k354.take 18).all (fp354) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j354_1 : (k354.drop 18).all (fp354) = true := by decide +kernel
lemma ok354 : k354.all (fp354) = true := all_first k354 (fp354) 18 j354_0 j354_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o354 : r354.all (f354 10) = true := nopt1F_step_expand 1039404925 151258628 888146297 0xfffffffffffffffffffff 0x820820820820 7 r354 (by decide +kernel) ok354
lemma s354 : SubRefuteFrom 1039404925 (inpA 2046) 10 := prove_submatAGS (bL (bR (bR mc5))) (bc (srM (bL (bL (bR (bL (bL mb5))))) s53) (bc (srM (bL (bL (bR (bL (bL mb5))))) s101) (bc (srM (bL (bL (bR (bL (bL mb5))))) s47) (bc (srM (bL (bL (bR (bL (bL mb5))))) s216) (bc (srM (bL (bL (bR (bL (bL mb5))))) s48) (bc (srM (bL (bL (bR (bL (bL mb5))))) s352) (bc (srM (bL (bL (bR (bL (bL mb5))))) s347) (bc (srM (bL (bL (bR (bL (bL mb5))))) s353) ball_nil)))))))) o354
abbrev I355 := mkInpwA 9853285 397316 L355 (inpA 4094)
abbrev f355 (k : ℕ) (s : St) := !nopt1F 9853285 397316 9455969 0xffffffff 32 k true s.ls s.pz s.ws
abbrev r355 : List St := genRoots 0xffffffff 32 32 7 [] 9853285 I355
lemma o355 : r355.all (f355 7) = true := by decide +kernel
lemma s355 : SubRefuteFrom 9853285 (inpA 4094) 7 := prove_submatAGS (bL (bR (bR (bR mc5)))) (bc (s343) ball_nil) o355
lemma s356 : SubRefuteFrom 749912108 (inpA 4094) 7 := trAF (bR (bL (bR (bR (bR mb9))))) (s355)
abbrev I357 := mkInpwA 1039654781 151492100 L357 (inpA 2046)
abbrev f357 (k : ℕ) (s : St) := !nopt1F 1039654781 151492100 888162681 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r357 : List St := genRoots 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820 0x248618a28a2 12 [] 1039654781 I357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o357 : r357.all (f357 12) = true := by decide +kernel
lemma s357 : SubRefuteFrom 1039654781 (inpA 2046) 12 := prove_submatAGS (bR (bR (bR (bR mc5)))) (bc (srM (bL (bL (bR (bL (bL mb5))))) s349) (bc (srM (bL (bL (bR (bL (bL mb5))))) s350) (bc (srM (bL (bL (bR (bL (bL mb5))))) s351) (bc (srM (bL (bL (bR (bL (bL mb5))))) s348) (bc (s354) (bc (s220) (bc (srM (bL (bL (bR (bL (bL mb5))))) s356) ball_nil))))))) o357
lemma s358 : RootFree CELL_FULL (inpA 2014) 13 (inpA 2014) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bR mb9))))) (srM (bR (bR (bR (bR (bR mb9))))) s357)
abbrev allMasks : List ℕ := [2014,2015,2031,2039,2043,2045,2046,2047,3038,3039,3055,3063,3067,3069,3070,3071,3550,3551,3567,3575,3579,3581,3582,3583,3806,3807,3823,3831,3835,3837,3838,3839,3934,3935,3951,3959,3963,3965,3966,3967,3998,3999,4015,4023,4027,4029,4030,4031,4062,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hFullChk : checkNodeS CELL_FULL TARGET_FULL 62125001081 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : (genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL)).all (fun s => allMasks.any (fun m => s.ws.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 13 := fullRefuteG hFullChk fullInputProper rootsCovered (bc (s358) (bc (s326) (bc (s325) (bc (s324) (bc (s323) (bc (s322) (bc (s321) (bc (s283) (bc (s342) (bc (s320) (bc (s319) (bc (s318) (bc (s317) (bc (s316) (bc (s315) (bc (s174) (bc (s341) (bc (s314) (bc (s313) (bc (s312) (bc (s311) (bc (s310) (bc (s309) (bc (s139) (bc (s340) (bc (s308) (bc (s307) (bc (s306) (bc (s305) (bc (s304) (bc (s303) (bc (s138) (bc (s339) (bc (s302) (bc (s300) (bc (s299) (bc (s298) (bc (s297) (bc (s296) (bc (s137) (bc (s327) (bc (s295) (bc (s294) (bc (s293) (bc (s292) (bc (s291) (bc (s290) (bc (s136) (bc (s289) (bc (s135) (bc (s133) (bc (s132) (bc (s28) (bc (s131) (bc (s130) (bc (s129) ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hN : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6594475654 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := buildN_mono (nu2 := 1) (to_buildNM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs (by rw [notCountL_eq_notCount]; exact hN)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hn : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (6594475654 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124808__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hn (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 22]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [19, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124808__k14_aux

open PEqualNP.Outside.V_meta_124808__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124808__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => lower C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

