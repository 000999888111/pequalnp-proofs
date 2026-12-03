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

namespace PEqualNP.Outside.V_meta_124918__k14_aux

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
def TARGET_FULL : ℕ := 14414506879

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
lemma hGOAL_eq : enc (allCells.map (fun p => (14414506879 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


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
abbrev L2 := [(786627,4)]
abbrev L3 : List (ℕ × ℕ) := []
abbrev L4 := [(4981971,6),(79059,5)]
abbrev L13 := [(37590141155,8),(20406075411,6),(13110450,6)]
abbrev L16 := [(56706993460,8),(40812153254,8),(23997186070,8),(851971250,8),(374867350,8),(58902183990,9),(57996217782,9)]
abbrev L20 : List (ℕ × ℕ) := []
abbrev L23 := [(51118272,5),(1597824,5)]
abbrev L25 : List (ℕ × ℕ) := []
abbrev L28 : List (ℕ × ℕ) := []
abbrev L31 := [(37590282240,6),(37590141120,6),(37581109440,6),(9320640,6)]
abbrev L32 : List (ℕ × ℕ) := []
abbrev L33 : List (ℕ × ℕ) := []
abbrev L34 := [(5059776,7),(6657600,6)]
abbrev L38 : List (ℕ × ℕ) := []
abbrev L39 := [(40812153216,7),(374867328,6),(54539062400,7)]
abbrev L44 : List (ℕ × ℕ) := []
abbrev L48 := [(1864128,6),(1835463,5)]
abbrev L51 := [(41439725952,6),(40349356032,6),(38168309760,6),(37581109440,6),(7633661952,6),(587348160,6),(117469632,6),(41876093376,7),(40349358400,7)]
abbrev L54 := [(37590141120,7),(54539062400,7)]
abbrev L57 : List (ℕ × ℕ) := []
abbrev L58 := [(40349356032,6),(40358903808,4)]
abbrev L59 := [(7635496960,8),(37590282240,6),(40359055360,7)]
abbrev L66 := [(5059776,6)]
abbrev L68 : List (ℕ × ℕ) := []
abbrev L70 := [(41439725952,6),(40812153216,6),(37590141120,6),(7635468288,6),(596379840,6),(119275968,6),(42540466176,7),(42530245056,7),(7518027776,4)]
abbrev L72 : List (ℕ × ℕ) := []
abbrev L75 := [(42530402304,8),(37590284480,8),(852176000,8),(58902187392,9),(57797729600,9),(55629843648,9),(42540625920,9),(42540468672,9),(822086720,5),(570566784,5),(9054336,5)]
abbrev L76 : List (ℕ × ℕ) := []
abbrev L79 := [(56706990080,5),(52344916992,5)]
abbrev L80 := [(56706993408,8)]
abbrev L82 := [(57797512512,9)]
abbrev L84 := [(822284288,4)]
abbrev L85 := [(835129344,6)]
abbrev L86 := [(835132480,9)]
abbrev L88 := [(25088061440,10)]
abbrev L89 : List (ℕ × ℕ) := []
abbrev L90 := [(822287424,8)]
abbrev L92 := [(22906490880,9)]
abbrev L94 := [(851971200,7)]
abbrev L96 := [(5059776,7)]
abbrev L100 := [(56720624896,8),(41439725990,8),(851971250,8),(37077649536,5)]
abbrev L102 := [(58902408576,11)]
abbrev L108 := [(37590284480,8),(52613553216,6),(20406153216,6),(5059776,6),(52626398272,7),(18253681728,4)]
abbrev L111 := [(352408896,6)]
abbrev L113 := [(374867328,6),(352408896,6),(119275968,6),(117469632,6),(5059776,6),(1864128,6),(374957440,7),(357913920,7),(323826880,7)]
abbrev L119 := [(56706993408,7),(54774414528,9),(25088061440,9),(392000960,9),(56706990080,5),(22548664320,5),(18538893312,5),(285283392,5),(21810462720,5)]
abbrev L135 := [(5059776,7),(323826880,8),(352407552,5),(285283392,5),(117469184,5),(83906880,5),(51118272,5),(50344128,5),(4981952,5),(87360,5),(29120,5),(1864128,6),(357913920,7)]
abbrev L137 := [(25088061440,10)]
abbrev L140 : List (ℕ × ℕ) := []
abbrev L142 := [(851971200,7),(374867328,7),(817892352,5),(14159232,5)]
abbrev L147 : List (ℕ × ℕ) := []
abbrev L150 := [(37590141120,6)]
abbrev L154 := [(851971200,7),(374867328,7),(920128896,8),(52344916992,5),(37077649536,5),(36516137088,5),(817892352,5),(340788480,5),(102236544,5),(56706993408,6),(41439725952,6),(40812153216,6),(57996217728,7),(21810382080,4),(579340416,5),(14159232,5)]
abbrev L156 := [(58902187392,10)]
abbrev L157 := [(59993190400,11),(59992968640,11)]
abbrev L162 := [(1597824,5),(798912,5),(29120,5)]
abbrev L167 := [(41439725952,7),(40812153216,7),(37590141120,7),(7635468288,7),(119275968,7),(3272343552,5),(587204800,5)]
abbrev L173 := [(37590141120,7),(7518056448,7),(1864128,7),(40812308864,8),(37590284480,8),(7516221440,5),(1835456,5)]
abbrev L174 := [(42540468672,10),(41886316992,10)]
abbrev L180 := [(119275968,7),(1864128,7),(117440960,5),(100688256,5),(51118272,5),(50344128,5),(1597824,5),(29120,5)]
abbrev L182 := [(7635496960,9)]
abbrev L184 := [(58902187392,10)]
abbrev L189 := [(58902408576,11),(57797512512,8),(42530245056,8),(20724920320,8),(323826880,8)]
abbrev L191 := [(40812153216,7),(37590141120,7),(596523200,8),(119304640,8),(42540625920,9),(1597824,5)]
abbrev L192 := [(42540628416,11)]
abbrev L197 := [(37590284480,8),(57797729600,9),(42540468672,9),(42530404800,9),(25088061440,9),(869219520,9),(392000960,9),(56706993408,6),(53435633664,6),(52613553216,6),(117469632,6),(822287424,6),(7518056448,6)]
abbrev L220 := [(1864128,7),(3670912,5),(2884288,5),(45760,5)]
abbrev L223 := [(119304640,9),(255591360,8),(3994560,8),(234881920,5),(3670912,5),(2884288,5),(45760,5)]
abbrev L243 : List (ℕ × ℕ) := []
abbrev L246 := [(47982837804,5),(221511693,5)]
abbrev L248 := [(13110450,6)]
abbrev L252 := [(851971250,8),(63265308730,8),(62292233914,8),(60129545784,5),(45097159338,5)]
abbrev L259 := [(67628433470,10),(66588250046,10),(65446874940,10),(63265312442,10),(56706993460,8),(50163878784,8),(40812153254,8),(23997186070,8),(851971250,8),(374867350,8),(60129545784,5),(47256174636,5),(64440241980,8)]
abbrev L260 := [(67628437438,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb0 : ((((((checkTransportA [(17,23),(16,22),(15,21),(14,20),(13,19),(12,18)] 786627 12483 INP_ALL INP_ALL) && (checkTransportA [(33,34),(32,34),(31,35),(30,35),(26,29),(25,28),(24,27),(23,33),(22,35),(21,31),(20,30),(19,32),(18,34),(17,25),(16,27),(15,26),(14,28),(13,24),(12,29),(11,27),(10,29),(9,25),(8,24),(7,26),(6,28),(4,5),(3,4),(2,4),(1,2),(0,4)] 56706993460 5059795 (inpA 4094) (inpA 4094))) && ((checkTransportA [(34,35),(31,32),(30,32),(29,35),(28,34),(27,33),(26,30),(25,32),(24,31),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,23),(16,22),(15,21),(14,19),(13,18),(12,20),(11,22),(10,23),(9,21),(8,18),(7,20),(6,19),(4,5),(1,2),(0,1)] 40812153254 5059795 (inpA 4094) (inpA 4094)) && (checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(11,35),(10,34),(9,33),(8,30),(7,31),(6,32),(0,2)] 23997186070 5059795 (inpA 4094) (inpA 4094)))) && (((checkTransportA [(33,35),(32,35),(30,35),(26,29),(24,27),(21,23),(20,23),(18,23),(17,27),(16,28),(15,26),(14,24),(13,25),(12,29),(9,11),(8,11),(6,11),(3,5),(2,5),(0,5)] 851971250 5059795 (inpA 4094) (inpA 4094)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 374867350 5059795 (inpA 4094) (inpA 4094))) && ((checkTransportA [(34,35),(30,31),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,34),(22,35),(21,33),(20,32),(19,30),(18,31),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,22),(10,23),(9,21),(8,20),(7,18),(6,19),(4,5),(0,1)] 37590141155 5059795 (inpA 4094) (inpA 4094)) && (checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(17,35),(16,34),(15,33),(14,32),(13,31),(12,30),(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 20406075411 4981971 (inpA 4094) (inpA 4094))))) && ((((checkTransportA [(33,35),(32,35),(31,35),(30,31),(27,29),(26,29),(25,29),(24,25),(21,23),(20,21),(19,21),(18,23),(15,17),(14,17),(13,17),(12,13),(11,21),(10,22),(9,20),(8,18),(7,23),(6,19),(3,5),(2,5),(1,5),(0,1)] 13110450 4981971 (inpA 4094) (inpA 4094)) && (checkTransportA [(31,32),(30,32),(28,29),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,29),(16,28),(15,27),(14,25),(13,24),(12,26),(11,28),(10,29),(9,27),(8,24),(7,26),(6,25),(4,5),(1,2),(0,1)] 58902183990 54774205683 (inpA 4094) (inpA 4094))) && ((checkTransportA [(30,32),(24,26),(18,20),(12,14),(6,8),(0,2)] 57996217782 54774205683 (inpA 4094) (inpA 4094)) && (checkSingleKill 58902187446 10 13 (inpA 4094)))) && (((checkTransportA [(30,33),(28,32),(24,27),(22,35),(20,29),(18,21),(17,18),(16,30),(14,24),(12,15),(11,19),(10,31),(9,13),(8,25),(6,9),(5,21),(4,33),(3,15),(2,27),(1,9),(0,3)] 67628437376 58902187446 (inpA 3583) (inpA 4094)) && (checkSingleKill 67628437376 10 13 (inpA 3583))) && ((checkTransportA [(30,31),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,23),(10,22),(9,21),(8,20),(7,18),(6,19),(5,29),(4,28),(3,27),(2,26),(1,24),(0,25)] 51118272 12483 (inpA 4087) (inpA 4093)) && (checkTransportA [(31,32),(30,31),(25,26),(24,25),(19,20),(18,19),(17,23),(16,22),(15,21),(14,19),(13,18),(12,20),(11,23),(10,22),(9,21),(8,18),(7,20),(6,19),(5,17),(4,16),(3,15),(2,12),(1,14),(0,13)] 1597824 12483 (inpA 4087) (inpA 4093)))))) && (((((checkTransportA [(30,34),(28,32),(24,32),(22,35),(20,29),(18,35),(17,19),(16,31),(14,25),(12,31),(11,18),(10,30),(9,33),(8,24),(7,12),(6,30),(5,21),(4,9),(2,27),(1,15),(0,33)] 42530402304 119304640 (inpA 2047) (inpA 4087)) && (checkTransportA [(34,35),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(22,23),(16,17),(11,34),(10,35),(9,33),(8,32),(7,31),(6,30),(4,5)] 37590282240 5059776 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(30,31),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,34),(22,35),(21,33),(20,32),(19,30),(18,31),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,22),(10,23),(9,21),(8,20),(7,18),(6,19),(4,5),(0,1)] 37590141120 5059776 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(32,33),(30,31),(29,33),(28,32),(27,35),(26,34),(25,31),(24,30),(23,34),(22,33),(21,32),(20,35),(19,30),(18,31),(15,17),(14,16),(11,16),(10,15),(9,14),(8,17),(7,12),(6,13),(4,5),(3,5),(2,5),(0,1)] 37581109440 1864128 INP_ALL INP_ALL))) && (((checkTransportA [(34,35),(33,35),(32,35),(28,29),(27,29),(26,29),(22,23),(21,23),(20,23),(16,17),(15,17),(14,17),(10,11),(9,11),(8,11),(4,5),(3,5),(2,5)] 9320640 1864128 INP_ALL INP_ALL) && (checkTransportA [(33,35),(30,31),(29,32),(28,34),(27,30),(26,35),(25,26),(24,30),(23,34),(21,28),(20,23),(19,28),(18,23),(17,31),(16,19),(15,25),(14,24),(13,25),(12,29),(11,35),(10,23),(9,17),(8,30),(7,29),(6,11),(5,30),(4,18),(3,12),(2,6),(1,24),(0,6)] 852176000 7190208 (inpA 2047) (inpA 4093))) && ((checkTransportA [(34,35),(31,32),(30,32),(29,35),(28,34),(27,33),(26,30),(25,32),(24,31),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,23),(16,22),(15,21),(14,19),(13,18),(12,20),(11,22),(10,23),(9,21),(8,18),(7,20),(6,19),(4,5),(1,2),(0,1)] 40812153216 5059776 (inpA 4087) (inpA 4093)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 374867328 5059776 INP_ALL INP_ALL)))) && ((((checkTransportA [(28,32),(22,35),(20,29),(17,21),(16,33),(14,27),(11,19),(10,31),(9,13),(8,25),(5,18),(4,30),(3,12),(2,24),(1,6)] 58902187392 58902187392 (inpA 2047) (inpA 4087)) && (checkTransportA [(31,32),(30,32),(28,29),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,29),(16,28),(15,27),(14,25),(13,24),(12,26),(11,28),(10,29),(9,27),(8,24),(7,26),(6,25),(4,5),(1,2),(0,1)] 41439725952 5059776 INP_ALL INP_ALL)) && ((checkTransportA [(29,31),(28,30),(27,35),(26,32),(25,34),(24,33),(23,28),(22,27),(21,25),(20,26),(19,24),(18,29),(17,34),(16,33),(15,31),(14,32),(13,30),(12,35),(11,16),(10,15),(9,13),(8,14),(7,12),(6,17),(4,5),(3,5),(1,5),(0,5)] 40349356032 1864128 INP_ALL INP_ALL) && (checkTransportA [(33,35),(32,34),(31,35),(30,34),(26,29),(25,28),(24,27),(23,34),(22,33),(21,32),(20,31),(19,30),(18,35),(17,28),(16,27),(15,26),(14,25),(13,24),(12,29),(11,16),(10,15),(9,14),(8,13),(7,12),(6,17),(4,5),(3,5),(2,5),(1,5),(0,5)] 38168309760 1864128 INP_ALL INP_ALL))) && (((checkTransportA [(23,35),(22,34),(21,33),(20,32),(19,31),(18,30),(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 7633661952 117469632 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,35),(32,35),(28,29),(27,29),(26,29),(22,23),(21,23),(20,23),(16,17),(15,17),(14,17),(10,11),(9,11),(8,11),(4,5),(3,5),(2,5)] 587348160 117469632 INP_ALL INP_ALL)) && ((checkTransportA [(33,34),(32,33),(30,31),(27,28),(26,27),(24,25),(18,19),(17,23),(16,21),(15,20),(14,22),(13,19),(12,18),(11,23),(10,20),(9,22),(8,21),(7,18),(6,19),(3,4),(2,3),(0,1)] 1835463 79059 INP_ALL INP_ALL) && (checkTransportA [(33,35),(31,32),(30,34),(29,30),(28,33),(27,30),(26,32),(25,26),(24,33),(23,25),(22,29),(21,24),(20,35),(19,29),(18,31),(17,29),(16,23),(15,26),(14,24),(13,17),(12,35),(11,24),(10,18),(9,32),(8,30),(7,12),(6,30),(5,26),(4,20),(3,8),(2,8),(1,14),(0,32)] 41876093376 1864135 INP_ALL INP_ALL)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb1 : ((((((checkTransportA [(34,35),(33,35),(31,35),(30,35),(29,30),(28,35),(27,34),(26,32),(25,33),(24,31),(23,28),(22,27),(21,25),(20,26),(19,24),(18,29),(17,34),(16,33),(15,31),(14,32),(13,30),(12,35),(11,16),(10,15),(9,13),(8,14),(7,12),(6,17),(5,10),(4,9),(3,7),(2,8),(1,6),(0,11)] 40349358400 1864135 INP_ALL INP_ALL) && (checkTransportA [(33,34),(31,34),(27,28),(25,28),(21,22),(19,22),(15,16),(13,16),(9,10),(7,10),(3,4),(1,4)] 57797729600 42530404800 INP_ALL INP_ALL)) && ((checkTransportA [(34,35),(30,31),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,34),(22,35),(21,33),(20,32),(19,30),(18,31),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,22),(10,23),(9,21),(8,20),(7,18),(6,19),(4,5),(0,1)] 37590141120 5059776 (inpA 4087) (inpA 4093)) && (checkTransportA [(28,30),(22,35),(18,29),(17,21),(16,33),(12,27),(11,19),(10,31),(9,13),(6,25),(5,20),(4,32),(3,14),(1,8),(0,26)] 55629843648 55629843648 (inpA 2047) (inpA 4087)))) && (((checkTransportA [(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 7635496960 119304640 (inpA 4087) (inpA 4087)) && (checkTransportA [(24,32),(20,29),(18,35),(17,19),(14,25),(12,31),(11,22),(8,28),(7,16),(6,34),(5,21),(4,9),(2,27),(1,15),(0,33)] 42540625920 42540625920 (inpA 2047) (inpA 4087))) && ((checkTransportA [(34,35),(31,32),(30,32),(29,35),(28,34),(27,33),(26,30),(25,32),(24,31),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,23),(16,22),(15,21),(14,19),(13,18),(12,20),(11,22),(10,23),(9,21),(8,18),(7,20),(6,19),(4,5),(1,2),(0,1)] 40812153216 5059776 INP_ALL INP_ALL) && (checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(11,35),(10,34),(9,33),(8,30),(7,31),(6,32),(0,2)] 7635468288 1864128 INP_ALL INP_ALL)))) && ((((checkTransportA [(34,35),(33,35),(32,35),(30,35),(28,29),(27,28),(26,29),(24,28),(22,23),(21,23),(20,23),(18,23),(17,28),(16,27),(15,26),(14,24),(13,25),(12,29),(10,11),(9,11),(8,11),(6,11),(4,5),(3,5),(2,5),(0,5)] 596379840 1864128 INP_ALL INP_ALL) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 119275968 1864128 INP_ALL INP_ALL)) && ((checkTransportA [(33,34),(31,33),(27,28),(25,27),(24,32),(21,22),(20,29),(19,21),(18,35),(17,19),(14,25),(13,16),(12,31),(11,22),(10,16),(9,10),(8,28),(7,15),(6,34),(5,21),(4,15),(3,9),(2,27),(1,3),(0,33)] 42540466176 40359055360 INP_ALL INP_ALL) && (checkTransportA [(32,33),(30,33),(28,33),(24,27),(22,35),(21,29),(20,29),(18,29),(17,20),(16,32),(15,24),(14,24),(13,25),(12,26),(11,19),(10,31),(9,13),(8,25),(6,25),(5,18),(4,30),(3,12),(2,24),(1,6),(0,24)] 42530245056 5059795 INP_ALL INP_ALL))) && (((checkTransportA [(30,31),(29,35),(28,33),(27,32),(26,34),(25,31),(24,30),(21,22),(20,22),(17,35),(16,32),(15,34),(14,33),(13,30),(12,31),(11,23),(10,20),(9,22),(8,21),(7,18),(6,19),(3,4),(2,3),(0,1)] 7518027776 79040 INP_ALL INP_ALL) && (checkTransportA [(33,35),(31,32),(30,34),(29,32),(28,30),(27,29),(26,35),(25,26),(24,30),(23,31),(22,25),(21,28),(20,24),(19,25),(18,29),(17,34),(16,22),(15,16),(14,18),(13,28),(12,23),(11,35),(10,23),(9,17),(8,30),(7,29),(6,11),(5,30),(4,18),(3,12),(2,6),(1,24),(0,6)] 822086720 12483 (inpA 2047) (inpA 4093))) && ((checkTransportA [(34,35),(31,33),(30,32),(29,33),(28,29),(27,35),(26,30),(25,27),(24,30),(23,32),(22,25),(21,29),(20,25),(19,26),(18,31),(17,31),(16,19),(15,24),(14,25),(13,25),(12,29),(11,35),(10,23),(9,30),(8,17),(7,29),(6,11),(5,30),(4,18),(3,6),(2,12),(1,24),(0,6)] 570566784 29120 (inpA 2047) (inpA 4093)) && (checkTransportA [(34,35),(30,33),(29,33),(28,35),(27,35),(26,31),(25,32),(24,30),(23,32),(22,26),(21,23),(19,20),(18,31),(17,31),(16,25),(15,18),(14,19),(13,19),(12,23),(11,35),(10,29),(9,30),(8,17),(7,23),(6,11),(5,30),(4,24),(3,6),(2,12),(1,18),(0,6)] 9054336 29120 (inpA 2047) (inpA 4093)))))) && (((((checkTransportA [(33,34),(30,31),(28,31),(27,28),(26,30),(24,25),(22,35),(21,22),(20,22),(19,29),(18,29),(17,20),(16,32),(15,34),(14,34),(13,28),(12,26),(11,22),(10,34),(9,16),(8,10),(7,30),(6,28),(5,18),(4,30),(3,12),(2,6),(1,24),(0,24)] 56706990080 4527168 (inpA 3071) (inpA 4093)) && (checkTransportA [(33,34),(32,35),(31,34),(30,35),(26,28),(25,29),(24,27),(23,33),(22,35),(21,32),(20,31),(19,30),(18,34),(17,26),(16,27),(15,25),(14,24),(13,28),(12,29),(11,27),(10,29),(9,26),(8,25),(7,24),(6,28),(4,5),(3,4),(2,4),(1,4),(0,4)] 52344916992 4527168 (inpA 4079) (inpA 4093))) && (((inpA 3055).all (fun a => (inpA 3071).contains a)) && ((inpA 3055).all (fun a => (inpA 4079).contains a)))) && (((checkTransportA [(30,31),(29,34),(24,25),(23,33),(22,27),(18,19),(17,30),(16,24),(15,18),(12,13),(11,32),(10,26),(9,20),(7,14),(6,7),(5,31),(4,25),(3,19),(2,7),(1,13),(0,1)] 57797512512 56707206400 (inpA 3055) (inpA 3055)) && (checkTransportA [(33,35),(32,34),(30,31),(29,32),(28,31),(27,28),(26,35),(25,34),(24,26),(23,31),(22,35),(21,29),(20,23),(19,35),(18,25),(17,35),(16,23),(15,30),(14,34),(13,17),(12,29),(11,30),(10,18),(9,24),(8,28),(7,12),(6,24),(5,34),(4,22),(3,10),(2,4),(1,16),(0,28)] 822284288 12483 INP_ALL INP_ALL)) && ((checkTransportA [(33,35),(32,35),(27,29),(26,27),(21,23),(20,21),(15,17),(14,15),(11,32),(10,34),(9,35),(8,33),(7,31),(6,30),(3,5),(2,3)] 25088061440 869219520 (inpA 3063) (inpA 3063)) && (checkTransportA [(32,35),(30,33),(26,29),(24,27),(21,23),(20,21),(18,20),(17,24),(16,28),(15,29),(14,27),(13,25),(12,26),(11,30),(10,34),(9,35),(8,33),(7,31),(6,32),(3,5),(2,3),(0,2)] 22906490880 835132480 (inpA 3067) (inpA 3055))))) && ((((checkTransportA [(33,35),(32,35),(30,35),(26,29),(24,27),(21,23),(20,23),(18,23),(17,27),(16,28),(15,26),(14,24),(13,25),(12,29),(9,11),(8,11),(6,11),(3,5),(2,5),(0,5)] 851971200 5059776 (inpA 4093) (inpA 4093)) && (checkTransportA [(23,34),(22,35),(21,33),(20,31),(19,32),(18,30),(16,17),(13,14),(11,28),(10,29),(9,27),(8,25),(7,26),(6,24),(4,5),(1,2)] 56720624896 54539062400 (inpA 4079) (inpA 4093))) && ((checkTransportA [(31,32),(30,32),(28,29),(23,34),(22,35),(21,33),(20,30),(19,32),(18,31),(17,29),(16,28),(15,27),(14,25),(13,24),(12,26),(11,28),(10,29),(9,27),(8,24),(7,26),(6,25),(4,5),(1,2),(0,1)] 41439725990 5059795 (inpA 4079) (inpA 4093)) && (checkTransportA [(33,35),(31,32),(29,32),(27,29),(25,26),(24,31),(23,34),(21,23),(20,28),(19,28),(18,23),(17,31),(16,19),(15,24),(14,25),(13,25),(12,29),(11,35),(10,23),(9,30),(8,17),(7,29),(6,11),(5,30),(4,18),(3,6),(2,12),(1,24),(0,6)] 851971250 7190208 (inpA 2047) (inpA 4093)))) && (((checkTransportA [(28,29),(24,25),(23,34),(22,35),(21,33),(20,32),(19,30),(18,31),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,28),(10,29),(9,27),(8,26),(7,24),(6,25),(4,5),(0,1)] 37077649536 4527168 (inpA 4079) (inpA 4093)) && ((inpA 2031).all (fun a => (inpA 4079).contains a))) && (((inpA 2031).all (fun a => (inpA 2047).contains a)) && (checkTransportA [(23,34),(22,35),(21,33),(20,31),(19,32),(18,30),(11,28),(10,29),(9,27),(8,25),(7,26),(6,24),(5,16),(4,17),(3,15),(2,13),(1,14),(0,12)] 58902408576 58902187446 (inpA 3069) (inpA 2031))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb2 : ((((((checkTransportA [(33,34),(31,32),(29,35),(28,31),(27,30),(26,28),(25,34),(24,25),(22,35),(21,29),(20,29),(19,22),(18,29),(17,20),(16,32),(15,24),(14,24),(13,30),(12,26),(11,22),(10,34),(9,16),(8,30),(7,10),(6,28),(5,18),(4,30),(3,12),(2,24),(1,6),(0,24)] 56706993408 5059776 (inpA 3071) (inpA 4093)) && (checkTransportA [(33,34),(31,32),(30,35),(29,31),(28,35),(27,30),(26,33),(25,34),(24,32),(23,33),(22,32),(21,31),(20,35),(19,30),(18,34),(16,17),(14,15),(13,16),(12,14),(11,15),(10,14),(9,13),(8,17),(7,12),(6,16),(4,5),(3,4),(2,5),(1,4),(0,4)] 52613553216 1864128 INP_ALL INP_ALL)) && ((checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 20406153216 5059776 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(32,33),(29,34),(28,33),(27,32),(26,35),(25,31),(24,30),(22,23),(21,23),(20,23),(16,17),(15,17),(14,17),(11,28),(10,27),(9,26),(8,29),(7,25),(6,24),(4,5),(3,5),(2,5)] 52626398272 40359055360 INP_ALL INP_ALL))) && (((checkTransportA [(34,35),(31,33),(29,34),(28,33),(27,34),(26,31),(25,32),(24,30),(23,26),(22,32),(21,34),(20,34),(19,31),(18,30),(17,24),(16,30),(15,18),(14,16),(13,16),(11,28),(10,34),(9,22),(8,31),(7,10),(6,16),(5,25),(4,31),(3,19),(2,7),(1,7),(0,13)] 18253681728 79040 INP_ALL INP_ALL) && (checkTransportA [(33,34),(32,34),(31,32),(26,27),(25,28),(21,22),(20,22),(19,20),(15,16),(14,16),(13,14),(11,29),(10,27),(9,25),(8,28),(7,26),(6,24),(3,4),(2,4),(1,2)] 352408896 117469632 INP_ALL INP_ALL)) && ((checkTransportA [(30,32),(24,26),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(5,17),(4,16),(3,15),(2,12),(1,13),(0,14)] 374957440 5059795 INP_ALL INP_ALL) && (checkTransportA [(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 323826880 5059795 INP_ALL INP_ALL)))) && ((((checkTransportA [(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 25088061440 392000960 INP_ALL INP_ALL) && (checkTransportA [(33,34),(31,35),(29,31),(28,34),(27,31),(26,32),(25,33),(24,30),(23,25),(22,31),(21,34),(20,32),(19,31),(18,30),(17,24),(16,18),(15,16),(13,30),(11,28),(10,22),(9,10),(8,20),(7,34),(6,16),(5,26),(4,20),(3,8),(1,32),(0,14)] 22548664320 12483 (inpA 3071) (inpA 4093))) && ((checkTransportA [(32,33),(31,35),(29,33),(28,34),(27,31),(26,27),(25,33),(24,30),(23,26),(22,28),(21,25),(20,26),(19,32),(18,24),(17,18),(15,30),(14,24),(13,30),(11,22),(9,34),(8,28),(7,34),(6,16),(5,19),(4,7),(3,31),(2,25),(1,31),(0,13)] 18538893312 29120 (inpA 3071) (inpA 4093)) && (checkTransportA [(33,34),(32,33),(31,34),(29,33),(26,27),(25,28),(23,32),(22,26),(21,25),(20,26),(19,28),(18,24),(17,30),(16,18),(15,16),(14,24),(13,16),(11,34),(10,22),(9,19),(8,28),(7,10),(6,16),(5,31),(4,19),(3,7),(2,25),(1,7),(0,13)] 285283392 29120 (inpA 3071) (inpA 4093)))) && (((checkTransportA [(31,35),(29,30),(25,33),(24,27),(23,31),(22,34),(21,30),(20,32),(19,31),(18,25),(17,20),(15,26),(13,32),(12,26),(11,22),(9,28),(8,16),(7,34),(6,28),(5,18),(4,6),(3,24),(2,12),(1,30),(0,24)] 21810462720 29120 (inpA 3071) (inpA 4093)) && ((inpA 3071).all (fun a => a == 4032 || (inpA 3069).contains a))) && (([4032,258048,16515072,1056964608,34905131040].all (fun r => (4032 :: [258048,16515072,1056964608,34905131040]).contains r)) && ((inpA 3071).all (fun a => a == 258048 || (inpA 3067).contains a)))))) && ((((([258048,16515072,1056964608,34905131040].all (fun r => (258048 :: [16515072,1056964608,34905131040]).contains r)) && ((inpA 3071).all (fun a => a == 16515072 || (inpA 3063).contains a))) && (([16515072,1056964608,34905131040].all (fun r => (16515072 :: [1056964608,34905131040]).contains r)) && ((inpA 3071).all (fun a => a == 1056964608 || (inpA 3055).contains a)))) && ((([1056964608,34905131040].all (fun r => (1056964608 :: [34905131040]).contains r)) && (checkTransportA [(29,33),(23,34),(21,28),(17,31),(16,19),(15,25),(11,30),(10,18),(9,24),(7,12),(5,32),(4,20),(3,26),(1,14),(0,8)] 5059776 5059776 (inpA 4031) (inpA 4093))) && ((checkTransportA [(29,33),(23,34),(21,28),(17,31),(16,19),(15,25),(11,30),(10,18),(9,24),(7,12),(5,32),(4,20),(3,26),(1,14),(0,8)] 323826880 7190208 (inpA 4031) (inpA 4093)) && (checkTransportA [(32,34),(31,32),(30,33),(29,33),(26,28),(25,28),(24,27),(23,31),(21,26),(19,22),(18,25),(17,32),(16,20),(15,28),(14,22),(13,14),(12,26),(11,30),(10,18),(9,24),(8,28),(7,12),(6,24),(5,34),(4,22),(3,10),(2,4),(1,16),(0,28)] 352407552 12483 (inpA 4031) (inpA 4093))))) && ((((checkTransportA [(33,34),(32,33),(31,34),(29,33),(26,27),(25,28),(23,32),(22,26),(21,25),(20,26),(19,28),(18,24),(17,34),(16,22),(15,19),(14,28),(13,16),(12,18),(11,30),(10,18),(9,12),(8,24),(7,12),(5,31),(4,19),(3,13),(2,25),(1,13),(0,7)] 285283392 29120 (inpA 4031) (inpA 4093)) && (checkTransportA [(33,34),(31,32),(30,34),(29,34),(25,26),(24,28),(23,33),(22,24),(21,24),(20,26),(19,25),(18,27),(17,32),(16,20),(15,25),(13,14),(12,26),(11,30),(10,18),(9,24),(8,25),(7,12),(6,24),(5,31),(4,19),(3,7),(2,13),(1,13),(0,25)] 117469184 12483 (inpA 4031) (inpA 4093))) && ((checkTransportA [(33,34),(32,34),(31,32),(30,34),(29,34),(26,27),(24,28),(23,33),(22,24),(21,24),(20,25),(19,26),(18,27),(17,32),(16,20),(15,26),(14,24),(13,14),(12,26),(11,30),(10,18),(9,25),(8,24),(7,12),(6,24),(5,31),(4,19),(3,13),(2,7),(1,13),(0,25)] 83906880 29120 (inpA 4031) (inpA 4093)) && (checkTransportA [(33,34),(32,34),(31,33),(29,34),(26,28),(25,27),(23,33),(22,27),(21,26),(20,27),(19,21),(18,24),(17,31),(16,19),(15,20),(14,25),(13,19),(12,18),(11,30),(10,12),(9,24),(8,24),(7,18),(5,32),(4,14),(3,26),(2,26),(1,20),(0,8)] 51118272 29120 (inpA 4031) (inpA 4093)))) && (((checkTransportA [(33,34),(32,34),(29,34),(26,28),(23,33),(22,26),(21,26),(20,27),(19,25),(18,24),(17,31),(16,19),(15,25),(14,25),(11,30),(10,18),(9,24),(8,24),(7,12),(5,32),(4,20),(3,26),(2,26),(1,14),(0,8)] 50344128 29120 (inpA 4031) (inpA 4093)) && (checkTransportA [(31,32),(29,33),(25,26),(23,34),(21,28),(19,20),(17,31),(16,19),(15,25),(13,14),(11,30),(10,18),(9,24),(8,12),(7,8),(5,32),(4,20),(3,26),(2,14),(1,2),(0,8)] 4981952 4527168 (inpA 4031) (inpA 4093))) && ((checkTransportA [(33,34),(31,34),(29,33),(27,28),(23,31),(22,25),(21,28),(20,26),(19,28),(18,24),(17,34),(16,28),(15,22),(14,26),(13,16),(12,24),(11,30),(10,24),(9,18),(7,12),(5,32),(4,26),(3,20),(1,14),(0,8)] 87360 12483 (inpA 4031) (inpA 4093)) && (checkTransportA [(29,34),(23,33),(22,27),(17,31),(16,25),(15,19),(11,30),(10,24),(9,18),(7,12),(5,32),(4,26),(3,20),(1,14),(0,8)] 29120 12483 (inpA 4031) (inpA 4093))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb3 : ((((((checkTransportA [(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(11,35),(10,34),(9,33),(8,30),(7,31),(6,32),(0,2)] 25088061440 392000960 (inpA 3839) (inpA 4031)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 374867328 5059776 (inpA 4093) (inpA 4093))) && ((checkTransportA [(33,35),(32,35),(31,35),(30,35),(27,29),(26,27),(25,29),(24,27),(21,23),(20,23),(19,23),(18,23),(17,27),(16,28),(15,26),(14,25),(13,24),(12,29),(9,11),(8,11),(7,11),(6,11),(3,5),(2,5),(1,5),(0,5)] 817892352 4527168 (inpA 4093) (inpA 4093)) && (checkTransportA [(33,35),(32,35),(30,32),(27,29),(26,29),(24,26),(21,23),(20,23),(18,20),(15,17),(14,17),(12,14),(9,11),(8,11),(6,8),(3,5),(2,5),(0,2)] 14159232 6030784 (inpA 4093) (inpA 4093)))) && (((checkTransportA [(33,35),(32,33),(31,35),(30,33),(27,29),(26,27),(25,29),(24,27),(23,33),(22,34),(21,32),(20,31),(19,30),(18,35),(17,27),(16,28),(15,26),(14,25),(13,24),(12,29),(9,11),(8,11),(7,11),(6,11),(3,5),(2,5),(1,5),(0,5)] 52344916992 4527168 (inpA 4093) (inpA 4093)) && (checkTransportA [(31,35),(30,34),(25,29),(24,28),(23,34),(22,31),(21,33),(20,32),(19,30),(18,35),(17,28),(16,25),(15,27),(14,26),(13,24),(12,29),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 37077649536 4527168 (inpA 4093) (inpA 4093))) && ((checkTransportA [(29,30),(28,35),(27,33),(26,32),(25,34),(24,31),(23,34),(22,31),(21,33),(20,32),(19,30),(18,35),(17,22),(16,19),(15,21),(14,20),(13,18),(12,23),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 36516137088 4527168 (inpA 4093) (inpA 4093)) && (checkTransportA [(31,32),(30,32),(25,26),(24,25),(19,20),(18,20),(17,29),(16,28),(15,27),(14,25),(13,24),(12,26),(7,8),(6,8),(1,2),(0,2)] 340788480 4527168 (inpA 4093) (inpA 4093))))) && ((((checkTransportA [(30,32),(24,26),(23,29),(22,28),(21,27),(20,24),(19,25),(18,26),(17,23),(16,22),(15,21),(14,18),(13,19),(12,20),(6,8),(0,2)] 102236544 798912 (inpA 4093) (inpA 4093)) && (checkTransportA [(33,34),(32,34),(31,35),(30,35),(26,29),(25,28),(24,27),(23,33),(22,35),(21,31),(20,30),(19,32),(18,34),(17,25),(16,27),(15,26),(14,28),(13,24),(12,29),(11,27),(10,29),(9,25),(8,24),(7,26),(6,28),(4,5),(3,4),(2,4),(1,2),(0,4)] 56706993408 5059776 INP_ALL INP_ALL)) && ((checkTransportA [(30,32),(24,26),(18,20),(12,14),(6,8),(0,2)] 57996217728 54774205632 (inpA 4093) (inpA 4093)) && (checkTransportA [(34,35),(29,30),(28,33),(25,32),(24,27),(23,34),(22,31),(21,30),(20,28),(19,34),(18,25),(17,20),(16,32),(15,24),(14,24),(13,30),(12,26),(11,22),(10,34),(9,16),(8,30),(7,10),(6,28),(5,18),(4,30),(3,12),(2,24),(1,6),(0,24)] 21810382080 79040 INP_ALL INP_ALL))) && (((checkTransportA [(34,35),(33,35),(32,35),(30,35),(28,29),(27,29),(26,28),(24,27),(23,28),(22,27),(21,26),(20,24),(19,25),(18,29),(17,22),(16,21),(15,20),(14,18),(13,19),(12,23),(10,11),(9,11),(8,11),(6,11),(4,5),(3,5),(2,5),(0,5)] 579340416 798912 (inpA 4093) (inpA 4093)) && (checkTransportA [(29,31),(23,34),(19,28),(17,33),(16,21),(13,27),(11,32),(10,20),(9,14),(7,26),(5,30),(4,18),(3,12),(2,6),(1,24)] 58902187392 58902187392 (inpA 3839) (inpA 4093))) && ((checkTransportA [(32,33),(30,33),(28,33),(24,27),(22,35),(21,29),(20,29),(18,29),(17,20),(16,32),(15,24),(14,24),(13,25),(12,26),(11,19),(10,31),(9,13),(8,25),(6,25),(5,18),(4,30),(3,12),(2,24),(1,6),(0,24)] 41439725952 5059776 (inpA 3967) (inpA 4093)) && (checkTransportA [(33,35),(32,35),(30,35),(28,33),(27,29),(24,26),(23,29),(22,35),(21,26),(20,24),(19,25),(18,23),(17,26),(16,32),(15,18),(14,18),(13,19),(12,20),(11,25),(10,31),(9,13),(8,19),(6,19),(5,24),(4,30),(3,12),(2,18),(1,6),(0,18)] 40812153216 5059776 (inpA 3967) (inpA 4093)))))) && (((((checkTransportA [(33,35),(30,35),(28,33),(27,29),(23,29),(22,35),(21,24),(20,26),(19,25),(18,23),(17,24),(16,30),(15,18),(14,20),(13,19),(12,18),(11,25),(10,31),(9,13),(6,19),(5,26),(4,32),(3,14),(1,8),(0,20)] 37590141120 5059776 (inpA 3967) (inpA 4093)) && (checkTransportA [(30,32),(24,26),(18,20),(17,23),(16,22),(15,21),(14,18),(13,19),(12,20),(6,8),(5,17),(4,16),(3,15),(2,12),(1,13),(0,14)] 1597824 12483 (inpA 4093) (inpA 4093))) && ((checkTransportA [(31,35),(30,34),(29,32),(28,31),(27,33),(26,28),(25,34),(24,25),(23,24),(22,25),(21,27),(20,26),(19,32),(18,20),(17,18),(16,19),(15,21),(14,24),(13,30),(12,18),(11,13),(10,31),(9,33),(8,25),(7,31),(6,19),(5,15),(4,9),(2,27),(1,33),(0,21)] 7635468288 1864128 (inpA 3967) (inpA 4093)) && (checkTransportA [(32,34),(30,32),(29,34),(26,28),(23,32),(22,24),(21,27),(20,26),(19,25),(18,20),(17,30),(16,18),(15,21),(14,24),(13,19),(12,18),(11,31),(10,13),(8,25),(6,19),(5,33),(4,15),(2,27),(1,9),(0,21)] 119275968 1864128 (inpA 3967) (inpA 4093)))) && (((checkTransportA [(32,33),(31,35),(30,34),(29,33),(28,31),(27,34),(26,28),(25,34),(24,32),(23,27),(22,32),(21,26),(20,27),(19,33),(18,21),(17,18),(16,19),(15,20),(14,24),(13,30),(12,18),(11,13),(10,31),(9,32),(8,25),(7,31),(6,19),(5,14),(4,8),(3,26),(2,26),(1,32),(0,20)] 3272343552 29120 (inpA 3967) (inpA 4093)) && (checkTransportA [(34,35),(32,33),(29,33),(28,30),(27,35),(26,29),(25,31),(24,27),(23,32),(22,24),(21,30),(20,24),(19,25),(18,26),(17,35),(16,23),(15,17),(14,30),(13,31),(12,29),(11,31),(10,19),(9,13),(8,25),(6,25),(5,30),(4,18),(3,12),(2,24),(1,6),(0,24)] 587204800 12483 (inpA 3967) (inpA 4093))) && ((checkTransportA [(31,35),(29,31),(28,31),(27,33),(26,32),(25,34),(24,30),(23,24),(22,30),(19,30),(17,26),(16,32),(13,32),(12,20),(11,25),(10,31),(9,33),(8,13),(7,31),(6,19),(5,27),(4,9),(2,15),(1,33),(0,21)] 7518056448 1864128 (inpA 3967) (inpA 4093)) && (checkTransportA [(29,34),(23,30),(22,24),(17,32),(16,26),(12,20),(11,31),(10,25),(8,13),(6,19),(5,33),(4,27),(2,15),(1,9),(0,21)] 1864128 1864128 (inpA 3967) (inpA 4093))))) && ((((checkTransportA [(33,35),(32,35),(30,35),(28,33),(27,29),(24,26),(23,29),(22,35),(21,26),(20,24),(19,25),(18,23),(17,26),(16,32),(15,18),(14,18),(13,19),(12,20),(11,25),(10,31),(9,13),(8,19),(6,19),(5,24),(4,30),(3,12),(2,18),(1,6),(0,18)] 40812308864 7190208 (inpA 3967) (inpA 4093)) && (checkTransportA [(33,34),(31,35),(29,31),(28,31),(27,33),(26,32),(25,34),(24,30),(23,27),(22,31),(21,31),(20,32),(19,33),(18,30),(17,24),(16,18),(15,30),(13,30),(11,25),(10,19),(9,31),(8,32),(7,31),(6,13),(5,26),(4,20),(3,8),(1,32),(0,14)] 7516221440 12483 (inpA 3967) (inpA 4093))) && ((checkTransportA [(32,33),(30,32),(29,34),(26,27),(24,26),(23,32),(22,26),(18,20),(17,30),(16,24),(15,18),(14,21),(13,19),(12,18),(11,31),(10,25),(9,13),(8,9),(6,19),(5,33),(4,27),(3,15),(2,3),(1,9),(0,21)] 1835456 798912 (inpA 3967) (inpA 4093)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 119275968 1864128 (inpA 4093) (inpA 4093)))) && (((checkTransportA [(30,32),(24,26),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 117440960 29120 (inpA 4093) (inpA 4093)) && (checkTransportA [(30,32),(23,29),(22,28),(21,27),(20,24),(19,25),(18,26),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(5,17),(4,16),(3,15),(2,12),(1,13),(0,14)] 100688256 12483 (inpA 4093) (inpA 4093))) && ((checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 51118272 12483 (inpA 4093) (inpA 4093)) && (checkTransportA [(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 50344128 12483 (inpA 4093) (inpA 4093))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb4 : ((((((checkTransportA [(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 7635496960 119304640 (inpA 4063) (inpA 4093)) && (checkTransportA [(23,34),(22,35),(21,33),(20,31),(19,32),(18,30),(16,17),(13,14),(11,28),(10,29),(9,27),(8,25),(7,26),(6,24),(4,5),(1,2)] 58902187392 58902187392 (inpA 4079) (inpA 4093))) && ((checkTransportA [(33,34),(30,35),(28,29),(27,29),(25,26),(24,27),(23,33),(22,35),(21,30),(20,31),(19,32),(18,34),(17,24),(16,27),(15,28),(14,26),(13,25),(12,29),(11,27),(10,29),(9,24),(8,25),(7,26),(6,28),(4,5),(3,4),(1,2),(0,4)] 57797512512 7190208 (inpA 4079) (inpA 4093)) && (checkTransportA [(31,33),(30,32),(28,29),(26,27),(25,27),(24,27),(23,34),(22,35),(21,30),(20,33),(19,32),(18,31),(17,29),(16,28),(15,25),(14,24),(13,27),(12,26),(11,28),(10,29),(9,24),(8,27),(7,26),(6,25),(4,5),(2,3),(1,2),(0,1)] 42530245056 7190208 (inpA 4079) (inpA 4093)))) && (((checkTransportA [(11,35),(10,34),(9,33),(8,32),(7,31),(6,30),(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 20724920320 5059795 (inpA 4079) (inpA 4094)) && (checkTransportA [(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] 323826880 5059795 (inpA 4079) (inpA 4094))) && ((checkTransportA [(34,35),(33,35),(32,35),(28,29),(27,29),(26,29),(22,23),(21,23),(20,23),(16,17),(15,17),(14,17),(10,11),(9,11),(8,11),(4,5),(3,5),(2,5)] 596523200 119304640 (inpA 4087) (inpA 4087)) && (checkTransportA [(33,35),(32,35),(27,29),(26,29),(21,23),(20,23),(15,17),(14,17),(9,11),(8,11),(3,5),(2,5)] 869219520 392000960 INP_ALL INP_ALL)))) && ((((checkTransportA [(31,35),(30,33),(27,29),(26,28),(25,27),(24,25),(23,33),(22,32),(21,31),(20,34),(19,30),(18,35),(17,27),(16,26),(15,25),(14,28),(13,24),(12,29),(11,15),(10,14),(9,13),(8,16),(7,12),(6,17),(3,5),(2,4),(1,5),(0,5)] 53435633664 1864128 INP_ALL INP_ALL) && (checkTransportA [(34,35),(33,34),(32,35),(31,34),(28,29),(27,28),(26,29),(25,28),(22,23),(21,22),(20,23),(19,22),(16,17),(15,16),(14,17),(13,16),(10,11),(9,10),(8,11),(7,10),(4,5),(3,4),(2,5),(1,4)] 822287424 117469632 INP_ALL INP_ALL)) && ((checkTransportA [(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(11,35),(10,34),(9,33),(8,32),(7,31),(6,30)] 7518056448 1864128 INP_ALL INP_ALL) && (INP_ALL.all (fun a => a == 16515072 || (inpA 4087).contains a)))) && ((([16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040].all (fun r => (16515072 :: [1056964608,67645734912,2181570690,4363141380,17452565520,34905131040]).contains r)) && (INP_ALL.all (fun a => a == 1056964608 || (inpA 4079).contains a))) && (([1056964608,67645734912,2181570690,4363141380,17452565520,34905131040].all (fun r => (1056964608 :: [67645734912,2181570690,4363141380,17452565520,34905131040]).contains r)) && (INP_ALL.all (fun a => a == 67645734912 || (inpA 4063).contains a)))))) && ((((([67645734912,2181570690,4363141380,17452565520,34905131040].all (fun r => (67645734912 :: [2181570690,4363141380,17452565520,34905131040]).contains r)) && (INP_ALL.all (fun a => a == 2181570690 || (inpA 3967).contains a))) && (([2181570690,4363141380,17452565520,34905131040].all (fun r => (2181570690 :: [4363141380,17452565520,34905131040]).contains r)) && (INP_ALL.all (fun a => a == 4363141380 || (inpA 3839).contains a)))) && ((([4363141380,17452565520,34905131040].all (fun r => (4363141380 :: [17452565520,34905131040]).contains r)) && (INP_ALL.all (fun a => a == 17452565520 || (inpA 3071).contains a))) && (([17452565520,34905131040].all (fun r => (17452565520 :: [34905131040]).contains r)) && (INP_ALL.all (fun a => a == 34905131040 || (inpA 2047).contains a))))) && (((([34905131040].all (fun r => (34905131040 :: []).contains r)) && (checkSingleKill 59993193920 11 13 (inpA 4095))) && ((checkSingleKill 119304640 8 13 (inpA 4093)) && (checkSingleKill 59993193920 11 13 (inpA 4091)))) && (((checkSingleKill 42540628416 10 13 (inpA 4087)) && (checkSingleKill 58902187392 9 13 (inpA 4079))) && ((checkSingleKill 7635496960 8 13 (inpA 4063)) && (checkSingleKill 392000960 9 13 (inpA 4031))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb5 : ((((((checkSingleKill 41886316992 9 13 (inpA 3967)) && (checkSingleKill 25088061440 9 13 (inpA 3839))) && ((checkSingleKill 59993193920 11 13 (inpA 3071)) && (checkSingleKill 59993193920 11 13 (inpA 2047)))) && (((checkTransportA [(32,33),(30,32),(26,27),(24,26),(20,21),(18,21),(17,23),(16,22),(15,18),(14,21),(13,19),(12,20),(8,9),(6,8),(2,3),(0,2)] 3670912 29120 (inpA 4093) (inpA 4093)) && (checkTransportA [(32,33),(26,27),(17,23),(16,22),(15,20),(14,21),(13,19),(12,18),(8,9),(2,3)] 2884288 29120 (inpA 4093) (inpA 4093))) && ((checkTransportA [(32,33),(26,27),(20,21),(14,15),(8,9),(2,3)] 45760 29120 (inpA 4093) (inpA 4093)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 255591360 3994560 (inpA 4093) (inpA 4093))))) && ((((checkTransportA [(32,33),(30,32),(23,29),(22,28),(21,26),(20,24),(19,25),(18,27),(17,29),(16,28),(15,24),(14,27),(13,25),(12,26),(8,9),(6,8),(2,3),(0,2)] 234881920 29120 (inpA 4093) (inpA 4093)) && (checkTransportA [(30,34),(28,32),(24,32),(22,35),(20,29),(18,35),(17,19),(16,31),(14,25),(12,31),(11,18),(10,30),(9,33),(8,24),(7,12),(6,30),(5,21),(4,9),(2,27),(1,15),(0,33)] 42530402343 255652800 (inpA 4031) (inpA 4093))) && ((checkSingleKill 42530402343 9 13 (inpA 4030)) && ((inpA 4030).all (fun a => (inpA 4031).contains a)))) && (((checkSingleKill 119304640 8 13 (inpA 4029)) && ((inpA 4029).all (fun a => (inpA 4093).contains a))) && ((checkSingleKill 392000960 9 13 (inpA 4027)) && ((inpA 4027).all (fun a => (inpA 4031).contains a)))))) && (((((checkSingleKill 392000960 9 13 (inpA 4023)) && ((inpA 4023).all (fun a => (inpA 4031).contains a))) && ((checkSingleKill 392000960 9 13 (inpA 4015)) && ((inpA 4015).all (fun a => (inpA 4031).contains a)))) && (((checkSingleKill 7635496960 8 13 (inpA 3999)) && ((inpA 3999).all (fun a => (inpA 4063).contains a))) && ((checkSingleKill 58902187446 10 13 (inpA 3966)) && ((inpA 3966).all (fun a => (inpA 4094).contains a))))) && ((((checkSingleKill 119304640 8 13 (inpA 3965)) && ((inpA 3965).all (fun a => (inpA 4093).contains a))) && ((checkSingleKill 41886316992 9 13 (inpA 3963)) && ((inpA 3963).all (fun a => (inpA 3967).contains a)))) && (((checkSingleKill 41886316992 9 13 (inpA 3959)) && ((inpA 3959).all (fun a => (inpA 3967).contains a))) && ((checkSingleKill 42540468672 9 13 (inpA 3951)) && ((inpA 3951).all (fun a => (inpA 3967).contains a))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb6 : ((((((checkSingleKill 7635496960 8 13 (inpA 3935)) && ((inpA 3935).all (fun a => (inpA 4063).contains a))) && ((checkSingleKill 58902187446 10 13 (inpA 3838)) && ((inpA 3838).all (fun a => (inpA 4094).contains a)))) && (((checkSingleKill 119304640 8 13 (inpA 3837)) && ((inpA 3837).all (fun a => (inpA 4093).contains a))) && ((checkSingleKill 25088061440 9 13 (inpA 3835)) && ((inpA 3835).all (fun a => (inpA 3839).contains a))))) && ((((checkSingleKill 25088061440 9 13 (inpA 3831)) && ((inpA 3831).all (fun a => (inpA 3839).contains a))) && ((checkSingleKill 25088061440 9 13 (inpA 3823)) && ((inpA 3823).all (fun a => (inpA 3839).contains a)))) && (((checkSingleKill 7635496960 8 13 (inpA 3807)) && ((inpA 3807).all (fun a => (inpA 4063).contains a))) && ((checkTransportA [(29,31),(28,30),(27,33),(26,32),(25,35),(24,34),(23,28),(22,25),(21,27),(20,26),(19,24),(18,29),(17,34),(16,31),(15,33),(14,32),(13,30),(12,35),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 47982837804 3461133 (inpA 3582) (inpA 3582)) && (checkTransportA [(30,32),(18,20),(17,29),(16,28),(15,27),(14,24),(13,25),(12,26),(6,8),(0,2)] 221511693 3461133 (inpA 3582) (inpA 3582)))))) && (((((checkTransportA [(32,34),(30,31),(29,35),(28,34),(27,33),(26,32),(25,31),(24,30),(23,35),(22,32),(21,33),(20,34),(19,30),(18,31),(14,16),(12,13),(8,10),(6,7),(2,4),(0,1)] 63265308730 49085153325 (inpA 3582) (inpA 3582)) && (checkTransportA [(28,32),(22,35),(20,29),(17,18),(16,30),(14,24),(11,19),(10,31),(8,25),(6,13),(5,21),(4,33),(2,27),(1,9),(0,15)] 62292233914 62292233914 (inpA 3583) (inpA 4094))) && ((checkTransportA [(32,35),(29,35),(28,30),(27,33),(26,32),(25,34),(24,31),(23,32),(22,31),(21,33),(20,35),(19,30),(18,34),(13,16),(12,13),(11,14),(10,13),(9,15),(8,17),(7,12),(6,16),(2,5),(1,4),(0,4)] 60129545784 3461133 (inpA 3582) (inpA 3582)) && (checkTransportA [(30,31),(29,32),(28,35),(27,33),(26,34),(25,31),(24,30),(23,34),(22,32),(21,33),(20,35),(19,30),(18,31),(16,17),(14,16),(11,16),(10,14),(9,15),(8,17),(7,12),(6,13),(4,5),(2,5),(0,1)] 45097159338 3461133 (inpA 3582) (inpA 3582)))) && ((((inpA 3582).all (fun a => (inpA 4094).contains a)) && ((inpA 3582).all (fun a => (inpA 3583).contains a))) && ((checkTransportA [(30,32),(29,31),(24,26),(23,34),(19,28),(18,20),(17,30),(16,18),(13,24),(12,14),(11,32),(10,20),(9,15),(8,14),(7,26),(6,8),(5,33),(4,21),(2,15),(1,27),(0,9)] 67628433470 63265312442 (inpA 3582) (inpA 3582)) && (checkTransportA [(28,32),(22,35),(20,29),(17,18),(16,30),(14,24),(11,19),(10,31),(8,25),(6,13),(5,21),(4,33),(2,27),(1,9),(0,15)] 66588250046 63265312442 (inpA 3582) (inpA 3582))))) && ((((checkTransportA [(23,34),(22,35),(21,33),(20,31),(19,32),(18,30),(16,17),(13,14),(11,28),(10,29),(9,27),(8,25),(7,26),(6,24),(4,5),(1,2)] 65446874940 63265312442 (inpA 3582) (inpA 3582)) && (checkTransportA [(32,33),(28,30),(26,27),(22,35),(20,21),(18,29),(17,20),(16,32),(14,15),(12,26),(11,19),(10,31),(9,13),(8,9),(6,25),(5,21),(4,33),(3,15),(2,3),(1,9),(0,27)] 50163878784 5059795 (inpA 3583) (inpA 4094))) && ((checkTransportA [(34,35),(31,34),(30,31),(29,31),(28,30),(27,33),(26,32),(25,35),(24,34),(22,23),(19,23),(18,23),(17,34),(16,31),(15,33),(14,32),(13,30),(12,35),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] 47256174636 3461133 (inpA 3582) (inpA 3582)) && (checkTransportA [(34,35),(32,34),(31,34),(30,31),(29,34),(28,31),(27,33),(26,35),(25,30),(24,32),(22,23),(20,23),(19,20),(18,20),(17,28),(16,25),(15,27),(14,29),(13,24),(12,26),(11,16),(10,13),(9,15),(8,17),(7,12),(6,14),(4,5),(2,5),(1,2),(0,2)] 64440241980 49085153325 (inpA 3582) (inpA 3582)))) && (((checkSingleKill 68719218687 12 13 (inpA 3582)) && (checkSingleKill 255652800 9 13 (inpA 3581))) && (((inpA 3581).all (fun a => (inpA 4093).contains a)) && (checkTransportA [(34,35),(32,34),(28,29),(26,29),(24,25),(23,34),(22,32),(21,33),(20,35),(19,30),(18,31),(16,17),(14,16),(11,16),(10,14),(9,15),(8,17),(7,12),(6,13),(4,5),(2,5),(0,1)] 46892497600 255652800 (inpA 4091) (inpA 4093))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb7 : (((((checkSingleKill 46892497600 9 13 (inpA 3579)) && (((inpA 3579).all (fun a => (inpA 4091).contains a)) && (checkSingleKill 67628437376 10 13 (inpA 3575)))) && (((inpA 3575).all (fun a => (inpA 3583).contains a)) && ((checkSingleKill 67628437376 10 13 (inpA 3567)) && ((inpA 3567).all (fun a => (inpA 3583).contains a))))) && (((checkSingleKill 67628437376 10 13 (inpA 3551)) && (((inpA 3551).all (fun a => (inpA 3583).contains a)) && (checkSingleKill 58902187446 10 13 (inpA 3070)))) && ((((inpA 3070).all (fun a => (inpA 4094).contains a)) && (checkSingleKill 58902187392 9 13 (inpA 3069))) && (((inpA 3069).all (fun a => (inpA 4093).contains a)) && (checkSingleKill 22906490880 8 13 (inpA 3067)))))) && ((((checkSingleKill 835132480 8 13 (inpA 3063)) && ((checkSingleKill 822287424 7 13 (inpA 3055)) && (checkSingleKill 59993193920 11 13 (inpA 3039)))) && ((checkSingleKill 58902187446 10 13 (inpA 2046)) && (((inpA 2046).all (fun a => (inpA 4094).contains a)) && (checkSingleKill 58902187392 9 13 (inpA 2045))))) && ((((inpA 2045).all (fun a => (inpA 4093).contains a)) && ((checkSingleKill 46892497600 9 13 (inpA 2043)) && ((inpA 2043).all (fun a => (inpA 4091).contains a)))) && (((checkSingleKill 42540628416 10 13 (inpA 2039)) && ((inpA 2039).all (fun a => (inpA 4087).contains a))) && ((checkSingleKill 58902187392 9 13 (inpA 2031)) && (checkSingleKill 59993193920 11 13 (inpA 2015))))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc0 : (((((checkNodeS 12483 8259 4224 255 0 0 3 L0) && (checkNodeS 4981971 524371 4457600 0xfffff 32 33 5 L2)) && ((checkNodeS 79059 73811 5248 0x3ffff 0 0 4 L3) && (checkNodeS 5059795 598099 4461696 0x7ffffffff 2080 2209 7 L4))) && (((checkNodeS 54774205683 1074268275 53699937408 0xffffffffffffffff 0x20820 0x228a0 8 L13) && (checkNodeS 58902187446 4597483830 54304703616 0xfffffffffffffffffffffffff 0x20820820820 0x218628a28a2 10 L16)) && ((checkNodeS 12483 8259 4224 255 0 0 4 L20) && (checkNodeS 119304640 50880832 68423808 0x7ffffffff 2080 2210 7 L23)))) && ((((checkNodeS 5059776 598080 4461696 0xfffff 0 0 5 L25) && (checkNodeS 1864128 549184 1314944 0xfffff 0 0 5 L28)) && ((checkNodeS 37590284480 1074407488 36515876992 0xfffffffff 0x820820 0x861861 7 L31) && (checkNodeS 5059776 598080 4461696 0xfffff 0 0 6 L32))) && (((checkNodeS 6657600 2196032 4461568 0xfffff 0 0 5 L33) && (checkNodeS 7190208 2728512 4461696 0x7ffffffff 2080 2144 7 L34)) && ((checkNodeS 54539062400 302516224 54236546176 0xffffffff 0 0 6 L38) && (checkNodeS 58902187392 4597483776 54304703616 0xfffffffffffffff 0x20820 0x218a1 8 L39))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc1 : (((((checkNodeS 117469632 50356544 67113088 0x3ffff 0 0 5 L44) && (checkNodeS 1864135 549191 1314944 0xffffffff 2080 2144 6 L48)) && ((checkNodeS 42530404800 5419198784 37111206016 0xfffffffffffffff 0x20820820820820 0x218628a28a28a2 8 L51) && (checkNodeS 55629843648 1393035328 54236808320 0x7fffffffffffffff 2080 2145 8 L54))) && (((checkNodeS 40358903808 5385486336 34973417472 0x3ffff 0 0 3 L57) && (checkNodeS 40359055360 5385633792 34973421568 0x7ffffffff 2080 2208 6 L58)) && ((checkNodeS 42540625920 5419720704 37120905216 0xffffffffffffffff 0x20820 0x218a0 8 L59) && (checkNodeS 5059795 598099 4461696 0x7ffffffff 32 32 6 L66)))) && ((((checkNodeS 79040 73792 5248 511 0 0 3 L68) && (checkNodeS 42540468672 5419567424 37120901248 0xffffffffffffffff 0x20820820820820 0x248618a28a28a2 8 L70)) && ((checkNodeS 29120 24896 4224 255 0 0 4 L72) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x269a68a28a28a38e3 11 L75))) && (((checkNodeS 4527168 65600 4461568 255 0 0 4 L76) && (checkNodeS 56706993408 4563405056 52143588352 0xfffff 2080 2210 7 L79)) && ((checkNodeS 56707206400 4563618048 52143588352 0x7ffffffff 32 32 8 L80) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 L82))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc2 : (((((checkNodeS 835129344 285409280 549720064 0xfffff 32 33 5 L84) && (checkNodeS 835132480 285411392 549721088 0xfffffffff 32 34 8 L85)) && ((checkNodeS 869219520 319498304 549721216 0x7fffffffffffffff 32 32 9 L86) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 L88))) && (((checkNodeS 822287424 285411392 536876032 0x3ffff 0 0 7 L89) && (checkNodeS 835132480 285411392 549721088 0xfffffffff 32 32 8 L90)) && ((checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 L92) && (checkNodeS 54539062400 302516224 54236546176 0xffffffff 32 32 7 L94)))) && ((((checkNodeS 5059795 598099 4461696 0x7ffffffff 32 32 7 L96) && (checkNodeS 58902187446 4597483830 54304703616 0xfffffffffffffffffffffffff 0x820820 0x9628a2 10 L100)) && ((checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 32 11 L102) && (checkNodeS 54774414528 1074473024 53699941504 0x7fffffffffffffff 0x820820820 0x9218a28a0 8 L108))) && (((checkNodeS 357913920 285294912 72619008 0xfffffffff 32 32 6 L111) && (checkNodeS 392000960 319381824 72619136 0x7fffffffffffffff 0x20820820820820 0x218618a28a28a2 8 L113)) && ((checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x269a69a68a28a4 11 L119) && (checkNodeS 392000960 319381824 72619136 0x7fffffffffffffff 0x20820820820820820820 0x228e4924924924924862 9 L135))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc3 : (((((checkNodeS 59993190400 5688221696 54304968704 0xfffffffffffffffffffffffff 32 32 10 L137) && (checkNodeS 6030784 524608 5506176 32767 0 0 4 L140)) && ((checkNodeS 920128896 302516480 617612416 0x7ffffffff 0x820820 0x8a2820 7 L142) && (checkNodeS 798912 532544 266368 511 0 0 4 L147))) && (((checkNodeS 54774205632 1074268224 53699937408 0xffffffff 32 32 6 L150) && (checkNodeS 58902187392 4597483776 54304703616 0xfffffffffffffff 0x820820820820820820820820 0x9249628e38e49249249218a2 9 L154)) && ((checkNodeS 59992968640 5688002880 54304965760 0x7ffffffffffffffffffffffff 32 32 10 L156) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 2080 2080 11 L157)))) && ((((checkNodeS 1864128 549184 1314944 0xfffff 0x20820 0x21861 6 L162) && (checkNodeS 42540468672 5419567424 37120901248 0xffffffffffffffff 0x20820820820 0x249228a28a2 9 L167)) && ((checkNodeS 41886316992 5369391424 36516925568 0x7fffffffffffffff 0x20820820820 0x249218628a2 9 L173) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 11 L174))) && (((checkNodeS 119304640 50880832 68423808 0x7ffffffff 0x820820820820 0x8e38e38e3861 8 L180) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 L182)) && ((checkNodeS 58902408576 4597704960 54304703616 0xfffffffffffffffffffffffff 32 32 10 L184) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e38e0 11 L189))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc4 : ((((checkNodeS 42540628416 5419723072 37120905344 0x7ffffffffffffffffffffffff 0x820820820 0x9618a28e3 10 L191) && (checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 32 11 L192)) && ((checkNodeS 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x259659659628a28a28a3 11 L197) && ((checkNodeS 3994560 2679616 1314944 0xffffffff 0x820820 0x8a28a0 7 L220) && (checkNodeS 255652800 187228992 68423808 0x7fffffffffffff 0x20820820820 0x24924921860 9 L223)))) && (((checkNodeS 3461133 2146317 1314816 0x3ffff 0 0 4 L243) && ((checkNodeS 49085153325 14111735853 34973417472 0xfffffffffffffff 2080 2210 7 L246) && (checkNodeS 62292233914 8592558650 53699675264 0x7fffffffffffffff 32 33 7 L248))) && ((checkNodeS 63265312442 9028766266 54236546176 0xffffffffffffffffffffffff 0x20820820 0x24921861 9 L252) && ((checkNodeS 67628437438 13323733822 54304703616 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x239a68e38e38e3861861 11 L259) && (checkNodeS 68719218687 14414252927 54304965760 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 L260))))) = true := by decide +kernel
abbrev I0 := mkInpwA 12483 8259 L0 INP_ALL
abbrev f0 (k : ℕ) (s : St) := !nopt1F 12483 8259 4224 255 0 k true s.ls s.pz s.ws
abbrev r0 : List St := genRoots 255 0 0 3 [] 12483 I0
lemma o0 : r0.all (f0 3) = true := by decide +kernel
lemma s0 : SubRefute 12483 3 := prove_submatGS (bL (bL (bL (bL mc0)))) ball_nil o0
lemma s1 : SubRefute 786627 3 := sOfA (trAF (bL (bL (bL (bL (bL mb0))))) (srA s0))
abbrev I2 := mkInpwA 4981971 524371 L2 (inpA 4094)
abbrev f2 (k : ℕ) (s : St) := !nopt1F 4981971 524371 4457600 0xfffff 32 k true s.ls s.pz s.ws
abbrev r2 : List St := genRoots 0xfffff 32 33 5 [] 4981971 I2
lemma o2 : r2.all (f2 5) = true := by decide +kernel
lemma s2 : SubRefuteFrom 4981971 (inpA 4094) 5 := prove_submatAGS (bR (bL (bL (bL mc0)))) (bc (srF 4094 s1) ball_nil) o2
abbrev I3 := mkInpwA 79059 73811 L3 INP_ALL
abbrev f3 (k : ℕ) (s : St) := !nopt1F 79059 73811 5248 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r3 : List St := genRoots 0x3ffff 0 0 4 [] 79059 I3
lemma o3 : r3.all (f3 4) = true := by decide +kernel
lemma s3 : SubRefute 79059 4 := prove_submatGS (bL (bR (bL (bL mc0)))) ball_nil o3
abbrev I4 := mkInpwA 5059795 598099 L4 (inpA 4094)
abbrev f4 (k : ℕ) (s : St) := !nopt1F 5059795 598099 4461696 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r4 : List St := genRoots 0x7ffffffff 2080 2209 7 [] 5059795 I4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4 : r4.all (f4 7) = true := by decide +kernel
lemma s4 : SubRefuteFrom 5059795 (inpA 4094) 7 := prove_submatAGS (bR (bR (bL (bL mc0)))) (bc (s2) (bc (srF 4094 s3) ball_nil)) o4
lemma s5 : SubRefuteFrom 56706993460 (inpA 4094) 7 := trAF (bR (bL (bL (bL (bL mb0))))) (s4)
lemma s6 : SubRefuteFrom 40812153254 (inpA 4094) 7 := trAF (bL (bR (bL (bL (bL mb0))))) (s4)
lemma s7 : SubRefuteFrom 23997186070 (inpA 4094) 7 := trAF (bR (bR (bL (bL (bL mb0))))) (s4)
lemma s8 : SubRefuteFrom 851971250 (inpA 4094) 7 := trAF (bL (bL (bR (bL (bL mb0))))) (s4)
lemma s9 : SubRefuteFrom 374867350 (inpA 4094) 7 := trAF (bR (bL (bR (bL (bL mb0))))) (s4)
lemma s10 : SubRefuteFrom 37590141155 (inpA 4094) 7 := trAF (bL (bR (bR (bL (bL mb0))))) (s4)
lemma s11 : SubRefuteFrom 20406075411 (inpA 4094) 5 := trAF (bR (bR (bR (bL (bL mb0))))) (s2)
lemma s12 : SubRefuteFrom 13110450 (inpA 4094) 5 := trAF (bL (bL (bL (bR (bL mb0))))) (s2)
abbrev I13 := mkInpwA 54774205683 1074268275 L13 (inpA 4094)
abbrev f13 (k : ℕ) (s : St) := !nopt1F 54774205683 1074268275 53699937408 0xffffffffffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r13 : List St := genRoots 0xffffffffffffffff 0x20820 0x228a0 8 [] 54774205683 I13
lemma o13 : r13.all (f13 8) = true := by decide +kernel
lemma s13 : SubRefuteFrom 54774205683 (inpA 4094) 8 := prove_submatAGS (bL (bL (bR (bL mc0)))) (bc (s10) (bc (s11) (bc (s12) ball_nil))) o13
lemma s14 : SubRefuteFrom 58902183990 (inpA 4094) 8 := trAF (bR (bL (bL (bR (bL mb0))))) (s13)
lemma s15 : SubRefuteFrom 57996217782 (inpA 4094) 8 := trAF (bL (bR (bL (bR (bL mb0))))) (s13)
abbrev I16 := mkInpwA 58902187446 4597483830 L16 (inpA 4094)
abbrev f16 (k : ℕ) (s : St) := !nopt1F 58902187446 4597483830 54304703616 0xfffffffffffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r16 : List St := genRoots 0xfffffffffffffffffffffffff 0x20820820820 0x218628a28a2 10 [] 58902187446 I16
lemma o16 : r16.all (f16 10) = true := by decide +kernel
lemma s16 : SubRefuteFrom 58902187446 (inpA 4094) 10 := prove_submatAGS (bR (bL (bR (bL mc0)))) (bc (s5) (bc (s6) (bc (s7) (bc (s8) (bc (s9) (bc (s14) (bc (s15) ball_nil))))))) o16
lemma s17 : RootFree CELL_FULL (inpA 4094) 13 (inpA 4094) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bR (bL mb0))))) (s16)
lemma s18 : SubRefuteFrom 67628437376 (inpA 3583) 10 := trAF (bL (bL (bR (bR (bL mb0))))) (s16)
lemma s19 : RootFree CELL_FULL (inpA 3583) 13 (inpA 3583) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bR (bL mb0))))) (s18)
abbrev I20 := mkInpwA 12483 8259 L20 (inpA 4093)
abbrev f20 (k : ℕ) (s : St) := !nopt1F 12483 8259 4224 255 0 k true s.ls s.pz s.ws
abbrev r20 : List St := genRoots 255 0 0 4 [] 12483 I20
lemma o20 : r20.all (f20 4) = true := by decide +kernel
lemma s20 : SubRefuteFrom 12483 (inpA 4093) 4 := prove_submatAGS (bL (bR (bR (bL mc0)))) ball_nil o20
lemma s21 : SubRefuteFrom 51118272 (inpA 4087) 4 := trAF (bL (bR (bR (bR (bL mb0))))) (s20)
lemma s22 : SubRefuteFrom 1597824 (inpA 4087) 4 := trAF (bR (bR (bR (bR (bL mb0))))) (s20)
abbrev I23 := mkInpwA 119304640 50880832 L23 (inpA 4087)
abbrev f23 (k : ℕ) (s : St) := !nopt1F 119304640 50880832 68423808 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r23 : List St := genRoots 0x7ffffffff 2080 2210 7 [] 119304640 I23
lemma o23 : r23.all (f23 7) = true := by decide +kernel
lemma s23 : SubRefuteFrom 119304640 (inpA 4087) 7 := prove_submatAGS (bR (bR (bR (bL mc0)))) (bc (s21) (bc (s22) ball_nil)) o23
lemma s24 : SubRefuteFrom 42530402304 (inpA 2047) 7 := trAF (bL (bL (bL (bL (bR mb0))))) (s23)
abbrev I25 := mkInpwA 5059776 598080 L25 INP_ALL
abbrev f25 (k : ℕ) (s : St) := !nopt1F 5059776 598080 4461696 0xfffff 0 k true s.ls s.pz s.ws
abbrev r25 : List St := genRoots 0xfffff 0 0 5 [] 5059776 I25
lemma o25 : r25.all (f25 5) = true := by decide +kernel
lemma s25 : SubRefute 5059776 5 := prove_submatGS (bL (bL (bL (bR mc0)))) ball_nil o25
lemma s26 : SubRefute 37590282240 5 := sOfA (trAF (bR (bL (bL (bL (bR mb0))))) (srA s25))
lemma s27 : SubRefute 37590141120 5 := sOfA (trAF (bL (bR (bL (bL (bR mb0))))) (srA s25))
abbrev I28 := mkInpwA 1864128 549184 L28 INP_ALL
abbrev f28 (k : ℕ) (s : St) := !nopt1F 1864128 549184 1314944 0xfffff 0 k true s.ls s.pz s.ws
abbrev r28 : List St := genRoots 0xfffff 0 0 5 [] 1864128 I28
lemma o28 : r28.all (f28 5) = true := by decide +kernel
lemma s28 : SubRefute 1864128 5 := prove_submatGS (bR (bL (bL (bR mc0)))) ball_nil o28
lemma s29 : SubRefute 37581109440 5 := sOfA (trAF (bR (bR (bL (bL (bR mb0))))) (srA s28))
lemma s30 : SubRefute 9320640 5 := sOfA (trAF (bL (bL (bR (bL (bR mb0))))) (srA s28))
abbrev I31 := mkInpwA 37590284480 1074407488 L31 INP_ALL
abbrev f31 (k : ℕ) (s : St) := !nopt1F 37590284480 1074407488 36515876992 0xfffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r31 : List St := genRoots 0xfffffffff 0x820820 0x861861 7 [] 37590284480 I31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o31 : r31.all (f31 7) = true := by decide +kernel
lemma s31 : SubRefute 37590284480 7 := prove_submatGS (bL (bR (bL (bR mc0)))) (bc (s26) (bc (s27) (bc (s29) (bc (s30) ball_nil)))) o31
abbrev I32 := mkInpwA 5059776 598080 L32 (inpA 4093)
abbrev f32 (k : ℕ) (s : St) := !nopt1F 5059776 598080 4461696 0xfffff 0 k true s.ls s.pz s.ws
abbrev r32 : List St := genRoots 0xfffff 0 0 6 [] 5059776 I32
lemma o32 : r32.all (f32 6) = true := by decide +kernel
lemma s32 : SubRefuteFrom 5059776 (inpA 4093) 6 := prove_submatAGS (bR (bR (bL (bR mc0)))) ball_nil o32
abbrev I33 := mkInpwA 6657600 2196032 L33 (inpA 4093)
abbrev f33 (k : ℕ) (s : St) := !nopt1F 6657600 2196032 4461568 0xfffff 0 k true s.ls s.pz s.ws
abbrev r33 : List St := genRoots 0xfffff 0 0 5 [] 6657600 I33
lemma o33 : r33.all (f33 5) = true := by decide +kernel
lemma s33 : SubRefuteFrom 6657600 (inpA 4093) 5 := prove_submatAGS (bL (bL (bR (bR mc0)))) ball_nil o33
abbrev I34 := mkInpwA 7190208 2728512 L34 (inpA 4093)
abbrev f34 (k : ℕ) (s : St) := !nopt1F 7190208 2728512 4461696 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r34 : List St := genRoots 0x7ffffffff 2080 2144 7 [] 7190208 I34
lemma o34 : r34.all (f34 7) = true := by decide +kernel
lemma s34 : SubRefuteFrom 7190208 (inpA 4093) 7 := prove_submatAGS (bR (bL (bR (bR mc0)))) (bc (s32) (bc (s33) ball_nil)) o34
lemma s35 : SubRefuteFrom 852176000 (inpA 2047) 7 := trAF (bR (bL (bR (bL (bR mb0))))) (s34)
lemma s36 : SubRefuteFrom 40812153216 (inpA 4087) 6 := trAF (bL (bR (bR (bL (bR mb0))))) (s32)
lemma s37 : SubRefute 374867328 5 := sOfA (trAF (bR (bR (bR (bL (bR mb0))))) (srA s25))
abbrev I38 := mkInpwA 54539062400 302516224 L38 (inpA 4087)
abbrev f38 (k : ℕ) (s : St) := !nopt1F 54539062400 302516224 54236546176 0xffffffff 0 k true s.ls s.pz s.ws
abbrev r38 : List St := genRoots 0xffffffff 0 0 6 [] 54539062400 I38
lemma o38 : r38.all (f38 6) = true := by decide +kernel
lemma s38 : SubRefuteFrom 54539062400 (inpA 4087) 6 := prove_submatAGS (bL (bR (bR (bR mc0)))) ball_nil o38
abbrev I39 := mkInpwA 58902187392 4597483776 L39 (inpA 4087)
abbrev f39 (k : ℕ) (s : St) := !nopt1F 58902187392 4597483776 54304703616 0xfffffffffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r39 : List St := genRoots 0xfffffffffffffff 0x20820 0x218a1 8 [] 58902187392 I39
lemma o39 : r39.all (f39 8) = true := by decide +kernel
lemma s39 : SubRefuteFrom 58902187392 (inpA 4087) 8 := prove_submatAGS (bR (bR (bR (bR mc0)))) (bc (s36) (bc (srF 4087 s37) (bc (s38) ball_nil))) o39
lemma s40 : SubRefuteFrom 58902187392 (inpA 2047) 8 := trAF (bL (bL (bL (bR (bR mb0))))) (s39)
lemma s41 : SubRefute 41439725952 5 := sOfA (trAF (bR (bL (bL (bR (bR mb0))))) (srA s25))
lemma s42 : SubRefute 40349356032 5 := sOfA (trAF (bL (bR (bL (bR (bR mb0))))) (srA s28))
lemma s43 : SubRefute 38168309760 5 := sOfA (trAF (bR (bR (bL (bR (bR mb0))))) (srA s28))
abbrev I44 := mkInpwA 117469632 50356544 L44 INP_ALL
abbrev f44 (k : ℕ) (s : St) := !nopt1F 117469632 50356544 67113088 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r44 : List St := genRoots 0x3ffff 0 0 5 [] 117469632 I44
lemma o44 : r44.all (f44 5) = true := by decide +kernel
lemma s44 : SubRefute 117469632 5 := prove_submatGS (bL (bL (bL (bL mc1)))) ball_nil o44
lemma s45 : SubRefute 7633661952 5 := sOfA (trAF (bL (bL (bR (bR (bR mb0))))) (srA s44))
lemma s46 : SubRefute 587348160 5 := sOfA (trAF (bR (bL (bR (bR (bR mb0))))) (srA s44))
lemma s47 : SubRefute 1835463 4 := sOfA (trAF (bL (bR (bR (bR (bR mb0))))) (srA s3))
abbrev I48 := mkInpwA 1864135 549191 L48 INP_ALL
abbrev f48 (k : ℕ) (s : St) := !nopt1F 1864135 549191 1314944 0xffffffff 2080 k true s.ls s.pz s.ws
abbrev r48 : List St := genRoots 0xffffffff 2080 2144 6 [] 1864135 I48
lemma o48 : r48.all (f48 6) = true := by decide +kernel
lemma s48 : SubRefute 1864135 6 := prove_submatGS (bR (bL (bL (bL mc1)))) (bc (s28) (bc (s47) ball_nil)) o48
lemma s49 : SubRefute 41876093376 6 := sOfA (trAF (bR (bR (bR (bR (bR mb0))))) (srA s48))
lemma s50 : SubRefute 40349358400 6 := sOfA (trAF (bL (bL (bL (bL (bL mb1))))) (srA s48))
abbrev I51 := mkInpwA 42530404800 5419198784 L51 INP_ALL
abbrev f51 (k : ℕ) (s : St) := !nopt1F 42530404800 5419198784 37111206016 0xfffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r51 : List St := genRoots 0xfffffffffffffff 0x20820820820820 0x218628a28a28a2 8 [] 42530404800 I51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o51 : r51.all (f51 8) = true := by decide +kernel
lemma s51 : SubRefute 42530404800 8 := prove_submatGS (bL (bR (bL (bL mc1)))) (bc (s41) (bc (s42) (bc (s43) (bc (s29) (bc (s45) (bc (s46) (bc (s44) (bc (s49) (bc (s50) ball_nil))))))))) o51
lemma s52 : SubRefute 57797729600 8 := sOfA (trAF (bR (bL (bL (bL (bL mb1))))) (srA s51))
lemma s53 : SubRefuteFrom 37590141120 (inpA 4087) 6 := trAF (bL (bR (bL (bL (bL mb1))))) (s32)
abbrev I54 := mkInpwA 55629843648 1393035328 L54 (inpA 4087)
abbrev f54 (k : ℕ) (s : St) := !nopt1F 55629843648 1393035328 54236808320 0x7fffffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r54 : List St := genRoots 0x7fffffffffffffff 2080 2145 8 [] 55629843648 I54
lemma o54 : r54.all (f54 8) = true := by decide +kernel
lemma s54 : SubRefuteFrom 55629843648 (inpA 4087) 8 := prove_submatAGS (bR (bR (bL (bL mc1)))) (bc (s53) (bc (s38) ball_nil)) o54
lemma s55 : SubRefuteFrom 55629843648 (inpA 2047) 8 := trAF (bR (bR (bL (bL (bL mb1))))) (s54)
lemma s56 : SubRefuteFrom 7635496960 (inpA 4087) 7 := trAF (bL (bL (bR (bL (bL mb1))))) (s23)
abbrev I57 := mkInpwA 40358903808 5385486336 L57 INP_ALL
abbrev f57 (k : ℕ) (s : St) := !nopt1F 40358903808 5385486336 34973417472 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r57 : List St := genRoots 0x3ffff 0 0 3 [] 40358903808 I57
lemma o57 : r57.all (f57 3) = true := by decide +kernel
lemma s57 : SubRefute 40358903808 3 := prove_submatGS (bL (bL (bR (bL mc1)))) ball_nil o57
abbrev I58 := mkInpwA 40359055360 5385633792 L58 INP_ALL
abbrev f58 (k : ℕ) (s : St) := !nopt1F 40359055360 5385633792 34973421568 0x7ffffffff 2080 k true s.ls s.pz s.ws
abbrev r58 : List St := genRoots 0x7ffffffff 2080 2208 6 [] 40359055360 I58
lemma o58 : r58.all (f58 6) = true := by decide +kernel
lemma s58 : SubRefute 40359055360 6 := prove_submatGS (bR (bL (bR (bL mc1)))) (bc (s42) (bc (s57) ball_nil)) o58
abbrev I59 := mkInpwA 42540625920 5419720704 L59 (inpA 4087)
abbrev f59 (k : ℕ) (s : St) := !nopt1F 42540625920 5419720704 37120905216 0xffffffffffffffff 0x20820 k true s.ls s.pz s.ws
abbrev r59 : List St := genRoots 0xffffffffffffffff 0x20820 0x218a0 8 [] 42540625920 I59
lemma o59 : r59.all (f59 8) = true := by decide +kernel
lemma s59 : SubRefuteFrom 42540625920 (inpA 4087) 8 := prove_submatAGS (bL (bR (bR (bL mc1)))) (bc (s56) (bc (srF 4087 s26) (bc (srF 4087 s58) ball_nil))) o59
lemma s60 : SubRefuteFrom 42540625920 (inpA 2047) 8 := trAF (bR (bL (bR (bL (bL mb1))))) (s59)
lemma s61 : SubRefute 40812153216 5 := sOfA (trAF (bL (bR (bR (bL (bL mb1))))) (srA s25))
lemma s62 : SubRefute 7635468288 5 := sOfA (trAF (bR (bR (bR (bL (bL mb1))))) (srA s28))
lemma s63 : SubRefute 596379840 5 := sOfA (trAF (bL (bL (bL (bR (bL mb1))))) (srA s28))
lemma s64 : SubRefute 119275968 5 := sOfA (trAF (bR (bL (bL (bR (bL mb1))))) (srA s28))
lemma s65 : SubRefute 42540466176 6 := sOfA (trAF (bL (bR (bL (bR (bL mb1))))) (srA s58))
abbrev I66 := mkInpwA 5059795 598099 L66 INP_ALL
abbrev f66 (k : ℕ) (s : St) := !nopt1F 5059795 598099 4461696 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r66 : List St := genRoots 0x7ffffffff 32 32 6 [] 5059795 I66
lemma o66 : r66.all (f66 6) = true := by decide +kernel
lemma s66 : SubRefute 5059795 6 := prove_submatGS (bR (bR (bR (bL mc1)))) (bc (s25) ball_nil) o66
lemma s67 : SubRefute 42530245056 6 := sOfA (trAF (bR (bR (bL (bR (bL mb1))))) (srA s66))
abbrev I68 := mkInpwA 79040 73792 L68 INP_ALL
abbrev f68 (k : ℕ) (s : St) := !nopt1F 79040 73792 5248 511 0 k true s.ls s.pz s.ws
abbrev r68 : List St := genRoots 511 0 0 3 [] 79040 I68
lemma o68 : r68.all (f68 3) = true := by decide +kernel
lemma s68 : SubRefute 79040 3 := prove_submatGS (bL (bL (bL (bR mc1)))) ball_nil o68
lemma s69 : SubRefute 7518027776 3 := sOfA (trAF (bL (bL (bR (bR (bL mb1))))) (srA s68))
abbrev I70 := mkInpwA 42540468672 5419567424 L70 INP_ALL
abbrev f70 (k : ℕ) (s : St) := !nopt1F 42540468672 5419567424 37120901248 0xffffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r70 : List St := genRoots 0xffffffffffffffff 0x20820820820820 0x248618a28a28a2 8 [] 42540468672 I70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o70 : r70.all (f70 8) = true := by decide +kernel
lemma s70 : SubRefute 42540468672 8 := prove_submatGS (bR (bL (bL (bR mc1)))) (bc (s41) (bc (s61) (bc (s27) (bc (s62) (bc (s63) (bc (s64) (bc (s65) (bc (s67) (bc (s69) ball_nil))))))))) o70
lemma s71 : SubRefuteFrom 822086720 (inpA 2047) 4 := trAF (bR (bL (bR (bR (bL mb1))))) (s20)
abbrev I72 := mkInpwA 29120 24896 L72 (inpA 4093)
abbrev f72 (k : ℕ) (s : St) := !nopt1F 29120 24896 4224 255 0 k true s.ls s.pz s.ws
abbrev r72 : List St := genRoots 255 0 0 4 [] 29120 I72
lemma o72 : r72.all (f72 4) = true := by decide +kernel
lemma s72 : SubRefuteFrom 29120 (inpA 4093) 4 := prove_submatAGS (bL (bR (bL (bR mc1)))) ball_nil o72
lemma s73 : SubRefuteFrom 570566784 (inpA 2047) 4 := trAF (bL (bR (bR (bR (bL mb1))))) (s72)
lemma s74 : SubRefuteFrom 9054336 (inpA 2047) 4 := trAF (bR (bR (bR (bR (bL mb1))))) (s72)
abbrev I75 := mkInpwA 59993193920 5688224064 L75 (inpA 2047)
abbrev f75 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev r75 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x269a68a28a28a38e3 11 [] 59993193920 I75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o75 : r75.all (f75 11) = true := by decide +kernel
lemma s75 : RootFree 59993193920 (inpA 2047) 11 [] := prove_rootFreeGS (bR (bR (bL (bR mc1)))) (bc (s24) (bc (srF 2047 s31) (bc (s35) (bc (s40) (bc (srF 2047 s52) (bc (s55) (bc (s60) (bc (srF 2047 s70) (bc (s71) (bc (s73) (bc (s74) ball_nil))))))))))) o75
abbrev I76 := mkInpwA 4527168 65600 L76 (inpA 4093)
abbrev f76 (k : ℕ) (s : St) := !nopt1F 4527168 65600 4461568 255 0 k true s.ls s.pz s.ws
abbrev r76 : List St := genRoots 255 0 0 4 [] 4527168 I76
lemma o76 : r76.all (f76 4) = true := by decide +kernel
lemma s76 : SubRefuteFrom 4527168 (inpA 4093) 4 := prove_submatAGS (bL (bL (bR (bR mc1)))) ball_nil o76
lemma s77 : SubRefuteFrom 56706990080 (inpA 3071) 4 := trAF (bL (bL (bL (bL (bR mb1))))) (s76)
lemma s78 : SubRefuteFrom 52344916992 (inpA 4079) 4 := trAF (bR (bL (bL (bL (bR mb1))))) (s76)
abbrev I79 := mkInpwA 56706993408 4563405056 L79 (inpA 3055)
abbrev f79 (k : ℕ) (s : St) := !nopt1F 56706993408 4563405056 52143588352 0xfffff 2080 k true s.ls s.pz s.ws
abbrev r79 : List St := genRoots 0xfffff 2080 2210 7 [] 56706993408 I79
lemma o79 : r79.all (f79 7) = true := by decide +kernel
lemma s79 : SubRefuteFrom 56706993408 (inpA 3055) 7 := prove_submatAGS (bR (bL (bR (bR mc1)))) (bc (srM (bL (bR (bL (bL (bR mb1))))) s77) (bc (srM (bR (bR (bL (bL (bR mb1))))) s78) ball_nil)) o79
abbrev I80 := mkInpwA 56707206400 4563618048 L80 (inpA 3055)
abbrev f80 (k : ℕ) (s : St) := !nopt1F 56707206400 4563618048 52143588352 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r80 : List St := genRoots 0x7ffffffff 32 32 8 [] 56707206400 I80
lemma o80 : r80.all (f80 8) = true := by decide +kernel
lemma s80 : SubRefuteFrom 56707206400 (inpA 3055) 8 := prove_submatAGS (bL (bR (bR (bR mc1)))) (bc (s79) ball_nil) o80
lemma s81 : SubRefuteFrom 57797512512 (inpA 3055) 8 := trAF (bL (bL (bR (bL (bR mb1))))) (s80)
abbrev I82 := mkInpwA 59993193920 5688224064 L82 (inpA 3055)
abbrev f82 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r82 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 [34905131040] 59993193920 I82
lemma o82 : r82.all (f82 11) = true := by decide +kernel
lemma s82 : RootFree 59993193920 (inpA 3055) 11 [34905131040] := prove_rootFreeGS (bR (bR (bR (bR mc1)))) (bc (s81) ball_nil) o82
lemma s83 : SubRefute 822284288 3 := sOfA (trAF (bR (bL (bR (bL (bR mb1))))) (srA s0))
abbrev I84 := mkInpwA 835129344 285409280 L84 (inpA 3063)
abbrev f84 (k : ℕ) (s : St) := !nopt1F 835129344 285409280 549720064 0xfffff 32 k true s.ls s.pz s.ws
abbrev r84 : List St := genRoots 0xfffff 32 33 5 [] 835129344 I84
lemma o84 : r84.all (f84 5) = true := by decide +kernel
lemma s84 : SubRefuteFrom 835129344 (inpA 3063) 5 := prove_submatAGS (bL (bL (bL (bL mc2)))) (bc (srF 3063 s83) ball_nil) o84
abbrev I85 := mkInpwA 835132480 285411392 L85 (inpA 3063)
abbrev f85 (k : ℕ) (s : St) := !nopt1F 835132480 285411392 549721088 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r85 : List St := genRoots 0xfffffffff 32 34 8 [] 835132480 I85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o85 : r85.all (f85 8) = true := by decide +kernel
lemma s85 : SubRefuteFrom 835132480 (inpA 3063) 8 := prove_submatAGS (bR (bL (bL (bL mc2)))) (bc (s84) ball_nil) o85
abbrev I86 := mkInpwA 869219520 319498304 L86 (inpA 3063)
abbrev f86 (k : ℕ) (s : St) := !nopt1F 869219520 319498304 549721216 0x7fffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r86 : List St := genRoots 0x7fffffffffffffff 32 32 9 [] 869219520 I86
lemma o86 : r86.all (f86 9) = true := by decide +kernel
lemma s86 : SubRefuteFrom 869219520 (inpA 3063) 9 := prove_submatAGS (bL (bR (bL (bL mc2)))) (bc (s85) ball_nil) o86
lemma s87 : SubRefuteFrom 25088061440 (inpA 3063) 9 := trAF (bL (bR (bR (bL (bR mb1))))) (s86)
abbrev I88 := mkInpwA 59993193920 5688224064 L88 (inpA 3063)
abbrev f88 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r88 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 33 11 [1056964608,34905131040] 59993193920 I88
lemma o88 : r88.all (f88 11) = true := by decide +kernel
lemma s88 : RootFree 59993193920 (inpA 3063) 11 [1056964608,34905131040] := prove_rootFreeGS (bR (bR (bL (bL mc2)))) (bc (s87) ball_nil) o88
abbrev I89 := mkInpwA 822287424 285411392 L89 (inpA 3055)
abbrev f89 (k : ℕ) (s : St) := !nopt1F 822287424 285411392 536876032 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r89 : List St := genRoots 0x3ffff 0 0 7 [] 822287424 I89
lemma o89 : r89.all (f89 7) = true := by decide +kernel
lemma s89 : SubRefuteFrom 822287424 (inpA 3055) 7 := prove_submatAGS (bL (bL (bR (bL mc2)))) ball_nil o89
abbrev I90 := mkInpwA 835132480 285411392 L90 (inpA 3055)
abbrev f90 (k : ℕ) (s : St) := !nopt1F 835132480 285411392 549721088 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r90 : List St := genRoots 0xfffffffff 32 32 8 [] 835132480 I90
lemma o90 : r90.all (f90 8) = true := by decide +kernel
lemma s90 : SubRefuteFrom 835132480 (inpA 3055) 8 := prove_submatAGS (bR (bL (bR (bL mc2)))) (bc (s89) ball_nil) o90
lemma s91 : SubRefuteFrom 22906490880 (inpA 3067) 8 := trAF (bR (bR (bR (bL (bR mb1))))) (s90)
abbrev I92 := mkInpwA 59993193920 5688224064 L92 (inpA 3067)
abbrev f92 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r92 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 [16515072,1056964608,34905131040] 59993193920 I92
lemma o92 : r92.all (f92 11) = true := by decide +kernel
lemma s92 : RootFree 59993193920 (inpA 3067) 11 [16515072,1056964608,34905131040] := prove_rootFreeGS (bL (bR (bR (bL mc2)))) (bc (s91) ball_nil) o92
lemma s93 : SubRefuteFrom 851971200 (inpA 4093) 6 := trAF (bL (bL (bL (bR (bR mb1))))) (s32)
abbrev I94 := mkInpwA 54539062400 302516224 L94 (inpA 4093)
abbrev f94 (k : ℕ) (s : St) := !nopt1F 54539062400 302516224 54236546176 0xffffffff 32 k true s.ls s.pz s.ws
abbrev r94 : List St := genRoots 0xffffffff 32 32 7 [] 54539062400 I94
lemma o94 : r94.all (f94 7) = true := by decide +kernel
lemma s94 : SubRefuteFrom 54539062400 (inpA 4093) 7 := prove_submatAGS (bR (bR (bR (bL mc2)))) (bc (s93) ball_nil) o94
lemma s95 : SubRefuteFrom 56720624896 (inpA 4079) 7 := trAF (bR (bL (bL (bR (bR mb1))))) (s94)
abbrev I96 := mkInpwA 5059795 598099 L96 (inpA 4093)
abbrev f96 (k : ℕ) (s : St) := !nopt1F 5059795 598099 4461696 0x7ffffffff 32 k true s.ls s.pz s.ws
abbrev r96 : List St := genRoots 0x7ffffffff 32 32 7 [] 5059795 I96
lemma o96 : r96.all (f96 7) = true := by decide +kernel
lemma s96 : SubRefuteFrom 5059795 (inpA 4093) 7 := prove_submatAGS (bL (bL (bL (bR mc2)))) (bc (s32) ball_nil) o96
lemma s97 : SubRefuteFrom 41439725990 (inpA 4079) 7 := trAF (bL (bR (bL (bR (bR mb1))))) (s96)
lemma s98 : SubRefuteFrom 851971250 (inpA 2047) 7 := trAF (bR (bR (bL (bR (bR mb1))))) (s34)
lemma s99 : SubRefuteFrom 37077649536 (inpA 4079) 4 := trAF (bL (bL (bR (bR (bR mb1))))) (s76)
abbrev I100 := mkInpwA 58902187446 4597483830 L100 (inpA 2031)
abbrev f100 (k : ℕ) (s : St) := !nopt1F 58902187446 4597483830 54304703616 0xfffffffffffffffffffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r100 : List St := genRoots 0xfffffffffffffffffffffffff 0x820820 0x9628a2 10 [] 58902187446 I100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 10) = true := by decide +kernel
lemma s100 : SubRefuteFrom 58902187446 (inpA 2031) 10 := prove_submatAGS (bR (bL (bL (bR mc2)))) (bc (srM (bR (bL (bR (bR (bR mb1))))) s95) (bc (srM (bR (bL (bR (bR (bR mb1))))) s97) (bc (srM (bL (bR (bR (bR (bR mb1))))) s98) (bc (srM (bR (bL (bR (bR (bR mb1))))) s99) ball_nil)))) o100
lemma s101 : SubRefuteFrom 58902408576 (inpA 3069) 10 := trAF (bR (bR (bR (bR (bR mb1))))) (s100)
abbrev I102 := mkInpwA 59993193920 5688224064 L102 (inpA 3069)
abbrev f102 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r102 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 32 11 [258048,16515072,1056964608,34905131040] 59993193920 I102
lemma o102 : r102.all (f102 11) = true := by decide +kernel
lemma s102 : RootFree 59993193920 (inpA 3069) 11 [258048,16515072,1056964608,34905131040] := prove_rootFreeGS (bL (bR (bL (bR mc2)))) (bc (s101) ball_nil) o102
lemma s103 : SubRefuteFrom 56706993408 (inpA 3071) 6 := trAF (bL (bL (bL (bL (bL mb2))))) (s32)
lemma s104 : SubRefute 52613553216 5 := sOfA (trAF (bR (bL (bL (bL (bL mb2))))) (srA s28))
lemma s105 : SubRefute 20406153216 5 := sOfA (trAF (bL (bR (bL (bL (bL mb2))))) (srA s25))
lemma s106 : SubRefute 52626398272 6 := sOfA (trAF (bR (bR (bL (bL (bL mb2))))) (srA s58))
lemma s107 : SubRefute 18253681728 3 := sOfA (trAF (bL (bL (bR (bL (bL mb2))))) (srA s68))
abbrev I108 := mkInpwA 54774414528 1074473024 L108 INP_ALL
abbrev f108 (k : ℕ) (s : St) := !nopt1F 54774414528 1074473024 53699941504 0x7fffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r108 : List St := genRoots 0x7fffffffffffffff 0x820820820 0x9218a28a0 8 [] 54774414528 I108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o108 : r108.all (f108 8) = true := by decide +kernel
lemma s108 : SubRefute 54774414528 8 := prove_submatGS (bR (bR (bL (bR mc2)))) (bc (s31) (bc (s104) (bc (s105) (bc (s25) (bc (s106) (bc (s107) ball_nil)))))) o108
lemma s109 : SubRefute 352408896 5 := sOfA (trAF (bR (bL (bR (bL (bL mb2))))) (srA s44))
lemma s110 : SubRefute 374957440 6 := sOfA (trAF (bL (bR (bR (bL (bL mb2))))) (srA s66))
abbrev I111 := mkInpwA 357913920 285294912 L111 INP_ALL
abbrev f111 (k : ℕ) (s : St) := !nopt1F 357913920 285294912 72619008 0xfffffffff 32 k true s.ls s.pz s.ws
abbrev r111 : List St := genRoots 0xfffffffff 32 32 6 [] 357913920 I111
lemma o111 : r111.all (f111 6) = true := by decide +kernel
lemma s111 : SubRefute 357913920 6 := prove_submatGS (bL (bL (bR (bR mc2)))) (bc (s109) ball_nil) o111
lemma s112 : SubRefute 323826880 6 := sOfA (trAF (bR (bR (bR (bL (bL mb2))))) (srA s66))
abbrev I113 := mkInpwA 392000960 319381824 L113 INP_ALL
abbrev f113 (k : ℕ) (s : St) := !nopt1F 392000960 319381824 72619136 0x7fffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r113 : List St := genRoots 0x7fffffffffffffff 0x20820820820820 0x218618a28a28a2 8 [] 392000960 I113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o113 : r113.all (f113 8) = true := by decide +kernel
lemma s113 : SubRefute 392000960 8 := prove_submatGS (bR (bL (bR (bR mc2)))) (bc (s37) (bc (s109) (bc (s64) (bc (s44) (bc (s25) (bc (s28) (bc (s110) (bc (s111) (bc (s112) ball_nil))))))))) o113
lemma s114 : SubRefute 25088061440 8 := sOfA (trAF (bL (bL (bL (bR (bL mb2))))) (srA s113))
lemma s115 : SubRefuteFrom 22548664320 (inpA 3071) 4 := trAF (bR (bL (bL (bR (bL mb2))))) (s20)
lemma s116 : SubRefuteFrom 18538893312 (inpA 3071) 4 := trAF (bL (bR (bL (bR (bL mb2))))) (s72)
lemma s117 : SubRefuteFrom 285283392 (inpA 3071) 4 := trAF (bR (bR (bL (bR (bL mb2))))) (s72)
lemma s118 : SubRefuteFrom 21810462720 (inpA 3071) 4 := trAF (bL (bL (bR (bR (bL mb2))))) (s72)
abbrev I119 := mkInpwA 59993193920 5688224064 L119 (inpA 3071)
abbrev f119 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev r119 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x269a69a68a28a4 11 [4032,258048,16515072,1056964608,34905131040] 59993193920 I119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o119 : r119.all (f119 11) = true := by decide +kernel
lemma s119 : RootFree 59993193920 (inpA 3071) 11 [4032,258048,16515072,1056964608,34905131040] := prove_rootFreeGS (bL (bR (bR (bR mc2)))) (bc (s103) (bc (srF 3071 s108) (bc (srF 3071 s114) (bc (srF 3071 s113) (bc (s77) (bc (s115) (bc (s116) (bc (s117) (bc (s118) ball_nil))))))))) o119
lemma s120 : RootFree 59993193920 (inpA 3071) 11 [258048,16515072,1056964608,34905131040] := rSp 4032 (bR (bL (bR (bR (bL mb2))))) s102 (rRm (bL (bR (bR (bR (bL mb2))))) s119)
lemma s121 : RootFree 59993193920 (inpA 3071) 11 [16515072,1056964608,34905131040] := rSp 258048 (bR (bR (bR (bR (bL mb2))))) s92 (rRm (bL (bL (bL (bL (bR mb2))))) s120)
lemma s122 : RootFree 59993193920 (inpA 3071) 11 [1056964608,34905131040] := rSp 16515072 (bR (bL (bL (bL (bR mb2))))) s88 (rRm (bL (bR (bL (bL (bR mb2))))) s121)
lemma s123 : RootFree 59993193920 (inpA 3071) 11 [34905131040] := rSp 1056964608 (bR (bR (bL (bL (bR mb2))))) s82 (rRm (bL (bL (bR (bL (bR mb2))))) s122)
lemma s124 : SubRefuteFrom 5059776 (inpA 4031) 6 := trAF (bR (bL (bR (bL (bR mb2))))) (s32)
lemma s125 : SubRefuteFrom 323826880 (inpA 4031) 7 := trAF (bL (bR (bR (bL (bR mb2))))) (s34)
lemma s126 : SubRefuteFrom 352407552 (inpA 4031) 4 := trAF (bR (bR (bR (bL (bR mb2))))) (s20)
lemma s127 : SubRefuteFrom 285283392 (inpA 4031) 4 := trAF (bL (bL (bL (bR (bR mb2))))) (s72)
lemma s128 : SubRefuteFrom 117469184 (inpA 4031) 4 := trAF (bR (bL (bL (bR (bR mb2))))) (s20)
lemma s129 : SubRefuteFrom 83906880 (inpA 4031) 4 := trAF (bL (bR (bL (bR (bR mb2))))) (s72)
lemma s130 : SubRefuteFrom 51118272 (inpA 4031) 4 := trAF (bR (bR (bL (bR (bR mb2))))) (s72)
lemma s131 : SubRefuteFrom 50344128 (inpA 4031) 4 := trAF (bL (bL (bR (bR (bR mb2))))) (s72)
lemma s132 : SubRefuteFrom 4981952 (inpA 4031) 4 := trAF (bR (bL (bR (bR (bR mb2))))) (s76)
lemma s133 : SubRefuteFrom 87360 (inpA 4031) 4 := trAF (bL (bR (bR (bR (bR mb2))))) (s20)
lemma s134 : SubRefuteFrom 29120 (inpA 4031) 4 := trAF (bR (bR (bR (bR (bR mb2))))) (s20)
abbrev I135 := mkInpwA 392000960 319381824 L135 (inpA 4031)
abbrev f135 (k : ℕ) (s : St) := !nopt1F 392000960 319381824 72619136 0x7fffffffffffffff 0x20820820820820820820 k true s.ls s.pz s.ws
abbrev r135 : List St := genRoots 0x7fffffffffffffff 0x20820820820820820820 0x228e4924924924924862 9 [] 392000960 I135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 9) = true := by decide +kernel
lemma s135 : SubRefuteFrom 392000960 (inpA 4031) 9 := prove_submatAGS (bR (bR (bR (bR mc2)))) (bc (s124) (bc (s125) (bc (s126) (bc (s127) (bc (s128) (bc (s129) (bc (s130) (bc (s131) (bc (s132) (bc (s133) (bc (s134) (bc (srF 4031 s28) (bc (srF 4031 s111) ball_nil))))))))))))) o135
lemma s136 : SubRefuteFrom 25088061440 (inpA 3839) 9 := trAF (bL (bL (bL (bL (bL mb3))))) (s135)
abbrev I137 := mkInpwA 59993190400 5688221696 L137 (inpA 3839)
abbrev f137 (k : ℕ) (s : St) := !nopt1F 59993190400 5688221696 54304968704 0xfffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r137 : List St := genRoots 0xfffffffffffffffffffffffff 32 32 10 [] 59993190400 I137
lemma o137 : r137.all (f137 10) = true := by decide +kernel
lemma s137 : SubRefuteFrom 59993190400 (inpA 3839) 10 := prove_submatAGS (bL (bL (bL (bL mc3)))) (bc (s136) ball_nil) o137
lemma s138 : SubRefuteFrom 374867328 (inpA 4093) 6 := trAF (bR (bL (bL (bL (bL mb3))))) (s32)
lemma s139 : SubRefuteFrom 817892352 (inpA 4093) 4 := trAF (bL (bR (bL (bL (bL mb3))))) (s76)
abbrev I140 := mkInpwA 6030784 524608 L140 (inpA 4093)
abbrev f140 (k : ℕ) (s : St) := !nopt1F 6030784 524608 5506176 32767 0 k true s.ls s.pz s.ws
abbrev r140 : List St := genRoots 32767 0 0 4 [] 6030784 I140
lemma o140 : r140.all (f140 4) = true := by decide +kernel
lemma s140 : SubRefuteFrom 6030784 (inpA 4093) 4 := prove_submatAGS (bR (bL (bL (bL mc3)))) ball_nil o140
lemma s141 : SubRefuteFrom 14159232 (inpA 4093) 4 := trAF (bR (bR (bL (bL (bL mb3))))) (s140)
abbrev I142 := mkInpwA 920128896 302516480 L142 (inpA 4093)
abbrev f142 (k : ℕ) (s : St) := !nopt1F 920128896 302516480 617612416 0x7ffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r142 : List St := genRoots 0x7ffffffff 0x820820 0x8a2820 7 [] 920128896 I142
lemma o142 : r142.all (f142 7) = true := by decide +kernel
lemma s142 : SubRefuteFrom 920128896 (inpA 4093) 7 := prove_submatAGS (bL (bR (bL (bL mc3)))) (bc (s93) (bc (s138) (bc (s139) (bc (s141) ball_nil)))) o142
lemma s143 : SubRefuteFrom 52344916992 (inpA 4093) 4 := trAF (bL (bL (bR (bL (bL mb3))))) (s76)
lemma s144 : SubRefuteFrom 37077649536 (inpA 4093) 4 := trAF (bR (bL (bR (bL (bL mb3))))) (s76)
lemma s145 : SubRefuteFrom 36516137088 (inpA 4093) 4 := trAF (bL (bR (bR (bL (bL mb3))))) (s76)
lemma s146 : SubRefuteFrom 340788480 (inpA 4093) 4 := trAF (bR (bR (bR (bL (bL mb3))))) (s76)
abbrev I147 := mkInpwA 798912 532544 L147 (inpA 4093)
abbrev f147 (k : ℕ) (s : St) := !nopt1F 798912 532544 266368 511 0 k true s.ls s.pz s.ws
abbrev r147 : List St := genRoots 511 0 0 4 [] 798912 I147
lemma o147 : r147.all (f147 4) = true := by decide +kernel
lemma s147 : SubRefuteFrom 798912 (inpA 4093) 4 := prove_submatAGS (bR (bR (bL (bL mc3)))) ball_nil o147
lemma s148 : SubRefuteFrom 102236544 (inpA 4093) 4 := trAF (bL (bL (bL (bR (bL mb3))))) (s147)
lemma s149 : SubRefute 56706993408 5 := sOfA (trAF (bR (bL (bL (bR (bL mb3))))) (srA s25))
abbrev I150 := mkInpwA 54774205632 1074268224 L150 (inpA 4093)
abbrev f150 (k : ℕ) (s : St) := !nopt1F 54774205632 1074268224 53699937408 0xffffffff 32 k true s.ls s.pz s.ws
abbrev r150 : List St := genRoots 0xffffffff 32 32 6 [] 54774205632 I150
lemma o150 : r150.all (f150 6) = true := by decide +kernel
lemma s150 : SubRefuteFrom 54774205632 (inpA 4093) 6 := prove_submatAGS (bL (bL (bR (bL mc3)))) (bc (srF 4093 s27) ball_nil) o150
lemma s151 : SubRefuteFrom 57996217728 (inpA 4093) 6 := trAF (bL (bR (bL (bR (bL mb3))))) (s150)
lemma s152 : SubRefute 21810382080 3 := sOfA (trAF (bR (bR (bL (bR (bL mb3))))) (srA s68))
lemma s153 : SubRefuteFrom 579340416 (inpA 4093) 4 := trAF (bL (bL (bR (bR (bL mb3))))) (s147)
abbrev I154 := mkInpwA 58902187392 4597483776 L154 (inpA 4093)
abbrev f154 (k : ℕ) (s : St) := !nopt1F 58902187392 4597483776 54304703616 0xfffffffffffffff 0x820820820820820820820820 k true s.ls s.pz s.ws
abbrev r154 : List St := genRoots 0xfffffffffffffff 0x820820820820820820820820 0x9249628e38e49249249218a2 9 [] 58902187392 I154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o154 : r154.all (f154 9) = true := by decide +kernel
lemma s154 : SubRefuteFrom 58902187392 (inpA 4093) 9 := prove_submatAGS (bR (bL (bR (bL mc3)))) (bc (s93) (bc (s138) (bc (s142) (bc (s143) (bc (s144) (bc (s145) (bc (s139) (bc (s146) (bc (s148) (bc (srF 4093 s149) (bc (srF 4093 s41) (bc (srF 4093 s61) (bc (s151) (bc (srF 4093 s152) (bc (s153) (bc (s141) ball_nil)))))))))))))))) o154
lemma s155 : SubRefuteFrom 58902187392 (inpA 3839) 9 := trAF (bR (bL (bR (bR (bL mb3))))) (s154)
abbrev I156 := mkInpwA 59992968640 5688002880 L156 (inpA 3839)
abbrev f156 (k : ℕ) (s : St) := !nopt1F 59992968640 5688002880 54304965760 0x7ffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r156 : List St := genRoots 0x7ffffffffffffffffffffffff 32 32 10 [] 59992968640 I156
lemma o156 : r156.all (f156 10) = true := by decide +kernel
lemma s156 : SubRefuteFrom 59992968640 (inpA 3839) 10 := prove_submatAGS (bL (bR (bR (bL mc3)))) (bc (s155) ball_nil) o156
abbrev I157 := mkInpwA 59993193920 5688224064 L157 (inpA 3839)
abbrev f157 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r157 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 2080 2080 11 [17452565520,34905131040] 59993193920 I157
lemma o157 : r157.all (f157 11) = true := by decide +kernel
lemma s157 : RootFree 59993193920 (inpA 3839) 11 [17452565520,34905131040] := prove_rootFreeGS (bR (bR (bR (bL mc3)))) (bc (s137) (bc (s156) ball_nil)) o157
lemma s158 : SubRefuteFrom 41439725952 (inpA 3967) 6 := trAF (bL (bR (bR (bR (bL mb3))))) (s32)
lemma s159 : SubRefuteFrom 40812153216 (inpA 3967) 6 := trAF (bR (bR (bR (bR (bL mb3))))) (s32)
lemma s160 : SubRefuteFrom 37590141120 (inpA 3967) 6 := trAF (bL (bL (bL (bL (bR mb3))))) (s32)
lemma s161 : SubRefuteFrom 1597824 (inpA 4093) 4 := trAF (bR (bL (bL (bL (bR mb3))))) (s20)
abbrev I162 := mkInpwA 1864128 549184 L162 (inpA 4093)
abbrev f162 (k : ℕ) (s : St) := !nopt1F 1864128 549184 1314944 0xfffff 0x20820 k true s.ls s.pz s.ws
abbrev r162 : List St := genRoots 0xfffff 0x20820 0x21861 6 [] 1864128 I162
lemma o162 : r162.all (f162 6) = true := by decide +kernel
lemma s162 : SubRefuteFrom 1864128 (inpA 4093) 6 := prove_submatAGS (bL (bL (bL (bR mc3)))) (bc (s161) (bc (s147) (bc (s72) ball_nil))) o162
lemma s163 : SubRefuteFrom 7635468288 (inpA 3967) 6 := trAF (bL (bR (bL (bL (bR mb3))))) (s162)
lemma s164 : SubRefuteFrom 119275968 (inpA 3967) 6 := trAF (bR (bR (bL (bL (bR mb3))))) (s162)
lemma s165 : SubRefuteFrom 3272343552 (inpA 3967) 4 := trAF (bL (bL (bR (bL (bR mb3))))) (s72)
lemma s166 : SubRefuteFrom 587204800 (inpA 3967) 4 := trAF (bR (bL (bR (bL (bR mb3))))) (s20)
abbrev I167 := mkInpwA 42540468672 5419567424 L167 (inpA 3967)
abbrev f167 (k : ℕ) (s : St) := !nopt1F 42540468672 5419567424 37120901248 0xffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r167 : List St := genRoots 0xffffffffffffffff 0x20820820820 0x249228a28a2 9 [] 42540468672 I167
lemma o167 : r167.all (f167 9) = true := by decide +kernel
lemma s167 : SubRefuteFrom 42540468672 (inpA 3967) 9 := prove_submatAGS (bR (bL (bL (bR mc3)))) (bc (s158) (bc (s159) (bc (s160) (bc (s163) (bc (s164) (bc (s165) (bc (s166) ball_nil))))))) o167
lemma s168 : SubRefuteFrom 7518056448 (inpA 3967) 6 := trAF (bL (bR (bR (bL (bR mb3))))) (s162)
lemma s169 : SubRefuteFrom 1864128 (inpA 3967) 6 := trAF (bR (bR (bR (bL (bR mb3))))) (s162)
lemma s170 : SubRefuteFrom 40812308864 (inpA 3967) 7 := trAF (bL (bL (bL (bR (bR mb3))))) (s34)
lemma s171 : SubRefuteFrom 7516221440 (inpA 3967) 4 := trAF (bR (bL (bL (bR (bR mb3))))) (s20)
lemma s172 : SubRefuteFrom 1835456 (inpA 3967) 4 := trAF (bL (bR (bL (bR (bR mb3))))) (s147)
abbrev I173 := mkInpwA 41886316992 5369391424 L173 (inpA 3967)
abbrev f173 (k : ℕ) (s : St) := !nopt1F 41886316992 5369391424 36516925568 0x7fffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r173 : List St := genRoots 0x7fffffffffffffff 0x20820820820 0x249218628a2 9 [] 41886316992 I173
lemma o173 : r173.all (f173 9) = true := by decide +kernel
lemma s173 : SubRefuteFrom 41886316992 (inpA 3967) 9 := prove_submatAGS (bL (bR (bL (bR mc3)))) (bc (s160) (bc (s168) (bc (s169) (bc (s170) (bc (srF 3967 s31) (bc (s171) (bc (s172) ball_nil))))))) o173
abbrev I174 := mkInpwA 59993193920 5688224064 L174 (inpA 3967)
abbrev f174 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r174 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 11 [4363141380,17452565520,34905131040] 59993193920 I174
lemma o174 : r174.all (f174 11) = true := by decide +kernel
lemma s174 : RootFree 59993193920 (inpA 3967) 11 [4363141380,17452565520,34905131040] := prove_rootFreeGS (bR (bR (bL (bR mc3)))) (bc (s167) (bc (s173) ball_nil)) o174
lemma s175 : SubRefuteFrom 119275968 (inpA 4093) 6 := trAF (bR (bR (bL (bR (bR mb3))))) (s162)
lemma s176 : SubRefuteFrom 117440960 (inpA 4093) 4 := trAF (bL (bL (bR (bR (bR mb3))))) (s72)
lemma s177 : SubRefuteFrom 100688256 (inpA 4093) 4 := trAF (bR (bL (bR (bR (bR mb3))))) (s20)
lemma s178 : SubRefuteFrom 51118272 (inpA 4093) 4 := trAF (bL (bR (bR (bR (bR mb3))))) (s20)
lemma s179 : SubRefuteFrom 50344128 (inpA 4093) 4 := trAF (bR (bR (bR (bR (bR mb3))))) (s20)
abbrev I180 := mkInpwA 119304640 50880832 L180 (inpA 4093)
abbrev f180 (k : ℕ) (s : St) := !nopt1F 119304640 50880832 68423808 0x7ffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev r180 : List St := genRoots 0x7ffffffff 0x820820820820 0x8e38e38e3861 8 [] 119304640 I180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o180 : r180.all (f180 8) = true := by decide +kernel
lemma s180 : SubRefuteFrom 119304640 (inpA 4093) 8 := prove_submatAGS (bL (bL (bR (bR mc3)))) (bc (s175) (bc (s162) (bc (s176) (bc (s177) (bc (s178) (bc (s179) (bc (s161) (bc (s72) ball_nil)))))))) o180
lemma s181 : SubRefuteFrom 7635496960 (inpA 4063) 8 := trAF (bL (bL (bL (bL (bL mb4))))) (s180)
abbrev I182 := mkInpwA 59993193920 5688224064 L182 (inpA 4063)
abbrev f182 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r182 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 34 11 [2181570690,4363141380,17452565520,34905131040] 59993193920 I182
lemma o182 : r182.all (f182 11) = true := by decide +kernel
lemma s182 : RootFree 59993193920 (inpA 4063) 11 [2181570690,4363141380,17452565520,34905131040] := prove_rootFreeGS (bR (bL (bR (bR mc3)))) (bc (s181) ball_nil) o182
lemma s183 : SubRefuteFrom 58902187392 (inpA 4079) 9 := trAF (bR (bL (bL (bL (bL mb4))))) (s154)
abbrev I184 := mkInpwA 58902408576 4597704960 L184 (inpA 4079)
abbrev f184 (k : ℕ) (s : St) := !nopt1F 58902408576 4597704960 54304703616 0xfffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r184 : List St := genRoots 0xfffffffffffffffffffffffff 32 32 10 [] 58902408576 I184
lemma o184 : r184.all (f184 10) = true := by decide +kernel
lemma s184 : SubRefuteFrom 58902408576 (inpA 4079) 10 := prove_submatAGS (bL (bR (bR (bR mc3)))) (bc (s183) ball_nil) o184
lemma s185 : SubRefuteFrom 57797512512 (inpA 4079) 7 := trAF (bL (bR (bL (bL (bL mb4))))) (s34)
lemma s186 : SubRefuteFrom 42530245056 (inpA 4079) 7 := trAF (bR (bR (bL (bL (bL mb4))))) (s34)
lemma s187 : SubRefuteFrom 20724920320 (inpA 4079) 7 := trAF (bL (bL (bR (bL (bL mb4))))) (s4)
lemma s188 : SubRefuteFrom 323826880 (inpA 4079) 7 := trAF (bR (bL (bR (bL (bL mb4))))) (s4)
abbrev I189 := mkInpwA 59993193920 5688224064 L189 (inpA 4079)
abbrev f189 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r189 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e38e0 11 [67645734912,2181570690,4363141380,17452565520,34905131040] 59993193920 I189
lemma o189 : r189.all (f189 11) = true := by decide +kernel
lemma s189 : RootFree 59993193920 (inpA 4079) 11 [67645734912,2181570690,4363141380,17452565520,34905131040] := prove_rootFreeGS (bR (bR (bR (bR mc3)))) (bc (s184) (bc (s185) (bc (s186) (bc (s187) (bc (s188) ball_nil))))) o189
lemma s190 : SubRefuteFrom 596523200 (inpA 4087) 7 := trAF (bL (bR (bR (bL (bL mb4))))) (s23)
abbrev I191 := mkInpwA 42540628416 5419723072 L191 (inpA 4087)
abbrev f191 (k : ℕ) (s : St) := !nopt1F 42540628416 5419723072 37120905344 0x7ffffffffffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev r191 : List St := genRoots 0x7ffffffffffffffffffffffff 0x820820820 0x9618a28e3 10 [] 42540628416 I191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o191 : r191.all (f191 10) = true := by decide +kernel
lemma s191 : SubRefuteFrom 42540628416 (inpA 4087) 10 := prove_submatAGS (bL (bL (bL mc4))) (bc (s36) (bc (s53) (bc (s190) (bc (s23) (bc (s59) (bc (s22) ball_nil)))))) o191
abbrev I192 := mkInpwA 59993193920 5688224064 L192 (inpA 4087)
abbrev f192 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r192 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 32 32 11 [1056964608,67645734912,2181570690,4363141380,17452565520,34905131040] 59993193920 I192
lemma o192 : r192.all (f192 11) = true := by decide +kernel
lemma s192 : RootFree 59993193920 (inpA 4087) 11 [1056964608,67645734912,2181570690,4363141380,17452565520,34905131040] := prove_rootFreeGS (bR (bL (bL mc4))) (bc (s191) ball_nil) o192
lemma s193 : SubRefute 869219520 8 := sOfA (trAF (bR (bR (bR (bL (bL mb4))))) (srA s113))
lemma s194 : SubRefute 53435633664 5 := sOfA (trAF (bL (bL (bL (bR (bL mb4))))) (srA s28))
lemma s195 : SubRefute 822287424 5 := sOfA (trAF (bR (bL (bL (bR (bL mb4))))) (srA s44))
lemma s196 : SubRefute 7518056448 5 := sOfA (trAF (bL (bR (bL (bR (bL mb4))))) (srA s28))
abbrev I197 := mkInpwA 59993193920 5688224064 L197 INP_ALL
abbrev f197 (k : ℕ) (s : St) := !nopt1F 59993193920 5688224064 54304969856 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 k true s.ls s.pz s.ws
abbrev r197 : List St := genRoots 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x259659659628a28a28a3 11 [16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040] 59993193920 I197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o197 : r197.all (f197 11) = true := by decide +kernel
lemma s197 : RootFree 59993193920 INP_ALL 11 [16515072,1056964608,67645734912,2181570690,4363141380,17452565520,34905131040] := prove_rootFreeGS (bL (bR (bL mc4))) (bc (srA s31) (bc (srA s52) (bc (srA s70) (bc (srA s51) (bc (srA s114) (bc (srA s193) (bc (srA s113) (bc (srA s149) (bc (srA s194) (bc (srA s104) (bc (srA s44) (bc (srA s195) (bc (srA s196) ball_nil))))))))))))) o197
lemma s198 : RootFree 59993193920 INP_ALL 11 [1056964608,67645734912,2181570690,4363141380,17452565520,34905131040] := rSp 16515072 (bR (bR (bL (bR (bL mb4))))) s192 (rRm (bL (bL (bR (bR (bL mb4))))) s197)
lemma s199 : RootFree 59993193920 INP_ALL 11 [67645734912,2181570690,4363141380,17452565520,34905131040] := rSp 1056964608 (bR (bL (bR (bR (bL mb4))))) s189 (rRm (bL (bR (bR (bR (bL mb4))))) s198)
lemma s200 : RootFree 59993193920 INP_ALL 11 [2181570690,4363141380,17452565520,34905131040] := rSp 67645734912 (bR (bR (bR (bR (bL mb4))))) s182 (rRm (bL (bL (bL (bL (bR mb4))))) s199)
lemma s201 : RootFree 59993193920 INP_ALL 11 [4363141380,17452565520,34905131040] := rSp 2181570690 (bR (bL (bL (bL (bR mb4))))) s174 (rRm (bL (bR (bL (bL (bR mb4))))) s200)
lemma s202 : RootFree 59993193920 INP_ALL 11 [17452565520,34905131040] := rSp 4363141380 (bR (bR (bL (bL (bR mb4))))) s157 (rRm (bL (bL (bR (bL (bR mb4))))) s201)
lemma s203 : RootFree 59993193920 INP_ALL 11 [34905131040] := rSp 17452565520 (bR (bL (bR (bL (bR mb4))))) s123 (rRm (bL (bR (bR (bL (bR mb4))))) s202)
lemma s204 : RootFree 59993193920 INP_ALL 11 [] := rSp 34905131040 (bR (bR (bR (bL (bR mb4))))) s75 (rRm (bL (bL (bL (bR (bR mb4))))) s203)
lemma s205 : SubRefute 59993193920 11 := sOfA (sRF s204)
lemma s206 : RootFree CELL_FULL (inpA 4095) 13 (inpA 4095) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bR (bR mb4))))) (srF 4095 s205)
lemma s207 : RootFree CELL_FULL (inpA 4093) 13 (inpA 4093) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bR mb4))))) (s180)
lemma s208 : RootFree CELL_FULL (inpA 4091) 13 (inpA 4091) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bR (bR mb4))))) (srF 4091 s205)
lemma s209 : RootFree CELL_FULL (inpA 4087) 13 (inpA 4087) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bR mb4))))) (s191)
lemma s210 : RootFree CELL_FULL (inpA 4079) 13 (inpA 4079) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bR (bR mb4))))) (s183)
lemma s211 : RootFree CELL_FULL (inpA 4063) 13 (inpA 4063) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bR mb4))))) (s181)
lemma s212 : RootFree CELL_FULL (inpA 4031) 13 (inpA 4031) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bR mb4))))) (s135)
lemma s213 : RootFree CELL_FULL (inpA 3967) 13 (inpA 3967) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bL mb5))))) (s173)
lemma s214 : RootFree CELL_FULL (inpA 3839) 13 (inpA 3839) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bL (bL (bL mb5))))) (s136)
lemma s215 : RootFree CELL_FULL (inpA 3071) 13 (inpA 3071) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bL mb5))))) (srF 3071 s205)
lemma s216 : RootFree CELL_FULL (inpA 2047) 13 (inpA 2047) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bL mb5))))) (srF 2047 s205)
lemma s217 : SubRefuteFrom 3670912 (inpA 4093) 4 := trAF (bL (bL (bR (bL (bL mb5))))) (s72)
lemma s218 : SubRefuteFrom 2884288 (inpA 4093) 4 := trAF (bR (bL (bR (bL (bL mb5))))) (s72)
lemma s219 : SubRefuteFrom 45760 (inpA 4093) 4 := trAF (bL (bR (bR (bL (bL mb5))))) (s72)
abbrev I220 := mkInpwA 3994560 2679616 L220 (inpA 4093)
abbrev f220 (k : ℕ) (s : St) := !nopt1F 3994560 2679616 1314944 0xffffffff 0x820820 k true s.ls s.pz s.ws
abbrev r220 : List St := genRoots 0xffffffff 0x820820 0x8a28a0 7 [] 3994560 I220
lemma o220 : r220.all (f220 7) = true := by decide +kernel
lemma s220 : SubRefuteFrom 3994560 (inpA 4093) 7 := prove_submatAGS (bL (bR (bR (bL mc4)))) (bc (s162) (bc (s217) (bc (s218) (bc (s219) ball_nil)))) o220
lemma s221 : SubRefuteFrom 255591360 (inpA 4093) 7 := trAF (bR (bR (bR (bL (bL mb5))))) (s220)
lemma s222 : SubRefuteFrom 234881920 (inpA 4093) 4 := trAF (bL (bL (bL (bR (bL mb5))))) (s72)
abbrev I223 := mkInpwA 255652800 187228992 L223 (inpA 4093)
abbrev f223 (k : ℕ) (s : St) := !nopt1F 255652800 187228992 68423808 0x7fffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev r223 : List St := genRoots 0x7fffffffffffff 0x20820820820 0x24924921860 9 [] 255652800 I223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o223 : r223.all (f223 9) = true := by decide +kernel
lemma s223 : SubRefuteFrom 255652800 (inpA 4093) 9 := prove_submatAGS (bR (bR (bR (bL mc4)))) (bc (s180) (bc (s221) (bc (s220) (bc (s222) (bc (s217) (bc (s218) (bc (s219) ball_nil))))))) o223
lemma s224 : SubRefuteFrom 42530402343 (inpA 4031) 9 := trAF (bR (bL (bL (bR (bL mb5))))) (s223)
lemma s225 : RootFree CELL_FULL (inpA 4030) 13 (inpA 4030) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bL mb5))))) (srM (bR (bR (bL (bR (bL mb5))))) s224)
lemma s226 : RootFree CELL_FULL (inpA 4029) 13 (inpA 4029) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bL mb5))))) (srM (bR (bL (bR (bR (bL mb5))))) s180)
lemma s227 : RootFree CELL_FULL (inpA 4027) 13 (inpA 4027) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bL mb5))))) (srM (bR (bR (bR (bR (bL mb5))))) s135)
lemma s228 : RootFree CELL_FULL (inpA 4023) 13 (inpA 4023) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bR mb5))))) (srM (bR (bL (bL (bL (bR mb5))))) s135)
lemma s229 : RootFree CELL_FULL (inpA 4015) 13 (inpA 4015) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bR mb5))))) (srM (bR (bR (bL (bL (bR mb5))))) s135)
lemma s230 : RootFree CELL_FULL (inpA 3999) 13 (inpA 3999) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL (bR mb5))))) (srM (bR (bL (bR (bL (bR mb5))))) s181)
lemma s231 : RootFree CELL_FULL (inpA 3966) 13 (inpA 3966) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bR mb5))))) (srM (bR (bR (bR (bL (bR mb5))))) s16)
lemma s232 : RootFree CELL_FULL (inpA 3965) 13 (inpA 3965) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bR mb5))))) (srM (bR (bL (bL (bR (bR mb5))))) s180)
lemma s233 : RootFree CELL_FULL (inpA 3963) 13 (inpA 3963) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bR mb5))))) (srM (bR (bR (bL (bR (bR mb5))))) s173)
lemma s234 : RootFree CELL_FULL (inpA 3959) 13 (inpA 3959) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bR mb5))))) (srM (bR (bL (bR (bR (bR mb5))))) s173)
lemma s235 : RootFree CELL_FULL (inpA 3951) 13 (inpA 3951) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bR mb5))))) (srM (bR (bR (bR (bR (bR mb5))))) s167)
lemma s236 : RootFree CELL_FULL (inpA 3935) 13 (inpA 3935) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL (bL mb6))))) (srM (bR (bL (bL (bL (bL mb6))))) s181)
lemma s237 : RootFree CELL_FULL (inpA 3838) 13 (inpA 3838) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bL mb6))))) (srM (bR (bR (bL (bL (bL mb6))))) s16)
lemma s238 : RootFree CELL_FULL (inpA 3837) 13 (inpA 3837) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL (bL mb6))))) (srM (bR (bL (bR (bL (bL mb6))))) s180)
lemma s239 : RootFree CELL_FULL (inpA 3835) 13 (inpA 3835) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bL mb6))))) (srM (bR (bR (bR (bL (bL mb6))))) s136)
lemma s240 : RootFree CELL_FULL (inpA 3831) 13 (inpA 3831) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR (bL mb6))))) (srM (bR (bL (bL (bR (bL mb6))))) s136)
lemma s241 : RootFree CELL_FULL (inpA 3823) 13 (inpA 3823) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bL mb6))))) (srM (bR (bR (bL (bR (bL mb6))))) s136)
lemma s242 : RootFree CELL_FULL (inpA 3807) 13 (inpA 3807) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bL mb6))))) (srM (bR (bL (bR (bR (bL mb6))))) s181)
abbrev I243 := mkInpwA 3461133 2146317 L243 (inpA 3582)
abbrev f243 (k : ℕ) (s : St) := !nopt1F 3461133 2146317 1314816 0x3ffff 0 k true s.ls s.pz s.ws
abbrev r243 : List St := genRoots 0x3ffff 0 0 4 [] 3461133 I243
lemma o243 : r243.all (f243 4) = true := by decide +kernel
lemma s243 : SubRefuteFrom 3461133 (inpA 3582) 4 := prove_submatAGS (bL (bL (bR mc4))) ball_nil o243
lemma s244 : SubRefuteFrom 47982837804 (inpA 3582) 4 := trAF (bL (bR (bR (bR (bL mb6))))) (s243)
lemma s245 : SubRefuteFrom 221511693 (inpA 3582) 4 := trAF (bR (bR (bR (bR (bL mb6))))) (s243)
abbrev I246 := mkInpwA 49085153325 14111735853 L246 (inpA 3582)
abbrev f246 (k : ℕ) (s : St) := !nopt1F 49085153325 14111735853 34973417472 0xfffffffffffffff 2080 k true s.ls s.pz s.ws
abbrev r246 : List St := genRoots 0xfffffffffffffff 2080 2210 7 [] 49085153325 I246
lemma o246 : r246.all (f246 7) = true := by decide +kernel
lemma s246 : SubRefuteFrom 49085153325 (inpA 3582) 7 := prove_submatAGS (bL (bR (bL (bR mc4)))) (bc (s244) (bc (s245) ball_nil)) o246
lemma s247 : SubRefuteFrom 63265308730 (inpA 3582) 7 := trAF (bL (bL (bL (bL (bR mb6))))) (s246)
abbrev I248 := mkInpwA 62292233914 8592558650 L248 (inpA 4094)
abbrev f248 (k : ℕ) (s : St) := !nopt1F 62292233914 8592558650 53699675264 0x7fffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r248 : List St := genRoots 0x7fffffffffffffff 32 33 7 [] 62292233914 I248
lemma o248 : r248.all (f248 7) = true := by decide +kernel
lemma s248 : SubRefuteFrom 62292233914 (inpA 4094) 7 := prove_submatAGS (bR (bR (bL (bR mc4)))) (bc (s12) ball_nil) o248
lemma s249 : SubRefuteFrom 62292233914 (inpA 3583) 7 := trAF (bR (bL (bL (bL (bR mb6))))) (s248)
lemma s250 : SubRefuteFrom 60129545784 (inpA 3582) 4 := trAF (bL (bR (bL (bL (bR mb6))))) (s243)
lemma s251 : SubRefuteFrom 45097159338 (inpA 3582) 4 := trAF (bR (bR (bL (bL (bR mb6))))) (s243)
abbrev I252 := mkInpwA 63265312442 9028766266 L252 (inpA 3582)
abbrev f252 (k : ℕ) (s : St) := !nopt1F 63265312442 9028766266 54236546176 0xffffffffffffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev r252 : List St := genRoots 0xffffffffffffffffffffffff 0x20820820 0x24921861 9 [] 63265312442 I252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o252 : r252.all (f252 9) = true := by decide +kernel
lemma s252 : SubRefuteFrom 63265312442 (inpA 3582) 9 := prove_submatAGS (bL (bR (bR mc4))) (bc (srM (bL (bL (bR (bL (bR mb6))))) s8) (bc (s247) (bc (srM (bR (bL (bR (bL (bR mb6))))) s249) (bc (s250) (bc (s251) ball_nil))))) o252
lemma s253 : SubRefuteFrom 67628433470 (inpA 3582) 9 := trAF (bL (bR (bR (bL (bR mb6))))) (s252)
lemma s254 : SubRefuteFrom 66588250046 (inpA 3582) 9 := trAF (bR (bR (bR (bL (bR mb6))))) (s252)
lemma s255 : SubRefuteFrom 65446874940 (inpA 3582) 9 := trAF (bL (bL (bL (bR (bR mb6))))) (s252)
lemma s256 : SubRefuteFrom 50163878784 (inpA 3583) 7 := trAF (bR (bL (bL (bR (bR mb6))))) (s4)
lemma s257 : SubRefuteFrom 47256174636 (inpA 3582) 4 := trAF (bL (bR (bL (bR (bR mb6))))) (s243)
lemma s258 : SubRefuteFrom 64440241980 (inpA 3582) 7 := trAF (bR (bR (bL (bR (bR mb6))))) (s246)
abbrev I259 := mkInpwA 67628437438 13323733822 L259 (inpA 3582)
abbrev f259 (k : ℕ) (s : St) := !nopt1F 67628437438 13323733822 54304703616 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 k true s.ls s.pz s.ws
abbrev r259 : List St := genRoots 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 0x239a68e38e38e3861861 11 [] 67628437438 I259
abbrev k259 := r259.flatMap (fun s => kids1St 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 10 (true, s))
abbrev fp259 (q : Bool × St) := !nopt1F 67628437438 13323733822 54304703616 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 10 q.1 q.2.ls q.2.pz q.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_0 : (k259.take 5).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_1 : ((k259.drop 5).take 4).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_2 : ((k259.drop 9).take 1).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_3 : ((k259.drop 10).take 3).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_4 : ((k259.drop 13).take 1).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_5 : ((k259.drop 14).take 5).all (fp259) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j259_6 : (k259.drop 19).all (fp259) = true := by decide +kernel
lemma ok259 : k259.all (fp259) = true := all_first k259 (fp259) 5 j259_0 (all_next k259 (fp259) 5 4 j259_1 (all_next k259 (fp259) 9 1 j259_2 (all_next k259 (fp259) 10 3 j259_3 (all_next k259 (fp259) 13 1 j259_4 (all_next k259 (fp259) 14 5 j259_5 j259_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o259 : r259.all (f259 11) = true := nopt1F_step_expand 67628437438 13323733822 54304703616 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820820820 8 r259 (by decide +kernel) ok259
lemma s259 : SubRefuteFrom 67628437438 (inpA 3582) 11 := prove_submatAGS (bL (bR (bR (bR mc4)))) (bc (s253) (bc (s254) (bc (s255) (bc (s252) (bc (srM (bL (bL (bR (bL (bR mb6))))) s5) (bc (srM (bR (bL (bR (bL (bR mb6))))) s256) (bc (srM (bL (bL (bR (bL (bR mb6))))) s6) (bc (srM (bL (bL (bR (bL (bR mb6))))) s7) (bc (srM (bL (bL (bR (bL (bR mb6))))) s8) (bc (srM (bL (bL (bR (bL (bR mb6))))) s9) (bc (s250) (bc (s257) (bc (s258) ball_nil))))))))))))) o259
abbrev I260 := mkInpwA 68719218687 14414252927 L260 (inpA 3582)
abbrev f260 (k : ℕ) (s : St) := !nopt1F 68719218687 14414252927 54304965760 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k true s.ls s.pz s.ws
abbrev r260 : List St := genRoots 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 12 [] 68719218687 I260
lemma o260 : r260.all (f260 12) = true := by decide +kernel
lemma s260 : SubRefuteFrom 68719218687 (inpA 3582) 12 := prove_submatAGS (bR (bR (bR (bR mc4)))) (bc (s259) ball_nil) o260
lemma s261 : RootFree CELL_FULL (inpA 3582) 13 (inpA 3582) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bR mb6))))) (s260)
lemma s262 : RootFree CELL_FULL (inpA 3581) 13 (inpA 3581) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bR (bR mb6))))) (srM (bL (bR (bR (bR (bR mb6))))) s223)
lemma s263 : SubRefuteFrom 46892497600 (inpA 4091) 9 := trAF (bR (bR (bR (bR (bR mb6))))) (s223)
lemma s264 : RootFree CELL_FULL (inpA 3579) 13 (inpA 3579) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bL mb7)))) (srM (bL (bR (bL (bL (bL mb7))))) s263)
lemma s265 : RootFree CELL_FULL (inpA 3575) 13 (inpA 3575) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bL mb7))))) (srM (bL (bR (bL (bL mb7)))) s18)
lemma s266 : RootFree CELL_FULL (inpA 3567) 13 (inpA 3567) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bL (bL mb7))))) (srM (bR (bR (bR (bL (bL mb7))))) s18)
lemma s267 : RootFree CELL_FULL (inpA 3551) 13 (inpA 3551) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bL mb7)))) (srM (bL (bR (bL (bR (bL mb7))))) s18)
lemma s268 : RootFree CELL_FULL (inpA 3070) 13 (inpA 3070) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bR (bL mb7))))) (srM (bL (bL (bR (bR (bL mb7))))) s16)
lemma s269 : RootFree CELL_FULL (inpA 3069) 13 (inpA 3069) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bL (bR (bR (bL mb7))))) (srM (bL (bR (bR (bR (bL mb7))))) s154)
lemma s270 : RootFree CELL_FULL (inpA 3067) 13 (inpA 3067) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bL mb7))))) (s91)
lemma s271 : RootFree CELL_FULL (inpA 3063) 13 (inpA 3063) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bL (bR mb7)))) (s85)
lemma s272 : RootFree CELL_FULL (inpA 3055) 13 (inpA 3055) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bL (bR mb7))))) (s89)
lemma s273 : RootFree CELL_FULL (inpA 3039) 13 (inpA 3039) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bL (bL (bR mb7))))) (srF 3039 s205)
lemma s274 : RootFree CELL_FULL (inpA 2046) 13 (inpA 2046) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR mb7)))) (srM (bL (bR (bR (bL (bR mb7))))) s16)
lemma s275 : RootFree CELL_FULL (inpA 2045) 13 (inpA 2045) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bL (bR mb7))))) (srM (bL (bL (bR (bR mb7)))) s154)
lemma s276 : RootFree CELL_FULL (inpA 2043) 13 (inpA 2043) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bL (bR (bR mb7))))) (srM (bR (bR (bL (bR (bR mb7))))) s263)
lemma s277 : RootFree CELL_FULL (inpA 2039) 13 (inpA 2039) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bL (bR (bR (bR mb7))))) (srM (bR (bL (bR (bR (bR mb7))))) s191)
lemma s278 : RootFree CELL_FULL (inpA 2031) 13 (inpA 2031) := prove_exactRootSingleKill fullInputProper fullInputNodup (bL (bR (bR (bR (bR mb7))))) (srM (bR (bL (bR (bR (bR mb1))))) s183)
lemma s279 : RootFree CELL_FULL (inpA 2015) 13 (inpA 2015) := prove_exactRootSingleKill fullInputProper fullInputNodup (bR (bR (bR (bR (bR mb7))))) (srF 2015 s205)
abbrev allMasks : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hFullChk : checkNodeS CELL_FULL TARGET_FULL 54304969856 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : (genRoots 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL)).all (fun s => allMasks.any (fun m => s.ws.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 13 := fullRefuteG hFullChk fullInputProper rootsCovered (bc (s279) (bc (s278) (bc (s277) (bc (s276) (bc (s275) (bc (s274) (bc (s216) (bc (s273) (bc (s272) (bc (s271) (bc (s270) (bc (s269) (bc (s268) (bc (s215) (bc (s267) (bc (s266) (bc (s265) (bc (s264) (bc (s262) (bc (s261) (bc (s19) (bc (s242) (bc (s241) (bc (s240) (bc (s239) (bc (s238) (bc (s237) (bc (s214) (bc (s236) (bc (s235) (bc (s234) (bc (s233) (bc (s232) (bc (s231) (bc (s213) (bc (s230) (bc (s229) (bc (s228) (bc (s227) (bc (s226) (bc (s225) (bc (s212) (bc (s211) (bc (s210) (bc (s209) (bc (s208) (bc (s207) (bc (s17) (bc (s206) ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hN : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14414506879 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (14414506879 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124918__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hn (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [3, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.not, [20]⟩, ⟨.or, [7, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [13, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124918__k14_aux

open PEqualNP.Outside.V_meta_124918__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124918__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => lower C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

