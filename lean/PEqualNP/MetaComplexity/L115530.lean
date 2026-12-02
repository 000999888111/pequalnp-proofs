import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib

/-!
# L-meta-115530: "some edge, and not more than k(k-1)/2 edges" on the standard test graphs

Edge `{i, j}` with `i < j` sits at input `j * (j - 1) / 2 + i`. The function is true on every
planted `k`-clique and false on every complete `(k - 1)`-partite graph, once
`k * (k - 1) / 2 + 2 ≤ v`. This is counting only: the edge numbering is a bijection from pairs
onto the numbers below `v * (v - 1) / 2`.
-/

namespace PEqualNP.MetaComplexity.Star115530

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 h

theorem tri_succ (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  have h : (j + 1).choose 2 = j.choose 1 + j.choose 2 := Nat.choose_succ_succ j 1
  rw [Nat.choose_one_right] at h
  omega

/-- The edge index is in range. -/
theorem e_lt {i j v : ℕ} (hij : i < j) (hjv : j < v) :
    j * (j - 1) / 2 + i < v * (v - 1) / 2 := by
  have h1 := tri_succ j
  have h2 := tri_mono (show j + 1 ≤ v from hjv)
  omega

/-- The edge numbering is injective on pairs `i < j`. -/
theorem e_inj {i j i' j' : ℕ} (hij : i < j) (hij' : i' < j')
    (h : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have h1 := tri_succ j
    have h2 := tri_mono (show j + 1 ≤ j' from hlt)
    omega
  · omega
  · have h1 := tri_succ j'
    have h2 := tri_mono (show j' + 1 ≤ j from hgt)
    omega

/-- Every index in range is the index of a pair. -/
theorem e_surj : ∀ (v e : ℕ), e < v * (v - 1) / 2 →
    ∃ i j, i < j ∧ j < v ∧ e = j * (j - 1) / 2 + i
  | 0, e, h => by simp at h
  | v + 1, e, h => by
      have h' : e < (v + 1) * (v + 1 - 1) / 2 := h
      have h1 := tri_succ v
      by_cases he : e < v * (v - 1) / 2
      · obtain ⟨i, j, hij, hjv, hej⟩ := e_surj v e he
        exact ⟨i, j, hij, by omega, hej⟩
      · exact ⟨e - v * (v - 1) / 2, v, by omega, by omega, by omega⟩

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (e : ℕ) (h : e < n) :
    (List.ofFn x).getD e false = x ⟨e, h⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]

/-- The index of the unordered pair `{a, b}`. -/
def pairIdx (a b : ℕ) : ℕ := if a < b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

theorem pairIdx_lt {a b v : ℕ} (hab : a ≠ b) (ha : a < v) (hb : b < v) :
    pairIdx a b < v * (v - 1) / 2 := by
  unfold pairIdx
  split_ifs with h
  · exact e_lt h hb
  · exact e_lt (by omega) ha

theorem pairIdx_inj {a b a' b' : ℕ} (hab : a ≠ b) (hab' : a' ≠ b')
    (h : pairIdx a b = pairIdx a' b') : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  unfold pairIdx at h
  split_ifs at h with h1 h2 h2
  · have := e_inj h1 h2 h
    omega
  · have := e_inj h1 (show b' < a' by omega) h
    omega
  · have := e_inj (show b < a by omega) h2 h
    omega
  · have := e_inj (show b < a by omega) (show b' < a' by omega) h
    omega

/-- A neighbour of `z` across the colouring: `w` if `z` has the colour of `u`, else `u`. -/
def partner {v m : ℕ} (c : Fin v → Fin m) (u w z : Fin v) : Fin v := if c z = c u then w else u

theorem partner_ne {v m : ℕ} (c : Fin v → Fin m) (u w : Fin v) (huw : c u ≠ c w) (z : Fin v) :
    c z ≠ c (partner c u w z) := by
  unfold partner
  split_ifs with h
  · rw [h]
    exact huw
  · exact h

theorem clique_side (k v : ℕ) (hk : 2 ≤ k) (x : Fin (v * (v - 1) / 2) → Bool)
    (S : Finset (Fin v)) (hS : S.card = k)
    (hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (i ∈ S ∧ j ∈ S)) :
    0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card ∧
      (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card
        ≤ k * (k - 1) / 2 := by
  constructor
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by rw [hS]; omega)
    have key : ∀ a b : Fin v, a ∈ S → b ∈ S → (a : ℕ) < (b : ℕ) →
        0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card := by
      intro a b ha hb hlt
      have hlt' := e_lt hlt b.isLt
      apply Finset.card_pos.mpr
      refine ⟨⟨_, hlt'⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← getD_ofFn x _ hlt', hx a b hlt]
      exact decide_eq_true ⟨ha, hb⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact key a b ha hb h
    · exact key b a hb ha h
  · have hA : ((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).card ≤ k * (k - 1) / 2 := by
      have hinj : Set.InjOn (fun p : Fin v × Fin v => ({p.1, p.2} : Finset (Fin v)))
          ↑((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)) := by
        rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        have hab : (a : ℕ) < b := hp.2
        have hcd : (c : ℕ) < d := hq.2
        have h' : ({a, b} : Finset (Fin v)) = {c, d} := h
        have h1 : a ∈ ({c, d} : Finset (Fin v)) := by rw [← h']; simp
        have h2 : b ∈ ({c, d} : Finset (Fin v)) := by rw [← h']; simp
        have h3 : c ∈ ({a, b} : Finset (Fin v)) := by rw [h']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
        have : (a : ℕ) = c ∧ (b : ℕ) = d := by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            simp only [Fin.ext_iff] at h1 h2 h3 <;> omega
        rw [Prod.mk.injEq]
        exact ⟨Fin.ext this.1, Fin.ext this.2⟩
      have hsub : ((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).image
          (fun p : Fin v × Fin v => ({p.1, p.2} : Finset (Fin v))) ⊆ S.powersetCard 2 := by
        intro P hP
        rw [Finset.mem_image] at hP
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := hP
        rw [Finset.mem_filter, Finset.mem_product] at hp
        have hab : a < b := hp.2
        have haS : a ∈ S := hp.1.1
        have hbS : b ∈ S := hp.1.2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hab)⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact haS
        · rw [hz]; exact hbS
      calc ((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).card
          = (((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).image
              (fun p : Fin v × Fin v => ({p.1, p.2} : Finset (Fin v)))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
        _ = k * (k - 1) / 2 := by rw [Finset.card_powersetCard, hS, Nat.choose_two_right]
    have hT : (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).image Fin.val ⊆
        ((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).image
          (fun p : Fin v × Fin v => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ)) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨e, he, rfl⟩ := hm
      rw [Finset.mem_filter] at he
      obtain ⟨i, j, hij, hjv, hej⟩ := e_surj v e e.isLt
      have hiv : i < v := by omega
      have hlt : j * (j - 1) / 2 + i < v * (v - 1) / 2 := by rw [← hej]; exact e.isLt
      have hg := getD_ofFn x _ hlt
      have hxe : x ⟨j * (j - 1) / 2 + i, hlt⟩ = true := by
        have : (⟨j * (j - 1) / 2 + i, hlt⟩ : Fin (v * (v - 1) / 2)) = e := Fin.ext hej.symm
        rw [this]
        exact he.2
      rw [hxe] at hg
      have hv' : (List.ofFn x).getD (j * (j - 1) / 2 + i) false
          = decide ((⟨i, hiv⟩ : Fin v) ∈ S ∧ (⟨j, hjv⟩ : Fin v) ∈ S) := hx ⟨i, hiv⟩ ⟨j, hjv⟩ hij
      rw [hg] at hv'
      have hmem := of_decide_eq_true hv'.symm
      rw [Finset.mem_image]
      refine ⟨(⟨i, hiv⟩, ⟨j, hjv⟩), ?_, hej.symm⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨hmem, hij⟩
    calc (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card
        = ((Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).image
          (fun p : Fin v × Fin v => (p.2 : ℕ) * ((p.2 : ℕ) - 1) / 2 + (p.1 : ℕ))).card :=
          Finset.card_le_card hT
      _ ≤ ((S ×ˢ S).filter (fun p : Fin v × Fin v => p.1 < p.2)).card := Finset.card_image_le
      _ ≤ k * (k - 1) / 2 := hA

theorem colour_side (k v : ℕ) (hv : k * (k - 1) / 2 + 2 ≤ v) (x : Fin (v * (v - 1) / 2) → Bool)
    (c : Fin v → Fin (k - 1))
    (hx : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (c i ≠ c j))
    (hpos : 0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card) :
    k * (k - 1) / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card := by
  have key : ∀ a b : Fin v, c a ≠ c b →
      ∃ e ∈ Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true),
        (e : ℕ) = pairIdx a b := by
    intro a b hc
    have hne : (a : ℕ) ≠ b := fun h => hc (by rw [Fin.ext h])
    have hlt := pairIdx_lt hne a.isLt b.isLt
    refine ⟨⟨_, hlt⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← getD_ofFn x _ hlt]
    unfold pairIdx
    split_ifs with h
    · rw [hx a b h]
      exact decide_eq_true hc
    · rw [hx b a (by omega)]
      exact decide_eq_true (Ne.symm hc)
  have hex : ∃ u w : Fin v, c u ≠ c w := by
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at he0
    obtain ⟨i, j, hij, hjv, hej⟩ := e_surj v e0 e0.isLt
    have hiv : i < v := by omega
    have hlt : j * (j - 1) / 2 + i < v * (v - 1) / 2 := by rw [← hej]; exact e0.isLt
    have hg := getD_ofFn x _ hlt
    have hxe : x ⟨j * (j - 1) / 2 + i, hlt⟩ = true := by
      have : (⟨j * (j - 1) / 2 + i, hlt⟩ : Fin (v * (v - 1) / 2)) = e0 := Fin.ext hej.symm
      rw [this]
      exact he0.2
    rw [hxe] at hg
    have hv' : (List.ofFn x).getD (j * (j - 1) / 2 + i) false
        = decide (c ⟨i, hiv⟩ ≠ c ⟨j, hjv⟩) := hx ⟨i, hiv⟩ ⟨j, hjv⟩ hij
    rw [hg] at hv'
    exact ⟨_, _, of_decide_eq_true hv'.symm⟩
  obtain ⟨u, w, huw⟩ := hex
  have hinj : Set.InjOn (fun z : Fin v => pairIdx (z : ℕ) (partner c u w z : Fin v))
      ↑((Finset.univ : Finset (Fin v)).erase u) := by
    intro z hz z' hz' h
    rw [Finset.mem_coe, Finset.mem_erase] at hz hz'
    have h' : pairIdx (z : ℕ) (partner c u w z : Fin v)
        = pairIdx (z' : ℕ) (partner c u w z' : Fin v) := h
    have n1 : (z : ℕ) ≠ (partner c u w z : Fin v) :=
      fun e => partner_ne c u w huw z (by rw [← Fin.ext e])
    have n2 : (z' : ℕ) ≠ (partner c u w z' : Fin v) :=
      fun e => partner_ne c u w huw z' (by rw [← Fin.ext e])
    rcases pairIdx_inj n1 n2 h' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · exfalso
      have e1 : z = partner c u w z' := Fin.ext h1
      have e2 : partner c u w z = z' := Fin.ext h2
      unfold partner at e1 e2
      split_ifs at e1 with q1
      · rw [e1, if_neg (Ne.symm huw)] at e2
        exact hz'.1 e2.symm
      · exact hz.1 e1
  have hsub : ((Finset.univ : Finset (Fin v)).erase u).image
      (fun z : Fin v => pairIdx (z : ℕ) (partner c u w z : Fin v)) ⊆
      (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).image Fin.val := by
    intro m hm
    rw [Finset.mem_image] at hm ⊢
    obtain ⟨z, _, rfl⟩ := hm
    obtain ⟨e, he, hev⟩ := key z (partner c u w z) (partner_ne c u w huw z)
    exact ⟨e, he, hev⟩
  have hcard : v - 1 ≤ (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card :=
    calc v - 1 = ((Finset.univ : Finset (Fin v)).erase u).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      _ = (((Finset.univ : Finset (Fin v)).erase u).image
            (fun z : Fin v => pairIdx (z : ℕ) (partner c u w z : Fin v))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).image Fin.val).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card :=
          Finset.card_image_le
  omega

end PEqualNP.MetaComplexity.Star115530

theorem PEqualNP.MetaComplexity.L115530 : ∀ (k v : ℕ), 2 ≤ k → k * (k - 1) / 2 + 2 ≤ v →
  (∀ (x : Fin (v * (v - 1) / 2) → Bool) (S : Finset (Fin v)), S.card = k →
    (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (i ∈ S ∧ j ∈ S)) →
    (decide (0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card) && !decide (k * (k - 1) / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card)) = true) ∧
  (∀ (x : Fin (v * (v - 1) / 2) → Bool) (c : Fin v → Fin (k - 1)),
    (∀ i j : Fin v, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = decide (c i ≠ c j)) →
    (decide (0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card) && !decide (k * (k - 1) / 2 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card)) = false) := by
  intro k v hk hv
  refine ⟨?_, ?_⟩
  · intro x S hS hx
    obtain ⟨h1, h2⟩ := PEqualNP.MetaComplexity.Star115530.clique_side k v hk x S hS hx
    rw [decide_eq_true h1, decide_eq_false (not_lt.mpr h2)]
    rfl
  · intro x c hx
    by_cases h : 0 < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card
    · have h2 := PEqualNP.MetaComplexity.Star115530.colour_side k v hv x c hx h
      rw [decide_eq_true h2]
      simp
    · rw [decide_eq_false h]
      rfl
