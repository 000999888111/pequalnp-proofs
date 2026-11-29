import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61561

open Finset SimpleGraph

def Essential {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b, G.Adj a b → ∃ w : V → Fin 3, w a = w b ∧
    ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → w x ≠ w y

def Proper {V : Type*} (G : SimpleGraph V) (w : V → Fin 3) : Prop :=
  ∀ x y, G.Adj x y → w x ≠ w y

lemma forced_equal (u v a b : Fin 3) (ha : u ≠ a) (hb : u ≠ b)
    (hc : v ≠ a) (hd : v ≠ b) (he : a ≠ b) : u = v := by
  omega

lemma no_four_colors (u v a b : Fin 3) (huv : u ≠ v) (hua : u ≠ a)
    (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) : False :=
  huv (forced_equal u v a b hua hub hva hvb hab)

lemma clique_outside_isolated {V : Type*} {G : SimpleGraph V} (hG : Essential G)
    {u v a b z : V} (huv : G.Adj u v) (hua : G.Adj u a) (hub : G.Adj u b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (hzu : z ≠ u) (hzv : z ≠ v) (hza : z ≠ a) (hzb : z ≠ b) :
    ∀ y, ¬ G.Adj z y := by
  intro y hy
  obtain ⟨w, _, hw⟩ := hG z y hy
  have other : ∀ {p q : V}, z ≠ p → z ≠ q → s(p, q) ≠ s(z, y) := by
    intro p q hp hq h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
    · exact hp h.symm
    · exact hq h.symm
  exact no_four_colors _ _ _ _ (hw _ _ huv (other hzu hzv))
    (hw _ _ hua (other hzu hza)) (hw _ _ hub (other hzu hzb))
    (hw _ _ hva (other hzv hza)) (hw _ _ hvb (other hzv hzb))
    (hw _ _ hab (other hza hzb))

lemma common_eq_of_adjacent_pair {V : Type*} {G : SimpleGraph V} (hG : Essential G)
    {u v a b z : V} (huv : u ≠ v) (hua : G.Adj u a) (hub : G.Adj u b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (huz : G.Adj u z) (hvz : G.Adj v z) : z = a ∨ z = b := by
  by_contra h
  push Not at h
  obtain ⟨w, heq, hw⟩ := hG u z huz
  have haz := h.1
  have hbz := h.2
  have hua' := G.ne_of_adj hua
  have hub' := G.ne_of_adj hub
  have hvz' := G.ne_of_adj hvz
  have wz : w v ≠ w z := hw _ _ hvz (by grind [Sym2.eq_iff])
  apply wz
  calc
    w v = w u := forced_equal _ _ _ _
      (hw _ _ hva (by grind [Sym2.eq_iff]))
      (hw _ _ hvb (by grind [Sym2.eq_iff]))
      (hw _ _ hua (by grind [Sym2.eq_iff]))
      (hw _ _ hub (by grind [Sym2.eq_iff]))
      (hw _ _ hab (by grind [Sym2.eq_iff]))
    _ = w z := heq

lemma diamond_degree_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : Essential G)
    {u v a b : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hua : G.Adj u a) (hub : G.Adj u b) (hva : G.Adj v a)
    (hvb : G.Adj v b) (hab : G.Adj a b) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  classical
  have hi : G.neighborFinset u ∩ G.neighborFinset v = {a, b} := by
    ext z
    simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · exact fun h ↦ common_eq_of_adjacent_pair hG huv hua hub hva hvb hab h.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨hua, hva⟩
      · exact ⟨hub, hvb⟩
  have hu : G.neighborFinset u ∪ G.neighborFinset v ⊆ ({u, v} : Finset V)ᶜ := by
    intro z hz
    simp only [mem_union, mem_neighborFinset] at hz
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    have hn' : ¬ G.Adj v u := fun h ↦ hn h.symm
    rcases hz with h | h
    · exact ⟨(G.ne_of_adj h).symm, fun e ↦ hn (e ▸ h)⟩
    · exact ⟨fun e ↦ hn' (e ▸ h), (G.ne_of_adj h).symm⟩
  have hc := card_le_card hu
  rw [card_compl] at hc
  have hs := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [hi, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hs
  have hn₂ := ({u, v} : Finset V).card_le_univ
  simp [huv] at hn₂
  simp [huv] at hc
  simp [G.ne_of_adj hab] at hs
  omega

lemma triangle_degree_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hd : ∀ u v a b, u ≠ v → G.Adj u a → G.Adj u b → G.Adj v a →
      G.Adj v b → G.Adj a b → False)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.degree a + G.degree b + G.degree c ≤ Fintype.card V + 3 := by
  classical
  let T : Finset V := {a, b, c}
  let N (x : V) := G.neighborFinset x \ T
  have ab := G.ne_of_adj hab
  have ac := G.ne_of_adj hac
  have bc := G.ne_of_adj hbc
  have hT : T.card = 3 := by simp [T, ab, ac, bc]
  have hdis : ∀ {x y z : V}, G.Adj x y → G.Adj z x → G.Adj z y →
      z ∈ T → Disjoint (N x) (N y) := by
    intro x y z hxy hzx hzy hz
    refine disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    rw [show N x = G.neighborFinset x \ T from rfl, mem_sdiff, mem_neighborFinset] at ht₁
    rw [show N y = G.neighborFinset y \ T from rfl, mem_sdiff, mem_neighborFinset] at ht₂
    exact hd z t x y (fun e ↦ ht₁.2 (e ▸ hz)) hzx hzy ht₁.1.symm ht₂.1.symm hxy
  have d₁ := hdis hab hac.symm hbc.symm (by simp [T] : c ∈ T)
  have d₂ := hdis hac hab.symm hbc (by simp [T] : b ∈ T)
  have d₃ := hdis hbc hab hac (by simp [T] : a ∈ T)
  have hcalc : ∀ {x y z : V}, G.Adj x y → G.Adj x z → x ≠ y → x ≠ z → y ≠ z →
      T = {x, y, z} → (N x).card + 2 = G.degree x := by
    intro x y z hxy hxz hxy' hxz' hyz' h
    have hi : G.neighborFinset x ∩ T = {y, z} := by
      ext t
      simp only [h, mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ha, rfl | ht | ht⟩
        · exact (G.irrefl ha).elim
        · exact Or.inl ht
        · exact Or.inr ht
      · rintro (rfl | rfl)
        · exact ⟨hxy, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxz, Or.inr (Or.inr rfl)⟩
    simpa [N, hi, hyz'] using card_sdiff_add_card_inter (G.neighborFinset x) T
  have ha := hcalc hab hac ab ac bc rfl
  have hb := hcalc hab.symm hbc ab.symm bc ac (by ext t; simp [T]; tauto)
  have hc := hcalc hac.symm hbc.symm ac.symm bc.symm ab (by ext t; simp [T]; tauto)
  have hu : N a ∪ N b ∪ N c ⊆ Tᶜ := by
    intro t ht
    simpa only [mem_union, mem_sdiff, mem_compl, N] using
      (show t ∉ T by simp only [mem_union, mem_sdiff, N] at ht; tauto)
  have hle := card_le_card hu
  have hn := T.card_le_univ
  rw [hT] at hn
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d₂, d₃⟩),
    card_union_of_disjoint d₁, card_compl, hT] at hle
  omega

lemma low_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Essential G) (hn : 6 ≤ Fintype.card V) :
    ∃ v, G.degree v ≤ Fintype.card V / 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hK : ∃ u v a b, G.Adj u v ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj v a ∧
      G.Adj v b ∧ G.Adj a b
  · obtain ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab⟩ := hK
    let S : Finset V := {u, v, a, b}
    have hS : S.card = 4 := by
      have h₁ := G.ne_of_adj huv
      have h₂ := G.ne_of_adj hua
      have h₃ := G.ne_of_adj hub
      have h₄ := G.ne_of_adj hva
      have h₅ := G.ne_of_adj hvb
      have h₆ := G.ne_of_adj hab
      simp [S, h₁, h₂, h₃, h₄, h₅, h₆]
    have hne : S ≠ univ := by intro h; rw [h, card_univ] at hS; omega
    obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
      by_contra! h
      exact hne (eq_univ_of_forall h)
    simp only [S, mem_insert, mem_singleton, not_or] at hz
    have hz0 : G.degree z = 0 :=
      (G.degree_eq_zero z).mpr (clique_outside_isolated hG huv hua hub hva hvb hab
        hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
    exact ⟨z, by omega⟩
  by_cases hD : ∃ u v a b, u ≠ v ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj v a ∧
      G.Adj v b ∧ G.Adj a b
  · obtain ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab⟩ := hD
    have hnuv : ¬ G.Adj u v := fun h ↦ hK ⟨u, v, a, b, h, hua, hub, hva, hvb, hab⟩
    have h := diamond_degree_bound hG huv hnuv hua hub hva hvb hab
    by_contra! hh
    have hu := hh u
    have hv := hh v
    omega
  by_cases hT : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨a, b, c, hab, hac, hbc⟩ := hT
    have hd : ∀ u v a b, u ≠ v → G.Adj u a → G.Adj u b → G.Adj v a →
        G.Adj v b → G.Adj a b → False := by
      intro u v a b huv hua hub hva hvb hab
      exact hD ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab⟩
    have h := triangle_degree_bound hd hab hac hbc
    by_contra! hh
    have ha := hh a
    have hb := hh b
    have hc := hh c
    omega
  by_cases hE : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hE
    have hd : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      refine disjoint_left.mpr fun c ha hb ↦ ?_
      exact hT ⟨a, b, c, hab, (G.mem_neighborFinset a c).mp ha, (G.mem_neighborFinset b c).mp hb⟩
    have h := (G.neighborFinset a ∪ G.neighborFinset b).card_le_univ
    rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at h
    by_contra! hh
    have ha := hh a
    have hb := hh b
    omega
  · obtain ⟨v⟩ := ‹Nonempty V›
    have h : G.degree v = 0 := (G.degree_eq_zero v).mpr (fun w hw ↦ hE ⟨v, w, hw⟩)
    exact ⟨v, by omega⟩

lemma essential_comap {V W : Type*} {G : SimpleGraph W} (hG : Essential G)
    (f : V ↪ W) : Essential (G.comap f) := by
  intro a b hab
  obtain ⟨w, hw, hrest⟩ := hG (f a) (f b) hab
  refine ⟨w ∘ f, hw, fun x y hxy hne ↦ hrest _ _ hxy ?_⟩
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨f.injective h₁, f.injective h₂⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨f.injective h₁, f.injective h₂⟩))

lemma card_peel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) [DecidableEq V] :
    (G.induce (↑(univ.erase x) : Set V)).edgeFinset.card + G.degree x = G.edgeFinset.card := by
  rw [← G.card_filter_edgeFinset_toFinset_subset (univ.erase x),
    ← G.card_incidenceFinset_eq_degree x, G.incidenceFinset_eq_filter]
  have hp (e : Sym2 V) : e.toFinset ⊆ univ.erase x ↔ x ∉ e := by
    constructor
    · intro h he
      have := h (Sym2.mem_toFinset.mpr he)
      exact notMem_erase x univ this
    · intro h y hy
      exact mem_erase.mpr ⟨fun e ↦ h (e ▸ Sym2.mem_toFinset.mp hy), mem_univ _⟩
  simp_rw [hp]
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not _

lemma square_even (k : ℕ) : (2*k)*(2*k)/4 = k*k := by
  have h : (2*k)*(2*k) = 4*(k*k) := by ring
  rw [h]
  omega

lemma square_odd (k : ℕ) : (2*k+1)*(2*k+1)/4 = k*(k+1) := by
  have h : (2*k+1)*(2*k+1) = 4*(k*(k+1))+1 := by ring
  rw [h]
  omega

lemma budget_step (m : ℕ) : (m+1)*(m+1)/4 = m*m/4 + (m+1)/2 := by
  have h : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  generalize m/2 = k at h
  rcases h with rfl | rfl
  · rw [square_even, square_odd, Nat.mul_succ]
    omega
  · have h : 2*k+1+1 = 2*(k+1) := by omega
    rw [h, square_even, square_odd, Nat.succ_mul]
    omega

lemma budget_product (n : ℕ) : n*n/4 = (n/2)*(n-n/2) := by
  have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  generalize n/2 = k at h
  rcases h with rfl | rfl
  · rw [square_even, show 2*k-k = k by omega]
  · rw [square_odd, show 2*k+1-k = k+1 by omega]

lemma general_bound
    (base : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = 6 → Essential G → (∃ w, Proper G w) → G.edgeFinset.card ≤ 9)
    (n : ℕ) (hn : 7 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = n) (hG : Essential G) :
    G.edgeFinset.card ≤ n*n/4 := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hsmall : Fintype.card G.support ≤ 5
    · have hbound := (G.induce G.support).card_edgeFinset_le_card_choose_two
      rw [G.card_edgeFinset_induce_support] at hbound
      have hs := Nat.choose_le_choose 2 hsmall
      have hn₂ := Nat.mul_le_mul hn hn
      have h₁₀ : Nat.choose 5 2 = 10 := by decide
      exact (hbound.trans hs).trans (by omega)
    have hEs : Essential (G.induce G.support) :=
      essential_comap hG (Function.Embedding.subtype _)
    obtain ⟨v, hv⟩ := low_degree hEs (by omega)
    let x := v.val
    obtain ⟨y, hy⟩ := v.property
    let S : Set V := ↑((univ : Finset V).erase x)
    let H := G.induce S
    have hS : Fintype.card S = n-1 := by
      change Fintype.card ↥((univ : Finset V).erase x) = n-1
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ x), card_univ, hcard]
    have hH : Essential H := essential_comap hG (Function.Embedding.subtype _)
    have hpeel : H.edgeFinset.card + G.degree x = G.edgeFinset.card := card_peel G x
    rw [G.degree_induce_support] at hv
    have hle : Fintype.card G.support ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hd : G.degree x ≤ Fintype.card V / 2 := by
      change G.degree v.val ≤ _
      omega
    rw [hcard] at hd
    have hstep : n*n/4 = (n-1)*(n-1)/4 + n/2 := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using budget_step (n-1)
    by_cases h7 : n = 7
    · obtain ⟨w, _, hw⟩ := hG x y hy
      have hprop : Proper H (fun v ↦ w v.val) := by
        intro a b hab
        apply hw _ _ hab
        have ha : a.val ≠ x := (mem_erase.mp a.property).1
        have hb : b.val ≠ x := (mem_erase.mp b.property).1
        change s(a.val, b.val) ≠ s(x, y)
        intro he
        rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨_, he⟩
        · exact ha he
        · exact hb he
      have hbound := base H (by omega) hH ⟨_, hprop⟩
      rw [h7] at hd ⊢
      omega
    · have hbound := ih (n-1) (by omega) (by omega) H hS hH
      omega

def sixPair (i : Fin 15) : Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4),
    (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)] i

def sixIndex (a b : Fin 6) : ℕ :=
  (max a.val b.val) * (max a.val b.val - 1) / 2 + min a.val b.val

lemma sixPair_lt : ∀ i : Fin 15, (sixPair i).1 < (sixPair i).2 := by decide

lemma sixIndex_pair : ∀ i : Fin 15, sixIndex (sixPair i).1 (sixPair i).2 = i.val := by decide

lemma sixPair_complete : ∀ a b : Fin 6, a < b → ∃ i : Fin 15, sixPair i = (a, b) := by decide

def sixAdj (m : ℕ) (a b : Fin 6) : Bool :=
  a != b && m.testBit (sixIndex a b)

def sixCount (m : ℕ) : List (Fin 15) :=
  (List.finRange 15).filter (fun i ↦ m.testBit i.val)

def sixBad (m : ℕ) : Bool :=
  (sixCount m).any fun i ↦
    let (a, b) := sixPair i
    (List.finRange 15).any fun j ↦
      let (u, v) := sixPair j
      if sixAdj m u a && sixAdj m u b && sixAdj m v a && sixAdj m v b then
        sixAdj m u v || (List.finRange 6).any
          (fun z ↦ z != a && z != b && sixAdj m u z && sixAdj m v z)
      else false

def sixWheel (m : ℕ) : Bool :=
  (List.finRange 6).any fun c ↦
    let rim := (List.finRange 6).filter (sixAdj m c)
    rim.any fun a ↦ rim.any fun b ↦ sixAdj m a b &&
      rim.any fun d ↦ sixAdj m b d &&
        rim.any fun e ↦ sixAdj m d e &&
          rim.any fun f ↦ sixAdj m e f && sixAdj m f a

def sixTest (m : ℕ) : Bool :=
  decide ((sixCount m).length ≤ 9) || sixBad m || sixWheel m

def sixBlock (b : ℕ) : Bool :=
  (List.range 1024).all (fun r ↦ sixTest (b*1024+r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma six_checked_block (b : ℕ) (hb : b < 32) : sixBlock b = true := by
  interval_cases b <;> decide +kernel

lemma six_checked (m : ℕ) (hm : m < 32768) : sixTest m = true := by
  have hb := six_checked_block (m/1024) (by omega)
  have h := List.all_eq_true.mp hb (m%1024) (List.mem_range.mpr (by omega))
  convert h using 2; omega

def sixBits (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : List Bool :=
  List.ofFn fun i : Fin 15 ↦ decide (G.Adj (sixPair i).1 (sixPair i).2)

def sixMask (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : ℕ :=
  (BitVec.ofBoolListLE (sixBits G)).toNat

lemma sixMask_lt (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : sixMask G < 32768 := by
  have h := (BitVec.ofBoolListLE (sixBits G)).isLt
  simpa [sixMask, sixBits] using h

lemma sixMask_bit (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (i : Fin 15) :
    (sixMask G).testBit i.val = true ↔ G.Adj (sixPair i).1 (sixPair i).2 := by
  change (BitVec.ofBoolListLE (sixBits G)).getLsbD i.val = true ↔ _
  have hi : i.val < (sixBits G).length := by simp [sixBits]
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem (sixBits G) false hi]
  simp only [sixBits, List.getElem_ofFn, decide_eq_true_eq]

lemma sixMask_adj (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (a b : Fin 6) :
    sixAdj (sixMask G) a b = true ↔ G.Adj a b := by
  have hforward : ∀ a b : Fin 6, a < b → (sixAdj (sixMask G) a b = true ↔ G.Adj a b) := by
    intro x y hxy
    obtain ⟨i, hi⟩ := sixPair_complete x y hxy
    have hx : sixIndex x y = i.val := by simpa [hi] using sixIndex_pair i
    have hn := ne_of_lt hxy
    simpa [sixAdj, hn, hx, hi] using sixMask_bit G i
  rcases lt_trichotomy a b with h | rfl | h
  · exact hforward _ _ h
  · simp [sixAdj]
  · have he : sixAdj (sixMask G) a b = sixAdj (sixMask G) b a := by
      simp [sixAdj, sixIndex, max_comm, min_comm, bne_comm]
    rw [he, hforward _ _ h, G.adj_comm]

lemma sixMask_card (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    (sixCount (sixMask G)).length = G.edgeFinset.card := by
  classical
  let f (i : Fin 15) : Sym2 (Fin 6) := s((sixPair i).1, (sixPair i).2)
  have hfin : ((sixCount (sixMask G)).toFinset.image f) = G.edgeFinset := by
    ext z
    induction z using Sym2.ind with
    | h a b =>
      rw [mem_image, mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro ⟨i, hi, he⟩
        simp only [List.mem_toFinset, sixCount, List.mem_filter] at hi
        exact (G.adj_congr_of_sym2 he).mp ((sixMask_bit G i).mp hi.2)
      · intro hab
        have h : ∃ x y, x < y ∧ G.Adj x y ∧ s(x, y) = s(a, b) := by
          rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
          · exact ⟨a, b, h, hab, rfl⟩
          · exact ⟨b, a, h, hab.symm, Sym2.eq_swap⟩
        obtain ⟨x, y, hxy, hAdj, hEq⟩ := h
        obtain ⟨i, hi⟩ := sixPair_complete x y hxy
        refine ⟨i, ?_, by simpa [f, hi] using hEq⟩
        simp only [List.mem_toFinset, sixCount, List.mem_filter]
        exact ⟨by simp, (sixMask_bit G i).mpr (by simpa [hi] using hAdj)⟩
  have hf : Function.Injective f := by
    intro i j h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · apply Fin.ext
      rw [← sixIndex_pair i, ← sixIndex_pair j, h₁, h₂]
    · have hlt := sixPair_lt i
      rw [h₁, h₂] at hlt
      exact ((not_lt_of_ge (sixPair_lt j).le) hlt).elim
  have hn : (sixCount (sixMask G)).Nodup := (List.nodup_finRange 15).filter _
  rw [← hfin, card_image_of_injective _ hf, List.toFinset_card_of_nodup hn]

lemma sixBad_impossible (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (w : Fin 6 → Fin 3)
    (hw : Proper G w) (hG : Essential G) : sixBad (sixMask G) ≠ true := by
  intro h
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
  obtain ⟨j, _, h⟩ := List.any_eq_true.mp h
  let a := (sixPair i).1
  let b := (sixPair i).2
  let u := (sixPair j).1
  let v := (sixPair j).2
  change (if sixAdj (sixMask G) u a && sixAdj (sixMask G) u b &&
        sixAdj (sixMask G) v a && sixAdj (sixMask G) v b then
      sixAdj (sixMask G) u v || (List.finRange 6).any
        (fun z ↦ z != a && z != b && sixAdj (sixMask G) u z && sixAdj (sixMask G) v z)
      else false) = true at h
  split at h
  · rename_i hAdj
    simp only [Bool.and_eq_true, sixMask_adj] at hAdj
    rcases hAdj with ⟨⟨⟨hua, hub⟩, hva⟩, hvb⟩
    simp only [sixCount, List.mem_filter] at hi
    have hab : G.Adj a b := (sixMask_bit G i).mp hi.2
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have huv := (sixMask_adj G u v).mp h
      exact no_four_colors _ _ _ _ (hw _ _ huv) (hw _ _ hua) (hw _ _ hub)
        (hw _ _ hva) (hw _ _ hvb) (hw _ _ hab)
    · obtain ⟨z, _, hz⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, bne_iff_ne, sixMask_adj] at hz
      rcases hz with ⟨⟨⟨hza, hzb⟩, huz⟩, hvz⟩
      exact (common_eq_of_adjacent_pair hG (ne_of_lt (sixPair_lt j))
        hua hub hva hvb hab huz hvz).elim hza hzb
  · contradiction

lemma sixWheel_impossible (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (w : Fin 6 → Fin 3) (hw : Proper G w) : sixWheel (sixMask G) ≠ true := by
  intro h
  obtain ⟨c, _, h⟩ := List.any_eq_true.mp h
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
  obtain ⟨hab, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  obtain ⟨hbd, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨hde, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  obtain ⟨hef, hfa⟩ := Bool.and_eq_true_iff.mp h
  have spoke (x : Fin 6) (hx : x ∈ (List.finRange 6).filter (sixAdj (sixMask G) c)) :
      G.Adj x c := ((sixMask_adj G c x).mp (List.mem_filter.mp hx).2).symm
  simp only [sixMask_adj] at hab hbd hde hef hfa
  have had : w a = w d :=
    forced_equal (w a) (w d) (w c) (w b) (hw _ _ (spoke a ha)) (hw _ _ hab) (hw _ _ (spoke d hd))
      (hw _ _ hbd.symm) (hw _ _ (spoke b hb).symm)
  have hdf : w d = w f :=
    forced_equal (w d) (w f) (w c) (w e) (hw _ _ (spoke d hd)) (hw _ _ hde) (hw _ _ (spoke f hf))
      (hw _ _ hef.symm) (hw _ _ (spoke e he).symm)
  exact hw _ _ hfa (had.trans hdf).symm

lemma small_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hG : Essential G) (hproper : ∃ w, Proper G w) :
    G.edgeFinset.card ≤ 9 := by
  classical
  let f : Fin 6 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let H := G.comap f
  have hH : Essential H := essential_comap hG f.toEmbedding
  obtain ⟨w, hw⟩ := hproper
  have hW : Proper H (w ∘ f) := fun a b hab ↦ hw _ _ hab
  rw [← (SimpleGraph.Iso.comap f G).card_edgeFinset_eq, ← sixMask_card H]
  have h := six_checked (sixMask H) (sixMask_lt H)
  simp only [sixTest, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact h
  · exact (sixBad_impossible H (w ∘ f) hW hH h).elim
  · exact (sixWheel_impossible H (w ∘ f) hW h).elim

abbrev OrderedEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def edgeEmbedding (n : ℕ) : OrderedEdge n ↪ Sym2 (Fin n) where
  toFun e := s(e.val.1, e.val.2)
  inj' := by
    intro e f h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have hlt := e.property
      rw [h₁, h₂] at hlt
      exact ((not_lt_of_ge f.property.le) hlt).elim

def edgeGraph {n : ℕ} (A : Finset (OrderedEdge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑(A.map (edgeEmbedding n)) : Set (Sym2 (Fin n)))

def Legal {n : ℕ} (A : Finset (OrderedEdge n)) (w : Fin n → Fin 3) : Prop :=
  ∀ e ∈ A, w e.val.1 ≠ w e.val.2

def Irreducible {n : ℕ} (A : Finset (OrderedEdge n)) : Prop :=
  ∀ e ∈ A, ∃ w : Fin n → Fin 3, Legal (A.erase e) w ∧ w e.val.1 = w e.val.2

lemma edgeGraph_card {n : ℕ} (A : Finset (OrderedEdge n))
    [Fintype (edgeGraph A).edgeSet] : (edgeGraph A).edgeFinset.card = A.card := by
  classical
  have h : (edgeGraph A).edgeFinset = A.map (edgeEmbedding n) := by
    ext z
    rw [mem_edgeFinset]
    simp only [edgeGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
      and_iff_left_iff_imp]
    intro hz
    obtain ⟨e, _, rfl⟩ := mem_map.mp hz
    exact fun he ↦ (ne_of_lt e.property) (Sym2.mk_isDiag_iff.mp he)
  rw [h, card_map]

lemma edgeGraph_essential {n : ℕ} {A : Finset (OrderedEdge n)}
    (hA : Irreducible A) : Essential (edgeGraph A) := by
  intro a b hab
  obtain ⟨e, he, heq⟩ := mem_map.mp (((fromEdgeSet_adj _).mp hab).1)
  obtain ⟨w, hw, hwe⟩ := hA e he
  have hswap {x y : Fin n} {f : OrderedEdge n} (h : edgeEmbedding n f = s(x, y)) :
      (f.val.1 = x ∧ f.val.2 = y) ∨ (f.val.1 = y ∧ f.val.2 = x) :=
    Sym2.eq_iff.mp h
  refine ⟨w, ?_, ?_⟩
  · rcases hswap heq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simpa [hl, hr] using hwe
    · simpa [hl, hr] using hwe.symm
  · intro x y hxy hd
    obtain ⟨f, hf, hfq⟩ := mem_map.mp (((fromEdgeSet_adj _).mp hxy).1)
    have hfd : f ≠ e := by
      intro h
      exact hd (hfq.symm.trans (h ▸ heq))
    have hcol := hw f (mem_erase.mpr ⟨hfd, hf⟩)
    rcases hswap hfq with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simpa [hl, hr] using hcol
    · simpa [hl, hr] using Ne.symm hcol

lemma minimal_profile {n : ℕ} (A : Finset (OrderedEdge n)) :
    ∃ B ⊆ A, Irreducible B ∧ ∀ w, Legal A w ↔ Legal B w := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases hA : Irreducible A
  · exact ⟨A, Subset.rfl, hA, fun _ ↦ Iff.rfl⟩
  · unfold Irreducible at hA
    push Not at hA
    obtain ⟨e, he, h⟩ := hA
    obtain ⟨B, hB, hI, hs⟩ := ih (A.erase e) (erase_ssubset he)
    refine ⟨B, hB.trans (erase_subset _ _), hI, fun w ↦ Iff.trans ?_ (hs w)⟩
    constructor
    · exact fun hw f hf ↦ hw f (mem_of_mem_erase hf)
    · intro hw f hf
      by_cases hfe : f = e
      · subst f
        exact h w hw
      · exact hw f (mem_erase.mpr ⟨hfe, hf⟩)

def crossing {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Fin k × Fin (n-k) ↪ OrderedEdge n where
  toFun p :=
    ⟨(⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩, ⟨k+p.2.val, by omega⟩), by
      change p.1.val < k+p.2.val
      omega⟩
  inj' := by
    intro a b h
    have h₁ := congrArg (fun e : OrderedEdge n ↦ e.val.1.val) h
    have h₂ := congrArg (fun e : OrderedEdge n ↦ e.val.2.val) h
    apply Prod.ext <;> apply Fin.ext
    · exact h₁
    · change k+a.2.val = k+b.2.val at h₂
      omega

lemma balanced_witness (n : ℕ) :
    ∃ A : Finset (OrderedEdge n), A.card = n*n/4 ∧ Irreducible A := by
  let k := n/2
  let f := crossing k (by omega : k ≤ n)
  let A := univ.map f
  have hcross (e : OrderedEdge n) (he : e ∈ A) :
      e.val.1.val < k ∧ k ≤ e.val.2.val := by
    obtain ⟨p, _, rfl⟩ := mem_map.mp he
    exact ⟨p.1.isLt, by change k ≤ k+p.2.val; omega⟩
  refine ⟨A, ?_, ?_⟩
  · rw [show A = univ.map f from rfl, card_map, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, budget_product]
  · intro e he
    let w (x : Fin n) : Fin 3 :=
      if x = e.val.1 ∨ x = e.val.2 then 2 else if x.val < k then 0 else 1
    refine ⟨w, ?_, by simp [w]⟩
    intro d hd
    have hec := hcross e he
    have hdc := hcross d (mem_of_mem_erase hd)
    have hde₁ : d.val.1 ≠ e.val.2 := by
      intro h
      have := congrArg Fin.val h
      omega
    have hde₂ : d.val.2 ≠ e.val.1 := by
      intro h
      have := congrArg Fin.val h
      omega
    simp only [w, hde₁, hde₂, or_false, false_or, hdc.1,
      not_lt_of_ge hdc.2, ite_true, ite_false]
    split <;> split <;> rename_i h₁ h₂
    · exfalso
      exact (mem_erase.mp hd).1 (Subtype.ext (Prod.ext h₁ h₂))
    all_goals decide

end PEqualNP.Outside.L_meta_61561

theorem PEqualNP.Outside.L_meta_61561 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ n : ℕ, 7 ≤ n →
      let P := {p : Fin n × Fin n // p.1 < p.2}
      let ok := fun (A : Finset P) (w : Fin n → Fin 3) => ∀ e ∈ A, w e.val.1 ≠ w e.val.2
      let same := fun (A B : Finset P) => ∀ w, ok A w ↔ ok B w
      let budget := n*n/4
      (∀ A : Finset P, ∃ B ⊆ A, B.card ≤ budget ∧ same A B) ∧
      ∃ A : Finset P, A.card = budget ∧
        ∀ e ∈ A, ∃ w : Fin n → Fin 3, ok (A.erase e) w ∧ w e.val.1 = w e.val.2 := by
  classical
  intro n hn
  constructor
  · intro A
    obtain ⟨B, hB, hI, hsame⟩ := L_meta_61561.minimal_profile A
    refine ⟨B, hB, ?_, hsame⟩
    rw [← L_meta_61561.edgeGraph_card B]
    exact L_meta_61561.general_bound L_meta_61561.small_bound n hn _ (Fintype.card_fin n)
      (L_meta_61561.edgeGraph_essential hI)
  · obtain ⟨A, hA, hI⟩ := L_meta_61561.balanced_witness n
    refine ⟨A, hA, ?_⟩
    intro e he
    obtain ⟨w, hw, hwe⟩ := hI e he
    refine ⟨w, ?_, hwe⟩
    intro f hf
    apply hw f
    simp only [Finset.mem_erase] at hf ⊢
    exact hf
