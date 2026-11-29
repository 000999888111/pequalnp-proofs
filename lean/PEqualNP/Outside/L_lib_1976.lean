import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1976_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

section OrTree

private def oneHot (m : ℕ) (l : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = l))

private lemma oneHot_len (m : ℕ) (l : Fin m) : (oneHot m l).length = m := by
  simp [oneHot]

private lemma oneHot_getD (m : ℕ) (l : Fin m) (w : ℕ) (hw : w < m) :
    (oneHot m l).getD w false = decide (w = l.val) := by
  simp only [oneHot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hw, Option.getD_some]
  by_cases h : w = l.val
  · subst h; simp
  · have hne : (⟨w, hw⟩ : Fin m) ≠ l := fun he => h (congrArg Fin.val he)
    simp [h, hne]

private lemma wires_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g], 0⟩ : Circuit).wires x =
      (⟨gs, 0⟩ : Circuit).wires x ++ [g.op.eval (g.inputs.map fun i => ((⟨gs, 0⟩ : Circuit).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

private lemma wires_len (x : List Bool) (gs : List Gate) :
    ((⟨gs, 0⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_snoc, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    omega

private lemma wires_append_prefix (x : List Bool) (gs gs' : List Gate) (w : ℕ) (hw : w < x.length + gs.length) :
    ((⟨gs ++ gs', 0⟩ : Circuit).wires x).getD w false =
      ((⟨gs, 0⟩ : Circuit).wires x).getD w false := by
  induction gs' using List.reverseRecOn with
  | nil => simp
  | append_singleton gs' g ih =>
    rw [← List.append_assoc, wires_snoc]
    have hlt : w < ((⟨gs ++ gs', 0⟩ : Circuit).wires x).length := by
      rw [wires_len]; simp; omega
    rw [List.getD_append _ _ _ _ hlt]
    exact ih

private lemma wires_input (x : List Bool) (gs : List Gate) (w : ℕ) (hw : w < x.length) :
    ((⟨gs, 0⟩ : Circuit).wires x).getD w false = x.getD w false := by
  have := wires_append_prefix x [] gs w (by simpa using hw)
  simpa [Circuit.wires] using this

private def OrOk (m h : ℕ) (gs : List Gate) (lvl : ℕ → ℕ) : Prop :=
  (∀ w < m, lvl w = 0) ∧
  (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  (∀ j (hj : j < gs.length), lvl (m + j) ≤ h ∧
    ∀ w ∈ gs[j].inputs, w < m + j ∧ lvl w < lvl (m + j))

private lemma orOk_nil (m h : ℕ) : OrOk m h [] (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, by simp, fun j hj => by simp at hj⟩

private lemma orOk_snoc {m h : ℕ} {gs : List Gate} {lvl : ℕ → ℕ}
    (hok : OrOk m h gs lvl) (u v d : ℕ)
    (hu : u < m + gs.length) (hv : v < m + gs.length)
    (hd : d ≤ h) (hlu : lvl u < d) (hlv : lvl v < d) :
    let lvl' : ℕ → ℕ := fun w => if w = m + gs.length then d else lvl w
    OrOk m h (gs ++ [⟨GateOp.or, [u, v]⟩]) lvl' ∧
    (∀ w < m + gs.length, lvl' w = lvl w) ∧
    lvl' (m + gs.length) = d ∧
    ∀ x : List Bool, x.length = m →
      ((⟨gs ++ [⟨GateOp.or, [u, v]⟩], 0⟩ : Circuit).wires x).getD (m + gs.length) false =
        (((⟨gs, 0⟩ : Circuit).wires x).getD u false || ((⟨gs, 0⟩ : Circuit).wires x).getD v false) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only
    rw [if_neg (by omega)]
    exact hok.1 w hw
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hok.2.1 g hg
    · rw [List.mem_singleton.1 hg]; exact ⟨rfl, rfl⟩
  · intro j hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt]
      dsimp only
      rw [if_neg (by omega)]
      refine ⟨(hok.2.2 j hlt).1, fun w hw => ?_⟩
      have ⟨hw1, hw2⟩ := (hok.2.2 j hlt).2 w hw
      rw [if_neg (by omega)]
      exact ⟨hw1, hw2⟩
    · have hjeq : j = gs.length := by simp at hj; omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      refine ⟨hd, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [if_neg (by omega)]; exact ⟨hu, hlu⟩
      · rw [if_neg (by omega)]; exact ⟨hv, hlv⟩
  · intro w hw; exact if_neg (by omega)
  · exact if_pos rfl
  · intro x hx
    rw [wires_snoc]
    have hlen : ((⟨gs, 0⟩ : Circuit).wires x).length = m + gs.length := by rw [wires_len, hx]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen, GateOp.eval]

private lemma build_or_tree (m H : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ H) (gs : List Gate) (lvl : ℕ → ℕ),
      OrOk m H gs lvl →
      ∀ (L : List ℕ), 1 ≤ L.length → L.length ≤ 2 ^ d →
        (∀ u ∈ L, u < m) →
        ∃ (ext : List Gate) (lvl' : ℕ → ℕ) (w : ℕ),
          OrOk m H (gs ++ ext) lvl' ∧
          (∀ u < m + gs.length, lvl' u = lvl u) ∧
          w < m + (gs ++ ext).length ∧
          lvl' w ≤ d ∧
          ∀ x : List Bool, x.length = m →
            ((⟨gs ++ ext, 0⟩ : Circuit).wires x).getD w false =
              L.any (fun u => x.getD u false) := by
  intro d
  induction d with
  | zero =>
    intro hd gs lvl hok L hlen1 hlen2 hL
    have hlen : L.length = 1 := by simp at hlen2; omega
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hu : u < m := hL u (by simp)
    refine ⟨[], lvl, u, by simpa using hok, fun _ _ => rfl, by simp; omega, ?_, ?_⟩
    · rw [hok.1 u hu]
    · intro x hx
      simp only [List.append_nil, List.any_cons, List.any_nil, Bool.or_false]
      exact wires_input x gs u (by omega)
  | succ d ih =>
    intro hd gs lvl hok L hlen1 hlen2 hL
    by_cases hsmall : L.length ≤ 2 ^ d
    · obtain ⟨ext, lvl', w, hok', hlvl', hw, hlw, hev⟩ := ih (by omega) gs lvl hok L hlen1 hsmall hL
      exact ⟨ext, lvl', w, hok', hlvl', hw, by omega, hev⟩
    · set mid := L.length / 2
      set L1 := L.take mid
      set L2 := L.drop mid
      have hL1_len1 : 1 ≤ L1.length := by simp [L1, mid]; omega
      have hL1_len2 : L1.length ≤ 2 ^ d := by simp [L1, mid, Nat.pow_succ] at hlen2 ⊢; omega
      have hL2_len1 : 1 ≤ L2.length := by simp [L2, mid]; omega
      have hL2_len2 : L2.length ≤ 2 ^ d := by simp [L2, mid, Nat.pow_succ] at hlen2 ⊢; omega
      have hL1_mem : ∀ u ∈ L1, u < m := fun u hu => hL u (List.mem_of_mem_take hu)
      have hL2_mem : ∀ u ∈ L2, u < m := fun u hu => hL u (List.mem_of_mem_drop hu)
      obtain ⟨ext1, lvl1, w1, hok1, hlvl1, hw1, hlw1, hev1⟩ :=
        ih (by omega) gs lvl hok L1 hL1_len1 hL1_len2 hL1_mem
      obtain ⟨ext2, lvl2, w2, hok2, hlvl2, hw2, hlw2, hev2⟩ :=
        ih (by omega) (gs ++ ext1) lvl1 hok1 L2 hL2_len1 hL2_len2 hL2_mem
      have hlw1' : lvl2 w1 ≤ d := by rw [hlvl2 w1 hw1]; exact hlw1
      have hw1' : w1 < m + (gs ++ ext1 ++ ext2).length := by simp at hw1 ⊢; omega
      obtain ⟨hok3, hlvl3, hlw3, hev3⟩ :=
        orOk_snoc hok2 w1 w2 (d + 1) hw1' hw2 hd (by omega) (by omega)
      refine ⟨ext1 ++ ext2 ++ [⟨GateOp.or, [w1, w2]⟩],
        fun w => if w = m + (gs ++ ext1 ++ ext2).length then d + 1 else lvl2 w,
        m + (gs ++ ext1 ++ ext2).length, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hok3
      · intro u hu
        rw [hlvl3 u (by simp; omega), hlvl2 u (by simp; omega), hlvl1 u hu]
      · simp
      · rw [hlw3]
      · intro x hx
        have h3 := hev3 x hx
        have h1 := hev1 x hx
        have h2 := hev2 x hx
        have hp1 : ((⟨gs ++ ext1 ++ ext2, 0⟩ : Circuit).wires x).getD w1 false =
            ((⟨gs ++ ext1, 0⟩ : Circuit).wires x).getD w1 false :=
          wires_append_prefix x (gs ++ ext1) ext2 w1 (by rw [hx]; exact hw1)
        have heq_cat : L1 ++ L2 = L := List.take_append_drop mid L
        have h_any : ((L1.any fun u => x.getD u false) || (L2.any fun u => x.getD u false)) =
            L.any (fun u => x.getD u false) := by
          rw [← List.any_append, heq_cat]
        rw [hp1, h1, h2, h_any] at h3
        simpa only [List.append_assoc] using h3

private lemma build_all_or_trees (m H : ℕ) (S : List (List ℕ))
    (hS : ∀ L ∈ S, 1 ≤ L.length ∧ L.length ≤ 2 ^ H ∧ ∀ u ∈ L, u < m) :
    ∃ (gs : List Gate) (lvl : ℕ → ℕ),
      OrOk m H gs lvl ∧
      ∀ L ∈ S, ∃ w < m + gs.length,
        ∀ x : List Bool, x.length = m →
          ((⟨gs, 0⟩ : Circuit).wires x).getD w false = L.any (fun u => x.getD u false) := by
  induction S with
  | nil =>
    exact ⟨[], fun _ => 0, orOk_nil m H, by simp⟩
  | cons L rest ih =>
    obtain ⟨gs, lvl, hok, hrest⟩ := ih (fun L' hL' => hS L' (List.mem_cons_of_mem _ hL'))
    obtain ⟨h1, h2, h3⟩ := hS L (List.mem_cons_self)
    obtain ⟨ext, lvl', w, hok', _, hw, _, hev⟩ := build_or_tree m H H le_rfl gs lvl hok L h1 h2 h3
    refine ⟨gs ++ ext, lvl', hok', ?_⟩
    intro L' hL'
    rcases List.mem_cons.1 hL' with rfl | hmem
    · exact ⟨w, hw, hev⟩
    · obtain ⟨w', hw', hev'⟩ := hrest L' hmem
      refine ⟨w', by simp; omega, fun x hx => ?_⟩
      rw [wires_append_prefix x gs ext w' (by rw [hx]; exact hw')]
      exact hev' x hx

private lemma exists_shallow_circuit {n d h : ℕ} (hdh : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n))
    (hM : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) :
    ∃ C : Circuit,
      (ReadsBack (2 * n) C ∧
       (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
       ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
         (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
           decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) := by
  let enc : Bool → Fin n → List ℕ := fun b i =>
    (M b i).toList.map (fun j => 2 * j.val + (if j = i then 1 else 0))
  let keys : List (Bool × Fin n) := (Finset.univ : Finset (Bool × Fin n)).toList
  let S : List (List ℕ) := keys.map (fun p => enc p.1 p.2)
  have hS : ∀ L ∈ S, 1 ≤ L.length ∧ L.length ≤ 2 ^ h ∧ ∀ u ∈ L, u < 2 * n := by
    intro L hL
    simp only [S, List.mem_map] at hL
    obtain ⟨⟨b, i⟩, _, rfl⟩ := hL
    have ⟨hmem, hcard⟩ := hM b i
    refine ⟨?_, ?_, ?_⟩
    · simp only [enc, List.length_map, Finset.length_toList]
      exact Finset.card_pos.2 ⟨i, hmem⟩
    · simp only [enc, List.length_map, Finset.length_toList]
      omega
    · intro u hu
      simp only [enc, List.mem_map, Finset.mem_toList] at hu
      obtain ⟨j, _, rfl⟩ := hu
      have := j.isLt
      split_ifs <;> omega
  obtain ⟨gs, lvl, hok, hcov⟩ := build_all_or_trees (2 * n) h S hS
  refine ⟨⟨gs, 0⟩, ⟨?_, hok.2.1, ?_⟩, ⟨lvl, hok.1, ?_⟩⟩
  · intro j hj w hw
    have hg : gateAt ⟨gs, 0⟩ j = gs[j] := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hg] at hw
    exact ((hok.2.2 j hj).2 w hw).1
  · intro b i
    have hmemS : enc b i ∈ S :=
      List.mem_map.2 ⟨(b, i), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    obtain ⟨w, hw, hev⟩ := hcov (enc b i) hmemS
    refine ⟨w, hw, fun l => ?_⟩
    have h1 := hev (oneHot (2 * n) l) (oneHot_len (2 * n) l)
    change ((⟨gs, 0⟩ : Circuit).wires (oneHot (2 * n) l)).getD w false = _
    rw [h1]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, enc, List.mem_map, Finset.mem_toList, decide_eq_true_eq]
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, hu⟩
      have hlt : 2 * j.val + (if j = i then 1 else 0) < 2 * n := by
        have := j.isLt; split_ifs <;> omega
      rw [oneHot_getD (2 * n) l _ hlt, decide_eq_true_eq] at hu
      exact ⟨j, hj, hu.symm⟩
    · rintro ⟨j, hj, heq⟩
      have hlt : 2 * j.val + (if j = i then 1 else 0) < 2 * n := by
        have := j.isLt; split_ifs <;> omega
      refine ⟨2 * j.val + (if j = i then 1 else 0), ⟨j, hj, rfl⟩, ?_⟩
      rw [oneHot_getD (2 * n) l _ hlt, decide_eq_true_eq]
      exact heq.symm
  · intro j hj
    have hg : gateAt ⟨gs, 0⟩ j = gs[j] := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hg]
    exact ⟨(hok.2.2 j hj).1, fun w hw => ((hok.2.2 j hj).2 w hw).2⟩

end OrTree

section AlgebraHelpers

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℕ → α) :
    (Finset.range (2 * d + 1)).sum f =
      f (2 * d) + (Finset.range d).sum (fun k => f (2 * k) + f (2 * k + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Nat.mul_succ]
    ac_rfl

private lemma sum_pairs_succ (m : ℕ) (g : ℕ → ℕ → ℤ) :
    (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p => p.1 < p.2)).sum
        (fun p => g p.1 p.2) =
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 < p.2)).sum
        (fun p => g p.1 p.2) +
      (Finset.range m).sum (fun i => g i m) := by
  let S := ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p => p.1 < p.2)
  let S1 := ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 < p.2)
  let S2 := (Finset.range m).image (fun i => (i, m))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
    simp only [S2, Finset.mem_image, Finset.mem_range] at hp2
    rcases hp2 with ⟨i, _, rfl⟩
    omega
  have hunion : S = S1 ∪ S2 := by
    ext ⟨a, b⟩
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      by_cases hbm : b = m
      · right; exact ⟨a, by omega, rfl, hbm.symm⟩
      · left; exact ⟨⟨by omega, by omega⟩, hab⟩
    · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, hab⟩
      · exact ⟨⟨by omega, by omega⟩, hi⟩
  rw [show (((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p => p.1 < p.2)) = S from rfl,
    hunion, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]

private lemma sum_pairs_two_mul_add_one (d : ℕ) (g : ℕ → ℕ → ℤ) :
    (((Finset.range (2 * d + 1)) ×ˢ (Finset.range (2 * d + 1))).filter (fun p => p.1 < p.2)).sum
        (fun p => g p.1 p.2) =
      (Finset.range d).sum (fun u => g (2 * u) (2 * u + 1)) +
      (Finset.range d).sum (fun u => g (2 * u) (2 * d) + g (2 * u + 1) (2 * d)) +
      (((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 < p.2)).sum
        (fun p => g (2 * p.1) (2 * p.2) + g (2 * p.1) (2 * p.2 + 1) +
                  g (2 * p.1 + 1) (2 * p.2) + g (2 * p.1 + 1) (2 * p.2 + 1)) := by
  let P_all := ((Finset.range (2 * d + 1)) ×ˢ (Finset.range (2 * d + 1))).filter (fun p => p.1 < p.2)
  let P_mate := (Finset.range d).image (fun u => (2 * u, 2 * u + 1))
  let P_s0 := (Finset.range d).image (fun u => (2 * u, 2 * d))
  let P_s1 := (Finset.range d).image (fun u => (2 * u + 1, 2 * d))
  let pairsD := ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 < p.2)
  let P_00 := pairsD.image (fun p => (2 * p.1, 2 * p.2))
  let P_01 := pairsD.image (fun p => (2 * p.1, 2 * p.2 + 1))
  let P_10 := pairsD.image (fun p => (2 * p.1 + 1, 2 * p.2))
  let P_11 := pairsD.image (fun p => (2 * p.1 + 1, 2 * p.2 + 1))
  have hpart : ∀ x y, (x, y) ∈ P_all ↔
      (x, y) ∈ P_mate ∨ (x, y) ∈ P_s0 ∨ (x, y) ∈ P_s1 ∨
      (x, y) ∈ P_00 ∨ (x, y) ∈ P_01 ∨ (x, y) ∈ P_10 ∨ (x, y) ∈ P_11 := by
    intro x y
    simp only [P_all, P_mate, P_s0, P_s1, P_00, P_01, P_10, P_11, pairsD,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      by_cases hyd : y = 2 * d
      · rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
        · right; left; exact ⟨u, by omega, rfl, hyd.symm⟩
        · right; right; left; exact ⟨u, by omega, rfl, hyd.symm⟩
      · rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' y with ⟨v, rfl | rfl⟩
        · right; right; right; left; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩
        · by_cases huv : u = v
          · left; exact ⟨u, by omega, rfl, by omega⟩
          · right; right; right; right; left; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩
        · right; right; right; right; right; left; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩
        · right; right; right; right; right; right; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩
    · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩ |
        ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl, rfl⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl, rfl⟩ |
        ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl, rfl⟩ | ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl, rfl⟩) <;>
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hsum_eq : P_all.sum (fun p => g p.1 p.2) =
      P_mate.sum (fun p => g p.1 p.2) + P_s0.sum (fun p => g p.1 p.2) +
      P_s1.sum (fun p => g p.1 p.2) + P_00.sum (fun p => g p.1 p.2) +
      P_01.sum (fun p => g p.1 p.2) + P_10.sum (fun p => g p.1 p.2) +
      P_11.sum (fun p => g p.1 p.2) := by
    have hunion : P_all = P_mate ∪ (P_s0 ∪ (P_s1 ∪ (P_00 ∪ (P_01 ∪ (P_10 ∪ P_11))))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, hpart]
    have hd : ∀ (A B : Finset (ℕ × ℕ)), (∀ x y, (x, y) ∈ A → (x, y) ∉ B) → Disjoint A B := by
      intro A B h
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ hx hy
      exact h x y hx hy
    have hdisj_all :
        Disjoint P_mate (P_s0 ∪ (P_s1 ∪ (P_00 ∪ (P_01 ∪ (P_10 ∪ P_11))))) ∧
        Disjoint P_s0 (P_s1 ∪ (P_00 ∪ (P_01 ∪ (P_10 ∪ P_11)))) ∧
        Disjoint P_s1 (P_00 ∪ (P_01 ∪ (P_10 ∪ P_11))) ∧
        Disjoint P_00 (P_01 ∪ (P_10 ∪ P_11)) ∧
        Disjoint P_01 (P_10 ∪ P_11) ∧
        Disjoint P_10 P_11 := by
      refine ⟨hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_⟩ <;>
      · intro x y hx hy
        simp only [P_mate, P_s0, P_s1, P_00, P_01, P_10, P_11, pairsD,
          Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Prod.mk.injEq] at hx hy
        omega
    rw [hunion, Finset.sum_union hdisj_all.1, Finset.sum_union hdisj_all.2.1,
      Finset.sum_union hdisj_all.2.2.1, Finset.sum_union hdisj_all.2.2.2.1,
      Finset.sum_union hdisj_all.2.2.2.2.1, Finset.sum_union hdisj_all.2.2.2.2.2]
    ring
  rw [show (((Finset.range (2 * d + 1)) ×ˢ (Finset.range (2 * d + 1))).filter (fun p => p.1 < p.2)) = P_all from rfl,
    hsum_eq]
  rw [Finset.sum_image (fun a _ b _ h => by simp at h; omega),
      Finset.sum_image (fun a _ b _ h => by simp at h; omega),
      Finset.sum_image (fun a _ b _ h => by simp at h; omega),
      Finset.sum_image (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; ext <;> omega),
      Finset.sum_image (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; ext <;> omega),
      Finset.sum_image (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; ext <;> omega),
      Finset.sum_image (fun a _ b _ h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; ext <;> omega)]
  simp only [Finset.sum_add_distrib]
  ring

private lemma card_fin_pairs_eq_choose (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card = n.choose 2 := by
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card =
      ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨p.1.isLt, p.2.isLt⟩, hp⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      exact ⟨(⟨a, h.1.1⟩, ⟨b, h.1.2⟩), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact h.2, rfl⟩
  have hcard : ∀ m : ℕ, ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)).card = m.choose 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsum : (((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2)).card : ℤ) =
          (((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)).card : ℤ) + (m : ℤ) := by
        have := sum_pairs_succ m (fun _ _ => (1 : ℤ))
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hnat : ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2)).card =
          ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)).card + m := by omega
      rw [hnat, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  exact h1.trans (hcard n)

end AlgebraHelpers

section TournamentCount

private lemma fits_iff_cover {n : ℕ} (B : Bool → Fin n → Finset (Fin n))
    (hdiag : ∀ b i, i ∈ B b i) :
    (∀ i z, i ≠ z → ∃ j ∈ B false i, j ∈ B true z ∧ (j = i ↔ j ≠ z)) ↔
      ∀ i z, i ≠ z → z ∈ B false i ∨ i ∈ B true z := by
  constructor
  · intro h i z hne
    obtain ⟨j, hj1, hj2, hiff⟩ := h i z hne
    by_cases hji : j = i
    · right; exact hji ▸ hj2
    · have hjz : j = z := by
        by_contra hne'
        exact hji (hiff.mpr hne')
      left; exact hjz ▸ hj1
  · intro h i z hne
    rcases h i z hne with hz | hi
    · exact ⟨z, hz, hdiag true z, ⟨fun h => (hne h.symm).elim, fun h => (h rfl).elim⟩⟩
    · exact ⟨i, hdiag false i, hi, ⟨fun _ => hne, fun _ => rfl⟩⟩

private lemma card_four_cycles_eq_near {n d : ℕ}
    (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hirr : ∀ i, ¬ E i i)
    (hasym : ∀ i j, E i j → ¬ E j i)
    (htot : ∀ i j, i ≠ j → E i j ∨ E j i)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => E i j)).card = d) :
    let M : Bool → Fin n → Finset (Fin n) :=
      fun _ i => Finset.univ.filter (fun j => j = i ∨ E i j)
    let ok : (Bool → Fin n → Finset (Fin n)) → Prop := fun B =>
      (∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
      (∀ i z, i ≠ z → z ∈ B false i ∨ i ∈ B true z)
    let lost : (Bool → Fin n → Finset (Fin n)) → ℕ := fun B =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let F : Finset (Bool → Fin n → Finset (Fin n)) :=
      Finset.univ.filter (fun B => ok B ∧ lost B = 4)
    let C4 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      Finset.univ.filter (fun q =>
        q.1.1 < q.1.2 ∧ E q.1.1 q.2.1 ∧ E q.2.1 q.1.2 ∧ E q.1.2 q.2.2 ∧ E q.2.2 q.1.1)
    F.card = C4.card := by
  intro M ok lost F C4
  have hM_card : ∀ b i, (M b i).card = d + 1 := by
    intro b i
    have hsplit : M b i = insert i (Finset.univ.filter (fun j => E i j)) := by
      ext j
      simp [M]
    rw [hsplit, Finset.card_insert_of_notMem, hdeg i]
    simp [hirr i]
  have hM_mem : ∀ b i j, j ∈ M b i ↔ j = i ∨ E i j := by
    intro b i j; simp [M]
  let mkB : ((Fin n × Fin n) × (Fin n × Fin n)) → (Bool → Fin n → Finset (Fin n)) :=
    fun q b i =>
      let u := q.1.1; let v := q.1.2; let x := q.2.1; let y := q.2.2
      if b = false then
        if i = u then insert y (M false u \ {x})
        else if i = v then insert x (M false v \ {y})
        else M false i
      else
        if i = x then insert u (M true x \ {v})
        else if i = y then insert v (M true y \ {u})
        else M true i
  have hC4_ne : ∀ q ∈ C4,
      let u := q.1.1; let v := q.1.2; let x := q.2.1; let y := q.2.2
      u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
    intro ⟨⟨u, v⟩, ⟨x, y⟩⟩ hq
    simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨huv, hux, hxv, hvy, hyu⟩
    dsimp only
    refine ⟨ne_of_lt huv, ?_, fun h => by rw [h] at hux; exact hirr x hux,
      fun h => by rw [h] at hyu; exact hirr y hyu,
      fun h => by rw [h] at hxv; exact hirr x hxv,
      fun h => by rw [h] at hvy; exact hirr y hvy⟩
    intro hxy
    rw [← hxy] at hyu
    exact hasym u x hux hyu
  symm
  refine Finset.card_bij (fun q _ => mkB q) ?_ ?_ ?_
  ·
    intro q hq
    rcases q with ⟨⟨u, v⟩, ⟨x, y⟩⟩
    have hne := hC4_ne ((u, v), (x, y)) hq
    simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨huv, hux, hxv, hvy, hyu⟩
    rcases hne with ⟨huv_ne, hxy_ne, hux_ne, huy_ne, hvx_ne, hvy_ne⟩
    have hswap_card : ∀ (b : Bool) (a c e : Fin n), a ≠ c → E a c → a ≠ e → ¬ E a e →
        a ∈ insert e (M b a \ {c}) ∧ (insert e (M b a \ {c})).card = d + 1 ∧
        M b a \ insert e (M b a \ {c}) = {c} := by
      intro b a c e hac hEac hae hnotEae
      have hcM : c ∈ M b a := (hM_mem b a c).mpr (Or.inr hEac)
      have heNotM : e ∉ M b a := by
        rw [hM_mem b a e]; push Not; exact ⟨hae.symm, hnotEae⟩
      have hce : e ≠ c := fun h => heNotM (h ▸ hcM)
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hM_mem b a a).mpr (Or.inl rfl),
          Finset.notMem_singleton.mpr hac⟩)
      · rw [Finset.card_insert_of_notMem (fun h => heNotM (Finset.mem_sdiff.mp h).1)]
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcM), Finset.card_singleton, hM_card b a]
        omega
      · ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, not_and, not_not]
        constructor
        · rintro ⟨hzM, hze, hzimp⟩
          exact hzimp hzM
        · rintro rfl
          exact ⟨hcM, hce.symm, fun _ => rfl⟩
    have hs1 := hswap_card false u x y hux_ne hux huy_ne (hasym y u hyu)
    have hs2 := hswap_card false v y x hvy_ne hvy hvx_ne (hasym x v hxv)
    have hs3 := hswap_card true x v u hvx_ne.symm hxv hux_ne.symm (hasym u x hux)
    have hs4 := hswap_card true y u v huy_ne.symm hyu hvy_ne.symm (hasym v y hvy)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b i
      cases b
      · simp only [mkB, ↓reduceIte]
        by_cases h1 : i = u
        · rw [h1, if_pos rfl]; exact ⟨hs1.1, by omega⟩
        · by_cases h2 : i = v
          · rw [if_neg h1, h2, if_pos rfl]; exact ⟨hs2.1, by omega⟩
          · rw [if_neg h1, if_neg h2]; exact ⟨(hM_mem false i i).mpr (Or.inl rfl), by rw [hM_card false i]⟩
      · simp only [mkB, Bool.true_eq_false, ↓reduceIte]
        by_cases h1 : i = x
        · rw [h1, if_pos rfl]; exact ⟨hs3.1, by omega⟩
        · by_cases h2 : i = y
          · rw [if_neg h1, h2, if_pos rfl]; exact ⟨hs4.1, by omega⟩
          · rw [if_neg h1, if_neg h2]; exact ⟨(hM_mem true i i).mpr (Or.inl rfl), by rw [hM_card true i]⟩
    · intro i z hiz
      rcases htot i z hiz with hEiz | hEzi
      · by_cases hcase1 : i = u ∧ z = x
        · rcases hcase1 with ⟨rfl, rfl⟩
          right; simp [mkB]
        · by_cases hcase2 : i = v ∧ z = y
          · rcases hcase2 with ⟨rfl, rfl⟩
            right; simp [mkB, hxy_ne.symm]
          · left
            simp only [mkB, ↓reduceIte]
            by_cases hi1 : i = u
            · rw [if_pos hi1]
              have hzx : z ≠ x := fun h => hcase1 ⟨hi1, h⟩
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hM_mem false u z).mpr (Or.inr (hi1 ▸ hEiz)),
                Finset.notMem_singleton.mpr hzx⟩)
            · by_cases hi2 : i = v
              · rw [if_neg hi1, if_pos hi2]
                have hzy : z ≠ y := fun h => hcase2 ⟨hi2, h⟩
                exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hM_mem false v z).mpr (Or.inr (hi2 ▸ hEiz)),
                  Finset.notMem_singleton.mpr hzy⟩)
              · rw [if_neg hi1, if_neg hi2]
                exact (hM_mem false i z).mpr (Or.inr hEiz)
      · by_cases hcase3 : z = x ∧ i = v
        · rcases hcase3 with ⟨rfl, rfl⟩
          left; simp [mkB, huv_ne.symm]
        · by_cases hcase4 : z = y ∧ i = u
          · rcases hcase4 with ⟨rfl, rfl⟩
            left; simp [mkB]
          · right
            simp only [mkB, Bool.true_eq_false, ↓reduceIte]
            by_cases hz1 : z = x
            · rw [if_pos hz1]
              have hiv : i ≠ v := fun h => hcase3 ⟨hz1, h⟩
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hM_mem true x i).mpr (Or.inr (hz1 ▸ hEzi)),
                Finset.notMem_singleton.mpr hiv⟩)
            · by_cases hz2 : z = y
              · rw [if_neg hz1, if_pos hz2]
                have hiu : i ≠ u := fun h => hcase4 ⟨hz2, h⟩
                exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hM_mem true y i).mpr (Or.inr (hz2 ▸ hEzi)),
                  Finset.notMem_singleton.mpr hiu⟩)
              · rw [if_neg hz1, if_neg hz2]
                exact (hM_mem true z i).mpr (Or.inr hEzi)
    · have hsum_f : Finset.univ.sum (fun i : Fin n => (M false i \ mkB ((u, v), (x, y)) false i).card) = 2 := by
        have hterm : ∀ i : Fin n, (M false i \ mkB ((u, v), (x, y)) false i).card =
            (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
          intro i
          simp only [mkB, ↓reduceIte]
          by_cases h1 : i = u
          · subst h1; simp [hs1.2.2, huv_ne]
          · by_cases h2 : i = v
            · subst h2; simp [h1, hs2.2.2]
            · simp [h1, h2]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_t : Finset.univ.sum (fun i : Fin n => (M true i \ mkB ((u, v), (x, y)) true i).card) = 2 := by
        have hterm : ∀ i : Fin n, (M true i \ mkB ((u, v), (x, y)) true i).card =
            (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
          intro i
          simp only [mkB, Bool.true_eq_false, ↓reduceIte]
          by_cases h1 : i = x
          · subst h1; simp [hs3.2.2, hxy_ne]
          · by_cases h2 : i = y
            · subst h2; simp [h1, hs4.2.2]
            · simp [h1, h2]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [lost]
      rw [Finset.sum_add_distrib, hsum_f, hsum_t]
  ·
    intro q1 hq1 q2 hq2 heq
    rcases q1 with ⟨⟨u1, v1⟩, ⟨x1, y1⟩⟩
    rcases q2 with ⟨⟨u2, v2⟩, ⟨x2, y2⟩⟩
    have hdiff_set : ∀ q ∈ C4,
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 ∈ M false p.1 \ mkB q false p.1) =
          {(q.1.1, q.2.1), (q.1.2, q.2.2)} := by
      intro ⟨⟨u, v⟩, ⟨x, y⟩⟩ hq
      have hne := hC4_ne ((u, v), (x, y)) hq
      simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨huv, hux, hxv, hvy, hyu⟩
      rcases hne with ⟨huv_ne, _, hux_ne, huy_ne, hvx_ne, hvy_ne⟩
      have hxM : x ∈ M false u := (hM_mem false u x).mpr (Or.inr hux)
      have hyNotMu : y ∉ M false u := by rw [hM_mem false u y]; push Not; exact ⟨huy_ne.symm, hasym y u hyu⟩
      have hyM : y ∈ M false v := (hM_mem false v y).mpr (Or.inr hvy)
      have hxNotMv : x ∉ M false v := by rw [hM_mem false v x]; push Not; exact ⟨hvx_ne.symm, hasym x v hxv⟩
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, mkB, ↓reduceIte]
      by_cases ha1 : a = u
      · subst ha1
        simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          not_or, not_and, not_not, huv_ne, false_and, or_false, true_and]
        constructor
        · rintro ⟨hbM, _, hbimp⟩; exact hbimp hbM
        · rintro rfl; exact ⟨hxM, fun h => hyNotMu (h ▸ hxM), fun _ => rfl⟩
      · by_cases ha2 : a = v
        · subst ha2
          simp only [ha1, ↓reduceIte, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            not_or, not_and, not_not, false_and, false_or, true_and]
          constructor
          · rintro ⟨hbM, _, hbimp⟩; exact hbimp hbM
          · rintro rfl; exact ⟨hyM, fun h => hxNotMv (h ▸ hyM), fun _ => rfl⟩
        · simp [ha1, ha2]
    have hs1 := hdiff_set ((u1, v1), (x1, y1)) hq1
    have hs2 := hdiff_set ((u2, v2), (x2, y2)) hq2
    rw [heq] at hs1
    have hset : ({(u1, x1), (v1, y1)} : Finset (Fin n × Fin n)) = {(u2, x2), (v2, y2)} :=
      hs1.symm.trans hs2
    simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    have hmem1 : (u1, x1) ∈ ({(u2, x2), (v2, y2)} : Finset (Fin n × Fin n)) := by
      rw [← hset]; simp
    have hmem2 : (v1, y1) ∈ ({(u2, x2), (v2, y2)} : Finset (Fin n × Fin n)) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
    rcases hmem1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hmem2 with ⟨huv, _⟩ | ⟨rfl, rfl⟩
      · exact (ne_of_lt hq1.1 huv.symm).elim
      · rfl
    · rcases hmem2 with ⟨rfl, rfl⟩ | ⟨huv, _⟩
      · exact (lt_asymm hq1.1 hq2.1).elim
      · exact (ne_of_lt hq1.1 huv.symm).elim
  ·
    intro B hB
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rcases hB with ⟨⟨hB_card, hB_cov⟩, hB_lost⟩
    let Af : Fin n → Finset (Fin n) := fun i => M false i \ B false i
    let At : Fin n → Finset (Fin n) := fun i => M true i \ B true i
    let Gf : Fin n → Finset (Fin n) := fun i => B false i \ M false i
    let Gt : Fin n → Finset (Fin n) := fun i => B true i \ M true i
    have hAf_E : ∀ i j, j ∈ Af i → E i j := by
      intro i j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjM, hjNotB⟩
      rcases (hM_mem false i j).mp hjM with hji | hE
      · exact (hjNotB (hji ▸ (hB_card false i).1)).elim
      · exact hE
    have hAt_E : ∀ i j, j ∈ At i → E i j := by
      intro i j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjM, hjNotB⟩
      rcases (hM_mem true i j).mp hjM with hji | hE
      · exact (hjNotB (hji ▸ (hB_card true i).1)).elim
      · exact hE
    have hAf_to_Gt : ∀ i j, j ∈ Af i → i ∈ Gt j := by
      intro i j hj
      have hEij : E i j := hAf_E i j hj
      have hne : i ≠ j := fun h => hirr i (h ▸ hEij)
      have hjNotBf : j ∉ B false i := (Finset.mem_sdiff.mp hj).2
      have hiBt : i ∈ B true j := (hB_cov i j hne).resolve_left hjNotBf
      have hiNotMt : i ∉ M true j := by
        rw [hM_mem true j i]; push Not; exact ⟨hne, hasym i j hEij⟩
      exact Finset.mem_sdiff.mpr ⟨hiBt, hiNotMt⟩
    have hAt_to_Gf : ∀ i j, j ∈ At i → i ∈ Gf j := by
      intro i j hj
      have hEij : E i j := hAt_E i j hj
      have hne : i ≠ j := fun h => hirr i (h ▸ hEij)
      have hjNotBt : j ∉ B true i := (Finset.mem_sdiff.mp hj).2
      have hiBf : i ∈ B false j := (hB_cov j i hne.symm).resolve_right hjNotBt
      have hiNotMf : i ∉ M false j := by
        rw [hM_mem false j i]; push Not; exact ⟨hne, hasym i j hEij⟩
      exact Finset.mem_sdiff.mpr ⟨hiBf, hiNotMf⟩
    have hG_le_A : ∀ b i, (B b i \ M b i).card ≤ (M b i \ B b i).card := by
      intro b i
      have h1 : (B b i \ M b i).card + (B b i ∩ M b i).card = (B b i).card :=
        Finset.card_sdiff_add_card_inter (B b i) (M b i)
      have h2 : (M b i \ B b i).card + (B b i ∩ M b i).card = (M b i).card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter (M b i) (B b i)
      have h3 : (B b i).card ≤ (M b i).card := by rw [hM_card b i]; exact (hB_card b i).2
      omega
    let E0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ Af p.1)
    let E1 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ At p.1)
    let F0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ Gf p.1)
    let F1 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ Gt p.1)
    have hcard_row : ∀ (R : Fin n → Finset (Fin n)),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 ∈ R p.1)).card =
        Finset.univ.sum (fun i : Fin n => (R i).card) := by
      intro R
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp at h; exact Prod.ext h.1 h.2
      · intro s hs; simp at hs
        exact ⟨(s.1, s.2), by simp [hs], rfl⟩
    have hE0_sub : E0.image Prod.swap ⊆ F1 := by
      intro ⟨j, i⟩ h
      rcases Finset.mem_image.mp h with ⟨⟨i', j'⟩, hp, hsw⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hAf_to_Gt i' j' hp
    have hE1_sub : E1.image Prod.swap ⊆ F0 := by
      intro ⟨j, i⟩ h
      rcases Finset.mem_image.mp h with ⟨⟨i', j'⟩, hp, hsw⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hAt_to_Gf i' j' hp
    have hE0_le_F1 : E0.card ≤ F1.card := by
      calc E0.card = (E0.image Prod.swap).card :=
            (Finset.card_image_of_injective E0 Prod.swap_injective).symm
        _ ≤ F1.card := Finset.card_le_card hE0_sub
    have hE1_le_F0 : E1.card ≤ F0.card := by
      calc E1.card = (E1.image Prod.swap).card :=
            (Finset.card_image_of_injective E1 Prod.swap_injective).symm
        _ ≤ F0.card := Finset.card_le_card hE1_sub
    have hF0_le_E0 : F0.card ≤ E0.card := by
      rw [hcard_row Gf, hcard_row Af]
      exact Finset.sum_le_sum fun i _ => hG_le_A false i
    have hF1_le_E1 : F1.card ≤ E1.card := by
      rw [hcard_row Gt, hcard_row At]
      exact Finset.sum_le_sum fun i _ => hG_le_A true i
    have hsum4 : E0.card + E1.card = 4 := by
      rw [hcard_row Af, hcard_row At, ← Finset.sum_add_distrib]
      exact hB_lost
    have hE0_card : E0.card = 2 := by omega
    have hE1_card : E1.card = 2 := by omega
    have hF0_eq : F0 = E1.image Prod.swap :=
      (Finset.eq_of_subset_of_card_le hE1_sub (by
        rw [Finset.card_image_of_injective E1 Prod.swap_injective]; omega)).symm
    have hF1_eq : F1 = E0.image Prod.swap :=
      (Finset.eq_of_subset_of_card_le hE0_sub (by
        rw [Finset.card_image_of_injective E0 Prod.swap_injective]; omega)).symm
    have hF0_eq_E0 : F0.card = E0.card := by omega
    have hF1_eq_E1 : F1.card = E1.card := by omega
    have hGf_eq_Af_card : ∀ i, (Gf i).card = (Af i).card := by
      intro i
      by_contra hne
      have hlt : (Gf i).card < (Af i).card := lt_of_le_of_ne (hG_le_A false i) hne
      have hsum_lt : Finset.univ.sum (fun j => (Gf j).card) < Finset.univ.sum (fun j => (Af j).card) :=
        Finset.sum_lt_sum (fun j _ => hG_le_A false j) ⟨i, Finset.mem_univ i, hlt⟩
      rw [← hcard_row Gf, ← hcard_row Af] at hsum_lt
      change F0.card < E0.card at hsum_lt
      omega
    have hGt_eq_At_card : ∀ i, (Gt i).card = (At i).card := by
      intro i
      by_contra hne
      have hlt : (Gt i).card < (At i).card := lt_of_le_of_ne (hG_le_A true i) hne
      have hsum_lt : Finset.univ.sum (fun j => (Gt j).card) < Finset.univ.sum (fun j => (At j).card) :=
        Finset.sum_lt_sum (fun j _ => hG_le_A true j) ⟨i, Finset.mem_univ i, hlt⟩
      rw [← hcard_row Gt, ← hcard_row At] at hsum_lt
      change F1.card < E1.card at hsum_lt
      omega
    have hGf_iff : ∀ i j, j ∈ Gf i ↔ (j, i) ∈ E1 := by
      intro i j
      have : (i, j) ∈ F0 ↔ (i, j) ∈ E1.image Prod.swap := by rw [hF0_eq]
      simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at this
      rw [this]
      exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab, fun h => ⟨j, i, h, rfl, rfl⟩⟩
    have hGt_iff : ∀ i j, j ∈ Gt i ↔ (j, i) ∈ E0 := by
      intro i j
      have : (i, j) ∈ F1 ↔ (i, j) ∈ E0.image Prod.swap := by rw [hF1_eq]
      simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at this
      rw [this]
      exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab, fun h => ⟨j, i, h, rfl, rfl⟩⟩
    obtain ⟨p1, p2, hp12, hE0_pair⟩ := Finset.card_eq_two.mp hE0_card
    obtain ⟨q1, q2, hq12, hE1_pair⟩ := Finset.card_eq_two.mp hE1_card
    have hdeg_out_in : ∀ (S : Finset (Fin n × Fin n)) (R : Fin n → Finset (Fin n)),
        (∀ i j, j ∈ R i ↔ (i, j) ∈ S) → ∀ i, (R i).card = (S.filter (fun p => p.1 = i)).card := by
      intro S R hR i
      refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
      · intro j hj; simp [(hR i j).mp hj]
      · intro a _ b _ h; exact (Prod.mk.inj h).2
      · intro ⟨a, b⟩ h; simp at h; rcases h with ⟨hab, rfl⟩
        exact ⟨b, (hR a b).mpr hab, rfl⟩
    have hdeg_in : ∀ (S : Finset (Fin n × Fin n)) (R : Fin n → Finset (Fin n)),
        (∀ i j, j ∈ R i ↔ (j, i) ∈ S) → ∀ i, (R i).card = (S.filter (fun p => p.2 = i)).card := by
      intro S R hR i
      refine Finset.card_bij (fun j _ => (j, i)) ?_ ?_ ?_
      · intro j hj; simp [(hR i j).mp hj]
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · intro ⟨a, b⟩ h; simp at h; rcases h with ⟨hab, rfl⟩
        exact ⟨a, (hR b a).mpr hab, rfl⟩
    have hbal1 : ∀ i : Fin n,
        (E0.filter (fun p => p.1 = i)).card = (E1.filter (fun p => p.2 = i)).card := by
      intro i
      rw [← hdeg_out_in E0 Af (fun a b => by simp [E0]), ← hGf_eq_Af_card i,
          hdeg_in E1 Gf hGf_iff]
    have hbal2 : ∀ i : Fin n,
        (E1.filter (fun p => p.1 = i)).card = (E0.filter (fun p => p.2 = i)).card := by
      intro i
      rw [← hdeg_out_in E1 At (fun a b => by simp [E1]), ← hGt_eq_At_card i,
          hdeg_in E0 Gt hGt_iff]
    have hp_E : ∀ p ∈ E0, E p.1 p.2 := fun p hp => by
      simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hAf_E p.1 p.2 hp
    have hq_E : ∀ q ∈ E1, E q.1 q.2 := fun q hq => by
      simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hAt_E q.1 q.2 hq
    have hp1E : E p1.1 p1.2 := hp_E p1 (by rw [hE0_pair]; simp)
    have hp2E : E p2.1 p2.2 := hp_E p2 (by rw [hE0_pair]; simp)
    have hq1E : E q1.1 q1.2 := hq_E q1 (by rw [hE1_pair]; simp)
    have hq2E : E q2.1 q2.2 := hq_E q2 (by rw [hE1_pair]; simp)
    have hcount_pair : ∀ (a b : Fin n × Fin n) (hab : a ≠ b) (f : Fin n × Fin n → Fin n) (i : Fin n),
        (({a, b} : Finset (Fin n × Fin n)).filter (fun p => f p = i)).card =
          (if f a = i then 1 else 0) + (if f b = i then 1 else 0) := by
      intro a b hab f i
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : f a = i <;> by_cases h2 : f b = i
      · simp [h1, h2, hab]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hbal1' : ∀ i : Fin n,
        (if p1.1 = i then 1 else 0) + (if p2.1 = i then 1 else 0) =
        (if q1.2 = i then 1 else 0) + (if q2.2 = i then 1 else 0) := by
      intro i
      have := hbal1 i
      rw [hE0_pair, hE1_pair, hcount_pair p1 p2 hp12 Prod.fst i,
          hcount_pair q1 q2 hq12 Prod.snd i] at this
      exact this
    have hbal2' : ∀ i : Fin n,
        (if q1.1 = i then 1 else 0) + (if q2.1 = i then 1 else 0) =
        (if p1.2 = i then 1 else 0) + (if p2.2 = i then 1 else 0) := by
      intro i
      have := hbal2 i
      rw [hE0_pair, hE1_pair, hcount_pair q1 q2 hq12 Prod.fst i,
          hcount_pair p1 p2 hp12 Prod.snd i] at this
      exact this

    have hp_fst_ne : p1.1 ≠ p2.1 := by
      intro heq
      have h1 := hbal1' p1.1
      simp only [↓reduceIte, heq] at h1
      have hq1_2 : q1.2 = p1.1 := by by_contra h; split_ifs at h1 <;> omega
      have hq2_2 : q2.2 = p1.1 := by by_contra h; split_ifs at h1 <;> omega
      have h2 := hbal2' q1.1
      simp only [↓reduceIte] at h2
      have hq1_in : q1.1 = p1.2 ∨ q1.1 = p2.2 := by
        by_contra h; push Not at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at h2
        split_ifs at h2 <;> omega
      rcases hq1_in with h | h
      · exact hasym p1.1 p1.2 hp1E (h ▸ hq1_2 ▸ hq1E)
      · exact hasym p2.1 p2.2 hp2E (h ▸ heq ▸ hq1_2 ▸ hq1E)
    have hpair_eq : ∀ (a b c d : Fin n),
        (∀ i : Fin n, (if a = i then 1 else 0) + (if b = i then 1 else 0) =
                      (if c = i then 1 else 0) + (if d = i then 1 else 0)) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a b c d h
      have ha := h a
      simp only [↓reduceIte] at ha
      by_cases hac : a = c
      · left
        subst hac
        refine ⟨rfl, ?_⟩
        have hb := h b
        simp only [↓reduceIte] at hb
        by_cases hbd : b = d
        · exact hbd
        · rw [if_neg (Ne.symm hbd)] at hb
          omega
      · right
        have had : a = d := by
          rw [if_neg (Ne.symm hac)] at ha
          by_contra hne; rw [if_neg (Ne.symm hne)] at ha; split_ifs at ha <;> omega
        subst had
        refine ⟨rfl, ?_⟩
        have hb := h b
        simp only [↓reduceIte] at hb
        by_cases hbc : b = c
        · exact hbc
        · rw [if_neg (Ne.symm hbc)] at hb
          omega
    have hmatch1 := hpair_eq p1.1 p2.1 q1.2 q2.2 hbal1'
    have hmatch2 := hpair_eq p1.2 p2.2 q1.1 q2.1 (fun i => (hbal2' i).symm)

    have hex_uvxy : ∃ u v x y : Fin n, u < v ∧
        E0 = {(u, x), (v, y)} ∧ E1 = {(x, v), (y, u)} ∧
        E u x ∧ E x v ∧ E v y ∧ E y u := by
      have hcore : ∀ (a b c d : Fin n × Fin n),
          E0 = {a, b} → E1 = {c, d} → a.1 < b.1 →
          E a.1 a.2 → E b.1 b.2 → E c.1 c.2 → E d.1 d.2 →
          ((a.1 = c.2 ∧ b.1 = d.2) ∨ (a.1 = d.2 ∧ b.1 = c.2)) →
          ((a.2 = c.1 ∧ b.2 = d.1) ∨ (a.2 = d.1 ∧ b.2 = c.1)) →
          ∃ u v x y : Fin n, u < v ∧ E0 = {(u, x), (v, y)} ∧ E1 = {(x, v), (y, u)} ∧
            E u x ∧ E x v ∧ E v y ∧ E y u := by
        intro ⟨u, x⟩ ⟨v, y⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ hE0' hE1' huv hux hvy hc hd hm1 hm2
        dsimp only at huv hux hvy hc hd hm1 hm2
        rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hasym u x hux hc).elim
          · refine ⟨u, v, x, y, huv, hE0', ?_, hux, hd, hvy, hc⟩
            rw [hE1', Finset.pair_comm]
        · rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u, v, x, y, huv, hE0', hE1', hux, hc, hvy, hd⟩
          · exact (hasym u x hux hd).elim
      rcases lt_or_gt_of_ne hp_fst_ne with hlt | hgt
      · exact hcore p1 p2 q1 q2 hE0_pair hE1_pair hlt hp1E hp2E hq1E hq2E hmatch1 hmatch2
      · refine hcore p2 p1 q1 q2 (by rw [hE0_pair, Finset.pair_comm]) hE1_pair hgt
          hp2E hp1E hq1E hq2E ?_ ?_
        · rcases hmatch1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · rcases hmatch2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
    obtain ⟨u, v, x, y, huv, hE0_uv, hE1_uv, hux, hxv, hvy, hyu⟩ := hex_uvxy
    have hq_mem : ((u, v), (x, y)) ∈ C4 := by
      simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huv, hux, hxv, hvy, hyu⟩
    refine ⟨((u, v), (x, y)), hq_mem, ?_⟩
    have hne := hC4_ne ((u, v), (x, y)) hq_mem
    rcases hne with ⟨huv_ne, hxy_ne, hux_ne, huy_ne, hvx_ne, hvy_ne⟩
    have hB_eq : ∀ b i j, j ∈ B b i ↔ (j ∈ M b i ∧ j ∉ (M b i \ B b i)) ∨ j ∈ (B b i \ M b i) := by
      intro b i j
      by_cases h1 : j ∈ M b i <;> by_cases h2 : j ∈ B b i <;> simp [h1, h2]
    funext b i
    cases b
    · ext j
      rw [hB_eq false i j]
      have hAf_i : j ∈ M false i \ B false i ↔ (i, j) ∈ E0 := by simp [E0, Af]
      have hGf_i : j ∈ B false i \ M false i ↔ (j, i) ∈ E1 := hGf_iff i j
      rw [hAf_i, hGf_i, hE0_uv, hE1_uv]
      simp only [mkB, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      by_cases hi1 : i = u
      · rw [if_pos hi1, hi1]
        simp only [true_and, huv_ne, false_and, or_false, and_false, false_or, and_true,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hj1 : j = y <;> by_cases hj2 : j = x <;> simp [hj1, hj2]
      · by_cases hi2 : i = v
        · rw [if_neg hi1, if_pos hi2, hi2]
          simp only [Ne.symm huv_ne, false_and, false_or, true_and, and_false, or_false, and_true,
            Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hj1 : j = x <;> by_cases hj2 : j = y <;> simp [hj1, hj2]
        · rw [if_neg hi1, if_neg hi2]
          simp [hi1, hi2]
    · ext j
      rw [hB_eq true i j]
      have hAt_i : j ∈ M true i \ B true i ↔ (i, j) ∈ E1 := by simp [E1, At]
      have hGt_i : j ∈ B true i \ M true i ↔ (j, i) ∈ E0 := hGt_iff i j
      rw [hAt_i, hGt_i, hE0_uv, hE1_uv]
      simp only [mkB, Bool.true_eq_false, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      by_cases hi1 : i = x
      · rw [if_pos hi1, hi1]
        simp only [true_and, hxy_ne, false_and, or_false, and_false, false_or, and_true,
          Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hj1 : j = u <;> by_cases hj2 : j = v <;> simp [hj1, hj2]
      · by_cases hi2 : i = y
        · rw [if_neg hi1, if_pos hi2, hi2]
          simp only [Ne.symm hxy_ne, false_and, false_or, true_and, and_false, or_false, and_true,
            Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hj1 : j = v <;> by_cases hj2 : j = u <;> simp [hj1, hj2]
        · rw [if_neg hi1, if_neg hi2]
          simp [hi1, hi2]

private lemma sixteen_mul_C4_eq {n d t : ℕ} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hirr : ∀ i, ¬ E i i)
    (hasym : ∀ i j, E i j → ¬ E j i)
    (htot : ∀ i j, i ≠ j → E i j ∨ E j i)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => E i j)).card = d) :
    let S : Fin n → Fin n → ℤ := fun i j => if i = j then 0 else if E i j then 1 else -1
    let P : Fin n → Fin n → ℤ := fun u v => Finset.univ.sum (fun w => S u w * S v w)
    let C4 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      Finset.univ.filter (fun q =>
        q.1.1 < q.1.2 ∧ E q.1.1 q.2.1 ∧ E q.2.1 q.1.2 ∧ E q.1.2 q.2.2 ∧ E q.2.2 q.1.1)
    16 * (C4.card : ℤ) =
      16 * (n.choose 2 : ℤ) * (t : ℤ) * ((t : ℤ) + 1) +
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).sum
        (fun p => (P p.1 p.2 + 1) ^ 2) := by
  intro S P C4
  have hS_skew : ∀ i j, S j i = - S i j := by
    intro i j
    by_cases h : i = j
    · subst h; simp [S]
    · simp only [S, h, Ne.symm h, ↓reduceIte]
      rcases htot i j h with hE | hE
      · simp [hE, hasym i j hE]
      · simp [hE, hasym j i hE]
  have hS_sq : ∀ i j, i ≠ j → S i j * S i j = 1 := by
    intro i j h
    simp only [S, h, ↓reduceIte]
    split_ifs <;> norm_num
  have hS_row : ∀ i : Fin n, Finset.univ.sum (fun w => S i w) = 0 := by
    intro i
    have hsum : Finset.univ.sum (fun w => S i w) =
        2 * ((Finset.univ.filter (fun w => E i w)).card : ℤ) - ((n : ℤ) - 1) := by
      have h1 : Finset.univ.sum (fun w => S i w) =
          (Finset.univ.erase i).sum (fun w => if E i w then (1 : ℤ) else -1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : S i i = 0 := by simp [S]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : i ≠ w := (Finset.mem_erase.mp hw).1.symm
        simp [S, hne]
      rw [h1]
      have h2 : (Finset.univ.erase i).sum (fun w => if E i w then (1 : ℤ) else -1) =
          (Finset.univ.erase i).sum (fun w => (if E i w then (2 : ℤ) else 0) - 1) :=
        Finset.sum_congr rfl fun w _ => by split_ifs <;> norm_num
      rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h3 : (Finset.univ.erase i).sum (fun w => if E i w then (2 : ℤ) else 0) =
          2 * ((Finset.univ.filter (fun w => E i w)).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfeq : (Finset.univ.erase i).filter (fun w => E i w) = Finset.univ.filter (fun w => E i w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => hirr i (heq ▸ h), h⟩⟩
        rw [hfeq]
      rw [h3]
      omega
    rw [hsum, hdeg i]
    omega
  have hS_col : ∀ w : Fin n, Finset.univ.sum (fun u => S u w) = 0 := by
    intro w
    have : Finset.univ.sum (fun u => S u w) = - Finset.univ.sum (fun u => S w u) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => hS_skew w u
    rw [this, hS_row w, neg_zero]
  let c : Fin n → Fin n → ℕ := fun u v =>
    (Finset.univ.filter (fun x => E u x ∧ E x v)).card
  have hC4_sum : C4.card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).sum
        (fun p => c p.1 p.2 * c p.2 p.1) := by
    have hmap : ∀ q ∈ C4, q.1 ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) := by
      intro q hq
      simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hq.1]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hprod : (C4.filter (fun q => q.1 = p)).card =
        ((Finset.univ.filter (fun x => E p.1 x ∧ E x p.2)) ×ˢ
         (Finset.univ.filter (fun y => E p.2 y ∧ E y p.1))).card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        simp only [C4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨⟨_, h1, h2, h3, h4⟩, rfl⟩
        simp [h1, h2, h3, h4]
      · intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_filter] at hq1 hq2
        exact Prod.ext (hq1.2.trans hq2.2.symm) heq
      · intro xy hxy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        exact ⟨(p, xy), by simp [C4, hp, hxy], rfl⟩
    rw [hprod, Finset.card_product]
  have hpair_id : ∀ u v : Fin n, u ≠ v →
      16 * (c u v : ℤ) * (c v u : ℤ) = (2 * (d : ℤ) - 1 - P u v) ^ 2 - 4 := by
    intro u v huv
    have hsum_c : 2 * ((c u v : ℤ) + (c v u : ℤ)) = 2 * (d : ℤ) - 1 - P u v := by
      have h1 : Finset.univ.sum (fun w : Fin n =>
          if w = u ∨ w = v then (0 : ℤ) else 1 - S u w * S v w) =
          2 * ((c u v : ℤ) + (c v u : ℤ)) := by
        have hterm : ∀ w : Fin n,
            (if w = u ∨ w = v then (0 : ℤ) else 1 - S u w * S v w) =
            (if E u w ∧ E w v then (2 : ℤ) else 0) + (if E v w ∧ E w u then (2 : ℤ) else 0) := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp [hirr]
          · by_cases hwv : w = v
            · subst hwv; simp [hirr]
            · simp only [hwu, hwv, or_self, ↓reduceIte, S, Ne.symm hwu, Ne.symm hwv]
              rcases htot u w (Ne.symm hwu) with huw | hwuE <;>
              rcases htot v w (Ne.symm hwv) with hvw | hwvE
              · simp [huw, hvw, hasym u w huw, hasym v w hvw]
              · simp [huw, hwvE, hasym u w huw, hasym w v hwvE]
              · simp [hwuE, hvw, hasym w u hwuE, hasym v w hvw]
              · simp [hwuE, hwvE, hasym w u hwuE, hasym w v hwvE]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        dsimp only [c]
        ring
      have h2 : Finset.univ.sum (fun w : Fin n =>
          if w = u ∨ w = v then (0 : ℤ) else 1 - S u w * S v w) =
          ((n : ℤ) - 2) - P u v := by
        have hterm2 : ∀ w : Fin n,
            (if w = u ∨ w = v then (0 : ℤ) else 1 - S u w * S v w) =
            (if w = u ∨ w = v then (0 : ℤ) else 1) - S u w * S v w := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp [S]
          · by_cases hwv : w = v
            · subst hwv; simp [S]
            · simp [hwu, hwv]
        simp_rw [hterm2, Finset.sum_sub_distrib]
        have hcard2 : Finset.univ.sum (fun w : Fin n => if w = u ∨ w = v then (0 : ℤ) else 1) =
            (n : ℤ) - 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfilt : (Finset.univ.filter (fun w : Fin n => ¬ (w = u ∨ w = v))) =
              (Finset.univ.erase u).erase v := by
            ext w; simp [and_comm, not_or]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hcard2]
      rw [← h1, h2]
      omega
    have hdiff_c : 2 * ((c v u : ℤ) - (c u v : ℤ)) = 2 * S u v := by
      have h0 : Finset.univ.sum (fun w : Fin n => S u w - S v w) = 0 := by
        rw [Finset.sum_sub_distrib, hS_row u, hS_row v, sub_self]
      have h1 : Finset.univ.sum (fun w : Fin n => S u w - S v w) =
          2 * S u v + 2 * (c u v : ℤ) - 2 * (c v u : ℤ) := by
        have hterm : ∀ w : Fin n, S u w - S v w =
            (if w = u then S u v else 0) + (if w = v then S u v else 0) +
            (if E u w ∧ E w v then (2 : ℤ) else 0) - (if E v w ∧ E w u then (2 : ℤ) else 0) := by
          intro w
          by_cases hwu : w = u
          · rw [hwu]; simp [S, hirr, huv, hS_skew u v]
          · by_cases hwv : w = v
            · rw [hwv]; simp [S, hirr, huv.symm]
            · simp only [hwu, hwv, ↓reduceIte, zero_add, S, Ne.symm hwu, Ne.symm hwv]
              rcases htot u w (Ne.symm hwu) with huw | hwuE <;>
              rcases htot v w (Ne.symm hwv) with hvw | hwvE
              · simp [huw, hvw, hasym u w huw, hasym v w hvw]
              · simp [huw, hwvE, hasym u w huw, hasym w v hwvE]
              · simp [hwuE, hvw, hasym w u hwuE, hasym v w hvw]
              · simp [hwuE, hwvE, hasym w u hwuE, hasym w v hwvE]
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        dsimp only [c]
        ring
      linarith
    have hsq1 : (S u v) ^ 2 = 1 := by rw [sq]; exact hS_sq u v huv
    have hkey : 16 * (c u v : ℤ) * (c v u : ℤ) =
        (2 * ((c u v : ℤ) + (c v u : ℤ))) ^ 2 - (2 * ((c v u : ℤ) - (c u v : ℤ))) ^ 2 := by ring
    rw [hkey, hsum_c, hdiff_c]
    nlinarith
  have hsum_P1 :
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).sum
        (fun p => P p.1 p.2 + 1) = 0 := by
    have hP_symm : ∀ u v, P v u = P u v := fun u v =>
      Finset.sum_congr rfl fun w _ => mul_comm _ _
    have hP_diag : ∀ u, P u u = (n : ℤ) - 1 := by
      intro u
      dsimp only [P]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have h0 : S u u * S u u = 0 := by simp [S]
      rw [h0, zero_add]
      have h1 : (Finset.univ.erase u).sum (fun w => S u w * S u w) =
          (Finset.univ.erase u).sum (fun _ => (1 : ℤ)) :=
        Finset.sum_congr rfl fun w hw => hS_sq u w (Finset.mem_erase.mp hw).1.symm
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      omega
    have htot_P : Finset.univ.sum (fun p : Fin n × Fin n => P p.1 p.2) = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [P]
      calc Finset.univ.sum (fun u : Fin n => Finset.univ.sum (fun v : Fin n => Finset.univ.sum (fun w : Fin n => S u w * S v w)))
          = Finset.univ.sum (fun u : Fin n => Finset.univ.sum (fun w : Fin n => Finset.univ.sum (fun v : Fin n => S u w * S v w))) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = Finset.univ.sum (fun u : Fin n => Finset.univ.sum (fun w : Fin n => S u w * Finset.univ.sum (fun v : Fin n => S v w))) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by simp_rw [hS_col, mul_zero, Finset.sum_const_zero]
    have hsplit : Finset.univ.sum (fun p : Fin n × Fin n => P p.1 p.2) =
        Finset.univ.sum (fun u : Fin n => P u u) +
        2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).sum
          (fun p => P p.1 p.2) := by
      let Slt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
      let Sgt := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
      let Seq := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2)
      have hpart : (Finset.univ : Finset (Fin n × Fin n)) = Seq ∪ (Slt ∪ Sgt) := by
        ext ⟨a, b⟩
        simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h2 with h2 | h2 <;> exact ne_of_lt h2 (by omega)
      have hd2 : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hSeq : Seq.sum (fun p => P p.1 p.2) = Finset.univ.sum (fun u : Fin n => P u u) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p1 hp1 p2 hp2 h
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact Prod.ext h (hp1.symm.trans (h.trans hp2))
        · intro u _; exact ⟨(u, u), by simp [Seq], rfl⟩
        · intro p hp
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [hp]
      have hSgt : Sgt.sum (fun p => P p.1 p.2) = Slt.sum (fun p => P p.1 p.2) := by
        refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.swap_injective h
        · intro p hp; exact ⟨p.swap, by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, Prod.swap_swap p⟩
        · intro p _; exact hP_symm p.2 p.1
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, hSeq, hSgt]
      ring
    rw [htot_P] at hsplit
    simp_rw [hP_diag] at hsplit
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_pairs_eq_choose]
    have hch : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have h2 := Nat.choose_two_right n
      have hmul : 2 * n.choose 2 = n * (n - 1) := by
        rw [h2]
        have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
        rcases heven with ⟨m, hm⟩
        omega
      have : (n : ℤ) * ((n : ℤ) - 1) = ((n * (n - 1) : ℕ) : ℤ) := by
        cases n with
        | zero => simp
        | succ m => push_cast; ring
      rw [this, ← hmul]; push_cast; ring
    linarith
  rw [hC4_sum]
  push_cast
  rw [Finset.mul_sum]
  have hterm_eq : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      16 * ((c p.1 p.2 : ℤ) * (c p.2 p.1 : ℤ)) =
        16 * (t : ℤ) * ((t : ℤ) + 1) - 4 * (d : ℤ) * (P p.1 p.2 + 1) + (P p.1 p.2 + 1) ^ 2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hid := hpair_id p.1 p.2 (ne_of_lt hp)
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hd
    nlinarith
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, card_fin_pairs_eq_choose, nsmul_eq_mul, ← Finset.mul_sum, hsum_P1]
  ring

end TournamentCount

section LiftedSigns

private theorem main_thm
    (n : ℕ) (hn1 : 1 ≤ n) (t h : ℕ) (ht : 1 ≤ t)
    (hn : n = 2 * (2 * t + 1) + 1) (hdh : (2 * t + 1) + 1 ≤ 2 ^ h)
    (D : Finset (ℕ × ℕ))
    (hD : D ⊆ ((Finset.range (2 * t + 1)) ×ˢ (Finset.range (2 * t + 1))).filter (fun p => p.1 < p.2)) :
    let d := 2 * t + 1
    let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
      ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) =>
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))
    let shallow := fun (C : Circuit) (h : ℕ) =>
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let pairs := ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 < p.2)
    let pos := fun (u v : ℕ) => if u < v then (u, v) ∈ D else (v, u) ∉ D
    let sign := fun (u v : ℕ) => if u = v then (0 : ℤ) else if pos u v then 1 else -1
    let edge := fun (x y : ℕ) =>
      if x = n - 1 then y % 2 = 0 else if y = n - 1 then x % 2 = 1 else
      if x / 2 = y / 2 then x % 2 = 0 ∧ y % 2 = 1 else
        ((x % 2 = y % 2) ↔ pos (x / 2) (y / 2))
    let M := fun (_ : Bool) (i : Fin n) =>
      Finset.univ.filter (fun j : Fin n => j = i ∨ edge i.val j.val)
    let dot := fun (u v : ℕ) => (Finset.range d).sum (fun k => sign u k * sign v k)
    valid M ∧ ∃ F, near M F ∧ F.card = (n.choose 2) * t * (t + 1) +
      d * (d - 1) * (d + 1) / 4 + pairs.sum (fun p => (dot p.1 p.2 + 1).natAbs ^ 2) := by
  classical
  intro d fits makes shallow valid lost near pairs pos sign edge M dot
  have hd_def : d = 2 * t + 1 := rfl
  have hn_d : n = 2 * d + 1 := hn
  have hn1_eq : n - 1 = 2 * d := by omega

  have hpos_skew : ∀ u v, u ≠ v → (pos v u ↔ ¬ pos u v) := by
    intro u v huv
    dsimp only [pos]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt))]
    · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, not_not]
  have hsign_skew : ∀ u v, sign v u = - sign u v := by
    intro u v
    by_cases h : u = v
    · subst h; simp [sign]
    · simp only [sign, h, Ne.symm h, ↓reduceIte]
      by_cases hp : pos u v
      · have hnp : ¬ pos v u := fun h' => (hpos_skew u v h).mp h' hp
        simp [hp, hnp]
      · have hnp : pos v u := (hpos_skew u v h).mpr hp
        simp [hp, hnp]
  have hsign_sq : ∀ u v, u ≠ v → sign u v * sign u v = 1 := by
    intro u v h
    simp only [sign, h, ↓reduceIte]
    split_ifs <;> norm_num

  let S : ℕ → ℕ → ℤ := fun x y => if x = y then 0 else if edge x y then 1 else -1
  have hedge_asym : ∀ x < n, ∀ y < n, x ≠ y → edge x y → ¬ edge y x := by
    intro x hx y hy hxy_eq hxy hyx
    · dsimp only [edge] at hxy hyx
      by_cases hx1 : x = n - 1
      · rw [if_pos hx1] at hxy
        rw [if_neg (by omega), if_pos hx1] at hyx
        omega
      · by_cases hy1 : y = n - 1
        · rw [if_neg hx1, if_pos hy1] at hxy
          rw [if_pos hy1] at hyx
          omega
        · rw [if_neg hx1, if_neg hy1] at hxy
          rw [if_neg hy1, if_neg hx1] at hyx
          by_cases hdiv : x / 2 = y / 2
          · rw [if_pos hdiv] at hxy
            rw [if_pos hdiv.symm] at hyx
            omega
          · rw [if_neg hdiv] at hxy
            rw [if_neg (Ne.symm hdiv)] at hyx
            have hskew := hpos_skew (x / 2) (y / 2) hdiv
            tauto
  have hedge_tot : ∀ x < n, ∀ y < n, x ≠ y → edge x y ∨ edge y x := by
    intro x hx y hy hne
    dsimp only [edge]
    by_cases hx1 : x = n - 1
    · rw [if_pos hx1, if_neg (by omega), if_pos hx1]; omega
    · by_cases hy1 : y = n - 1
      · rw [if_neg hx1, if_pos hy1, if_pos hy1]; omega
      · rw [if_neg hx1, if_neg hy1, if_neg hy1, if_neg hx1]
        by_cases hdiv : x / 2 = y / 2
        · rw [if_pos hdiv, if_pos hdiv.symm]; omega
        · rw [if_neg hdiv, if_neg (Ne.symm hdiv)]
          have hskew := hpos_skew (x / 2) (y / 2) hdiv
          tauto

  have hS_2d_e : ∀ v < d, S (2 * d) (2 * v) = 1 := fun v hv => by
    have hne : 2 * d ≠ 2 * v := by omega
    simp only [S, hne, ↓reduceIte, edge, hn1_eq]
    have hmod : (2 * v) % 2 = 0 := by omega
    simp [hmod]
  have hS_2d_o : ∀ v < d, S (2 * d) (2 * v + 1) = -1 := fun v hv => by
    have hne : 2 * d ≠ 2 * v + 1 := by omega
    simp only [S, hne, ↓reduceIte, edge, hn1_eq]
    have hmod : ¬ (2 * v + 1) % 2 = 0 := by omega
    simp [hmod]
  have hS_e_2d : ∀ u < d, S (2 * u) (2 * d) = -1 := fun u hu => by
    have hne : 2 * u ≠ 2 * d := by omega
    simp only [S, hne, ↓reduceIte, edge, hn1_eq]
    have hmod : ¬ (2 * u) % 2 = 1 := by omega
    simp [hne, hmod]
  have hS_o_2d : ∀ u < d, S (2 * u + 1) (2 * d) = 1 := fun u hu => by
    have hne : 2 * u + 1 ≠ 2 * d := by omega
    simp only [S, hne, ↓reduceIte, edge, hn1_eq]
    have hmod : (2 * u + 1) % 2 = 1 := by omega
    simp [hne, hmod]
  have hS_mate : ∀ u < d, S (2 * u) (2 * u + 1) = 1 := fun u hu => by
    have hne : 2 * u ≠ 2 * u + 1 := by omega
    have h1 : 2 * u ≠ n - 1 := by omega
    have h2 : 2 * u + 1 ≠ n - 1 := by omega
    have hd1 : (2 * u) / 2 = (2 * u + 1) / 2 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1]
    have hm : (2 * u) % 2 = 0 ∧ (2 * u + 1) % 2 = 1 := by omega
    simp [hm]
  have hS_mate' : ∀ u < d, S (2 * u + 1) (2 * u) = -1 := fun u hu => by
    have hne : 2 * u + 1 ≠ 2 * u := by omega
    have h1 : 2 * u + 1 ≠ n - 1 := by omega
    have h2 : 2 * u ≠ n - 1 := by omega
    have hd1 : (2 * u + 1) / 2 = (2 * u) / 2 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1]
    have hm : ¬ ((2 * u + 1) % 2 = 0 ∧ (2 * u) % 2 = 1) := by omega
    simp [hm]
  have hS_ee : ∀ u < d, ∀ v < d, u ≠ v → S (2 * u) (2 * v) = sign u v := by
    intro u hu v hv huv
    have hne : 2 * u ≠ 2 * v := by omega
    have h1 : 2 * u ≠ n - 1 := by omega
    have h2 : 2 * v ≠ n - 1 := by omega
    have hd1 : (2 * u) / 2 = u := by omega
    have hd2 : (2 * v) / 2 = v := by omega
    have hm1 : (2 * u) % 2 = 0 := by omega
    have hm2 : (2 * v) % 2 = 0 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1, hd2, huv, hm1, hm2, true_iff, sign]
  have hS_oo : ∀ u < d, ∀ v < d, u ≠ v → S (2 * u + 1) (2 * v + 1) = sign u v := by
    intro u hu v hv huv
    have hne : 2 * u + 1 ≠ 2 * v + 1 := by omega
    have h1 : 2 * u + 1 ≠ n - 1 := by omega
    have h2 : 2 * v + 1 ≠ n - 1 := by omega
    have hd1 : (2 * u + 1) / 2 = u := by omega
    have hd2 : (2 * v + 1) / 2 = v := by omega
    have hm1 : (2 * u + 1) % 2 = 1 := by omega
    have hm2 : (2 * v + 1) % 2 = 1 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1, hd2, huv, hm1, hm2, true_iff, sign]
  have hS_eo : ∀ u < d, ∀ v < d, u ≠ v → S (2 * u) (2 * v + 1) = - sign u v := by
    intro u hu v hv huv
    have hne : 2 * u ≠ 2 * v + 1 := by omega
    have h1 : 2 * u ≠ n - 1 := by omega
    have h2 : 2 * v + 1 ≠ n - 1 := by omega
    have hd1 : (2 * u) / 2 = u := by omega
    have hd2 : (2 * v + 1) / 2 = v := by omega
    have hm : ¬ (2 * u) % 2 = (2 * v + 1) % 2 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1, hd2, huv, sign]
    by_cases hp : pos u v <;> simp [hm, hp]
  have hS_oe : ∀ u < d, ∀ v < d, u ≠ v → S (2 * u + 1) (2 * v) = - sign u v := by
    intro u hu v hv huv
    have hne : 2 * u + 1 ≠ 2 * v := by omega
    have h1 : 2 * u + 1 ≠ n - 1 := by omega
    have h2 : 2 * v ≠ n - 1 := by omega
    have hd1 : (2 * u + 1) / 2 = u := by omega
    have hd2 : (2 * v) / 2 = v := by omega
    have hm : ¬ (2 * u + 1) % 2 = (2 * v) % 2 := by omega
    simp only [S, hne, ↓reduceIte, edge, h1, h2, hd1, hd2, huv, sign]
    by_cases hp : pos u v <;> simp [hm, hp]

  have hS_row_zero : ∀ x < n, (Finset.range (2 * d + 1)).sum (fun k => S x k) = 0 := by
    intro x hx
    rw [sum_range_two_mul_add_one]
    by_cases hxd : x = 2 * d
    · subst hxd
      have h0 : S (2 * d) (2 * d) = 0 := by simp [S]
      rw [h0, zero_add]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkd : k < d := Finset.mem_range.mp hk
      rw [hS_2d_e k hkd, hS_2d_o k hkd]; ring
    · rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
      · have hud : u < d := by omega
        rw [hS_e_2d u hud, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hud)]
        have hself : S (2 * u) (2 * u) + S (2 * u) (2 * u + 1) = 1 := by
          simp only [S, ↓reduceIte, zero_add]; exact hS_mate u hud
        have hrest : ((Finset.range d).erase u).sum (fun k => S (2 * u) (2 * k) + S (2 * u) (2 * k + 1)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
          rw [hS_ee u hud k hkd hne, hS_eo u hud k hkd hne]; ring
        rw [hself, hrest]; ring
      · have hud : u < d := by omega
        rw [hS_o_2d u hud, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hud)]
        have hself : S (2 * u + 1) (2 * u) + S (2 * u + 1) (2 * u + 1) = -1 := by
          have h0 : S (2 * u + 1) (2 * u + 1) = 0 := by simp [S]
          rw [h0, add_zero]; exact hS_mate' u hud
        have hrest : ((Finset.range d).erase u).sum (fun k => S (2 * u + 1) (2 * k) + S (2 * u + 1) (2 * k + 1)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
          rw [hS_oe u hud k hkd hne, hS_oo u hud k hkd hne]; ring
        rw [hself, hrest]; ring
  let E : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ edge i.val j.val
  have hE_irr : ∀ i : Fin n, ¬ E i i := fun i h => h.1 rfl
  have hE_asym : ∀ i j : Fin n, E i j → ¬ E j i := fun i j h1 h2 =>
    hedge_asym i.val i.isLt j.val j.isLt (fun h => h1.1 (Fin.ext h)) h1.2 h2.2
  have hE_tot : ∀ i j : Fin n, i ≠ j → E i j ∨ E j i := fun i j hne => by
    rcases hedge_tot i.val i.isLt j.val j.isLt (fun h => hne (Fin.ext h)) with h | h
    · exact Or.inl ⟨hne, h⟩
    · exact Or.inr ⟨hne.symm, h⟩
  have hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => E i j)).card = d := by
    intro i
    have h0 := hS_row_zero i.val i.isLt
    have hfin : (Finset.univ : Finset (Fin n)).sum (fun j => S i.val j.val) = 0 := by
      rw [← h0]
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (hn_d ▸ j.isLt)
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, hn_d.symm ▸ Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have h1 : (Finset.univ : Finset (Fin n)).sum (fun j => S i.val j.val) =
        2 * ((Finset.univ.filter (fun j : Fin n => E i j)).card : ℤ) - ((n : ℤ) - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hii : S i.val i.val = 0 := by simp [S]
      rw [hii, zero_add]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          S i.val j.val = (if E i j then (2 : ℤ) else 0) - 1 := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        by_cases hE : edge i.val j.val
        · simp [S, E, hne, hne', hE]
        · simp [S, E, hne, hne', hE]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      have hfilt : (Finset.univ.erase i).sum (fun j : Fin n => if E i j then (2 : ℤ) else 0) =
          2 * ((Finset.univ.filter (fun j : Fin n => E i j)).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfeq : (Finset.univ.erase i).filter (fun j : Fin n => E i j) = Finset.univ.filter (fun j : Fin n => E i j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.1.symm, h⟩⟩
        rw [hfeq]
      rw [hfilt]; omega
    omega

  have hvalid_iff : ∀ B : Bool → Fin n → Finset (Fin n),
      valid B ↔
        (∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
        (∀ i z, i ≠ z → z ∈ B false i ∨ i ∈ B true z) := by
    intro B
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, (fits_iff_cover B (fun b i => (h1 b i).1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (fits_iff_cover B (fun b i => (h1 b i).1)).mpr h2,
        exists_shallow_circuit hdh B h1⟩
  have hM_eq_E : M = fun (_ : Bool) (i : Fin n) => Finset.univ.filter (fun j : Fin n => j = i ∨ E i j) := by
    funext _ i; ext j
    simp only [M, E, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i <;> simp [hji, Ne.symm]
  have hM_card : ∀ b i, (M b i).card = d + 1 := by
    intro b i
    have hsplit : M b i = insert i (Finset.univ.filter (fun j : Fin n => E i j)) := by
      rw [hM_eq_E]; ext j; simp
    rw [hsplit, Finset.card_insert_of_notMem, hdeg i]
    simp [hE_irr i]
  have hvalid_M : valid M := by
    rw [hvalid_iff]
    refine ⟨fun b i => ⟨by simp [M], by rw [hM_card b i]⟩, fun i z hiz => ?_⟩
    rcases hedge_tot i.val i.isLt z.val z.isLt (fun h => hiz (Fin.ext h)) with h | h
    · left; simp [M, h]
    · right; simp [M, h]

  let F : Finset (Bool → Fin n → Finset (Fin n)) :=
    Finset.univ.filter (fun B => valid B ∧ lost M B = 4)
  have hnear_F : near M F := fun B => by simp [F]
  let C4 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    Finset.univ.filter (fun q =>
      q.1.1 < q.1.2 ∧ E q.1.1 q.2.1 ∧ E q.2.1 q.1.2 ∧ E q.1.2 q.2.2 ∧ E q.2.2 q.1.1)
  have hF_eq_C4 : F.card = C4.card := by
    have hF_eq : F = Finset.univ.filter (fun B =>
        ((∀ b i, i ∈ B b i ∧ (B b i).card ≤ d + 1) ∧
          (∀ i z, i ≠ z → z ∈ B false i ∨ i ∈ B true z)) ∧ lost M B = 4) := by
      ext B; simp [F, hvalid_iff]
    rw [hF_eq, hM_eq_E]
    exact card_four_cycles_eq_near E hE_irr hE_asym hE_tot hdeg
  let P : ℕ → ℕ → ℤ := fun x y => (Finset.range (2 * d + 1)).sum (fun k => S x k * S y k)
  have h16_C4 : 16 * (F.card : ℤ) =
      16 * (n.choose 2 : ℤ) * (t : ℤ) * ((t : ℤ) + 1) +
      (((Finset.range (2 * d + 1)) ×ˢ (Finset.range (2 * d + 1))).filter (fun p => p.1 < p.2)).sum
        (fun p => (P p.1 p.2 + 1) ^ 2) := by
    rw [hF_eq_C4]
    have hmain := sixteen_mul_C4_eq hd_def hn_d E hE_irr hE_asym hE_tot hdeg
    rw [hmain]
    congr 1
    refine Finset.sum_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hn_d ▸ p.1.isLt, hn_d ▸ p.2.isLt⟩, hp⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      exact ⟨(⟨a, hn_d.symm ▸ h.1.1⟩, ⟨b, hn_d.symm ▸ h.1.2⟩), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact h.2, rfl⟩
    · intro p _
      congr 2
      refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_range.mpr (hn_d ▸ w.isLt)
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, hn_d.symm ▸ Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro w _
        by_cases h1 : p.1 = w
        · simp [S, E, h1]
        · by_cases h2 : p.2 = w
          · simp [S, E, h2]
          · have h1v : p.1.val ≠ w.val := fun h => h1 (Fin.ext h)
            have h2v : p.2.val ≠ w.val := fun h => h2 (Fin.ext h)
            by_cases he1 : edge p.1.val w.val <;> by_cases he2 : edge p.2.val w.val <;>
              simp [S, E, h1, h2, h1v, h2v, he1, he2]

  let R : ℕ → ℤ := fun u => (Finset.range d).sum (fun k => sign u k)
  have hP_mate : ∀ u < d, P (2 * u) (2 * u + 1) + 1 = 2 - 2 * (d : ℤ) := by
    intro u hu
    dsimp only [P]
    rw [sum_range_two_mul_add_one, hS_e_2d u hu, hS_o_2d u hu,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)]
    have hself : S (2 * u) (2 * u) * S (2 * u + 1) (2 * u) +
        S (2 * u) (2 * u + 1) * S (2 * u + 1) (2 * u + 1) = 0 := by simp [S]
    have hrest : ((Finset.range d).erase u).sum
        (fun k => S (2 * u) (2 * k) * S (2 * u + 1) (2 * k) +
                  S (2 * u) (2 * k + 1) * S (2 * u + 1) (2 * k + 1)) =
        ((Finset.range d).erase u).sum (fun _ => (-2 : ℤ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : u ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [hS_ee u hu k hkd hne, hS_oe u hu k hkd hne, hS_eo u hu k hkd hne, hS_oo u hu k hkd hne]
      have hsq := hsign_sq u k hne
      linarith
    rw [hself, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hu),
        Finset.card_range, nsmul_eq_mul]
    omega
  have hP_s0 : ∀ u < d, P (2 * u) (2 * d) + 1 = 2 * R u := by
    intro u hu
    dsimp only [P, R]
    rw [sum_range_two_mul_add_one]
    have h2d0 : S (2 * u) (2 * d) * S (2 * d) (2 * d) = 0 := by simp [S]
    rw [h2d0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)]
    have hself : S (2 * u) (2 * u) * S (2 * d) (2 * u) +
        S (2 * u) (2 * u + 1) * S (2 * d) (2 * u + 1) = -1 := by
      have h0 : S (2 * u) (2 * u) = 0 := by simp [S]
      rw [h0, zero_mul, zero_add, hS_mate u hu, hS_2d_o u hu]; ring
    have hrest : ((Finset.range d).erase u).sum
        (fun k => S (2 * u) (2 * k) * S (2 * d) (2 * k) +
                  S (2 * u) (2 * k + 1) * S (2 * d) (2 * k + 1)) =
        ((Finset.range d).erase u).sum (fun k => 2 * sign u k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : u ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [hS_ee u hu k hkd hne, hS_2d_e k hkd, hS_eo u hu k hkd hne, hS_2d_o k hkd]; ring
    have hRu : (Finset.range d).sum (fun k => sign u k) =
        ((Finset.range d).erase u).sum (fun k => sign u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)]
      have : sign u u = 0 := by simp [sign]
      rw [this, zero_add]
    rw [hself, hrest, ← Finset.mul_sum, hRu]; ring
  have hP_s1 : ∀ u < d, P (2 * u + 1) (2 * d) + 1 = - 2 * R u := by
    intro u hu
    dsimp only [P, R]
    rw [sum_range_two_mul_add_one]
    have h2d0 : S (2 * u + 1) (2 * d) * S (2 * d) (2 * d) = 0 := by simp [S]
    rw [h2d0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)]
    have hself : S (2 * u + 1) (2 * u) * S (2 * d) (2 * u) +
        S (2 * u + 1) (2 * u + 1) * S (2 * d) (2 * u + 1) = -1 := by
      have h0 : S (2 * u + 1) (2 * u + 1) = 0 := by simp [S]
      rw [h0, zero_mul, add_zero, hS_mate' u hu, hS_2d_e u hu]; ring
    have hrest : ((Finset.range d).erase u).sum
        (fun k => S (2 * u + 1) (2 * k) * S (2 * d) (2 * k) +
                  S (2 * u + 1) (2 * k + 1) * S (2 * d) (2 * k + 1)) =
        ((Finset.range d).erase u).sum (fun k => - 2 * sign u k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : u ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [hS_oe u hu k hkd hne, hS_2d_e k hkd, hS_oo u hu k hkd hne, hS_2d_o k hkd]; ring
    have hRu : (Finset.range d).sum (fun k => sign u k) =
        ((Finset.range d).erase u).sum (fun k => sign u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)]
      have : sign u u = 0 := by simp [sign]
      rw [this, zero_add]
    rw [hself, hrest, ← Finset.mul_sum, hRu]; ring
  have hP_quad : ∀ u < d, ∀ v < d, u < v →
      (P (2 * u) (2 * v) + 1) ^ 2 + (P (2 * u) (2 * v + 1) + 1) ^ 2 +
      (P (2 * u + 1) (2 * v) + 1) ^ 2 + (P (2 * u + 1) (2 * v + 1) + 1) ^ 2 =
      16 * (1 + dot u v + (dot u v) ^ 2) := by
    intro u hu v hv huv
    have huv_ne : u ≠ v := ne_of_lt huv
    have hdot_split : dot u v =
        (((Finset.range d).erase u).erase v).sum (fun k => sign u k * sign v k) := by
      dsimp only [dot]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_range.mpr hv⟩)]
      simp [sign]
    have h00 : P (2 * u) (2 * v) + 1 = 2 + 2 * dot u v := by
      dsimp only [P]
      rw [sum_range_two_mul_add_one, hS_e_2d u hu, hS_e_2d v hv,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_range.mpr hv⟩)]
      have hku : S (2 * u) (2 * u) * S (2 * v) (2 * u) +
          S (2 * u) (2 * u + 1) * S (2 * v) (2 * u + 1) = sign u v := by
        have h0 : S (2 * u) (2 * u) = 0 := by simp [S]
        rw [h0, zero_mul, zero_add, hS_mate u hu, hS_eo v hv u hu huv_ne.symm, hsign_skew u v]; ring
      have hkv : S (2 * u) (2 * v) * S (2 * v) (2 * v) +
          S (2 * u) (2 * v + 1) * S (2 * v) (2 * v + 1) = - sign u v := by
        have h0 : S (2 * v) (2 * v) = 0 := by simp [S]
        rw [h0, mul_zero, zero_add, hS_eo u hu v hv huv_ne, hS_mate v hv]; ring
      have hrest : (((Finset.range d).erase u).erase v).sum
          (fun k => S (2 * u) (2 * k) * S (2 * v) (2 * k) +
                    S (2 * u) (2 * k + 1) * S (2 * v) (2 * k + 1)) =
          2 * dot u v := by
        rw [hdot_split, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkv_ne : v ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hku_ne : u ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        rw [hS_ee u hu k hkd hku_ne, hS_ee v hv k hkd hkv_ne,
            hS_eo u hu k hkd hku_ne, hS_eo v hv k hkd hkv_ne]; ring
      rw [hku, hkv, hrest]; ring
    have h11 : P (2 * u + 1) (2 * v + 1) + 1 = 2 + 2 * dot u v := by
      dsimp only [P]
      rw [sum_range_two_mul_add_one, hS_o_2d u hu, hS_o_2d v hv,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_range.mpr hv⟩)]
      have hku : S (2 * u + 1) (2 * u) * S (2 * v + 1) (2 * u) +
          S (2 * u + 1) (2 * u + 1) * S (2 * v + 1) (2 * u + 1) = - sign u v := by
        have h0 : S (2 * u + 1) (2 * u + 1) = 0 := by simp [S]
        rw [h0, zero_mul, add_zero, hS_mate' u hu, hS_oe v hv u hu huv_ne.symm, hsign_skew u v]; ring
      have hkv : S (2 * u + 1) (2 * v) * S (2 * v + 1) (2 * v) +
          S (2 * u + 1) (2 * v + 1) * S (2 * v + 1) (2 * v + 1) = sign u v := by
        have h0 : S (2 * v + 1) (2 * v + 1) = 0 := by simp [S]
        rw [h0, mul_zero, add_zero, hS_oe u hu v hv huv_ne, hS_mate' v hv]; ring
      have hrest : (((Finset.range d).erase u).erase v).sum
          (fun k => S (2 * u + 1) (2 * k) * S (2 * v + 1) (2 * k) +
                    S (2 * u + 1) (2 * k + 1) * S (2 * v + 1) (2 * k + 1)) =
          2 * dot u v := by
        rw [hdot_split, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkv_ne : v ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hku_ne : u ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        rw [hS_oe u hu k hkd hku_ne, hS_oe v hv k hkd hkv_ne,
            hS_oo u hu k hkd hku_ne, hS_oo v hv k hkd hkv_ne]; ring
      rw [hku, hkv, hrest]; ring
    have h01 : P (2 * u) (2 * v + 1) + 1 = - 2 * sign u v - 2 * dot u v := by
      dsimp only [P]
      rw [sum_range_two_mul_add_one, hS_e_2d u hu, hS_o_2d v hv,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_range.mpr hv⟩)]
      have hku : S (2 * u) (2 * u) * S (2 * v + 1) (2 * u) +
          S (2 * u) (2 * u + 1) * S (2 * v + 1) (2 * u + 1) = - sign u v := by
        have h0 : S (2 * u) (2 * u) = 0 := by simp [S]
        rw [h0, zero_mul, zero_add, hS_mate u hu, hS_oo v hv u hu huv_ne.symm, hsign_skew u v]; ring
      have hkv : S (2 * u) (2 * v) * S (2 * v + 1) (2 * v) +
          S (2 * u) (2 * v + 1) * S (2 * v + 1) (2 * v + 1) = - sign u v := by
        have h0 : S (2 * v + 1) (2 * v + 1) = 0 := by simp [S]
        rw [h0, mul_zero, add_zero, hS_ee u hu v hv huv_ne, hS_mate' v hv]; ring
      have hrest : (((Finset.range d).erase u).erase v).sum
          (fun k => S (2 * u) (2 * k) * S (2 * v + 1) (2 * k) +
                    S (2 * u) (2 * k + 1) * S (2 * v + 1) (2 * k + 1)) =
          - 2 * dot u v := by
        rw [hdot_split, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkv_ne : v ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hku_ne : u ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        rw [hS_ee u hu k hkd hku_ne, hS_oe v hv k hkd hkv_ne,
            hS_eo u hu k hkd hku_ne, hS_oo v hv k hkd hkv_ne]; ring
      rw [hku, hkv, hrest]; ring
    have h10 : P (2 * u + 1) (2 * v) + 1 = 2 * sign u v - 2 * dot u v := by
      dsimp only [P]
      rw [sum_range_two_mul_add_one, hS_o_2d u hu, hS_e_2d v hv,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_range.mpr hv⟩)]
      have hku : S (2 * u + 1) (2 * u) * S (2 * v) (2 * u) +
          S (2 * u + 1) (2 * u + 1) * S (2 * v) (2 * u + 1) = sign u v := by
        have h0 : S (2 * u + 1) (2 * u + 1) = 0 := by simp [S]
        rw [h0, zero_mul, add_zero, hS_mate' u hu, hS_ee v hv u hu huv_ne.symm, hsign_skew u v]; ring
      have hkv : S (2 * u + 1) (2 * v) * S (2 * v) (2 * v) +
          S (2 * u + 1) (2 * v + 1) * S (2 * v) (2 * v + 1) = sign u v := by
        have h0 : S (2 * v) (2 * v) = 0 := by simp [S]
        rw [h0, mul_zero, zero_add, hS_oo u hu v hv huv_ne, hS_mate v hv]; ring
      have hrest : (((Finset.range d).erase u).erase v).sum
          (fun k => S (2 * u + 1) (2 * k) * S (2 * v) (2 * k) +
                    S (2 * u + 1) (2 * k + 1) * S (2 * v) (2 * k + 1)) =
          - 2 * dot u v := by
        rw [hdot_split, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkv_ne : v ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hku_ne : u ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        rw [hS_oe u hu k hkd hku_ne, hS_ee v hv k hkd hkv_ne,
            hS_oo u hu k hkd hku_ne, hS_eo v hv k hkd hkv_ne]; ring
      rw [hku, hkv, hrest]; ring
    have hsq := hsign_sq u v huv_ne
    rw [h00, h11, h01, h10]
    nlinarith

  have hsum_R_sq : (Finset.range d).sum (fun u => (R u) ^ 2) =
      (d : ℤ) * ((d : ℤ) - 1) + 2 * pairs.sum (fun p => dot p.1 p.2) := by
    have h1 : (Finset.range d).sum (fun u => (R u) ^ 2) =
        ((Finset.range d) ×ˢ (Finset.range d)).sum (fun p => dot p.1 p.2) := by
      have hcol_sq : ∀ k : ℕ, ((Finset.range d).sum (fun u => sign u k)) ^ 2 = (R k) ^ 2 := by
        intro k
        have hneg : (Finset.range d).sum (fun u => sign u k) = - R k := by
          dsimp only [R]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun u _ => hsign_skew k u
        rw [hneg]; ring
      calc (Finset.range d).sum (fun u => (R u) ^ 2)
          = (Finset.range d).sum (fun k => ((Finset.range d).sum (fun u => sign u k)) ^ 2) :=
            Finset.sum_congr rfl fun k _ => (hcol_sq k).symm
        _ = (Finset.range d).sum (fun k =>
              (Finset.range d).sum (fun u => (Finset.range d).sum (fun v => sign u k * sign v k))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
        _ = (Finset.range d).sum (fun u => (Finset.range d).sum (fun v => dot u v)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
        _ = ((Finset.range d) ×ˢ (Finset.range d)).sum (fun p => dot p.1 p.2) := by
            rw [Finset.sum_product]
    rw [h1]
    let Slt := ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 < p.2)
    let Sgt := ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.2 < p.1)
    let Seq := ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 = p.2)
    have hpart : (Finset.range d) ×ˢ (Finset.range d) = Seq ∪ (Slt ∪ Sgt) := by
      ext ⟨a, b⟩
      simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h; rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inl ⟨h, heq⟩
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hd2 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
    have hdot_diag : ∀ u ∈ Finset.range d, dot u u = (d : ℤ) - 1 := by
      intro u hu
      dsimp only [dot]
      rw [← Finset.add_sum_erase _ _ hu]
      have h0 : sign u u * sign u u = 0 := by simp [sign]
      rw [h0, zero_add]
      have hrest : ((Finset.range d).erase u).sum (fun k => sign u k * sign u k) =
          ((Finset.range d).erase u).sum (fun _ => (1 : ℤ)) :=
        Finset.sum_congr rfl fun k hk => hsign_sq u k (Finset.mem_erase.mp hk).1.symm
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hu, Finset.card_range, nsmul_eq_mul, mul_one]
      omega
    have hSeq : Seq.sum (fun p => dot p.1 p.2) = (d : ℤ) * ((d : ℤ) - 1) := by
      have hbij : Seq.sum (fun p => dot p.1 p.2) = (Finset.range d).sum (fun u => dot u u) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 h
          have e1 := (Finset.mem_filter.mp hp1).2
          have e2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext h (e1.symm.trans (h.trans e2))
        · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
        · intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [hbij, Finset.sum_congr rfl hdot_diag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hSgt : Sgt.sum (fun p => dot p.1 p.2) = Slt.sum (fun p => dot p.1 p.2) := by
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ h; exact Prod.swap_injective h
      · intro p hp
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.swap, by simp [Sgt, hp], Prod.swap_swap p⟩
      · intro p _; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hSeq, hSgt]
    ring

  have hsum_P_sq :
      (((Finset.range (2 * d + 1)) ×ˢ (Finset.range (2 * d + 1))).filter (fun p => p.1 < p.2)).sum
        (fun p => (P p.1 p.2 + 1) ^ 2) =
      4 * (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1) +
      16 * pairs.sum (fun p => (dot p.1 p.2 + 1) ^ 2) := by
    rw [sum_pairs_two_mul_add_one d (fun x y => (P x y + 1) ^ 2)]
    have h1 : (Finset.range d).sum (fun u => (P (2 * u) (2 * u + 1) + 1) ^ 2) =
        4 * (d : ℤ) * ((d : ℤ) - 1) ^ 2 := by
      have : (Finset.range d).sum (fun u => (P (2 * u) (2 * u + 1) + 1) ^ 2) =
          (Finset.range d).sum (fun _ => (2 - 2 * (d : ℤ)) ^ 2) :=
        Finset.sum_congr rfl fun u hu => by rw [hP_mate u (Finset.mem_range.mp hu)]
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h2 : (Finset.range d).sum (fun u =>
          (P (2 * u) (2 * d) + 1) ^ 2 + (P (2 * u + 1) (2 * d) + 1) ^ 2) =
        8 * (d : ℤ) * ((d : ℤ) - 1) + 16 * pairs.sum (fun p => dot p.1 p.2) := by
      have : (Finset.range d).sum (fun u =>
            (P (2 * u) (2 * d) + 1) ^ 2 + (P (2 * u + 1) (2 * d) + 1) ^ 2) =
          8 * (Finset.range d).sum (fun u => (R u) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hud : u < d := Finset.mem_range.mp hu
        rw [hP_s0 u hud, hP_s1 u hud]; ring
      rw [this, hsum_R_sq]; ring
    have h3 : pairs.sum (fun p =>
          (P (2 * p.1) (2 * p.2) + 1) ^ 2 + (P (2 * p.1) (2 * p.2 + 1) + 1) ^ 2 +
          (P (2 * p.1 + 1) (2 * p.2) + 1) ^ 2 + (P (2 * p.1 + 1) (2 * p.2 + 1) + 1) ^ 2) =
        pairs.sum (fun p => 16 * (1 + dot p.1 p.2 + (dot p.1 p.2) ^ 2)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact hP_quad p.1 hp.1.1 p.2 hp.1.2 hp.2
    rw [h1, h2, h3]
    have h4 : 16 * pairs.sum (fun p => dot p.1 p.2) +
        pairs.sum (fun p => 16 * (1 + dot p.1 p.2 + (dot p.1 p.2) ^ 2)) =
        16 * pairs.sum (fun p => (dot p.1 p.2 + 1) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    linarith
  refine ⟨hvalid_M, F, hnear_F, ?_⟩
  have h16_final : 16 * (F.card : ℤ) =
      16 * (n.choose 2 : ℤ) * (t : ℤ) * ((t : ℤ) + 1) +
      4 * (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1) +
      16 * pairs.sum (fun p => (dot p.1 p.2 + 1) ^ 2) := by
    rw [h16_C4, hsum_P_sq]; ring
  have hdiv4 : 4 * (d * (d - 1) * (d + 1) / 4) = d * (d - 1) * (d + 1) := by
    have : d * (d - 1) * (d + 1) = 4 * (d * t * (t + 1)) := by
      have h1 : d - 1 = 2 * t := by omega
      have h2 : d + 1 = 2 * (t + 1) := by omega
      rw [h1, h2]; ring
    omega
  have hdiv4_z : 4 * (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1) =
      16 * ((d * (d - 1) * (d + 1) / 4 : ℕ) : ℤ) := by
    set q := d * (d - 1) * (d + 1) / 4
    have hq : 4 * q = d * (d - 1) * (d + 1) := hdiv4
    have hd1 : 1 ≤ d := by omega
    zify [hd1] at hq
    linarith
  have hnatAbs_sq : ∀ p : ℕ × ℕ, (((dot p.1 p.2 + 1).natAbs ^ 2 : ℕ) : ℤ) = (dot p.1 p.2 + 1) ^ 2 := by
    intro p
    simp
  have hsum_cast : ((pairs.sum (fun p => (dot p.1 p.2 + 1).natAbs ^ 2) : ℕ) : ℤ) =
      pairs.sum (fun p => (dot p.1 p.2 + 1) ^ 2) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => hnatAbs_sq p
  have hfinal_z : (F.card : ℤ) =
      (((n.choose 2) * t * (t + 1) + d * (d - 1) * (d + 1) / 4 +
        pairs.sum (fun p => (dot p.1 p.2 + 1).natAbs ^ 2) : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hsum_cast]
    linarith
  exact Int.ofNat.inj hfinal_z

end LiftedSigns



section HardBanks

private def pairsOf (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range d) ×ˢ (Finset.range d)).filter (fun p => p.1 < p.2)

private lemma pairsOf_card (d : ℕ) : (pairsOf d).card = d.choose 2 := by
  induction d with
  | zero => simp [pairsOf]
  | succ m ih =>
    have hsum : (((pairsOf (m + 1)).card : ℤ)) = ((pairsOf m).card : ℤ) + (m : ℤ) := by
      have := sum_pairs_succ m (fun _ _ => (1 : ℤ))
      simpa [pairsOf, Finset.sum_const, nsmul_eq_mul] using this
    have hnat : (pairsOf (m + 1)).card = (pairsOf m).card + m := by omega
    rw [hnat, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private abbrev posD (D : Finset (ℕ × ℕ)) (u v : ℕ) : Prop :=
  if u < v then (u, v) ∈ D else (v, u) ∉ D

private def signD (D : Finset (ℕ × ℕ)) (u v : ℕ) : ℤ :=
  if u = v then 0 else if posD D u v then 1 else -1

private abbrev edgeD (n : ℕ) (D : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  if x = n - 1 then y % 2 = 0 else if y = n - 1 then x % 2 = 1 else
  if x / 2 = y / 2 then x % 2 = 0 ∧ y % 2 = 1 else
    ((x % 2 = y % 2) ↔ posD D (x / 2) (y / 2))

private abbrev bankA (n : ℕ) (D : Finset (ℕ × ℕ)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j = i ∨ edgeD n D i.val j.val)

private def dotD (d : ℕ) (D : Finset (ℕ × ℕ)) (u v : ℕ) : ℤ :=
  (Finset.range d).sum (fun k => signD D u k * signD D v k)

private def excessD (d : ℕ) (D : Finset (ℕ × ℕ)) : ℕ :=
  d * (d - 1) * (d + 1) / 4 + (pairsOf d).sum (fun p => (dotD d D p.1 p.2 + 1).natAbs ^ 2)

private lemma mem_bankA_even {n d : ℕ} (hn : n = 2 * d + 1) (D : Finset (ℕ × ℕ))
    {p : ℕ × ℕ} (hp : p ∈ pairsOf d) :
    (⟨2 * p.2, by
      simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      omega⟩ : Fin n) ∈
      bankA n D ⟨2 * p.1, by
        simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        omega⟩ ↔ p ∈ D := by
  simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  rcases hp with ⟨⟨hp1, hp2⟩, hlt⟩
  simp only [bankA, Finset.mem_filter, Finset.mem_univ, true_and, edgeD, posD]
  have hne : (⟨2 * p.2, by omega⟩ : Fin n) ≠ ⟨2 * p.1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h1 : 2 * p.1 ≠ n - 1 := by omega
  have h2 : 2 * p.2 ≠ n - 1 := by omega
  have hd1 : (2 * p.1) / 2 = p.1 := by omega
  have hd2 : (2 * p.2) / 2 = p.2 := by omega
  have hm1 : (2 * p.1) % 2 = 0 := by omega
  have hm2 : (2 * p.2) % 2 = 0 := by omega
  have hne_p : p.1 ≠ p.2 := by omega
  simp [hne, h1, h2, hd1, hd2, hne_p, hm1, hm2, hlt]

private lemma bankA_injOn {n d : ℕ} (hn : n = 2 * d + 1) :
    Set.InjOn (bankA n) ((pairsOf d).powerset : Set (Finset (ℕ × ℕ))) := by
  intro D1 hD1 D2 hD2 hEq
  have h1 : D1 ⊆ pairsOf d := Finset.mem_powerset.mp hD1
  have h2 : D2 ⊆ pairsOf d := Finset.mem_powerset.mp hD2
  ext p
  by_cases hp : p ∈ pairsOf d
  · have hlt : p.1 < d ∧ p.2 < d ∧ p.1 < p.2 := by
      simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    have hi : 2 * p.1 < n := by omega
    have hj : 2 * p.2 < n := by omega
    have hev1 := mem_bankA_even hn D1 hp
    have hev2 := mem_bankA_even hn D2 hp
    have hrow : bankA n D1 ⟨2 * p.1, hi⟩ = bankA n D2 ⟨2 * p.1, hi⟩ :=
      congrFun hEq ⟨2 * p.1, hi⟩
    rw [← hev1, ← hev2, hrow]
  · exact ⟨fun hx => absurd (h1 hx) hp, fun hx => absurd (h2 hx) hp⟩

private def ordPair (a b : ℕ) : ℕ × ℕ :=
  if a < b then (a, b) else (b, a)

private lemma ordPair_mem_pairsOf {d a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    ordPair a b ∈ pairsOf d := by
  simp only [ordPair, pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  split_ifs with h <;> exact ⟨⟨by omega, by omega⟩, by omega⟩

private def flipPair (q : ℕ × ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  if q ∈ D then D.erase q else insert q D

private lemma flipPair_invol (q : ℕ × ℕ) (D : Finset (ℕ × ℕ)) :
    flipPair q (flipPair q D) = D := by
  unfold flipPair
  by_cases h : q ∈ D
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

private lemma flipPair_mem_powerset {d : ℕ} {q : ℕ × ℕ} (hq : q ∈ pairsOf d)
    {D : Finset (ℕ × ℕ)} (hD : D ∈ (pairsOf d).powerset) :
    flipPair q D ∈ (pairsOf d).powerset := by
  rw [Finset.mem_powerset] at hD ⊢
  unfold flipPair
  split_ifs with h
  · exact Finset.Subset.trans (Finset.erase_subset q D) hD
  · exact Finset.insert_subset_iff.mpr ⟨hq, hD⟩

private lemma signD_flipPair_eq {q : ℕ × ℕ} {D : Finset (ℕ × ℕ)} {a b : ℕ}
    (hab : a ≠ b) (hord : ordPair a b = q) :
    signD (flipPair q D) a b = - signD D a b := by
  unfold signD posD flipPair
  rw [if_neg hab, if_neg hab]
  unfold ordPair at hord
  by_cases hlt : a < b
  · rw [if_pos hlt] at hord
    subst hord
    by_cases hmem : (a, b) ∈ D
    · simp [hlt, hmem]
    · simp [hlt, hmem]
  · rw [if_neg hlt] at hord
    subst hord
    by_cases hmem : (b, a) ∈ D
    · simp [hlt, hmem]
    · simp [hlt, hmem]

private lemma signD_flipPair_ne {q : ℕ × ℕ} {D : Finset (ℕ × ℕ)} {a b : ℕ}
    (hab : a ≠ b) (hord : ordPair a b ≠ q) :
    signD (flipPair q D) a b = signD D a b := by
  unfold signD posD flipPair
  rw [if_neg hab, if_neg hab]
  unfold ordPair at hord
  by_cases hlt : a < b
  · rw [if_pos hlt] at hord
    by_cases hmem : q ∈ D
    · simp [hlt, hmem, Finset.mem_erase, hord]
    · simp [hlt, hmem, Finset.mem_insert, hord]
  · rw [if_neg hlt] at hord
    by_cases hmem : q ∈ D
    · simp [hlt, hmem, Finset.mem_erase, hord]
    · simp [hlt, hmem, Finset.mem_insert, hord]

private lemma signD_sq_one {D : Finset (ℕ × ℕ)} {a b : ℕ} (hab : a ≠ b) :
    signD D a b * signD D a b = 1 := by
  unfold signD
  rw [if_neg hab]
  split_ifs <;> norm_num

private lemma sum_powerset_eq_zero_of_flip {d : ℕ} {q : ℕ × ℕ} (hq : q ∈ pairsOf d)
    (f : Finset (ℕ × ℕ) → ℤ)
    (hf : ∀ D ∈ (pairsOf d).powerset, f (flipPair q D) = - f D) :
    ((pairsOf d).powerset).sum f = 0 := by
  have hbij : ((pairsOf d).powerset).sum f =
      ((pairsOf d).powerset).sum (fun D => f (flipPair q D)) := by
    refine Finset.sum_bij (fun D _ => flipPair q D) ?_ ?_ ?_ ?_
    · intro D hD; exact flipPair_mem_powerset hq hD
    · intro D1 _ D2 _ h
      have := congrArg (flipPair q) h
      rwa [flipPair_invol, flipPair_invol] at this
    · intro D hD
      exact ⟨flipPair q D, flipPair_mem_powerset hq hD, flipPair_invol q D⟩
    · intro D _; exact (congrArg f (flipPair_invol q D)).symm
  have hneg : ((pairsOf d).powerset).sum (fun D => f (flipPair q D)) =
      - ((pairsOf d).powerset).sum f := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun D hD => hf D hD
  linarith

private lemma ordPair_ne_of_left {a b c d' : ℕ} (hab : a ≠ b) (hcd : c ≠ d')
    (h1 : a ≠ c) (h2 : a ≠ d') : ordPair a b ≠ ordPair c d' := by
  unfold ordPair
  split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega

private lemma ordPair_ne_of_right {a b c d' : ℕ} (hab : a ≠ b) (hcd : c ≠ d')
    (h1 : b ≠ c) (h2 : b ≠ d') : ordPair a b ≠ ordPair c d' := by
  unfold ordPair
  split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> omega

private lemma sum_dotD_add_one_sq {d u v : ℕ} (hu : u < d) (hv : v < d) (huv : u < v) :
    ((pairsOf d).powerset).sum (fun D => (dotD d D u v + 1) ^ 2) =
      (2 ^ (pairsOf d).card : ℤ) * ((d : ℤ) - 1) := by
  set P := (pairsOf d).powerset
  set R := ((Finset.range d).erase u).erase v
  have hcardP : (P.card : ℤ) = (2 ^ (pairsOf d).card : ℤ) := by
    simp [P, Finset.card_powerset]
  have hcardR : (R.card : ℤ) = (d : ℤ) - 2 := by
    have hv_mem : v ∈ (Finset.range d).erase u :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hv⟩
    have hu_mem : u ∈ Finset.range d := Finset.mem_range.mpr hu
    have hr : R.card = d - 2 := by
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem, Finset.card_range]
      omega
    have hd2 : 2 ≤ d := by omega
    rw [hr]
    omega
  have hdot_eq : ∀ D, dotD d D u v = R.sum (fun k => signD D u k * signD D v k) := by
    intro D
    dsimp only [dotD, R]
    have hu_mem : u ∈ Finset.range d := Finset.mem_range.mpr hu
    have hv_mem : v ∈ (Finset.range d).erase u :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hv⟩
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
    have h0u : signD D u u = 0 := by simp [signD]
    have h0v : signD D v v = 0 := by simp [signD]
    rw [h0u, h0v, zero_mul, mul_zero, zero_add, zero_add]
  have hlin : P.sum (fun D => dotD d D u v) = 0 := by
    calc P.sum (fun D => dotD d D u v)
        = P.sum (fun D => R.sum (fun k => signD D u k * signD D v k)) :=
          Finset.sum_congr rfl fun D _ => hdot_eq D
      _ = R.sum (fun k => P.sum (fun D => signD D u k * signD D v k)) := Finset.sum_comm
      _ = R.sum (fun _ => (0 : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
          have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkd : k < d := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
          have hq : ordPair u k ∈ pairsOf d := ordPair_mem_pairsOf hu hkd hku.symm
          refine sum_powerset_eq_zero_of_flip hq _ fun D _ => ?_
          have h1 := signD_flipPair_eq (q := ordPair u k) (D := D) hku.symm rfl
          have hne : ordPair v k ≠ ordPair u k :=
            ordPair_ne_of_left hkv.symm hku.symm (by omega) hkv.symm
          have h2 := signD_flipPair_ne (q := ordPair u k) (D := D) hkv.symm hne
          rw [h1, h2]; ring
      _ = 0 := by simp
  have hquad : P.sum (fun D => (dotD d D u v) ^ 2) = (2 ^ (pairsOf d).card : ℤ) * ((d : ℤ) - 2) := by
    have hsq_exp : ∀ D, (dotD d D u v) ^ 2 =
        R.sum (fun k1 => R.sum (fun k2 =>
          (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2))) := by
      intro D
      rw [hdot_eq D, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
    calc P.sum (fun D => (dotD d D u v) ^ 2)
        = P.sum (fun D => R.sum (fun k1 => R.sum (fun k2 =>
            (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2)))) :=
          Finset.sum_congr rfl fun D _ => hsq_exp D
      _ = R.sum (fun k1 => P.sum (fun D => R.sum (fun k2 =>
            (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2)))) := Finset.sum_comm
      _ = R.sum (fun k1 => R.sum (fun k2 => P.sum (fun D =>
            (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2)))) := by
          refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      _ = R.sum (fun _ => (2 ^ (pairsOf d).card : ℤ)) := by
          refine Finset.sum_congr rfl fun k1 hk1 => ?_
          have hk1v : k1 ≠ v := (Finset.mem_erase.mp hk1).1
          have hk1u : k1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk1).2).1
          have hk1d : k1 < d :=
            Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk1).2).2
          rw [← Finset.add_sum_erase _ _ hk1]
          have hdiag : P.sum (fun D =>
              (signD D u k1 * signD D v k1) * (signD D u k1 * signD D v k1)) =
              (2 ^ (pairsOf d).card : ℤ) := by
            have h1 : ∀ D, (signD D u k1 * signD D v k1) * (signD D u k1 * signD D v k1) = 1 := by
              intro D
              have ha := signD_sq_one (D := D) hk1u.symm
              have hb := signD_sq_one (D := D) hk1v.symm
              calc (signD D u k1 * signD D v k1) * (signD D u k1 * signD D v k1)
                  = (signD D u k1 * signD D u k1) * (signD D v k1 * signD D v k1) := by ring
                _ = 1 * 1 := by rw [ha, hb]
                _ = 1 := by ring
            rw [Finset.sum_congr rfl fun D _ => h1 D, Finset.sum_const, nsmul_eq_mul, mul_one, hcardP]
          have hoff : (R.erase k1).sum (fun k2 => P.sum (fun D =>
              (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2))) = 0 := by
            have hzero : ∀ k2 ∈ R.erase k1, P.sum (fun D =>
                (signD D u k1 * signD D v k1) * (signD D u k2 * signD D v k2)) = 0 := by
              intro k2 hk2
              have hk21 : k2 ≠ k1 := (Finset.mem_erase.mp hk2).1
              have hk2R : k2 ∈ R := (Finset.mem_erase.mp hk2).2
              have hk2v : k2 ≠ v := (Finset.mem_erase.mp hk2R).1
              have hk2u : k2 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk2R).2).1
              have hq : ordPair u k1 ∈ pairsOf d := ordPair_mem_pairsOf hu hk1d hk1u.symm
              refine sum_powerset_eq_zero_of_flip hq _ fun D _ => ?_
              have h1 := signD_flipPair_eq (q := ordPair u k1) (D := D) hk1u.symm rfl
              have h2 := signD_flipPair_ne (q := ordPair u k1) (D := D) hk1v.symm
                (ordPair_ne_of_left hk1v.symm hk1u.symm (by omega) hk1v.symm)
              have h3 := signD_flipPair_ne (q := ordPair u k1) (D := D) hk2u.symm
                (ordPair_ne_of_right hk2u.symm hk1u.symm hk2u hk21)
              have h4 := signD_flipPair_ne (q := ordPair u k1) (D := D) hk2v.symm
                (ordPair_ne_of_right hk2v.symm hk1u.symm hk2u hk21)
              rw [h1, h2, h3, h4]; ring
            rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
          rw [hdiag, hoff, add_zero]
      _ = (2 ^ (pairsOf d).card : ℤ) * ((d : ℤ) - 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardR]; ring
  have hexp : P.sum (fun D => (dotD d D u v + 1) ^ 2) =
      P.sum (fun D => (dotD d D u v) ^ 2) + 2 * P.sum (fun D => dotD d D u v) +
      P.sum (fun _ => (1 : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun D _ => by ring
  have hone : P.sum (fun _ => (1 : ℤ)) = (2 ^ (pairsOf d).card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardP]
  rw [hexp, hquad, hlin, hone]
  ring

private lemma two_mul_choose_two_odd (t : ℕ) :
    2 * (2 * t + 1).choose 2 = (2 * t + 1) * (2 * t) := by
  rw [Nat.choose_two_right]
  have hsub : 2 * t + 1 - 1 = 2 * t := by omega
  rw [hsub]
  have heven : 2 ∣ (2 * t + 1) * (2 * t) := ⟨(2 * t + 1) * t, by ring⟩
  exact Nat.mul_div_cancel' heven

private lemma two_mul_sum_excessD {t : ℕ} (ht : 1 ≤ t) :
    let d := 2 * t + 1
    let bits := d.choose 2
    let cap := d * (d - 1) * (3 * d - 1) / 2
    2 * ((pairsOf d).powerset).sum (fun D => excessD d D) = 2 ^ bits * cap := by
  intro d bits cap
  set P := (pairsOf d).powerset
  have hcards : (pairsOf d).card = bits := pairsOf_card d
  have hcardP : P.card = 2 ^ bits := by
    rw [Finset.card_powerset, hcards]
  have hd_ge : 3 ≤ d := by omega
  have hdiv4 : 4 * (d * (d - 1) * (d + 1) / 4) = d * (d - 1) * (d + 1) := by
    have hmul : d * (d - 1) * (d + 1) = 4 * (d * t * (t + 1)) := by
      have h1 : d - 1 = 2 * t := by omega
      have h2 : d + 1 = 2 * (t + 1) := by omega
      rw [h1, h2]; ring
    omega
  have hdiv2 : 2 * cap = d * (d - 1) * (3 * d - 1) := by
    have hmul : d * (d - 1) * (3 * d - 1) = 2 * (d * t * (3 * d - 1)) := by
      have h1 : d - 1 = 2 * t := by omega
      rw [h1]; ring
    dsimp only [cap]
    omega
  have h2bits : 2 * bits = d * (d - 1) := by
    have h1 : d - 1 = 2 * t := by omega
    rw [h1]
    exact two_mul_choose_two_odd t
  have hsum_z : (4 : ℤ) * ((P.sum (fun D => excessD d D) : ℕ) : ℤ) =
      (2 ^ bits : ℤ) * (2 * (cap : ℤ)) := by
    have hex_z : ∀ D, ((excessD d D : ℕ) : ℤ) =
        ((d * (d - 1) * (d + 1) / 4 : ℕ) : ℤ) +
        (pairsOf d).sum (fun p => (dotD d D p.1 p.2 + 1) ^ 2) := by
      intro D
      dsimp only [excessD]
      rw [Nat.cast_add, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by simp
    rw [Nat.cast_sum, Finset.sum_congr rfl fun D _ => hex_z D, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcardP, Finset.sum_comm]
    have hpair_sum : (pairsOf d).sum (fun p => P.sum (fun D => (dotD d D p.1 p.2 + 1) ^ 2)) =
        (bits : ℤ) * ((2 ^ bits : ℤ) * ((d : ℤ) - 1)) := by
      have hcongr : (pairsOf d).sum (fun p => P.sum (fun D => (dotD d D p.1 p.2 + 1) ^ 2)) =
          (pairsOf d).sum (fun _ => (2 ^ bits : ℤ) * ((d : ℤ) - 1)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [sum_dotD_add_one_sq hp.1.1 hp.1.2 hp.2, hcards]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcards]
    rw [hpair_sum]
    have hd1 : 1 ≤ d := by omega
    have hdiv4_z : (4 : ℤ) * ((d * (d - 1) * (d + 1) / 4 : ℕ) : ℤ) =
        (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
      set q := d * (d - 1) * (d + 1) / 4
      have hq : 4 * q = d * (d - 1) * (d + 1) := hdiv4
      zify [hd1] at hq
      linarith
    have hdiv2_z : (2 : ℤ) * (cap : ℤ) = (d : ℤ) * ((d : ℤ) - 1) * (3 * (d : ℤ) - 1) := by
      set q2 := cap
      have hq2 : 2 * q2 = d * (d - 1) * (3 * d - 1) := hdiv2
      have hd3 : 1 ≤ 3 * d := by omega
      zify [hd1, hd3] at hq2
      linarith
    have h2bits_z : (2 : ℤ) * (bits : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
      zify [hd1] at h2bits
      linarith
    rw [hdiv2_z]
    calc (4 : ℤ) * ((2 ^ bits : ℤ) * ((d * (d - 1) * (d + 1) / 4 : ℕ) : ℤ) +
            (bits : ℤ) * ((2 ^ bits : ℤ) * ((d : ℤ) - 1)))
        = (2 ^ bits : ℤ) * ((4 : ℤ) * ((d * (d - 1) * (d + 1) / 4 : ℕ) : ℤ)) +
          (2 ^ bits : ℤ) * (2 * ((2 : ℤ) * (bits : ℤ)) * ((d : ℤ) - 1)) := by ring
      _ = (2 ^ bits : ℤ) * ((d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1)) +
          (2 ^ bits : ℤ) * (2 * ((d : ℤ) * ((d : ℤ) - 1)) * ((d : ℤ) - 1)) := by
          rw [hdiv4_z, h2bits_z]
      _ = (2 ^ bits : ℤ) * ((d : ℤ) * ((d : ℤ) - 1) * (3 * (d : ℤ) - 1)) := by ring
  have h2z : (2 : ℤ) * ((P.sum (fun D => excessD d D) : ℕ) : ℤ) = (2 ^ bits : ℤ) * (cap : ℤ) := by
    linarith
  exact Int.ofNat.inj (by simpa [Nat.cast_mul, Nat.cast_pow] using h2z)

private lemma card_low_excess {t : ℕ} (ht : 1 ≤ t) (hbits : 2 ≤ (2 * t + 1).choose 2) :
    let d := 2 * t + 1
    let bits := d.choose 2
    let cap := d * (d - 1) * (3 * d - 1) / 2
    2 ^ (bits - 1) ≤ ((pairsOf d).powerset.filter (fun D => excessD d D ≤ cap)).card := by
  intro d bits cap
  set P := (pairsOf d).powerset
  set Plow := P.filter (fun D => excessD d D ≤ cap)
  set Phigh := P.filter (fun D => ¬ (excessD d D ≤ cap))
  have hsum_eq : 2 * P.sum (fun D => excessD d D) = 2 ^ bits * cap := two_mul_sum_excessD ht
  have hsplit : Plow.card + Phigh.card = 2 ^ bits := by
    have hdisj : Disjoint Plow Phigh := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Plow ∪ Phigh = P := by
      ext D
      simp only [Plow, Phigh, Finset.mem_union, Finset.mem_filter]
      by_cases h : excessD d D ≤ cap <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset, pairsOf_card]
  have hhigh_le : Phigh.card * (cap + 1) ≤ P.sum (fun D => excessD d D) := by
    calc Phigh.card * (cap + 1)
        = Phigh.sum (fun _ => cap + 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ Phigh.sum (fun D => excessD d D) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hgt := (Finset.mem_filter.mp hD).2
          omega
      _ ≤ P.sum (fun D => excessD d D) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcap_pos : 1 ≤ cap := by
    have h1 : d - 1 = 2 * t := by omega
    have h2 : 3 * d - 1 = 6 * t + 2 := by omega
    have hprod : 48 ≤ d * (d - 1) * (3 * d - 1) := by
      rw [h1, h2]
      have hd_eq : d = 2 * t + 1 := rfl
      rw [hd_eq]
      calc 48 = 3 * 2 * 8 := by decide
        _ ≤ (2 * t + 1) * (2 * t) * (6 * t + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    dsimp only [cap]
    omega
  have h2high : 2 * Phigh.card ≤ 2 ^ bits := by
    have hmul : 2 * Phigh.card * (cap + 1) ≤ 2 ^ bits * cap := by
      calc 2 * Phigh.card * (cap + 1)
          = 2 * (Phigh.card * (cap + 1)) := by ring
        _ ≤ 2 * P.sum (fun D => excessD d D) := Nat.mul_le_mul_left 2 hhigh_le
        _ = 2 ^ bits * cap := hsum_eq
    nlinarith
  have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    have hb2 : 2 ≤ bits := hbits
    have hb1 : bits = (bits - 1) + 1 := by omega
    conv_lhs => rw [hb1, pow_succ]
    ring
  omega

private def xorSet {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

private lemma mem_xorSet {α : Type*} [DecidableEq α] (A B : Finset α) (x : α) :
    x ∈ xorSet A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  simp [xorSet]

private lemma xorSet_invol {α : Type*} [DecidableEq α] (A B : Finset α) :
    xorSet (xorSet A B) B = A := by
  ext x
  simp only [mem_xorSet]
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma xorSet_subset {α : Type*} [DecidableEq α] {s A B : Finset α}
    (hA : A ⊆ s) (hB : B ⊆ s) : xorSet A B ⊆ s := by
  intro x hx
  rw [mem_xorSet] at hx
  rcases hx with ⟨h, _⟩ | ⟨h, _⟩
  · exact hA h
  · exact hB h

private lemma card_ball_eq_card_low (s C0 : Finset (ℕ × ℕ)) (hC0 : C0 ⊆ s) (r : ℕ) :
    (s.powerset.filter (fun D => (xorSet D C0).card ≤ r)).card =
      (s.powerset.filter (fun E => E.card ≤ r)).card := by
  refine Finset.card_bij (fun D _ => xorSet D C0) ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    exact ⟨xorSet_subset hD.1 hC0, hD.2⟩
  · intro D1 _ D2 _ h
    have := congrArg (fun E => xorSet E C0) h
    rwa [xorSet_invol, xorSet_invol] at this
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    refine ⟨xorSet E C0, ?_, xorSet_invol E C0⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, xorSet_invol]
    exact ⟨xorSet_subset hE.1 hC0, hE.2⟩

private lemma sum_powerset_sixteen {α : Type*} [DecidableEq α] (s : Finset α) :
    s.powerset.sum (fun E => 16 ^ (s.card - E.card)) = 17 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.card_insert_of_notMem ha]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro E hE1 hE2
      rw [Finset.mem_image] at hE2
      rcases hE2 with ⟨E', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hE1 (Finset.mem_insert_self a E'))
    rw [Finset.sum_union hdisj]
    have hsum1 : s.powerset.sum (fun E => 16 ^ (s.card + 1 - E.card)) = 16 * 17 ^ s.card := by
      have hcongr : s.powerset.sum (fun E => 16 ^ (s.card + 1 - E.card)) =
          s.powerset.sum (fun E => 16 * 16 ^ (s.card - E.card)) := by
        refine Finset.sum_congr rfl fun E hE => ?_
        have hle : E.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
        have hsub : s.card + 1 - E.card = (s.card - E.card) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      rw [hcongr, ← Finset.mul_sum, ih]
    have hsum2 : (s.powerset.image (insert a)).sum (fun E => 16 ^ (s.card + 1 - E.card)) =
        17 ^ s.card := by
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
        intro E1 hE1 E2 hE2 hEq
        have ha1 : a ∉ E1 := fun h => ha (Finset.mem_powerset.mp hE1 h)
        have ha2 : a ∉ E2 := fun h => ha (Finset.mem_powerset.mp hE2 h)
        have := congrArg (fun T => T.erase a) hEq
        rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at this
      rw [Finset.sum_image hinj]
      have hcongr : s.powerset.sum (fun E => 16 ^ (s.card + 1 - (insert a E).card)) =
          s.powerset.sum (fun E => 16 ^ (s.card - E.card)) := by
        refine Finset.sum_congr rfl fun E hE => ?_
        have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
        rw [Finset.card_insert_of_notMem haE]
        have hsub : s.card + 1 - (E.card + 1) = s.card - E.card := by omega
        rw [hsub]
      rw [hcongr, ih]
    rw [hsum1, hsum2, pow_succ]
    ring

private lemma card_low_pow_eight_le (s : Finset (ℕ × ℕ)) (r : ℕ) (hr : 32 * r ≤ s.card) :
    (s.powerset.filter (fun E => E.card ≤ r)).card ^ 8 ≤ 2 ^ (2 * s.card) := by
  set F := s.powerset.filter (fun E => E.card ≤ r)
  have hball : F.card * 16 ^ (s.card - r) ≤ 17 ^ s.card := by
    calc F.card * 16 ^ (s.card - r)
        = F.sum (fun _ => 16 ^ (s.card - r)) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ F.sum (fun E => 16 ^ (s.card - E.card)) := by
          refine Finset.sum_le_sum fun E hE => ?_
          have hEr : E.card ≤ r := (Finset.mem_filter.mp hE).2
          exact Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)
      _ ≤ s.powerset.sum (fun E => 16 ^ (s.card - E.card)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 17 ^ s.card := sum_powerset_sixteen s
  have hpow8 : F.card ^ 8 * (16 ^ (s.card - r)) ^ 8 ≤ (17 ^ s.card) ^ 8 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hball 8
  have h17_le : (17 ^ s.card) ^ 8 ≤ 2 ^ (33 * s.card) := by
    have h17 : 17 ^ 8 ≤ 2 ^ 33 := by decide
    calc (17 ^ s.card) ^ 8
        = (17 ^ 8) ^ s.card := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 33) ^ s.card := Nat.pow_le_pow_left h17 s.card
      _ = 2 ^ (33 * s.card) := by rw [← pow_mul]
  have h16_ge : 2 ^ (31 * s.card) ≤ (16 ^ (s.card - r)) ^ 8 := by
    have h16 : (16 ^ (s.card - r)) ^ 8 = 2 ^ (32 * (s.card - r)) := by
      have h24 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [h24, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [h16]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmul : F.card ^ 8 * 2 ^ (31 * s.card) ≤ 2 ^ (2 * s.card) * 2 ^ (31 * s.card) := by
    calc F.card ^ 8 * 2 ^ (31 * s.card)
        ≤ F.card ^ 8 * (16 ^ (s.card - r)) ^ 8 := Nat.mul_le_mul_left _ h16_ge
      _ ≤ (17 ^ s.card) ^ 8 := hpow8
      _ ≤ 2 ^ (33 * s.card) := h17_le
      _ = 2 ^ (2 * s.card + 31 * s.card) := by congr 1; ring
      _ = 2 ^ (2 * s.card) * 2 ^ (31 * s.card) := pow_add 2 (2 * s.card) (31 * s.card)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 2))

private abbrev Desc (n d S : ℕ) :=
  Bool × (Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S)) ×
    (Fin d → Fin (2 * n + S))

private def evalSimAux {n S : ℕ}
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) : ∀ k, k ≤ S → List Bool
  | 0, _ => x
  | k + 1, hk =>
      let w := evalSimAux gates x k (Nat.le_of_succ_le hk)
      let g := gates ⟨k, hk⟩
      w ++ [g.1 (w.getD g.2.1.val false) (w.getD g.2.2.val false)]

private def evalDescGates {n S : ℕ}
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) : List Bool :=
  evalSimAux gates x S (le_refl S)

private lemma evalSimAux_len {n S : ℕ}
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) : ∀ k (hk : k ≤ S), (evalSimAux gates x k hk).length = x.length + k
  | 0, _ => by simp [evalSimAux]
  | k + 1, hk => by
    simp only [evalSimAux, List.length_append, List.length_singleton]
    rw [evalSimAux_len gates x k (Nat.le_of_succ_le hk)]
    omega

private lemma evalSimAux_prefix {n S : ℕ}
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) (k1 : ℕ) (hk1 : k1 ≤ S) (idx : ℕ) (hidx : idx < x.length + k1) :
    ∀ k2 (hk2 : k2 ≤ S), k1 ≤ k2 →
      (evalSimAux gates x k2 hk2).getD idx false = (evalSimAux gates x k1 hk1).getD idx false
  | 0, hk2, h12 => by
    have hk0 : k1 = 0 := by omega
    subst hk0
    rfl
  | k2 + 1, hk2, h12 => by
    by_cases heq : k1 = k2 + 1
    · subst heq; rfl
    · have hle : k1 ≤ k2 := by omega
      have hlen : idx < (evalSimAux gates x k2 (Nat.le_of_succ_le hk2)).length := by
        rw [evalSimAux_len]
        omega
      dsimp only [evalSimAux]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact evalSimAux_prefix gates x k1 hk1 idx hidx k2 (Nat.le_of_succ_le hk2) hle

private def simGate (n S : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j < S) (g : Gate) :
    (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S) :=
  match g.inputs with
  | [] => (fun _ _ => g.op.eval [], ⟨0, by omega⟩, ⟨0, by omega⟩)
  | [a] =>
    if ha : a < 2 * n + j then
      (fun x _ => g.op.eval [x], ⟨a, by omega⟩, ⟨0, by omega⟩)
    else
      (fun _ _ => g.op.eval [false], ⟨0, by omega⟩, ⟨0, by omega⟩)
  | [a, b] =>
    let a' : Fin (2 * n + S) := if ha : a < 2 * n + j then ⟨a, by omega⟩ else ⟨0, by omega⟩
    let b' : Fin (2 * n + S) := if hb : b < 2 * n + j then ⟨b, by omega⟩ else ⟨0, by omega⟩
    let f : Bool → Bool → Bool := fun x y =>
      g.op.eval [if a < 2 * n + j then x else false, if b < 2 * n + j then y else false]
    (f, a', b')
  | _ => (fun _ _ => false, ⟨0, by omega⟩, ⟨0, by omega⟩)

private lemma list_getD_ge {w : List Bool} {i : ℕ} (hi : w.length ≤ i) :
    w.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private lemma simGate_eval {n S : ℕ} (hn : 1 ≤ n) (j : ℕ) (hj : j < S)
    (g : Gate) (hg : g.inputs.length ≤ 2) (w : List Bool) (hw : w.length = 2 * n + j) :
    let sg := simGate n S hn j hj g
    sg.1 (w.getD sg.2.1.val false) (w.getD sg.2.2.val false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases g with ⟨op, inputs⟩
  dsimp only at hg ⊢
  cases inputs with
  | nil => simp [simGate]
  | cons a rest =>
    cases rest with
    | nil =>
      dsimp only [simGate]
      by_cases ha : a < 2 * n + j
      · simp [ha]
      · have hge : w.length ≤ a := by omega
        have hga : w.getD a false = false := list_getD_ge hge
        simp only [ha, dite_false, List.map_cons, List.map_nil, hga]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        dsimp only [simGate]
        by_cases ha : a < 2 * n + j <;> by_cases hb : b < 2 * n + j
        · simp [ha, hb]
        · have hgeB : w.length ≤ b := by omega
          have hgb : w.getD b false = false := list_getD_ge hgeB
          simp only [ha, hb, dite_true, dite_false, ite_true, ite_false, List.map_cons, List.map_nil, hgb]
        · have hgeA : w.length ≤ a := by omega
          have hga : w.getD a false = false := list_getD_ge hgeA
          simp only [ha, hb, dite_true, dite_false, ite_true, ite_false, List.map_cons, List.map_nil, hga]
        · have hgeA : w.length ≤ a := by omega
          have hgeB : w.length ≤ b := by omega
          have hga : w.getD a false = false := list_getD_ge hgeA
          have hgb : w.getD b false = false := list_getD_ge hgeB
          simp only [ha, hb, dite_false, ite_false, List.map_cons, List.map_nil, hga, hgb]
      | cons c rest3 =>
        simp at hg

private def simGatesOf (n S : ℕ) (hn : 1 ≤ n) (C : Circuit) :
    Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S) :=
  fun j =>
    if hj : j.val < C.gates.length then
      simGate n S hn j.val j.isLt (C.gates[j.val]'hj)
    else
      (fun _ _ => false, ⟨0, by omega⟩, ⟨0, by omega⟩)

private lemma evalSimAux_congr {n S : ℕ}
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) {k1 k2 : ℕ} (hk1 : k1 ≤ S) (hk2 : k2 ≤ S) (heq : k1 = k2) :
    evalSimAux gates x k1 hk1 = evalSimAux gates x k2 hk2 := by
  subst heq
  rfl

private lemma evalSimAux_eq_wires_of_match {n S : ℕ} (hn : 1 ≤ n)
    (gates : Fin S → (Bool → Bool → Bool) × Fin (2 * n + S) × Fin (2 * n + S))
    (x : List Bool) (hx : x.length = 2 * n)
    (gs : List Gate) (hlen : gs.length ≤ S)
    (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hmatch : ∀ (j : ℕ) (hj : j < gs.length),
      gates ⟨j, by omega⟩ = simGate n S hn j (by omega) (gs[j]'hj)) :
    evalSimAux gates x gs.length hlen = (⟨gs, 0⟩ : Circuit).wires x := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp [evalSimAux, Circuit.wires]
  | append_singleton gs g ih =>
    have hlen' : gs.length ≤ S := by simp at hlen; omega
    have hfan' : ∀ g' ∈ gs, g'.inputs.length ≤ 2 := fun g' hg' =>
      hfan g' (List.mem_append_left [g] hg')
    have hfg : g.inputs.length ≤ 2 := hfan g (List.mem_append_right gs (List.mem_singleton.mpr rfl))
    have hmatch' : ∀ (j : ℕ) (hj : j < gs.length),
        gates ⟨j, by omega⟩ = simGate n S hn j (by omega) (gs[j]'hj) := by
      intro j hj
      have hj' : j < (gs ++ [g]).length := by simp; omega
      have hm := hmatch j hj'
      rw [List.getElem_append_left hj] at hm
      exact hm
    have hprev := ih hlen' hfan' hmatch'
    have hlen_eq : (gs ++ [g]).length = gs.length + 1 := by simp
    have hltS : gs.length < S := by simp at hlen; omega
    have hlast : gates ⟨gs.length, hltS⟩ = simGate n S hn gs.length hltS g := by
      have hj' : gs.length < (gs ++ [g]).length := by simp
      have hm := hmatch gs.length hj'
      have hget : (gs ++ [g])[gs.length]'hj' = g := by simp
      rw [hget] at hm
      exact hm
    have heq_step : evalSimAux gates x (gs ++ [g]).length hlen =
        let w := evalSimAux gates x gs.length hlen'
        let sg := gates ⟨gs.length, hltS⟩
        w ++ [sg.1 (w.getD sg.2.1.val false) (w.getD sg.2.2.val false)] := by
      rw [evalSimAux_congr gates x hlen hltS hlen_eq]
      rfl
    rw [heq_step, hprev, wires_snoc, hlast]
    have hwlen : ((⟨gs, 0⟩ : Circuit).wires x).length = 2 * n + gs.length := by
      rw [wires_len, hx]
    dsimp only
    congr 2
    exact simGate_eval hn gs.length hltS g hfg _ hwlen

private lemma simGatesOf_getD {n S : ℕ} (hn : 1 ≤ n) (C : Circuit)
    (hsize : C.size ≤ S) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (x : List Bool) (hx : x.length = 2 * n)
    (idx : ℕ) (hidx : idx < 2 * n + C.size) :
    (evalDescGates (simGatesOf n S hn C) x).getD idx false = (C.wires x).getD idx false := by
  dsimp only [Circuit.size] at hsize hidx
  have hpre := evalSimAux_prefix (simGatesOf n S hn C) x C.gates.length hsize idx
    (by rw [hx]; exact hidx) S (le_refl S) hsize
  have hmatch : ∀ (j : ℕ) (hj : j < C.gates.length),
      simGatesOf n S hn C ⟨j, by omega⟩ = simGate n S hn j (by omega) (C.gates[j]'hj) := by
    intro j hj
    simp [simGatesOf, hj]
  have hEq := evalSimAux_eq_wires_of_match hn (simGatesOf n S hn C) x hx C.gates hsize hfan hmatch
  have hC : (⟨C.gates, 0⟩ : Circuit).wires x = C.wires x := rfl
  dsimp only [evalDescGates]
  rw [hpre, hEq, hC]

private def queryInput (n : ℕ) (rowOn : Bool) (i j : Fin n) : List Bool :=
  List.ofFn (fun l : Fin (2 * n) =>
    decide (l.val = 2 * j.val ∨ (rowOn = true ∧ l.val = 2 * i.val + 1)))

private def predDesc (n d S : ℕ) (hn : n = 2 * d + 1) (desc : Desc n d S) (p : ℕ × ℕ) : Bool :=
  if hp : p.1 < d ∧ p.2 < d then
    (evalDescGates desc.2.1 (queryInput n desc.1 ⟨2 * p.1, by omega⟩ ⟨2 * p.2, by omega⟩)).getD
      (desc.2.2 ⟨p.1, hp.1⟩).val false
  else false

private def centerOf (n d S : ℕ) (hn : n = 2 * d + 1) (desc : Desc n d S) : Finset (ℕ × ℕ) :=
  (pairsOf d).filter (fun p => predDesc n d S hn desc p = true)

private lemma sixtyfour_mul_le_pow {h : ℕ} (hh : 12 ≤ h) : 64 * h ≤ 2 ^ (h - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = 12 + k := ⟨h - 12, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (12 + (k + 1) - 1) = 2 * 2 ^ (12 + k - 1) := by
      have he : 12 + (k + 1) - 1 = (12 + k - 1) + 1 := by omega
      rw [he, pow_succ]; ring
    have hge : 64 ≤ 2 ^ (12 + k - 1) := by omega
    omega

private lemma card_desc_sq_le {n t h : ℕ} (ht : 1 ≤ t) (hn : n = 2 * (2 * t + 1) + 1)
    (hh12 : 12 ≤ h) (h2hn : 2 ^ h ≤ n) (hn2h : n < 2 ^ (h + 1)) :
    let d := 2 * t + 1
    let S := n ^ 2 / (128 * h)
    let bits := d.choose 2
    (Fintype.card (Desc n d S)) ^ 2 ≤ 2 ^ bits := by
  intro d S bits
  set W := 2 * n + S
  have h2hm1 : 2 ^ h = 2 * 2 ^ (h - 1) := by
    have he : h = (h - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ]
    ring
  have hd_ge_pow : 2 ^ (h - 1) ≤ d := by omega
  have h64h_le_d : 64 * h ≤ d := le_trans (sixtyfour_mul_le_pow hh12) hd_ge_pow
  have hd_ge_2048 : 2048 ≤ d := by
    have h211 : 2048 ≤ 2 ^ (h - 1) := by
      calc 2048 = 2 ^ 11 := by decide
        _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hS_mul : 128 * h * S ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) (128 * h)
  have hW_le : W ≤ 2 ^ (2 * h) := by
    have h2n_le : 2 * n ≤ 2 ^ (2 * h - 1) := by
      have hlt : 2 * n < 2 ^ (h + 2) := by
        have hp : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
        omega
      have hle : 2 ^ (h + 2) ≤ 2 ^ (2 * h - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hS_le : S ≤ 2 ^ (2 * h - 1) := by
      have hn2_lt : n ^ 2 < 8 * 2 ^ (2 * h - 1) := by
        have hsq : n ^ 2 < (2 ^ (h + 1)) ^ 2 := Nat.pow_lt_pow_left hn2h (by decide)
        have hp : (2 ^ (h + 1)) ^ 2 = 8 * 2 ^ (2 * h - 1) := by
          have he : 2 * (h + 1) = (2 * h - 1) + 3 := by omega
          rw [← pow_mul, mul_comm, he, pow_add]
          ring
        omega
      have h1536 : 1536 * S ≤ 128 * h * S := by
        have : 1536 ≤ 128 * h := by omega
        exact Nat.mul_le_mul_right S this
      omega
    have hadd : 2 ^ (2 * h - 1) + 2 ^ (2 * h - 1) = 2 ^ (2 * h) := by
      have he : 2 * h = (2 * h - 1) + 1 := by omega
      conv_rhs => rw [he, pow_succ]
      ring
    omega
  have hcard_eq : Fintype.card (Desc n d S) = 2 * (16 * (W * W)) ^ S * W ^ d := by
    simp only [Desc, W, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h16 : (2 ^ 2) ^ 2 = 16 := by decide
    rw [h16]
    ring
  have hcard_le : Fintype.card (Desc n d S) ≤ 2 ^ (1 + (4 * h + 4) * S + 2 * h * d) := by
    rw [hcard_eq]
    have h1 : 16 * (W * W) ≤ 2 ^ (4 * h + 4) := by
      have hWW : W * W ≤ 2 ^ (2 * h) * 2 ^ (2 * h) := Nat.mul_le_mul hW_le hW_le
      calc 16 * (W * W)
          ≤ 16 * (2 ^ (2 * h) * 2 ^ (2 * h)) := Nat.mul_le_mul_left 16 hWW
        _ = 2 ^ 4 * 2 ^ (2 * h + 2 * h) := by rw [← pow_add]; rfl
        _ = 2 ^ (4 + (2 * h + 2 * h)) := (pow_add 2 4 _).symm
        _ = 2 ^ (4 * h + 4) := by congr 1; ring
    have h2 : (16 * (W * W)) ^ S ≤ 2 ^ ((4 * h + 4) * S) := by
      calc (16 * (W * W)) ^ S
          ≤ (2 ^ (4 * h + 4)) ^ S := Nat.pow_le_pow_left h1 S
        _ = 2 ^ ((4 * h + 4) * S) := (pow_mul 2 _ S).symm
    have h3 : W ^ d ≤ 2 ^ (2 * h * d) := by
      calc W ^ d
          ≤ (2 ^ (2 * h)) ^ d := Nat.pow_le_pow_left hW_le d
        _ = 2 ^ (2 * h * d) := (pow_mul 2 _ d).symm
    calc 2 * (16 * (W * W)) ^ S * W ^ d
        ≤ 2 * 2 ^ ((4 * h + 4) * S) * 2 ^ (2 * h * d) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h3
      _ = 2 ^ 1 * 2 ^ ((4 * h + 4) * S) * 2 ^ (2 * h * d) := by rw [pow_one]
      _ = 2 ^ (1 + (4 * h + 4) * S + 2 * h * d) := by rw [pow_add, pow_add]
  have h2bits : 2 * bits = d * (2 * t) := two_mul_choose_two_odd t
  have hexp_le : 2 * (1 + (4 * h + 4) * S + 2 * h * d) ≤ bits := by
    have hd_eq : d = 2 * t + 1 := rfl
    have hn_d : n = 2 * d + 1 := hn
    have hn2_le : n ^ 2 ≤ 9 * bits := by
      have hdd : 2 * n ^ 2 ≤ 9 * (d * (2 * t)) := by nlinarith
      omega
    have hterm1 : 128 * ((4 * h + 4) * S) ≤ 45 * bits := by
      have h5 : 4 * h + 4 ≤ 5 * h := by omega
      have hstep : 128 * ((4 * h + 4) * S) ≤ 5 * (128 * h * S) := by nlinarith
      nlinarith
    have hterm2 : 128 * (2 * h * d) ≤ 16 * bits := by
      have hdd : d * d ≤ 2 * (d * (2 * t)) := by nlinarith
      have h1 : 128 * (2 * h * d) = 4 * (64 * h) * d := by ring
      have h2 : 4 * (64 * h) * d ≤ 4 * d * d := by nlinarith
      nlinarith
    have hterm0 : 128 ≤ bits := by nlinarith
    omega
  calc (Fintype.card (Desc n d S)) ^ 2
      ≤ (2 ^ (1 + (4 * h + 4) * S + 2 * h * d)) ^ 2 := Nat.pow_le_pow_left hcard_le 2
    _ = 2 ^ (2 * (1 + (4 * h + 4) * S + 2 * h * d)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le

private theorem hard_banks_main
    (n : ℕ) (hn1 : 1 ≤ n) (t h : ℕ) (ht : 1 ≤ t)
    (hn : n = 2 * (2 * t + 1) + 1) (hdh : (2 * t + 1) + 1 ≤ 2 ^ h)
    (hh12 : 12 ≤ h) (h2hn : 2 ^ h ≤ n) (hn2h : n < 2 ^ (h + 1)) :
    let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
      ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) =>
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))
    let shallow := fun (C : Circuit) (h : ℕ) =>
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)
    let d := 2 * t + 1
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let bits := d.choose 2
    let cap := d * (d - 1) * (3 * d - 1) / 2
    ∃ e ≤ cap, ∃ G : Finset (Fin n → Finset (Fin n)),
      2 ^ (bits - 2) ≤ (cap + 1) * G.card ∧
      ∀ A ∈ G, let M := fun (_ : Bool) => A
        valid M ∧ (∃ F, near M F ∧ F.card = (n.choose 2) * t * (t + 1) + e) ∧
        ∀ C : Circuit,
          (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 128 * h * C.size ≤ n ^ 2 →
          ∀ w : Fin n → ℕ, (∀ i, w i < 2 * n + C.size) →
          ∀ rowOn : Bool,
            let errors := Finset.univ.sum (fun i : Fin n =>
              ((Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧
                (C.wires (List.ofFn (fun l : Fin (2 * n) => decide
                  (l.val = 2 * j.val ∨ (rowOn = true ∧ l.val = 2 * i.val + 1))))).getD (w i) false ≠
                    decide (j ∈ A i))).card)
            bits < 32 * errors := by
  classical
  intro fits makes shallow d valid lost near bits cap
  set S := n ^ 2 / (128 * h)
  set P := (pairsOf d).powerset
  have hcards : (pairsOf d).card = bits := pairsOf_card d
  have hbits_ge8 : 8 ≤ bits := by
    have h2hm1 : 2 ^ h = 2 * 2 ^ (h - 1) := by
      have he : h = (h - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ]
      ring
    have hd_ge : 2048 ≤ d := by
      have h211 : 2048 ≤ 2 ^ (h - 1) := by
        calc 2048 = 2 ^ 11 := by decide
          _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hd_eq : d = 2 * t + 1 := rfl
    have h2b : 2 * bits = d * (2 * t) := two_mul_choose_two_odd t
    nlinarith
  set Plow := P.filter (fun D => excessD d D ≤ cap)
  have hPlow : 2 ^ (bits - 1) ≤ Plow.card := by
    have hbits2 : 2 ≤ (2 * t + 1).choose 2 := by
      dsimp only [bits, d] at hbits_ge8
      omega
    exact card_low_excess ht hbits2
  let isBad : Finset (ℕ × ℕ) → Prop := fun D =>
    ∃ C : Circuit,
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ 128 * h * C.size ≤ n ^ 2 ∧
      ∃ w : Fin n → ℕ, (∀ i, w i < 2 * n + C.size) ∧
      ∃ rowOn : Bool,
        32 * (Finset.univ.sum (fun i : Fin n =>
          ((Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧
            (C.wires (queryInput n rowOn i j)).getD (w i) false ≠
              decide (j ∈ bankA n D i))).card)) ≤ bits
  set Pbad := P.filter isBad
  set r := bits / 32
  have hr : 32 * r ≤ (pairsOf d).card := by
    rw [hcards]
    exact Nat.mul_div_le bits 32
  let ballOf : Desc n d S → Finset (Finset (ℕ × ℕ)) := fun desc =>
    P.filter (fun D => (xorSet D (centerOf n d S hn desc)).card ≤ r)
  have hPbad_sub : Pbad ⊆ (Finset.univ : Finset (Desc n d S)).biUnion ballOf := by
    intro D hD
    rw [Finset.mem_filter] at hD
    rcases hD with ⟨hDP, hbad⟩
    rcases hbad with ⟨C, hfan, hCsize_mul, w, hw, rowOn, herr⟩
    have hCsize : C.size ≤ S := by
      have hpos : 0 < 128 * h := by omega
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact hCsize_mul)
    let taps : Fin d → Fin (2 * n + S) := fun u =>
      ⟨w ⟨2 * u.val, by omega⟩, by have := hw ⟨2 * u.val, by omega⟩; omega⟩
    let desc : Desc n d S := (rowOn, simGatesOf n S hn1 C, taps)
    refine Finset.mem_biUnion.mpr ⟨desc, Finset.mem_univ desc, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hDP, ?_⟩
    let errPred : Fin n → Fin n → Prop := fun i j =>
      i ≠ j ∧ (C.wires (queryInput n rowOn i j)).getD (w i) false ≠ decide (j ∈ bankA n D i)
    set Eset := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun q => errPred q.1 q.2)
    have hEcard : Eset.card = Finset.univ.sum (fun i : Fin n =>
        ((Finset.univ : Finset (Fin n)).filter (fun j => errPred i j)).card) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    have hxor_le : (xorSet D (centerOf n d S hn desc)).card ≤ Eset.card := by
      let f : ℕ × ℕ → Fin n × Fin n := fun p =>
        if hp : p.1 < d ∧ p.2 < d then
          (⟨2 * p.1, by omega⟩, ⟨2 * p.2, by omega⟩)
        else
          (⟨0, by omega⟩, ⟨0, by omega⟩)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        have hsub_xor : xorSet D (centerOf n d S hn desc) ⊆ pairsOf d :=
          xorSet_subset (Finset.mem_powerset.mp hDP) (Finset.filter_subset _ _)
        have hpairs : p ∈ pairsOf d := hsub_xor hp
        have hlt : p.1 < d ∧ p.2 < d ∧ p.1 < p.2 := by
          simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpairs
          exact ⟨hpairs.1.1, hpairs.1.2, hpairs.2⟩
        have hf_eq : f p = (⟨2 * p.1, by omega⟩, ⟨2 * p.2, by omega⟩) := by
          simp [f, hlt.1, hlt.2.1]
        rw [Finset.mem_coe, hf_eq]
        simp only [Eset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, errPred]
        refine ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv; omega
        · have hsim : predDesc n d S hn desc p =
              (C.wires (queryInput n rowOn ⟨2 * p.1, by omega⟩ ⟨2 * p.2, by omega⟩)).getD
                (w ⟨2 * p.1, by omega⟩) false := by
            have hqlen : (queryInput n rowOn ⟨2 * p.1, by omega⟩ ⟨2 * p.2, by omega⟩).length = 2 * n := by
              simp [queryInput]
            have hwlt : w ⟨2 * p.1, by omega⟩ < 2 * n + C.size := hw ⟨2 * p.1, by omega⟩
            dsimp only [predDesc]
            rw [dif_pos ⟨hlt.1, hlt.2.1⟩]
            exact simGatesOf_getD hn1 C hCsize hfan _ hqlen _ hwlt
          rw [← hsim]
          have hmemA : (⟨2 * p.2, by omega⟩ : Fin n) ∈ bankA n D ⟨2 * p.1, by omega⟩ ↔ p ∈ D :=
            mem_bankA_even hn D hpairs
          have hmemA' : ((⟨2 * p.2, by omega⟩ : Fin n) = ⟨2 * p.1, by omega⟩ ∨
              edgeD n D (2 * p.1) (2 * p.2)) ↔ p ∈ D := by
            simpa [bankA] using hmemA
          have hmemC : p ∈ centerOf n d S hn desc ↔ predDesc n d S hn desc p = true := by
            simp [centerOf, hpairs]
          rw [Finset.mem_coe, mem_xorSet] at hp
          intro hEq
          have hiff : predDesc n d S hn desc p = true ↔ p ∈ D := by
            rw [hEq, decide_eq_true_iff, hmemA']
          rcases hp with ⟨hpD, hpNC⟩ | ⟨hpC, hpND⟩
          · exact hpNC (hmemC.mpr (hiff.mpr hpD))
          · exact hpND (hiff.mp (hmemC.mp hpC))
      · intro p1 hp1 p2 hp2 hEq
        have hsub_xor : xorSet D (centerOf n d S hn desc) ⊆ pairsOf d :=
          xorSet_subset (Finset.mem_powerset.mp hDP) (Finset.filter_subset _ _)
        have h1 : p1.1 < d ∧ p1.2 < d := by
          have := hsub_xor hp1
          simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at this
          exact this.1
        have h2 : p2.1 < d ∧ p2.2 < d := by
          have := hsub_xor hp2
          simp only [pairsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at this
          exact this.1
        simp only [f, dif_pos h1, dif_pos h2, Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext (by omega) (by omega)
    have herr_div : Eset.card ≤ r := by
      rw [hEcard]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by rw [mul_comm]; exact herr)
    exact le_trans hxor_le herr_div
  set Flow := P.filter (fun E => E.card ≤ r)
  have hPbad_card : Pbad.card ≤ Fintype.card (Desc n d S) * Flow.card := by
    calc Pbad.card
        ≤ ((Finset.univ : Finset (Desc n d S)).biUnion ballOf).card :=
          Finset.card_le_card hPbad_sub
      _ ≤ (Finset.univ : Finset (Desc n d S)).sum (fun desc => (ballOf desc).card) :=
          Finset.card_biUnion_le
      _ = (Finset.univ : Finset (Desc n d S)).sum (fun _ => Flow.card) := by
          refine Finset.sum_congr rfl fun desc _ => ?_
          exact card_ball_eq_card_low (pairsOf d) (centerOf n d S hn desc)
            (Finset.filter_subset _ _) r
      _ = Fintype.card (Desc n d S) * Flow.card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hPbad_le : Pbad.card ≤ 2 ^ (bits - 2) := by
    have hD2 : (Fintype.card (Desc n d S)) ^ 2 ≤ 2 ^ bits :=
      card_desc_sq_le ht hn hh12 h2hn hn2h
    have hD8 : (Fintype.card (Desc n d S)) ^ 8 ≤ 2 ^ (4 * bits) := by
      calc (Fintype.card (Desc n d S)) ^ 8
          = ((Fintype.card (Desc n d S)) ^ 2) ^ 4 := by ring
        _ ≤ (2 ^ bits) ^ 4 := Nat.pow_le_pow_left hD2 4
        _ = 2 ^ (4 * bits) := by rw [← pow_mul, mul_comm]
    have hF8 : Flow.card ^ 8 ≤ 2 ^ (2 * bits) := by
      have := card_low_pow_eight_le (pairsOf d) r hr
      rwa [hcards] at this
    have h8 : Pbad.card ^ 8 ≤ (2 ^ (bits - 2)) ^ 8 := by
      calc Pbad.card ^ 8
          ≤ (Fintype.card (Desc n d S) * Flow.card) ^ 8 := Nat.pow_le_pow_left hPbad_card 8
        _ = (Fintype.card (Desc n d S)) ^ 8 * Flow.card ^ 8 := mul_pow _ _ 8
        _ ≤ 2 ^ (4 * bits) * 2 ^ (2 * bits) := Nat.mul_le_mul hD8 hF8
        _ = 2 ^ (4 * bits + 2 * bits) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (8 * (bits - 2)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        _ = (2 ^ (bits - 2)) ^ 8 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp h8
  set Pgood := Plow \ Pbad
  have hPgood_card : 2 ^ (bits - 2) ≤ Pgood.card := by
    have hsdiff : Plow.card ≤ Pgood.card + Pbad.card := by
      have hsub : Plow ⊆ Pgood ∪ Pbad := by
        intro x hx
        by_cases hb : x ∈ Pbad
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hpow : 2 ^ (bits - 1) = 2 ^ (bits - 2) + 2 ^ (bits - 2) := by
      have he : bits - 1 = (bits - 2) + 1 := by omega
      rw [he, pow_succ]; ring
    omega
  have hpigeon : ∃ e ∈ Finset.range (cap + 1),
      2 ^ (bits - 2) ≤ (cap + 1) * (Pgood.filter (fun D => excessD d D = e)).card := by
    by_contra hnone
    have hlt_all : ∀ e ∈ Finset.range (cap + 1),
        (cap + 1) * (Pgood.filter (fun D => excessD d D = e)).card < 2 ^ (bits - 2) :=
      fun e he => Nat.lt_of_not_ge (fun h => hnone ⟨e, he, h⟩)
    have hsum_parts : (Finset.range (cap + 1)).sum
        (fun e => (Pgood.filter (fun D => excessD d D = e)).card) = Pgood.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext D
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hD, _⟩; exact hD
        · intro hD
          have hlow : excessD d D ≤ cap := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hD).1).2
          exact ⟨excessD d D, by omega, hD, rfl⟩
      · intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro D h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hlt_sum : (Finset.range (cap + 1)).sum
        (fun e => (cap + 1) * (Pgood.filter (fun D => excessD d D = e)).card) <
        (Finset.range (cap + 1)).sum (fun _ => 2 ^ (bits - 2)) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hlt_all
    rw [← Finset.mul_sum, hsum_parts, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
    have hle : (cap + 1) * 2 ^ (bits - 2) ≤ (cap + 1) * Pgood.card :=
      Nat.mul_le_mul_left (cap + 1) hPgood_card
    omega
  rcases hpigeon with ⟨e, he_mem, he_card⟩
  have he_le : e ≤ cap := by
    have := Finset.mem_range.mp he_mem
    omega
  set Pe := Pgood.filter (fun D => excessD d D = e)
  set G := Pe.image (bankA n)
  have hPe_sub_P : (Pe : Set (Finset (ℕ × ℕ))) ⊆ (P : Set (Finset (ℕ × ℕ))) := by
    intro D hD
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hD).1).1).1
  have hG_card : G.card = Pe.card :=
    Finset.card_image_of_injOn ((bankA_injOn hn).mono hPe_sub_P)
  refine ⟨e, he_le, G, ?_, ?_⟩
  · rw [hG_card]; exact he_card
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨D, hD_Pe, rfl⟩
    have hD_good : D ∈ Pgood := (Finset.mem_filter.mp hD_Pe).1
    have hD_ex : excessD d D = e := (Finset.mem_filter.mp hD_Pe).2
    have hD_low : D ∈ Plow := (Finset.mem_sdiff.mp hD_good).1
    have hD_nbad : D ∉ Pbad := (Finset.mem_sdiff.mp hD_good).2
    have hD_P : D ∈ P := (Finset.mem_filter.mp hD_low).1
    have hD_sub : D ⊆ pairsOf d := Finset.mem_powerset.mp hD_P
    have h1975 := main_thm n hn1 t h ht hn hdh D hD_sub
    have hvalid_M : valid (fun _ => bankA n D) := by
      exact h1975.1
    have hnear_M : ∃ F, near (fun _ => bankA n D) F ∧
        F.card = (n.choose 2) * t * (t + 1) + e := by
      rcases h1975.2 with ⟨F, hnearF, hFcard⟩
      refine ⟨F, hnearF, ?_⟩
      rw [hFcard, add_assoc]
      congr 1
    refine ⟨hvalid_M, hnear_M, ?_⟩
    intro C hfan hCsize w hw rowOn
    by_contra hle
    exact hD_nbad (Finset.mem_filter.mpr ⟨hD_P, C, hfan, hCsize, w, hw, rowOn, Nat.le_of_not_lt hle⟩)

end HardBanks

end PEqualNP.Outside.L_lib_1976_aux

theorem PEqualNP.Outside.L_lib_1976 : ∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ t h : Nat, 1 ≤ t →
    let d := 2*t+1
    n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    12 ≤ h → 2^h ≤ n → n < 2^(h+1) →
    let bits := d.choose 2
    let cap := d*(d-1)*(3*d-1)/2
    ∃ e ≤ cap, ∃ G : Finset (Fin n → Finset (Fin n)),
      2^(bits-2) ≤ (cap+1)*G.card ∧
      ∀ A ∈ G, let M := fun (_ : Bool) => A
        valid M ∧ (∃ F, near M F ∧ F.card = (n.choose 2)*t*(t+1)+e) ∧
        ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
          (∀ g ∈ C.gates, g.inputs.length ≤ 2) → 128*h*C.size ≤ n^2 →
          ∀ w : Fin n → Nat, (∀ i, w i < 2*n+C.size) →
          ∀ rowOn : Bool,
            let errors := Finset.univ.sum (fun i : Fin n =>
              ((Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧
                (C.wires (List.ofFn (fun l : Fin (2*n) => decide
                  (l.val = 2*j.val ∨ (rowOn = true ∧ l.val = 2*i.val+1))))).getD (w i) false ≠
                    decide (j ∈ A i))).card)
            bits < 32*errors := by
  intro n hn1 fits makes shallow t h ht d hn hdh valid lost near hh12 h2hn hn2h bits cap
  exact PEqualNP.Outside.L_lib_1976_aux.hard_banks_main n hn1 t h ht hn hdh hh12 h2hn hn2h
