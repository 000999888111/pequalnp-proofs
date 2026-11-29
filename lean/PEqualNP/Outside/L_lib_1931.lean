import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Zify
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1931_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

lemma card_image_prod_right {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (s : Finset β) :
    (s.image (fun b => (a, b))).card = s.card :=
  Finset.card_image_of_injective s (fun _ _ h => (Prod.mk.inj h).2)

lemma card_image_prod_left {α β : Type*} [DecidableEq α] [DecidableEq β] (b : β) (s : Finset α) :
    (s.image (fun a => (a, b))).card = s.card :=
  Finset.card_image_of_injective s (fun _ _ h => (Prod.mk.inj h).1)

def oneHot (m : ℕ) (l : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = l))

lemma oneHot_len (m : ℕ) (l : Fin m) : (oneHot m l).length = m := by
  simp [oneHot]

lemma oneHot_getD (m : ℕ) (l : Fin m) (w : ℕ) (hw : w < m) :
    (oneHot m l).getD w false = decide (w = l.val) := by
  simp only [oneHot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hw, Option.getD_some]
  by_cases h : w = l.val
  · subst h; simp
  · have hne : (⟨w, hw⟩ : Fin m) ≠ l := fun he => h (congrArg Fin.val he)
    simp [h, hne]

lemma wires_snoc (x : List Bool) (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g], 0⟩ : Circuit).wires x =
      (⟨gs, 0⟩ : Circuit).wires x ++ [g.op.eval (g.inputs.map fun i => ((⟨gs, 0⟩ : Circuit).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_len (x : List Bool) (gs : List Gate) :
    ((⟨gs, 0⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_snoc, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    omega

lemma wires_append_prefix (x : List Bool) (gs gs' : List Gate) (w : ℕ) (hw : w < x.length + gs.length) :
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

lemma wires_input (x : List Bool) (gs : List Gate) (w : ℕ) (hw : w < x.length) :
    ((⟨gs, 0⟩ : Circuit).wires x).getD w false = x.getD w false := by
  have := wires_append_prefix x [] gs w (by simpa using hw)
  simpa [Circuit.wires] using this

def OrOk (m h : ℕ) (gs : List Gate) (lvl : ℕ → ℕ) : Prop :=
  (∀ w < m, lvl w = 0) ∧
  (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  (∀ j (hj : j < gs.length), lvl (m + j) ≤ h ∧
    ∀ w ∈ gs[j].inputs, w < m + j ∧ lvl w < lvl (m + j))

lemma orOk_nil (m h : ℕ) : OrOk m h [] (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, by simp, fun j hj => by simp at hj⟩

lemma orOk_snoc {m h : ℕ} {gs : List Gate} {lvl : ℕ → ℕ}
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

lemma build_or_tree (m H : ℕ) :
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

lemma build_all_or_trees (m H : ℕ) (S : List (List ℕ))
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

lemma exists_shallow_circuit {n d h : ℕ} (hdh : d + 1 ≤ 2 ^ h)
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

def OffValid {n : ℕ} (d : ℕ) (PR PC R C : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∉ R i ∧ PR i ⊆ R i ∧ (R i).card ≤ d) ∧
  (∀ z, z ∉ C z ∧ PC z ⊆ C z ∧ (C z).card ≤ d) ∧
  (∀ i z, i ≠ z → z ∈ R i ∨ i ∈ C z)

lemma fits_iff_cover {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) (hdiag : ∀ b i, i ∈ M b i) :
    (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ↔
      ∀ i z, i ≠ z → z ∈ (M false i).erase i ∨ i ∈ (M true z).erase z := by
  constructor
  · intro h i z hne
    obtain ⟨j, hj1, hj2, hiff⟩ := h i z hne
    by_cases hji : j = i
    · subst hji
      right
      exact Finset.mem_erase.2 ⟨hne, hj2⟩
    · have hjz : j = z := by
        by_contra hnz
        exact hji (hiff.2 hnz)
      subst hjz
      left
      exact Finset.mem_erase.2 ⟨hne.symm, hj1⟩
  · intro h i z hne
    rcases h i z hne with hz | hi
    · refine ⟨z, (Finset.mem_erase.1 hz).2, hdiag true z, ?_⟩
      simp [hne.symm]
    · refine ⟨i, hdiag false i, (Finset.mem_erase.1 hi).2, ?_⟩
      simp [hne]

lemma unique_full_degrees {n d : ℕ} (hdn : d < n)
    (PR PC R C : Fin n → Finset (Fin n))
    (hv : OffValid d PR PC R C)
    (huniq : ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C) :
    (∀ i, (R i).card = d) ∧ (∀ z, (C z).card = d) := by
  constructor
  · intro i
    have hle := (hv.1 i).2.2
    by_contra hne
    have hlt : (R i).card < d := by omega
    have hcard_er : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hlt_er : (R i).card < (Finset.univ.erase i : Finset (Fin n)).card := by omega
    have hsub : R i ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => (hv.1 i).1 (h ▸ hx), Finset.mem_univ x⟩
    obtain ⟨z, hz_er, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_er
    have hzi : z ≠ i := (Finset.mem_erase.1 hz_er).1
    let R' : Fin n → Finset (Fin n) := fun k => if k = i then insert z (R i) else R k
    have hv' : OffValid d PR PC R' C := by
      refine ⟨?_, hv.2.1, ?_⟩
      · intro k
        dsimp only [R']
        split_ifs with hki
        · subst hki
          refine ⟨by simp [hzi.symm, (hv.1 k).1],
            Finset.Subset.trans (hv.1 k).2.1 (Finset.subset_insert _ _), ?_⟩
          rw [Finset.card_insert_of_notMem hz_not]; omega
        · exact hv.1 k
      · intro a b hab
        rcases hv.2.2 a b hab with h1 | h2
        · left
          dsimp only [R']
          split_ifs with hai
          · subst hai; exact Finset.mem_insert_of_mem h1
          · exact h1
        · exact Or.inr h2
    have heq := (huniq R' C hv').1
    have hRi : R' i = R i := congrFun heq i
    have hz_in : z ∈ R i := by
      rw [← hRi]
      simp [R']
    exact hz_not hz_in
  · intro z
    have hle := (hv.2.1 z).2.2
    by_contra hne
    have hlt : (C z).card < d := by omega
    have hcard_er : (Finset.univ.erase z : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    have hlt_er : (C z).card < (Finset.univ.erase z : Finset (Fin n)).card := by omega
    obtain ⟨i, hi_er, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_er
    have hiz : i ≠ z := (Finset.mem_erase.1 hi_er).1
    let C' : Fin n → Finset (Fin n) := fun k => if k = z then insert i (C z) else C k
    have hv' : OffValid d PR PC R C' := by
      refine ⟨hv.1, ?_, ?_⟩
      · intro k
        dsimp only [C']
        split_ifs with hkz
        · subst hkz
          refine ⟨by simp [hiz.symm, (hv.2.1 k).1],
            Finset.Subset.trans (hv.2.1 k).2.1 (Finset.subset_insert _ _), ?_⟩
          rw [Finset.card_insert_of_notMem hi_not]; omega
        · exact hv.2.1 k
      · intro a b hab
        rcases hv.2.2 a b hab with h1 | h2
        · exact Or.inl h1
        · right
          dsimp only [C']
          split_ifs with hbz
          · subst hbz; exact Finset.mem_insert_of_mem h2
          · exact h2
    have heq := (huniq R C' hv').2
    have hCz : C' z = C z := congrFun heq z
    have hi_in : i ∈ C z := by
      rw [← hCz]
      simp [C']
    exact hi_not hi_in

lemma unique_doubles_pinned {n d : ℕ}
    (PR PC R C : Fin n → Finset (Fin n))
    (hv : OffValid d PR PC R C)
    (huniq : ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C)
    (i z : Fin n) (hzR : z ∈ R i) (hiC : i ∈ C z) :
    z ∈ PR i ∧ i ∈ PC z := by
  constructor
  · by_contra hnot
    let R' : Fin n → Finset (Fin n) := fun k => if k = i then (R i).erase z else R k
    have hv' : OffValid d PR PC R' C := by
      refine ⟨?_, hv.2.1, ?_⟩
      · intro k
        dsimp only [R']
        split_ifs with hki
        · subst hki
          refine ⟨fun hm => (hv.1 k).1 (Finset.mem_of_mem_erase hm),
            fun x hx => Finset.mem_erase.2 ⟨fun hxz => hnot (hxz ▸ hx), (hv.1 k).2.1 hx⟩,
            le_trans (Finset.card_erase_le) (hv.1 k).2.2⟩
        · exact hv.1 k
      · intro a b hab
        by_cases hpair : a = i ∧ b = z
        · rcases hpair with ⟨rfl, rfl⟩
          exact Or.inr hiC
        · rcases hv.2.2 a b hab with h1 | h2
          · left
            dsimp only [R']
            split_ifs with hai
            · subst hai
              exact Finset.mem_erase.2 ⟨fun hbz => hpair ⟨rfl, hbz⟩, h1⟩
            · exact h1
          · exact Or.inr h2
    have heq := (huniq R' C hv').1
    have hRi : R' i = R i := congrFun heq i
    have : z ∈ R' i := hRi.symm ▸ hzR
    simp [R'] at this
  · by_contra hnot
    let C' : Fin n → Finset (Fin n) := fun k => if k = z then (C z).erase i else C k
    have hv' : OffValid d PR PC R C' := by
      refine ⟨hv.1, ?_, ?_⟩
      · intro k
        dsimp only [C']
        split_ifs with hkz
        · subst hkz
          refine ⟨fun hm => (hv.2.1 k).1 (Finset.mem_of_mem_erase hm),
            fun x hx => Finset.mem_erase.2 ⟨fun hxi => hnot (hxi ▸ hx), (hv.2.1 k).2.1 hx⟩,
            le_trans (Finset.card_erase_le) (hv.2.1 k).2.2⟩
        · exact hv.2.1 k
      · intro a b hab
        by_cases hpair : a = i ∧ b = z
        · rcases hpair with ⟨rfl, rfl⟩
          exact Or.inl hzR
        · rcases hv.2.2 a b hab with h1 | h2
          · exact Or.inl h1
          · right
            dsimp only [C']
            split_ifs with hbz
            · subst hbz
              exact Finset.mem_erase.2 ⟨fun hai => hpair ⟨hai, rfl⟩, h2⟩
            · exact h2
    have heq := (huniq R C' hv').2
    have hCz : C' z = C z := congrFun heq z
    have : i ∈ C' z := hCz.symm ▸ hiC
    simp [C'] at this

def FreeArc {n : ℕ} (PR PC R C : Fin n → Finset (Fin n)) (u v : Bool × Fin n) : Prop :=
  match u, v with
  | (false, i), (true, z) => z ∈ R i ∧ i ∉ C z ∧ z ∉ PR i
  | (true, z), (false, i) => i ∈ C z ∧ z ∉ R i ∧ i ∉ PC z
  | _, _ => False

lemma exists_simple_cycle {α : Type*} (E : α → α → Prop)
    (hcyc : ∃ x, Relation.TransGen E x x) :
    ∃ cyc : List α, 1 ≤ cyc.length ∧ cyc.Nodup ∧
      ∀ k (hk : k < cyc.length), E cyc[k] (cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) := by
  have hex_walk : ∃ m : ℕ, ∃ w : List α, w.length = m ∧ 1 ≤ m ∧
      ∀ k (hk : k < w.length), E w[k] (w[(k + 1) % w.length]'(Nat.mod_lt _ (by omega))) := by
    obtain ⟨x, hx⟩ := hcyc
    have hpath : ∀ a b, Relation.TransGen E a b →
        ∃ p : List α, ∃ hp1 : 1 ≤ p.length, p[0]'(by omega) = a ∧
          (∀ k (hk : k + 1 < p.length), E p[k] p[k + 1]) ∧
          E (p[p.length - 1]'(by omega)) b := by
      intro a b hab
      induction hab with
      | single h =>
        exact ⟨[a], by simp, rfl, fun k hk => by simp at hk, by simpa using h⟩
      | @tail b c _ hbc ih =>
        obtain ⟨p, hp1, hp0, hpstep, hplast⟩ := ih
        refine ⟨p ++ [b], by simp, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]; exact hp0
        · intro k hk
          by_cases hk1 : k + 1 < p.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
            exact hpstep k hk1
          · have hkeq : k = p.length - 1 := by simp at hk; omega
            subst hkeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hsub : p.length - 1 + 1 - p.length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero]
            exact hplast
        · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right (le_refl _)]
          simp [hbc]
    obtain ⟨p, hp1, hp0, hpstep, hplast⟩ := hpath x x hx
    refine ⟨p.length, p, rfl, hp1, ?_⟩
    intro k hk
    by_cases hlt : k + 1 < p.length
    · have hmod : (k + 1) % p.length = k + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact hpstep k hlt
    · have hkeq : k = p.length - 1 := by omega
      have hmod : (k + 1) % p.length = 0 := by
        rw [show k + 1 = p.length by omega, Nat.mod_self]
      subst hkeq
      simp only [hmod, hp0]
      exact hplast
  classical
  set m := Nat.find hex_walk
  obtain ⟨w, hwlen, hm1, hstep⟩ := Nat.find_spec hex_walk
  refine ⟨w, by omega, ?_, hstep⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  apply Fin.ext
  by_contra hne
  have hne' : a ≠ b := hne
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha heq.symm hne'.symm (Ne.symm hne') (by omega)
  let sub := (w.drop a).take (b - a)
  have hsub_len : sub.length = b - a := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  have hsub_get : ∀ k (hk : k < sub.length), sub[k] = w[a + k]'(by omega) := by
    intro k hk
    simp only [sub, List.getElem_take, List.getElem_drop]
  have hsub_lt : sub.length < m := by omega
  have hsub_valid : ∃ w' : List α, w'.length = sub.length ∧ 1 ≤ sub.length ∧
      ∀ k (hk : k < w'.length), E w'[k] (w'[(k + 1) % w'.length]'(Nat.mod_lt _ (by omega))) := by
    refine ⟨sub, rfl, by omega, ?_⟩
    intro k hk
    rw [hsub_get k hk]
    by_cases hk1 : k + 1 < sub.length
    · have hmod : (k + 1) % sub.length = k + 1 := Nat.mod_eq_of_lt hk1
      simp only [hmod, hsub_get (k + 1) hk1]
      have h1 := hstep (a + k) (by omega)
      have hmod2 : (a + k + 1) % w.length = a + (k + 1) := by
        rw [show a + k + 1 = a + (k + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod2] at h1
      exact h1
    · have hkeq : k + 1 = sub.length := by omega
      have hmod : (k + 1) % sub.length = 0 := by rw [hkeq, Nat.mod_self]
      simp only [hmod, hsub_get 0 (by omega), Nat.add_zero]
      have h1 := hstep (a + k) (by omega)
      have hmod2 : (a + k + 1) % w.length = b := by
        rw [show a + k + 1 = b by omega, Nat.mod_eq_of_lt hb]
      simpa [hmod2, heq] using h1
  exact Nat.find_min hex_walk hsub_lt hsub_valid

lemma unique_free_acyclic {n d : ℕ}
    (PR PC R C : Fin n → Finset (Fin n))
    (hv : OffValid d PR PC R C)
    (huniq : ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C) :
    ∀ x, ¬ Relation.TransGen (FreeArc PR PC R C) x x := by
  classical
  rintro x hxx
  obtain ⟨cyc, hlen1, hnodup, hstep⟩ := exists_simple_cycle (FreeArc PR PC R C) ⟨x, hxx⟩
  let nextV : Fin cyc.length → Bool × Fin n := fun k =>
    cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
  have hnext_inj : Function.Injective nextV := by
    intro a b hab
    have hnod := List.nodup_iff_injective_getElem.1 hnodup
    have hidx := congrArg Fin.val (@hnod ⟨(a.val + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
      ⟨(b.val + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ hab)
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases ha1 : a.val + 1 < cyc.length <;> by_cases hb1 : b.val + 1 < cyc.length
    · simp only [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hidx; omega
    · simp only [Nat.mod_eq_of_lt ha1, show b.val + 1 = cyc.length by omega, Nat.mod_self] at hidx; omega
    · simp only [show a.val + 1 = cyc.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hidx; omega
    · omega
  let outEdge : Bool × Fin n → Option (Bool × Fin n) := fun u =>
    if h : ∃ k : Fin cyc.length, cyc[k.val] = u then
      some (nextV (Classical.choose h))
    else none
  let inEdge : Bool × Fin n → Option (Bool × Fin n) := fun v =>
    if h : ∃ k : Fin cyc.length, nextV k = v then
      some (cyc[(Classical.choose h).val])
    else none
  have hout_some : ∀ (k : Fin cyc.length), outEdge cyc[k.val] = some (nextV k) := by
    intro k
    have hex : ∃ k' : Fin cyc.length, cyc[k'.val] = cyc[k.val] := ⟨k, rfl⟩
    simp only [outEdge, dif_pos hex]
    have hck := Classical.choose_spec hex
    have hnod := List.nodup_iff_injective_getElem.1 hnodup
    have heq : Classical.choose hex = k := hnod hck
    rw [heq]
  have hin_some : ∀ (k : Fin cyc.length), inEdge (nextV k) = some cyc[k.val] := by
    intro k
    have hex : ∃ k' : Fin cyc.length, nextV k' = nextV k := ⟨k, rfl⟩
    simp only [inEdge, dif_pos hex]
    have hck := Classical.choose_spec hex
    have heq : Classical.choose hex = k := hnext_inj hck
    simp only [heq]
  have hmem_iff : ∀ u, (∃ k : Fin cyc.length, cyc[k.val] = u) ↔ (∃ k : Fin cyc.length, nextV k = u) := by
    intro u
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨⟨cyc.length - 1, by omega⟩, ?_⟩
        simp only [nextV, show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        simp only [nextV, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨(k.val + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩, rfl⟩
  have harc_out : ∀ u v, outEdge u = some v → FreeArc PR PC R C u v := by
    intro u v h
    by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = u
    · simp only [outEdge, dif_pos hex, Option.some.injEq] at h
      have hck := Classical.choose_spec hex
      rw [← hck, ← h]
      exact hstep _ (Classical.choose hex).isLt
    · simp [outEdge, dif_neg hex] at h
  have harc_in : ∀ u v, inEdge v = some u → FreeArc PR PC R C u v := by
    intro u v h
    by_cases hex : ∃ k : Fin cyc.length, nextV k = v
    · simp only [inEdge, dif_pos hex, Option.some.injEq] at h
      have hck := Classical.choose_spec hex
      rw [← hck, ← h]
      exact hstep _ (Classical.choose hex).isLt
    · simp [inEdge, dif_neg hex] at h
  have hout_in : ∀ u v, outEdge u = some v ↔ inEdge v = some u := by
    intro u v
    constructor
    · intro h
      by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = u
      · simp only [outEdge, dif_pos hex, Option.some.injEq] at h
        have hck := Classical.choose_spec hex
        rw [← h, hin_some, hck]
      · simp [outEdge, dif_neg hex] at h
    · intro h
      by_cases hex : ∃ k : Fin cyc.length, nextV k = v
      · simp only [inEdge, dif_pos hex, Option.some.injEq] at h
        have hck := Classical.choose_spec hex
        rw [← h, hout_some, hck]
      · simp [inEdge, dif_neg hex] at h
  let R' : Fin n → Finset (Fin n) := fun i =>
    match outEdge (false, i), inEdge (false, i) with
    | some (_, zOut), some (_, zIn) => insert zIn ((R i).erase zOut)
    | _, _ => R i
  let C' : Fin n → Finset (Fin n) := fun z =>
    match outEdge (true, z), inEdge (true, z) with
    | some (_, iOut), some (_, iIn) => insert iIn ((C z).erase iOut)
    | _, _ => C z
  have hR'_spec : ∀ i,
      (∀ b zOut b2 zIn, outEdge (false, i) = some (b, zOut) → inEdge (false, i) = some (b2, zIn) →
        b = true ∧ b2 = true ∧ zOut ∈ R i ∧ zOut ∉ PR i ∧ zIn ∉ R i ∧ zIn ≠ i ∧
        R' i = insert zIn ((R i).erase zOut)) ∧
      (outEdge (false, i) = none → R' i = R i) := by
    intro i
    constructor
    · intro b zOut b2 zIn ho hi
      have hao := harc_out _ _ ho
      have hai := harc_in _ _ hi
      cases b
      · simp [FreeArc] at hao
      cases b2
      · simp [FreeArc] at hai
      simp only [FreeArc] at hao hai
      refine ⟨rfl, rfl, hao.1, hao.2.2, hai.2.1, fun heq => (hv.2.1 zIn).1 (heq ▸ hai.1), ?_⟩
      simp [R', ho, hi]
    · intro ho
      simp [R', ho]
  have hC'_spec : ∀ z,
      (∀ b iOut b2 iIn, outEdge (true, z) = some (b, iOut) → inEdge (true, z) = some (b2, iIn) →
        b = false ∧ b2 = false ∧ iOut ∈ C z ∧ iOut ∉ PC z ∧ iIn ∉ C z ∧ iIn ≠ z ∧
        C' z = insert iIn ((C z).erase iOut)) ∧
      (outEdge (true, z) = none → C' z = C z) := by
    intro z
    constructor
    · intro b iOut b2 iIn ho hi
      have hao := harc_out _ _ ho
      have hai := harc_in _ _ hi
      cases b
      swap
      · simp [FreeArc] at hao
      cases b2
      swap
      · simp [FreeArc] at hai
      simp only [FreeArc] at hao hai
      refine ⟨rfl, rfl, hao.1, hao.2.2, hai.2.1, fun heq => (hv.1 iIn).1 (heq ▸ hai.1), ?_⟩
      simp [C', ho, hi]
    · intro ho
      simp [C', ho]
  have hv' : OffValid d PR PC R' C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = (false, i)
      · have hex2 := (hmem_iff (false, i)).1 hex
        obtain ⟨k1, hk1⟩ := hex
        obtain ⟨k2, hk2⟩ := hex2
        have ho : outEdge (false, i) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
        have hi : inEdge (false, i) = some cyc[k2.val] := by rw [← hk2]; exact hin_some k2
        rcases hnv : nextV k1 with ⟨b1, zOut⟩
        rcases hcv : cyc[k2.val] with ⟨b2, zIn⟩
        rw [hnv] at ho; rw [hcv] at hi
        obtain ⟨rfl, rfl, hzR, hzP, hzNot, hzNe, hReq⟩ := (hR'_spec i).1 _ _ _ _ ho hi
        rw [hReq]
        refine ⟨by simp [hzNe.symm, (hv.1 i).1], ?_, ?_⟩
        · intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hzP (h ▸ hx), (hv.1 i).2.1 hx⟩)
        · have hnot_er : zIn ∉ (R i).erase zOut := fun h => hzNot (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hzR]
          have hpos : 1 ≤ (R i).card := Finset.card_pos.2 ⟨zOut, hzR⟩
          have hle := (hv.1 i).2.2
          omega
      · have ho : outEdge (false, i) = none := dif_neg hex
        rw [(hR'_spec i).2 ho]
        exact hv.1 i
    · intro z
      by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = (true, z)
      · have hex2 := (hmem_iff (true, z)).1 hex
        obtain ⟨k1, hk1⟩ := hex
        obtain ⟨k2, hk2⟩ := hex2
        have ho : outEdge (true, z) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
        have hi : inEdge (true, z) = some cyc[k2.val] := by rw [← hk2]; exact hin_some k2
        rcases hnv : nextV k1 with ⟨b1, iOut⟩
        rcases hcv : cyc[k2.val] with ⟨b2, iIn⟩
        rw [hnv] at ho; rw [hcv] at hi
        obtain ⟨rfl, rfl, hiC, hiP, hiNot, hiNe, hCeq⟩ := (hC'_spec z).1 _ _ _ _ ho hi
        rw [hCeq]
        refine ⟨by simp [hiNe.symm, (hv.2.1 z).1], ?_, ?_⟩
        · intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hiP (h ▸ hx), (hv.2.1 z).2.1 hx⟩)
        · have hnot_er : iIn ∉ (C z).erase iOut := fun h => hiNot (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hiC]
          have hpos : 1 ≤ (C z).card := Finset.card_pos.2 ⟨iOut, hiC⟩
          have hle := (hv.2.1 z).2.2
          omega
      · have ho : outEdge (true, z) = none := dif_neg hex
        rw [(hC'_spec z).2 ho]
        exact hv.2.1 z
    · intro i z hiz
      rcases hv.2.2 i z hiz with hzR | hiC
      · by_cases hrm : outEdge (false, i) = some (true, z)
        · right
          have hi : inEdge (true, z) = some (false, i) := (hout_in _ _).1 hrm
          have hex : ∃ k : Fin cyc.length, cyc[k.val] = (true, z) :=
            (hmem_iff (true, z)).2 (by
              by_cases h : ∃ k : Fin cyc.length, nextV k = (true, z)
              · exact h
              · simp [inEdge, dif_neg h] at hi)
          obtain ⟨k1, hk1⟩ := hex
          have ho : outEdge (true, z) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
          rcases hnv : nextV k1 with ⟨b1, iOut⟩
          rw [hnv] at ho
          obtain ⟨rfl, _, _, _, _, _, hCeq⟩ := (hC'_spec z).1 _ _ _ _ ho hi
          rw [hCeq]
          exact Finset.mem_insert_self i _
        · left
          by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = (false, i)
          · have hex2 := (hmem_iff (false, i)).1 hex
            obtain ⟨k1, hk1⟩ := hex
            obtain ⟨k2, hk2⟩ := hex2
            have ho : outEdge (false, i) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
            have hi : inEdge (false, i) = some cyc[k2.val] := by rw [← hk2]; exact hin_some k2
            rcases hnv : nextV k1 with ⟨b1, zOut⟩
            rcases hcv : cyc[k2.val] with ⟨b2, zIn⟩
            rw [hnv] at ho; rw [hcv] at hi
            obtain ⟨rfl, rfl, _, _, _, _, hReq⟩ := (hR'_spec i).1 _ _ _ _ ho hi
            rw [hReq]
            have hne : z ≠ zOut := fun h => hrm (by rw [ho, h])
            exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hzR⟩)
          · rw [(hR'_spec i).2 (dif_neg hex)]
            exact hzR
      · by_cases hrm : outEdge (true, z) = some (false, i)
        · left
          have hi : inEdge (false, i) = some (true, z) := (hout_in _ _).1 hrm
          have hex : ∃ k : Fin cyc.length, cyc[k.val] = (false, i) :=
            (hmem_iff (false, i)).2 (by
              by_cases h : ∃ k : Fin cyc.length, nextV k = (false, i)
              · exact h
              · simp [inEdge, dif_neg h] at hi)
          obtain ⟨k1, hk1⟩ := hex
          have ho : outEdge (false, i) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
          rcases hnv : nextV k1 with ⟨b1, zOut⟩
          rw [hnv] at ho
          obtain ⟨rfl, _, _, _, _, _, hReq⟩ := (hR'_spec i).1 _ _ _ _ ho hi
          rw [hReq]
          exact Finset.mem_insert_self z _
        · right
          by_cases hex : ∃ k : Fin cyc.length, cyc[k.val] = (true, z)
          · have hex2 := (hmem_iff (true, z)).1 hex
            obtain ⟨k1, hk1⟩ := hex
            obtain ⟨k2, hk2⟩ := hex2
            have ho : outEdge (true, z) = some (nextV k1) := by rw [← hk1]; exact hout_some k1
            have hi : inEdge (true, z) = some cyc[k2.val] := by rw [← hk2]; exact hin_some k2
            rcases hnv : nextV k1 with ⟨b1, iOut⟩
            rcases hcv : cyc[k2.val] with ⟨b2, iIn⟩
            rw [hnv] at ho; rw [hcv] at hi
            obtain ⟨rfl, rfl, _, _, _, _, hCeq⟩ := (hC'_spec z).1 _ _ _ _ ho hi
            rw [hCeq]
            have hne : i ≠ iOut := fun h => hrm (by rw [ho, h])
            exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hiC⟩)
          · rw [(hC'_spec z).2 (dif_neg hex)]
            exact hiC
  obtain ⟨hReq, hCeq⟩ := huniq R' C' hv'
  let k0 : Fin cyc.length := ⟨0, by omega⟩
  have ho0 : outEdge cyc[0] = some (nextV k0) := hout_some k0
  have hex2 := (hmem_iff cyc[0]).1 ⟨k0, rfl⟩
  obtain ⟨k2, hk2⟩ := hex2
  have hi0 : inEdge cyc[0] = some cyc[k2.val] := by rw [← hk2]; exact hin_some k2
  rcases hc0 : cyc[0] with ⟨b0, v0⟩
  rw [hc0] at ho0 hi0
  rcases hnv0 : nextV k0 with ⟨b1, v1⟩
  rcases hcv2 : cyc[k2.val] with ⟨b2, v2⟩
  rw [hnv0] at ho0; rw [hcv2] at hi0
  cases b0
  · obtain ⟨rfl, rfl, _, _, hv2Not, _, hR'eq⟩ := (hR'_spec v0).1 _ _ _ _ ho0 hi0
    have hv2In : v2 ∈ R v0 := by
      rw [← congrFun hReq v0, hR'eq]
      exact Finset.mem_insert_self v2 _
    exact hv2Not hv2In
  · obtain ⟨rfl, rfl, _, _, hv2Not, _, hC'eq⟩ := (hC'_spec v0).1 _ _ _ _ ho0 hi0
    have hv2In : v2 ∈ C v0 := by
      rw [← congrFun hCeq v0, hC'eq]
      exact Finset.mem_insert_self v2 _
    exact hv2Not hv2In

lemma exists_upward_closed {α : Type*} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) (hacyc : ∀ x, ¬ Relation.TransGen E x x) :
    ∀ m ≤ Fintype.card α, ∃ T : Finset α, T.card = m ∧ ∀ u ∈ T, ∀ v, E u v → v ∈ T := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨T, hTcard, hTcl⟩ := ih (by omega)
    let Rem := Finset.univ \ T
    have hRem_ne : Rem.Nonempty := by
      have hcard : Rem.card = Fintype.card α - m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hTcard]
      exact Finset.card_pos.1 (by omega)
    have hsink : ∃ x ∈ Rem, ∀ y ∈ Rem, ¬ E x y := by
      by_contra hno
      push_neg at hno
      obtain ⟨x0, hx0⟩ := hRem_ne
      let next : {x // x ∈ Rem} → {x // x ∈ Rem} := fun ⟨x, hx⟩ =>
        ⟨Classical.choose (hno x hx), (Classical.choose_spec (hno x hx)).1⟩
      let seq : ℕ → {x // x ∈ Rem} := fun k => next^[k] ⟨x0, hx0⟩
      have hstep_seq : ∀ k, E (seq k).1 (seq (k + 1)).1 := by
        intro k
        simp only [seq, Function.iterate_succ_apply']
        exact (Classical.choose_spec (hno _ (next^[k] ⟨x0, hx0⟩).2)).2
      have hreach : ∀ a b, a < b → Relation.TransGen E (seq a).1 (seq b).1 := by
        intro a b hab
        induction b with
        | zero => omega
        | succ b ihb =>
          by_cases h1 : a = b
          · subst h1; exact Relation.TransGen.single (hstep_seq a)
          · exact Relation.TransGen.tail (ihb (by omega)) (hstep_seq b)
      have hnotinj : ¬ Function.Injective seq := fun hinj =>
        not_finite_iff_infinite.2 inferInstance (Finite.of_injective seq hinj)
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      obtain ⟨a, b, heq, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have htr := hreach a b hlt
        rw [heq] at htr
        exact hacyc _ htr
      · have htr := hreach b a hgt
        rw [heq] at htr
        exact hacyc _ htr
    obtain ⟨x, hxRem, hxsink⟩ := hsink
    have hxnotT : x ∉ T := (Finset.mem_sdiff.1 hxRem).2
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxnotT, hTcard], ?_⟩
    intro u hu v huv
    rcases Finset.mem_insert.1 hu with rfl | huT
    · by_cases hvT : v ∈ T
      · exact Finset.mem_insert_of_mem hvT
      · exact (hxsink v (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvT⟩) huv).elim
    · exact Finset.mem_insert_of_mem (hTcl u huT v huv)

lemma lower_bound_off {n d : ℕ} (hdn : d < n) (hnd : n ≤ 2 * d + 1)
    (PR PC R C : Fin n → Finset (Fin n))
    (hv : OffValid d PR PC R C)
    (huniq : ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C) :
    (2 * n * d - n * (n - 1)) + ((d + 1) ^ 2 - n) ≤
      (∑ i : Fin n, (PR i).card) + (∑ z : Fin n, (PC z).card) := by
  classical
  obtain ⟨hRdeg, hCdeg⟩ := unique_full_degrees hdn PR PC R C hv huniq
  have hacyc := unique_free_acyclic PR PC R C hv huniq
  have h2d : 2 * (d + 1) ≤ Fintype.card (Bool × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨T, hTcard, hTcl⟩ := exists_upward_closed (FreeArc PR PC R C) hacyc (2 * (d + 1)) h2d
  let A : Finset (Fin n) := Finset.univ.filter (fun i => (false, i) ∈ T)
  let B : Finset (Fin n) := Finset.univ.filter (fun z => (true, z) ∈ T)
  have hAB_card : A.card + B.card = 2 * (d + 1) := by
    have hdisj : Disjoint (A.image (fun i => (false, i))) (B.image (fun z => (true, z))) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [Finset.mem_image] at hxA hxB
      obtain ⟨_, _, rfl⟩ := hxA
      obtain ⟨_, _, h2⟩ := hxB
      cases h2
    have hunion : A.image (fun i => (false, i)) ∪ B.image (fun z => (true, z)) = T := by
      ext ⟨b, x⟩
      cases b <;> simp [A, B]
    have h1 : (A.image (fun i => (false, i))).card = A.card :=
      Finset.card_image_of_injective A (fun _ _ h => by cases h; rfl)
    have h2 : (B.image (fun z => (true, z))).card = B.card :=
      Finset.card_image_of_injective B (fun _ _ h => by cases h; rfl)
    rw [← h1, ← h2, ← Finset.card_union_of_disjoint hdisj, hunion, hTcard]
  let Off : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let D : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ R p.1 ∧ p.1 ∈ C p.2)
  let E_R : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ R p.1)
  let E_C : Finset (Fin n × Fin n) := Off.filter (fun p => p.1 ∈ C p.2)
  have hER_card : E_R.card = n * d := by
    have h1 : E_R = Finset.univ.biUnion (fun i : Fin n => (R i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩
      simp only [E_R, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, hz⟩; exact ⟨i, z, hz, rfl⟩
      · rintro ⟨i', z', hz, h⟩; cases h; exact ⟨fun he => (hv.1 i).1 (he ▸ hz), hz⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left, hRdeg,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  have hEC_card : E_C.card = n * d := by
    have h1 : E_C = Finset.univ.biUnion (fun z : Fin n => (C z).image (fun i => (i, z))) := by
      ext ⟨i, z⟩
      simp only [E_C, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, hi⟩; exact ⟨z, i, hi, rfl⟩
      · rintro ⟨z', i', hi, h⟩; cases h; exact ⟨fun he => (hv.2.1 z).1 (he.symm ▸ hi), hi⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left, hCdeg,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  have hOff_card : Off.card = n * (n - 1) := by
    have h1 : Off = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩
      simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
      constructor
      · intro h; exact ⟨i, z, ⟨h.symm, trivial⟩, rfl⟩
      · rintro ⟨_, _, ⟨h1, _⟩, h2⟩; cases h2; exact h1.symm
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, smul_eq_mul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  have hD_card : D.card = 2 * n * d - n * (n - 1) := by
    have hu : E_R ∪ E_C = Off := by
      ext ⟨i, z⟩
      simp only [E_R, E_C, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hv.2.2 i z h with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hi : E_R ∩ E_C = D := by
      ext ⟨i, z⟩
      simp only [E_R, E_C, D, Off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hci := Finset.card_union_add_card_inter E_R E_C
    rw [hu, hi, hER_card, hEC_card, hOff_card] at hci
    have h2nd : n * d + n * d = 2 * n * d := by ring
    omega
  let PinR : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ PR p.1)
  let PinC : Finset (Fin n × Fin n) := Off.filter (fun p => p.1 ∈ PC p.2)
  have hPinR_card : PinR.card = ∑ i : Fin n, (PR i).card := by
    have h1 : PinR = Finset.univ.biUnion (fun i : Fin n => (PR i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩
      simp only [PinR, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, hz⟩; exact ⟨i, z, hz, rfl⟩
      · rintro ⟨_, _, hz, h⟩; cases h; exact ⟨fun he => (hv.1 i).1 ((hv.1 i).2.1 (he ▸ hz)), hz⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  have hPinC_card : PinC.card = ∑ z : Fin n, (PC z).card := by
    have h1 : PinC = Finset.univ.biUnion (fun z : Fin n => (PC z).image (fun i => (i, z))) := by
      ext ⟨i, z⟩
      simp only [PinC, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, hi⟩; exact ⟨z, i, hi, rfl⟩
      · rintro ⟨_, _, hi, h⟩; cases h; exact ⟨fun he => (hv.2.1 z).1 ((hv.2.1 z).2.1 (he.symm ▸ hi)), hi⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  let AB_off : Finset (Fin n × Fin n) := (A ×ˢ B).filter (fun p => p.1 ≠ p.2)
  have hAB_off_le : AB_off.card + (2 * d + 2 - n) ≤ (d + 1) ^ 2 := by
    have hdiag : ((A ×ˢ B).filter (fun p => p.1 = p.2)).card = (A ∩ B).card := by
      have h1 : (A ×ˢ B).filter (fun p => p.1 = p.2) = (A ∩ B).image (fun i => (i, i)) := by
        ext ⟨i, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hi, hz⟩, rfl⟩; exact ⟨i, ⟨hi, hz⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, h⟩; cases h; exact ⟨⟨hk1, hk2⟩, rfl⟩
      rw [h1, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hsplit : AB_off.card + ((A ×ˢ B).filter (fun p => p.1 = p.2)).card = (A ×ˢ B).card := by
      have hdisj : Disjoint AB_off ((A ×ˢ B).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [AB_off, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext p; simp only [AB_off, Finset.mem_union, Finset.mem_filter]; tauto
    have hprod : (A ×ˢ B).card = A.card * B.card := Finset.card_product A B
    have hamgm : A.card * B.card ≤ (d + 1) ^ 2 := by
      have hsq : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
      rw [hAB_card] at hsq
      nlinarith
    have hinter : 2 * d + 2 - n ≤ (A ∩ B).card := by
      have hu := Finset.card_union_add_card_inter A B
      have hule : (A ∪ B).card ≤ n := by
        calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega
    omega
  let ER_A := E_R.filter (fun p => p.1 ∈ A)
  let EC_B := E_C.filter (fun p => p.2 ∈ B)
  have hERA_card : ER_A.card = A.card * d := by
    have h1 : ER_A = A.biUnion (fun i => (R i).image (fun z => (i, z))) := by
      ext ⟨i, z⟩
      simp only [ER_A, E_R, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hz⟩, hiA⟩; exact ⟨i, hiA, z, hz, rfl⟩
      · rintro ⟨_, hiA, _, hz, h⟩; cases h; exact ⟨⟨fun he => (hv.1 i).1 (he ▸ hz), hz⟩, hiA⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left, hRdeg,
        Finset.sum_const, smul_eq_mul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  have hECB_card : EC_B.card = B.card * d := by
    have h1 : EC_B = B.biUnion (fun z => (C z).image (fun i => (i, z))) := by
      ext ⟨i, z⟩
      simp only [EC_B, E_C, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hi⟩, hzB⟩; exact ⟨z, hzB, i, hi, rfl⟩
      · rintro ⟨_, hzB, _, hi, h⟩; cases h; exact ⟨⟨fun he => (hv.2.1 z).1 (he.symm ▸ hi), hi⟩, hzB⟩
    rw [h1, Finset.card_biUnion]
    · simp only [card_image_prod_right, card_image_prod_left, hCdeg,
        Finset.sum_const, smul_eq_mul]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
      exact hij (by cases h2; rfl)
  let FreeR := ER_A.filter (fun p => p.1 ∉ C p.2 ∧ p.2 ∉ PR p.1)
  let FreeC := EC_B.filter (fun p => p.2 ∉ R p.1 ∧ p.1 ∉ PC p.2)
  let D_int := D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)
  have hdisj1 : Disjoint FreeR FreeC := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [FreeR, FreeC, ER_A, EC_B, E_R, E_C, Finset.mem_filter] at hp1 hp2
    exact hp2.2.1 hp1.1.1.2
  have hdisj2 : Disjoint (FreeR ∪ FreeC) D_int := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, FreeR, FreeC, D_int, D, Finset.mem_filter] at hp1 hp2
    rcases hp1 with h1 | h2
    · exact h1.2.1 hp2.1.2.2
    · exact h2.2.1 hp2.1.2.1
  have hsub_AB : FreeR ∪ FreeC ∪ D_int ⊆ AB_off := by
    intro ⟨i, z⟩ hp
    simp only [Finset.mem_union, FreeR, FreeC, D_int, ER_A, EC_B, E_R, E_C, D, Off, AB_off,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with (⟨⟨⟨hne, hzR⟩, hiA⟩, hiNotC, hzNotP⟩ | ⟨⟨⟨hne, hiC⟩, hzB⟩, hzNotR, hiNotP⟩) | ⟨⟨hne, _, _⟩, hiA, hzB⟩
    · have hiT : (false, i) ∈ T := (Finset.mem_filter.1 hiA).2
      have hzT : (true, z) ∈ T := hTcl (false, i) hiT (true, z) ⟨hzR, hiNotC, hzNotP⟩
      exact ⟨⟨hiA, Finset.mem_filter.2 ⟨Finset.mem_univ z, hzT⟩⟩, hne⟩
    · have hzT : (true, z) ∈ T := (Finset.mem_filter.1 hzB).2
      have hiT : (false, i) ∈ T := hTcl (true, z) hzT (false, i) ⟨hiC, hzNotR, hiNotP⟩
      exact ⟨⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, hiT⟩, hzB⟩, hne⟩
    · exact ⟨⟨hiA, hzB⟩, hne⟩
  have hfree_le : FreeR.card + FreeC.card + D_int.card ≤ AB_off.card := by
    have h1 := Finset.card_le_card hsub_AB
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1
    exact h1
  let PinR_A := ER_A.filter (fun p => p.2 ∈ PR p.1)
  let PinC_B := EC_B.filter (fun p => p.1 ∈ PC p.2)
  have hER_cover : ER_A.card ≤ FreeR.card + PinR_A.card := by
    have hsub : ER_A ⊆ FreeR ∪ PinR_A := by
      intro ⟨i, z⟩ hp
      simp only [Finset.mem_union, FreeR, PinR_A, Finset.mem_filter]
      by_cases hpz : z ∈ PR i
      · exact Or.inr ⟨hp, hpz⟩
      · left
        refine ⟨hp, ?_, hpz⟩
        intro hiC
        have hzR : z ∈ R i := by simp only [ER_A, E_R, Finset.mem_filter] at hp; exact hp.1.2
        exact hpz (unique_doubles_pinned PR PC R C hv huniq i z hzR hiC).1
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hEC_cover : EC_B.card ≤ FreeC.card + PinC_B.card := by
    have hsub : EC_B ⊆ FreeC ∪ PinC_B := by
      intro ⟨i, z⟩ hp
      simp only [Finset.mem_union, FreeC, PinC_B, Finset.mem_filter]
      by_cases hpi : i ∈ PC z
      · exact Or.inr ⟨hp, hpi⟩
      · left
        refine ⟨hp, ?_, hpi⟩
        intro hzR
        have hiC : i ∈ C z := by simp only [EC_B, E_C, Finset.mem_filter] at hp; exact hp.1.2
        exact hpi (unique_doubles_pinned PR PC R C hv huniq i z hzR hiC).2
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hD_sub_PinR : D ⊆ PinR := by
    intro ⟨i, z⟩ hp
    simp only [D, PinR, Off, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, (unique_doubles_pinned PR PC R C hv huniq i z hp.2.1 hp.2.2).1⟩
  have hD_sub_PinC : D ⊆ PinC := by
    intro ⟨i, z⟩ hp
    simp only [D, PinC, Off, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, (unique_doubles_pinned PR PC R C hv huniq i z hp.2.1 hp.2.2).2⟩
  have hPinR_split : PinR_A.card + (D \ PinR_A).card ≤ PinR.card := by
    have hsub : PinR_A ∪ (D \ PinR_A) ⊆ PinR := by
      intro p hp
      rcases Finset.mem_union.1 hp with h1 | h2
      · simp only [PinR_A, ER_A, E_R, PinR, Finset.mem_filter] at h1 ⊢
        exact ⟨h1.1.1.1, h1.2⟩
      · exact hD_sub_PinR (Finset.mem_sdiff.1 h2).1
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    exact Finset.card_le_card hsub
  have hPinC_split : PinC_B.card + (D \ PinC_B).card ≤ PinC.card := by
    have hsub : PinC_B ∪ (D \ PinC_B) ⊆ PinC := by
      intro p hp
      rcases Finset.mem_union.1 hp with h1 | h2
      · simp only [PinC_B, EC_B, E_C, PinC, Finset.mem_filter] at h1 ⊢
        exact ⟨h1.1.1.1, h1.2⟩
      · exact hD_sub_PinC (Finset.mem_sdiff.1 h2).1
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    exact Finset.card_le_card hsub
  have hD_inter : D.card + D_int.card ≤ (D ∩ PinR_A).card + (D ∩ PinC_B).card + (D \ PinR_A).card + (D \ PinC_B).card := by
    have h1 : (D ∩ PinR_A).card + (D \ PinR_A).card = D.card := Finset.card_inter_add_card_sdiff D PinR_A
    have h2 : (D ∩ PinC_B).card + (D \ PinC_B).card = D.card := Finset.card_inter_add_card_sdiff D PinC_B
    have hsub : D_int ⊆ D := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    omega
  have hD_sdiff_bound : D.card ≤ (D \ PinR_A).card + (D \ PinC_B).card + D_int.card := by
    have hsub : D ⊆ (D \ PinR_A) ∪ (D \ PinC_B) ∪ D_int := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : p ∈ PinR_A
      · by_cases h2 : p ∈ PinC_B
        · right
          simp only [D_int, Finset.mem_filter]
          refine ⟨hp, ?_, ?_⟩
          · simp only [PinR_A, ER_A, Finset.mem_filter] at h1; exact h1.1.2
          · simp only [PinC_B, EC_B, Finset.mem_filter] at h2; exact h2.1.2
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
    calc D.card ≤ ((D \ PinR_A) ∪ (D \ PinC_B) ∪ D_int).card := Finset.card_le_card hsub
      _ ≤ ((D \ PinR_A) ∪ (D \ PinC_B)).card + D_int.card := Finset.card_union_le _ _
      _ ≤ (D \ PinR_A).card + (D \ PinC_B).card + D_int.card := by linarith [Finset.card_union_le (D \ PinR_A) (D \ PinC_B)]
  have hsum_deg : ER_A.card + EC_B.card = 2 * (d + 1) * d := by
    rw [hERA_card, hECB_card, ← Nat.add_mul, hAB_card]
  rw [← hPinR_card, ← hPinC_card]
  have h2 : 2 * (d + 1) * d ≤ (d + 1) ^ 2 - (2 * d + 2 - n) - D_int.card + PinR_A.card + PinC_B.card := by omega
  have hgoal : D.card + ((d + 1) ^ 2 - n) ≤ PinR.card + PinC.card := by
    have halg : 2 * (d + 1) * d + (2 * d + 2 - n) = (d + 1) ^ 2 + ((d + 1) ^ 2 - n) := by
      have hle1 : n ≤ (d + 1) ^ 2 := by
        calc n ≤ 2 * d + 1 := hnd
          _ ≤ (d + 1) ^ 2 := by nlinarith only []
      have hle2 : n ≤ 2 * d + 2 := by omega
      have hsq : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
      have h2d : 2 * (d + 1) * d = 2 * (d * d) + 2 * d := by ring
      omega
    omega
  rw [hD_card] at hgoal
  exact hgoal

lemma exists_optimal_off {n d : ℕ} (hn : 1 ≤ n) (hdn : d < n) (hnd : n ≤ 2 * d + 1) :
    ∃ PR PC : Fin n → Finset (Fin n),
      (∀ i, i ∉ PR i) ∧ (∀ z, z ∉ PC z) ∧
      (∑ i : Fin n, (PR i).card) + (∑ z : Fin n, (PC z).card) =
        (2 * n * d - n * (n - 1)) + ((d + 1) ^ 2 - n) ∧
      ∃ R C : Fin n → Finset (Fin n),
        OffValid d PR PC R C ∧ ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C := by
  classical
  let m : ℕ := (n - 1) / 2
  let s : ℕ := 2 * m + 1
  have hs_lt : s < 2 * n := by omega
  have hm_le : m ≤ d := by omega
  have hm'_le : n - 1 - m ≤ d := by omega
  let posR : Fin n → ℕ := fun i => 2 * i.val
  let posC : Fin n → ℕ := fun z => (2 * z.val + s) % (2 * n)
  have hposR_lt : ∀ i, posR i < 2 * n := fun i => by have := i.isLt; simp only [posR]; omega
  have hposC_lt : ∀ z, posC z < 2 * n := fun z => Nat.mod_lt _ (by omega)
  have hposC_eq : ∀ z, posC z = if 2 * z.val + s < 2 * n then 2 * z.val + s else 2 * z.val + s - 2 * n := by
    intro z
    have hzz := z.isLt
    simp only [posC]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc (2 * z.val + s) % (2 * n) = ((2 * z.val + s - 2 * n) + 2 * n) % (2 * n) := by congr 1; omega
        _ = (2 * z.val + s - 2 * n) % (2 * n) := Nat.add_mod_right _ _
        _ = 2 * z.val + s - 2 * n := Nat.mod_eq_of_lt (by omega)
  have hposC_inj : Function.Injective posC := by
    intro z1 z2 h
    have h1 := hposC_eq z1; have h2 := hposC_eq z2
    have hz1 := z1.isLt; have hz2 := z2.isLt
    rw [h1, h2] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have hposR_even : ∀ i, posR i % 2 = 0 := fun i => by simp [posR]
  have hposC_odd : ∀ z, posC z % 2 = 1 := by
    intro z
    have hmod : (2 * z.val + s) % (2 * n) % 2 = (2 * z.val + s) % 2 := by
      have h1 : 2 ∣ 2 * n := ⟨n, rfl⟩
      exact Nat.mod_mod_of_dvd _ h1
    simp only [posC, hmod, s]; omega
  let offRC : Fin n → Fin n → ℕ := fun i z => (posC z + 2 * n - posR i) % (2 * n)
  let offCR : Fin n → Fin n → ℕ := fun z i => (posR i + 2 * n - posC z) % (2 * n)
  have hoffRC_eq : ∀ i z, offRC i z = if posR i ≤ posC z then posC z - posR i else posC z + 2 * n - posR i := by
    intro i z
    have h1 := hposR_lt i; have h2 := hposC_lt z
    simp only [offRC]
    split_ifs with h
    · rw [show posC z + 2 * n - posR i = (posC z - posR i) + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hoffCR_eq : ∀ z i, offCR z i = if posC z ≤ posR i then posR i - posC z else posR i + 2 * n - posC z := by
    intro z i
    have h1 := hposR_lt i; have h2 := hposC_lt z
    simp only [offCR]
    split_ifs with h
    · rw [show posR i + 2 * n - posC z = (posR i - posC z) + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hoff_odd : ∀ i z, offRC i z % 2 = 1 := by
    intro i z
    have h1 : 2 ∣ 2 * n := ⟨n, rfl⟩
    have h2 := Nat.mod_mod_of_dvd (posC z + 2 * n - posR i) h1
    have hlt := hposR_lt i
    have hpe := hposR_even i
    have hpo := hposC_odd z
    simp only [offRC, h2]; omega
  have hoff_sum : ∀ i z, offRC i z + offCR z i = 2 * n := by
    intro i z
    have h1 := hposR_lt i
    have h2 := hposC_lt z
    have hne : posR i ≠ posC z := by
      have he := hposR_even i; have ho := hposC_odd z; omega
    rw [hoffRC_eq, hoffCR_eq]
    split_ifs <;> omega
  have hoff_diag : ∀ i z, offRC i z = s ↔ i = z := by
    intro i z
    have hi := i.isLt; have hzz := z.isLt
    have hrc := hoffRC_eq i z
    have hpc := hposC_eq z
    constructor
    · intro h
      rw [hrc, hpc] at h
      simp only [posR] at h
      apply Fin.ext
      split_ifs at h <;> omega
    · rintro rfl
      rw [hrc, hpc]
      simp only [posR]
      split_ifs <;> omega
  have hoffRC_inj : ∀ i, Function.Injective (fun z : Fin n => offRC i z / 2) := by
    intro i z1 z2 h
    dsimp only at h
    have ho1 := hoff_odd i z1; have ho2 := hoff_odd i z2
    have heq : offRC i z1 = offRC i z2 := by omega
    rw [hoffRC_eq, hoffRC_eq] at heq
    have h1 := hposR_lt i; have hz1 := hposC_lt z1; have hz2 := hposC_lt z2
    have hpc : posC z1 = posC z2 := by split_ifs at heq <;> omega
    exact hposC_inj hpc
  have hoffCR_inj : ∀ z, Function.Injective (fun i : Fin n => offCR z i / 2) := by
    intro z i1 i2 h
    dsimp only at h
    have ho1 := hoff_odd i1 z; have ho2 := hoff_odd i2 z
    have hs1 := hoff_sum i1 z; have hs2 := hoff_sum i2 z
    have heq : offCR z i1 = offCR z i2 := by omega
    rw [hoffCR_eq, hoffCR_eq] at heq
    have hz := hposC_lt z; have hi1 := hposR_lt i1; have hi2 := hposR_lt i2
    have hpr : posR i1 = posR i2 := by split_ifs at heq <;> omega
    simp only [posR] at hpr
    apply Fin.ext; omega
  have hoff_t_bij_R : ∀ i : Fin n,
      (Finset.univ : Finset (Fin n)).image (fun z => offRC i z / 2) = Finset.range n := by
    intro i
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨z, rfl⟩ := ht
      have hlt : offRC i z < 2 * n := Nat.mod_lt _ (by omega)
      rw [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injective _ (hoffRC_inj i), Finset.card_univ, Fintype.card_fin, Finset.card_range]
  have hoff_t_bij_C : ∀ z : Fin n,
      (Finset.univ : Finset (Fin n)).image (fun i => offCR z i / 2) = Finset.range n := by
    intro z
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨i, rfl⟩ := ht
      have hlt : offCR z i < 2 * n := Nat.mod_lt _ (by omega)
      rw [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injective _ (hoffCR_inj z), Finset.card_univ, Fintype.card_fin, Finset.card_range]
  let R : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun z => z ≠ i ∧ offRC i z / 2 ≤ d)
  let C : Fin n → Finset (Fin n) := fun z =>
    Finset.univ.filter (fun i => i ≠ z ∧ offCR z i / 2 ≤ d)
  let PR : Fin n → Finset (Fin n) := fun i =>
    (R i).filter (fun z => i ∈ C z ∨ posC z < posR i)
  let PC : Fin n → Finset (Fin n) := fun z =>
    (C z).filter (fun i => z ∈ R i ∨ posR i < posC z)
  have hR_card : ∀ i, (R i).card = d := by
    intro i
    have himg : (R i).image (fun z => offRC i z / 2) = (Finset.range (d + 1)).erase m := by
      ext t
      simp only [Finset.mem_image, R, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨z, ⟨hzi, htd⟩, rfl⟩
        refine ⟨?_, by omega⟩
        intro heq
        have ho := hoff_odd i z
        have hofs : offRC i z = s := by simp only [s]; omega
        exact hzi ((hoff_diag i z).1 hofs).symm
      · rintro ⟨htm, htd⟩
        have ht_in : t ∈ Finset.range n := Finset.mem_range.2 (by omega)
        rw [← hoff_t_bij_R i, Finset.mem_image] at ht_in
        obtain ⟨z, _, hz⟩ := ht_in
        refine ⟨z, ⟨?_, by omega⟩, hz⟩
        intro hzi; subst hzi
        have hofs := (hoff_diag z z).2 rfl
        rw [hofs] at hz
        simp only [s] at hz; omega
    rw [← Finset.card_image_of_injective _ (hoffRC_inj i), himg, Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)),
      Finset.card_range]
    omega
  have hC_card : ∀ z, (C z).card = d := by
    intro z
    have himg : (C z).image (fun i => offCR z i / 2) = (Finset.range (d + 1)).erase (n - 1 - m) := by
      ext t
      simp only [Finset.mem_image, C, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hiz, htd⟩, rfl⟩
        refine ⟨?_, by omega⟩
        intro heq
        have ho := hoff_odd i z; have hsum := hoff_sum i z
        have hofs : offRC i z = s := by simp only [s]; omega
        exact hiz ((hoff_diag i z).1 hofs)
      · rintro ⟨htm, htd⟩
        have ht_in : t ∈ Finset.range n := Finset.mem_range.2 (by omega)
        rw [← hoff_t_bij_C z, Finset.mem_image] at ht_in
        obtain ⟨i, _, hi⟩ := ht_in
        refine ⟨i, ⟨?_, by omega⟩, hi⟩
        intro hiz; subst hiz
        have hofs := (hoff_diag i i).2 rfl
        have hsum := hoff_sum i i
        rw [hofs] at hsum
        simp only [s] at hsum; omega
    rw [← Finset.card_image_of_injective _ (hoffCR_inj z), himg, Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)),
      Finset.card_range]
    omega
  have hv : OffValid d PR PC R C := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨by simp [R], Finset.filter_subset _ _, by rw [hR_card]⟩
    · intro z
      refine ⟨by simp [C], Finset.filter_subset _ _, by rw [hC_card]⟩
    · intro i z hiz
      have ho := hoff_odd i z
      have hsum := hoff_sum i z
      by_cases h1 : offRC i z / 2 ≤ d
      · left; exact Finset.mem_filter.2 ⟨Finset.mem_univ z, hiz.symm, h1⟩
      · right; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hiz, by omega⟩
  have huniq : ∀ R' C', OffValid d PR PC R' C' → R' = R ∧ C' = C := by
    intro R' C' hv'
    let remR : Fin n → Finset (Fin n) := fun i => R i \ R' i
    let remC : Fin n → Finset (Fin n) := fun z => C z \ C' z
    let posV : Bool × Fin n → ℕ := fun v => match v with | (false, i) => posR i | (true, z) => posC z
    have hremR_prop : ∀ i z, z ∈ remR i → i ∉ C z ∧ posR i < posC z ∧ i ∈ C' z := by
      intro i z hz
      have ⟨hzR, hzNotR'⟩ := Finset.mem_sdiff.1 hz
      have hne : i ≠ z := fun h => (hv.1 i).1 (h ▸ hzR)
      have hnotP : z ∉ PR i := fun h => hzNotR' ((hv'.1 i).2.1 h)
      simp only [PR, Finset.mem_filter, not_and, not_or] at hnotP
      obtain ⟨hiNotC, hle⟩ := hnotP hzR
      have hposne : posR i ≠ posC z := by have := hposR_even i; have := hposC_odd z; omega
      have hiC' : i ∈ C' z := by
        rcases hv'.2.2 i z hne with h1 | h2
        · exact (hzNotR' h1).elim
        · exact h2
      exact ⟨hiNotC, by omega, hiC'⟩
    have hremC_prop : ∀ z i, i ∈ remC z → z ∉ R i ∧ posC z < posR i ∧ z ∈ R' i := by
      intro z i hi
      have ⟨hiC, hiNotC'⟩ := Finset.mem_sdiff.1 hi
      have hne : i ≠ z := fun h => (hv.2.1 z).1 (h.symm ▸ hiC)
      have hnotP : i ∉ PC z := fun h => hiNotC' ((hv'.2.1 z).2.1 h)
      simp only [PC, Finset.mem_filter, not_and, not_or] at hnotP
      obtain ⟨hzNotR, hle⟩ := hnotP hiC
      have hposne : posR i ≠ posC z := by have := hposR_even i; have := hposC_odd z; omega
      have hzR' : z ∈ R' i := by
        rcases hv'.2.2 i z hne with h1 | h2
        · exact h1
        · exact (hiNotC' h2).elim
      exact ⟨hzNotR, by omega, hzR'⟩
    have hrem_empty : (∀ i, remR i = ∅) ∧ (∀ z, remC z = ∅) := by
      by_contra hne
      let badV : Finset (Bool × Fin n) := Finset.univ.filter (fun v =>
        match v with
        | (false, i) => ∃ z, i ∈ remC z
        | (true, z) => ∃ i, z ∈ remR i)
      have hbad_ne : badV.Nonempty := by
        push_neg at hne
        by_cases h1 : ∃ i, (remR i).Nonempty
        · obtain ⟨i, z, hz⟩ := h1
          exact ⟨(true, z), Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hz⟩⟩
        · push_neg at h1
          obtain ⟨z, hz⟩ := hne h1
          obtain ⟨i, hi⟩ := hz
          exact ⟨(false, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hi⟩⟩
      obtain ⟨v, hvbad, hvmax⟩ := Finset.exists_max_image badV posV hbad_ne
      rcases v with ⟨b, u⟩
      cases b
      · simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and] at hvbad
        obtain ⟨z0, hz0⟩ := hvbad
        have hadd_sub : (Finset.univ.filter (fun z => u ∈ remC z)) ⊆ R' u \ R u := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          obtain ⟨hzNotR, _, hzR'⟩ := hremC_prop z u hz
          exact Finset.mem_sdiff.2 ⟨hzR', hzNotR⟩
        have hpos_add : 1 ≤ (R' u \ R u).card :=
          Finset.card_pos.2 ⟨z0, hadd_sub (Finset.mem_filter.2 ⟨Finset.mem_univ z0, hz0⟩)⟩
        have hcard_id : (R u).card + (R' u \ R u).card = (R' u).card + (R u \ R' u).card := by
          have h1 := Finset.card_inter_add_card_sdiff (R u) (R' u)
          have h2 := Finset.card_inter_add_card_sdiff (R' u) (R u)
          rw [Finset.inter_comm] at h2
          omega
        have hRdeg := hR_card u
        have hR'le := (hv'.1 u).2.2
        have hrem_pos : 1 ≤ (remR u).card := by change 1 ≤ (R u \ R' u).card; omega
        obtain ⟨z1, hz1⟩ := Finset.card_pos.1 hrem_pos
        have ⟨_, hlt, _⟩ := hremR_prop u z1 hz1
        have hz1bad : (true, z1) ∈ badV := Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hz1⟩
        have hle := hvmax (true, z1) hz1bad
        simp only [posV] at hle
        omega
      · simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and] at hvbad
        obtain ⟨i0, hi0⟩ := hvbad
        have hadd_sub : (Finset.univ.filter (fun i => u ∈ remR i)) ⊆ C' u \ C u := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨hiNotC, _, hiC'⟩ := hremR_prop i u hi
          exact Finset.mem_sdiff.2 ⟨hiC', hiNotC⟩
        have hpos_add : 1 ≤ (C' u \ C u).card :=
          Finset.card_pos.2 ⟨i0, hadd_sub (Finset.mem_filter.2 ⟨Finset.mem_univ i0, hi0⟩)⟩
        have hcard_id : (C u).card + (C' u \ C u).card = (C' u).card + (C u \ C' u).card := by
          have h1 := Finset.card_inter_add_card_sdiff (C u) (C' u)
          have h2 := Finset.card_inter_add_card_sdiff (C' u) (C u)
          rw [Finset.inter_comm] at h2
          omega
        have hCdeg := hC_card u
        have hC'le := (hv'.2.1 u).2.2
        have hrem_pos : 1 ≤ (remC u).card := by change 1 ≤ (C u \ C' u).card; omega
        obtain ⟨i1, hi1⟩ := Finset.card_pos.1 hrem_pos
        have ⟨_, hlt, _⟩ := hremC_prop u i1 hi1
        have hi1bad : (false, i1) ∈ badV := Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hi1⟩
        have hle := hvmax (false, i1) hi1bad
        simp only [posV] at hle
        omega
    constructor
    · funext i
      have hsub : R i ⊆ R' i := Finset.sdiff_eq_empty_iff_subset.1 (hrem_empty.1 i)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hR_card i]; exact (hv'.1 i).2.2)).symm
    · funext z
      have hsub : C z ⊆ C' z := Finset.sdiff_eq_empty_iff_subset.1 (hrem_empty.2 z)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hC_card z]; exact (hv'.2.1 z).2.2)).symm
  have hcost : (∑ i : Fin n, (PR i).card) + (∑ z : Fin n, (PC z).card) =
      (2 * n * d - n * (n - 1)) + ((d + 1) ^ 2 - n) := by
    let Off : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    let D : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ R p.1 ∧ p.1 ∈ C p.2)
    let BackR : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ R p.1 ∧ posC p.2 < posR p.1)
    let BackC : Finset (Fin n × Fin n) := Off.filter (fun p => p.1 ∈ C p.2 ∧ posR p.1 < posC p.2)
    let PinR : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ PR p.1)
    let PinC : Finset (Fin n × Fin n) := Off.filter (fun p => p.1 ∈ PC p.2)
    have hPRc : PinR.card = ∑ i : Fin n, (PR i).card := by
      have h1 : PinR = Finset.univ.biUnion (fun i : Fin n => (PR i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [PinR, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, hz⟩; exact ⟨i, z, hz, rfl⟩
        · rintro ⟨_, _, hz, h⟩; cases h; exact ⟨fun he => (hv.1 i).1 ((hv.1 i).2.1 (he ▸ hz)), hz⟩
      rw [h1, Finset.card_biUnion]
      · simp only [card_image_prod_right, card_image_prod_left]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
    have hPCc : PinC.card = ∑ z : Fin n, (PC z).card := by
      have h1 : PinC = Finset.univ.biUnion (fun z : Fin n => (PC z).image (fun i => (i, z))) := by
        ext ⟨i, z⟩
        simp only [PinC, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, hi⟩; exact ⟨z, i, hi, rfl⟩
        · rintro ⟨_, _, hi, h⟩; cases h; exact ⟨fun he => (hv.2.1 z).1 ((hv.2.1 z).2.1 (he.symm ▸ hi)), hi⟩
      rw [h1, Finset.card_biUnion]
      · simp only [card_image_prod_right, card_image_prod_left]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
    have hPin_eq : PinR.card + PinC.card = D.card + BackR.card + BackC.card := by
      have h1 : PinR.card = (D.filter (fun p => posR p.1 < posC p.2)).card + BackR.card := by
        have hdisj : Disjoint (D.filter (fun p => posR p.1 < posC p.2)) BackR := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [D, BackR, Finset.mem_filter] at hp1 hp2; omega
        have hu : D.filter (fun p => posR p.1 < posC p.2) ∪ BackR = PinR := by
          ext ⟨i, z⟩
          have hne : posR i ≠ posC z := by have := hposR_even i; have := hposC_odd z; omega
          simp only [D, BackR, PinR, PR, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨⟨h1, h2, h3⟩, _⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h1, h2, Or.inl h3⟩
            · exact ⟨h1, h2, Or.inr h3⟩
          · rintro ⟨h1, h2, h3 | h3⟩
            · by_cases hlt : posR i < posC z
              · exact Or.inl ⟨⟨h1, h2, h3⟩, hlt⟩
              · exact Or.inr ⟨h1, h2, by omega⟩
            · exact Or.inr ⟨h1, h2, h3⟩
        rw [← hu, Finset.card_union_of_disjoint hdisj]
      have h2 : PinC.card = (D.filter (fun p => posC p.2 < posR p.1)).card + BackC.card := by
        have hdisj : Disjoint (D.filter (fun p => posC p.2 < posR p.1)) BackC := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [D, BackC, Finset.mem_filter] at hp1 hp2; omega
        have hu : D.filter (fun p => posC p.2 < posR p.1) ∪ BackC = PinC := by
          ext ⟨i, z⟩
          have hne : posR i ≠ posC z := by have := hposR_even i; have := hposC_odd z; omega
          simp only [D, BackC, PinC, PC, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨⟨h1, h2, h3⟩, _⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h1, h3, Or.inl h2⟩
            · exact ⟨h1, h2, Or.inr h3⟩
          · rintro ⟨h1, h2, h3 | h3⟩
            · by_cases hlt : posC z < posR i
              · exact Or.inl ⟨⟨h1, h3, h2⟩, hlt⟩
              · exact Or.inr ⟨h1, h2, by omega⟩
            · exact Or.inr ⟨h1, h2, h3⟩
        rw [← hu, Finset.card_union_of_disjoint hdisj]
      have hDsp : (D.filter (fun p => posR p.1 < posC p.2)).card + (D.filter (fun p => posC p.2 < posR p.1)).card = D.card := by
        have hdisj : Disjoint (D.filter (fun p => posR p.1 < posC p.2)) (D.filter (fun p => posC p.2 < posR p.1)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2; omega
        have hu : D.filter (fun p => posR p.1 < posC p.2) ∪ D.filter (fun p => posC p.2 < posR p.1) = D := by
          ext ⟨i, z⟩
          have hne : posR i ≠ posC z := by have := hposR_even i; have := hposC_odd z; omega
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt : posR i < posC z
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hu]
      omega
    have hD_card : D.card = 2 * n * d - n * (n - 1) := by
      let E_R := Off.filter (fun p => p.2 ∈ R p.1)
      let E_C := Off.filter (fun p => p.1 ∈ C p.2)
      have hERc : E_R.card = n * d := by
        have h1 : E_R = Finset.univ.biUnion (fun i : Fin n => (R i).image (fun z => (i, z))) := by
          ext ⟨i, z⟩
          simp only [E_R, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, hz⟩; exact ⟨i, z, hz, rfl⟩
          · rintro ⟨_, _, hz, h⟩; cases h; exact ⟨fun he => (hv.1 i).1 (he ▸ hz), hz⟩
        rw [h1, Finset.card_biUnion]
        · simp only [card_image_prod_right, card_image_prod_left, hR_card,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
      have hECc : E_C.card = n * d := by
        have h1 : E_C = Finset.univ.biUnion (fun z : Fin n => (C z).image (fun i => (i, z))) := by
          ext ⟨i, z⟩
          simp only [E_C, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, hi⟩; exact ⟨z, i, hi, rfl⟩
          · rintro ⟨_, _, hi, h⟩; cases h; exact ⟨fun he => (hv.2.1 z).1 (he.symm ▸ hi), hi⟩
        rw [h1, Finset.card_biUnion]
        · simp only [card_image_prod_right, card_image_prod_left, hC_card,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
      have hOffc : Off.card = n * (n - 1) := by
        have h1 : Off = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun z => (i, z))) := by
          ext ⟨i, z⟩
          simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
          constructor
          · intro h; exact ⟨i, z, ⟨h.symm, trivial⟩, rfl⟩
          · rintro ⟨_, _, ⟨h1, _⟩, h2⟩; cases h2; exact h1.symm
        rw [h1, Finset.card_biUnion]
        · simp only [card_image_prod_right, card_image_prod_left,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.sum_const, smul_eq_mul]
        · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
      have hu : E_R ∪ E_C = Off := by
        ext ⟨i, z⟩
        simp only [E_R, E_C, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases hv.2.2 i z h with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
      have hi : E_R ∩ E_C = D := by
        ext ⟨i, z⟩
        simp only [E_R, E_C, D, Off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hci := Finset.card_union_add_card_inter E_R E_C
      rw [hu, hi, hERc, hECc, hOffc] at hci
      have h2nd : n * d + n * d = 2 * n * d := by ring
      omega
    have hBackR : BackR.card = (∑ t ∈ (Finset.range (d + 1)).erase m, t) := by
      have hbij : BackR.card = ∑ t ∈ (Finset.range (d + 1)).erase m,
          (BackR.filter (fun p => offRC p.1 p.2 / 2 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨i, z⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          constructor
          · intro hp
            have hzR : z ∈ R i := (Finset.mem_filter.1 hp).2.1
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hzR
            refine ⟨offRC i z / 2, ⟨?_, by omega⟩, hp, rfl⟩
            intro heq
            have ho := hoff_odd i z
            have hofs : offRC i z = s := by simp only [s]; omega
            exact hzR.1 ((hoff_diag i z).1 hofs).symm
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hbij]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      have hfib : (BackR.filter (fun p => offRC p.1 p.2 / 2 = t)).image Prod.fst =
          Finset.univ.filter (fun i : Fin n => n - t ≤ i.val) := by
        ext i
        simp only [Finset.mem_image, BackR, Off, R, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i', z⟩, ⟨⟨_, ⟨_, _⟩, hlt⟩, htd⟩, hfst⟩
          dsimp only at hfst hlt htd
          subst hfst
          have ho := hoff_odd i' z
          have hofe : offRC i' z = 2 * t + 1 := by omega
          rw [hoffRC_eq] at hofe
          have h1 := hposR_lt i'; have h2 := hposC_lt z
          simp only [posR] at hofe hlt
          split_ifs at hofe <;> omega
        · intro hile
          have ht_in : t ∈ Finset.range n := Finset.mem_range.2 (by omega)
          rw [← hoff_t_bij_R i, Finset.mem_image] at ht_in
          obtain ⟨z, _, hzt⟩ := ht_in
          have ho := hoff_odd i z
          have hofe : offRC i z = 2 * t + 1 := by omega
          rw [hoffRC_eq] at hofe
          have hne : i ≠ z := by
            intro heq; subst heq
            have := (hoff_diag i i).2 rfl
            simp only [s] at this; omega
          have h1 := hposR_lt i; have h2 := hposC_lt z; have hi := i.isLt
          have hlt : posC z < posR i := by
            simp only [posR] at hofe ⊢
            split_ifs at hofe <;> omega
          exact ⟨(i, z), ⟨⟨hne, ⟨hne.symm, by dsimp only; omega⟩, hlt⟩, hzt⟩, rfl⟩
      have hinj : Set.InjOn Prod.fst (BackR.filter (fun p => offRC p.1 p.2 / 2 = t) : Set (Fin n × Fin n)) := by
        rintro ⟨i1, z1⟩ h1 ⟨i2, z2⟩ h2 heq
        dsimp only at heq; subst heq
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        exact Prod.ext rfl (hoffRC_inj i1 (h1.2.trans h2.2.symm))
      rw [← Finset.card_image_of_injOn hinj, hfib]
      have hcard_flt : (Finset.univ.filter (fun i : Fin n => n - t ≤ i.val)).card = t := by
        have h1 : (Finset.univ.filter (fun i : Fin n => n - t ≤ i.val)).image Fin.val =
            (Finset.range n).filter (fun k => n - t ≤ k) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
          · rintro ⟨hk1, hk2⟩; exact ⟨⟨k, hk1⟩, hk2, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, h1]
        have h2 : (Finset.range n).filter (fun k => n - t ≤ k) = Finset.Ico (n - t) n := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [h2, Nat.card_Ico]; omega
      exact hcard_flt
    have hBackC : BackC.card = (∑ t ∈ (Finset.range (d + 1)).erase (n - 1 - m), (t + 1)) := by
      have hbij : BackC.card = ∑ t ∈ (Finset.range (d + 1)).erase (n - 1 - m),
          (BackC.filter (fun p => offCR p.2 p.1 / 2 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨i, z⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          constructor
          · intro hp
            have hiC : i ∈ C z := (Finset.mem_filter.1 hp).2.1
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
            refine ⟨offCR z i / 2, ⟨?_, by omega⟩, hp, rfl⟩
            intro heq
            have ho := hoff_odd i z; have hsum := hoff_sum i z
            have hofs : offRC i z = s := by simp only [s]; omega
            exact hiC.1 ((hoff_diag i z).1 hofs)
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hbij]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      have hposC_bij : (Finset.univ : Finset (Fin n)).image (fun z => posC z / 2) = Finset.range n := by
        have hinj : Function.Injective (fun z : Fin n => posC z / 2) := by
          intro z1 z2 h
          dsimp only at h
          have ho1 := hposC_odd z1; have ho2 := hposC_odd z2
          exact hposC_inj (by omega)
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
          obtain ⟨z, rfl⟩ := hk
          have := hposC_lt z
          rw [Finset.mem_range]; omega
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, Finset.card_range]
      have hfib : (BackC.filter (fun p => offCR p.2 p.1 / 2 = t)).image (fun p => posC p.2 / 2) =
          (Finset.range n).filter (fun u => n - 1 - t ≤ u) := by
        ext u
        simp only [Finset.mem_image, BackC, Off, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨⟨i, z⟩, ⟨⟨_, ⟨_, _⟩, hlt⟩, htd⟩, rfl⟩
          dsimp only at hlt htd ⊢
          have ho := hoff_odd i z; have hsum := hoff_sum i z
          have hofe : offCR z i = 2 * t + 1 := by omega
          rw [hoffCR_eq] at hofe
          have h1 := hposR_lt i; have h2 := hposC_lt z; have hpo := hposC_odd z
          refine ⟨by omega, ?_⟩
          split_ifs at hofe <;> omega
        · rintro ⟨hult, hule⟩
          have hu_in : u ∈ Finset.range n := Finset.mem_range.2 hult
          rw [← hposC_bij, Finset.mem_image] at hu_in
          obtain ⟨z, _, huz⟩ := hu_in
          have ht_in : t ∈ Finset.range n := Finset.mem_range.2 (by omega)
          rw [← hoff_t_bij_C z, Finset.mem_image] at ht_in
          obtain ⟨i, _, hit⟩ := ht_in
          have ho := hoff_odd i z; have hsum := hoff_sum i z
          have hofe : offCR z i = 2 * t + 1 := by omega
          rw [hoffCR_eq] at hofe
          have hne : i ≠ z := by
            intro heq; subst heq
            have := (hoff_diag i i).2 rfl
            simp only [s] at this; omega
          have h1 := hposR_lt i; have h2 := hposC_lt z; have hpo := hposC_odd z
          have hlt : posR i < posC z := by
            split_ifs at hofe <;> omega
          exact ⟨(i, z), ⟨⟨hne, ⟨hne, by dsimp only; omega⟩, hlt⟩, hit⟩, huz⟩
      have hinj : Set.InjOn (fun p : Fin n × Fin n => posC p.2 / 2)
          (BackC.filter (fun p => offCR p.2 p.1 / 2 = t) : Set (Fin n × Fin n)) := by
        rintro ⟨i1, z1⟩ h1 ⟨i2, z2⟩ h2 heq
        dsimp only at heq
        have ho1 := hposC_odd z1; have ho2 := hposC_odd z2
        have hzeq : z1 = z2 := hposC_inj (by omega)
        subst hzeq
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        exact Prod.ext (hoffCR_inj z1 (h1.2.trans h2.2.symm)) rfl
      rw [← Finset.card_image_of_injOn hinj, hfib]
      have h2 : (Finset.range n).filter (fun u => n - 1 - t ≤ u) = Finset.Ico (n - 1 - t) n := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [h2, Nat.card_Ico]; omega
    have hsum_back : BackR.card + BackC.card = (d + 1) ^ 2 - n := by
      rw [hBackR, hBackC]
      have h1 : (∑ t ∈ (Finset.range (d + 1)).erase m, t) + m = ∑ t ∈ Finset.range (d + 1), t :=
        Finset.sum_erase_add _ _ (Finset.mem_range.2 (by omega))
      have h2 : (∑ t ∈ (Finset.range (d + 1)).erase (n - 1 - m), (t + 1)) + (n - 1 - m + 1) =
          ∑ t ∈ Finset.range (d + 1), (t + 1) :=
        Finset.sum_erase_add _ _ (Finset.mem_range.2 (by omega))
      have htot : (∑ t ∈ Finset.range (d + 1), t) + (∑ t ∈ Finset.range (d + 1), (t + 1)) = (d + 1) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        have hodd : ∀ k, (∑ t ∈ Finset.range k, (t + (t + 1))) = k ^ 2 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        exact hodd (d + 1)
      omega
    rw [← hPRc, ← hPCc, hPin_eq, hD_card]
    omega
  refine ⟨PR, PC, ?_, ?_, hcost, R, C, hv, huniq⟩
  · intro i hi; exact (hv.1 i).1 ((hv.1 i).2.1 hi)
  · intro z hz; exact (hv.2.1 z).1 ((hv.2.1 z).2.1 hz)

lemma main_proof :
    ∀ n : Nat, 1 ≤ n →
      let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
        ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
      let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) =>
        ReadsBack (2*n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
      let shallow := fun (C : Circuit) (h : Nat) =>
        ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
          ∀ j < C.size, level (2*n+j) ≤ h ∧
            ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)
      ∀ d h : Nat, d < n → n ≤ 2*d+1 → d+1 ≤ 2^h →
        let valid := fun (P M : Bool → Fin n → Finset (Fin n)) =>
          (∀ b i, i ∈ M b i ∧ P b i ⊆ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
            ∃ C, makes M C ∧ shallow C h
        let cost := fun (P : Bool → Fin n → Finset (Fin n)) =>
          Finset.univ.sum (fun i : Fin n => ((P false i).erase i).card + ((P true i).erase i).card)
        let k := (2*n*d - n*(n-1)) + ((d+1)^2-n)
        (∀ P, (∃! M, valid P M) → k ≤ cost P) ∧
          ∃ P, cost P = k ∧ ∃! M, valid P M := by
  intro n hn fits makes shallow d h hdn hnd hdh valid cost k
  have hvalid_iff : ∀ P M, valid P M ↔
      (∀ b i, i ∈ M b i) ∧
      OffValid d (fun i => (P false i).erase i) (fun z => (P true z).erase z)
        (fun i => (M false i).erase i) (fun z => (M true z).erase z) := by
    intro P M
    constructor
    · rintro ⟨hM, hfits, _⟩
      refine ⟨fun b i => (hM b i).1, ⟨?_, ?_, (fits_iff_cover M (fun b i => (hM b i).1)).1 hfits⟩⟩
      · intro i
        have ⟨hi, hsub, hcard⟩ := hM false i
        refine ⟨Finset.notMem_erase i _, Finset.erase_subset_erase i hsub, ?_⟩
        rw [Finset.card_erase_of_mem hi]; omega
      · intro z
        have ⟨hz, hsub, hcard⟩ := hM true z
        refine ⟨Finset.notMem_erase z _, Finset.erase_subset_erase z hsub, ?_⟩
        rw [Finset.card_erase_of_mem hz]; omega
    · rintro ⟨hdiag, hoff⟩
      have hM : ∀ b i, i ∈ M b i ∧ P b i ⊆ M b i ∧ (M b i).card ≤ d + 1 := by
        intro b i
        cases b
        · refine ⟨hdiag false i, ?_, ?_⟩
          · intro x hx
            by_cases hxi : x = i
            · subst hxi; exact hdiag false x
            · exact Finset.mem_of_mem_erase ((hoff.1 i).2.1 (Finset.mem_erase.2 ⟨hxi, hx⟩))
          · have hle := (hoff.1 i).2.2
            rw [Finset.card_erase_of_mem (hdiag false i)] at hle
            omega
        · refine ⟨hdiag true i, ?_, ?_⟩
          · intro x hx
            by_cases hxi : x = i
            · subst hxi; exact hdiag true x
            · exact Finset.mem_of_mem_erase ((hoff.2.1 i).2.1 (Finset.mem_erase.2 ⟨hxi, hx⟩))
          · have hle := (hoff.2.1 i).2.2
            rw [Finset.card_erase_of_mem (hdiag true i)] at hle
            omega
      exact ⟨hM, (fits_iff_cover M hdiag).2 hoff.2.2,
        exists_shallow_circuit hdh M (fun b i => ⟨(hM b i).1, (hM b i).2.2⟩)⟩
  constructor
  · intro P ⟨M, hMv, hMu⟩
    obtain ⟨hdiag, hoff⟩ := (hvalid_iff P M).1 hMv
    have huniq_off : ∀ R' C',
        OffValid d (fun i => (P false i).erase i) (fun z => (P true z).erase z) R' C' →
        R' = (fun i => (M false i).erase i) ∧ C' = (fun z => (M true z).erase z) := by
      intro R' C' hoff'
      let M' : Bool → Fin n → Finset (Fin n) := fun b i =>
        match b with | false => insert i (R' i) | true => insert i (C' i)
      have hM'diag : ∀ b i, i ∈ M' b i := by
        intro b i; cases b <;> exact Finset.mem_insert_self i _
      have hM'erR : (fun i => (M' false i).erase i) = R' := by
        funext i; exact Finset.erase_insert (hoff'.1 i).1
      have hM'erC : (fun z => (M' true z).erase z) = C' := by
        funext z; exact Finset.erase_insert (hoff'.2.1 z).1
      have hM'v : valid P M' := (hvalid_iff P M').2 ⟨hM'diag, by rw [hM'erR, hM'erC]; exact hoff'⟩
      have hMeq : M' = M := hMu M' hM'v
      subst hMeq
      exact ⟨hM'erR.symm, hM'erC.symm⟩
    have hlb := lower_bound_off hdn hnd _ _ _ _ hoff huniq_off
    have hcost_eq : cost P =
        (∑ i : Fin n, ((P false i).erase i).card) + (∑ z : Fin n, ((P true z).erase z).card) := by
      simp only [cost, Finset.sum_add_distrib]
    rw [hcost_eq]
    exact hlb
  · obtain ⟨PR, PC, hPRn, hPCn, hcost, R, C, hoff, huniq_off⟩ := exists_optimal_off hn hdn hnd
    let P : Bool → Fin n → Finset (Fin n) := fun b i => match b with | false => PR i | true => PC i
    let M : Bool → Fin n → Finset (Fin n) := fun b i => match b with | false => insert i (R i) | true => insert i (C i)
    have hPerR : (fun i => (P false i).erase i) = PR := by
      funext i; exact Finset.erase_eq_of_notMem (hPRn i)
    have hPerC : (fun z => (P true z).erase z) = PC := by
      funext z; exact Finset.erase_eq_of_notMem (hPCn z)
    have hMerR : (fun i => (M false i).erase i) = R := by
      funext i; exact Finset.erase_insert (hoff.1 i).1
    have hMerC : (fun z => (M true z).erase z) = C := by
      funext z; exact Finset.erase_insert (hoff.2.1 z).1
    refine ⟨P, ?_, M, ?_, ?_⟩
    · simp only [cost, Finset.sum_add_distrib]
      have h1 : ∀ i, ((P false i).erase i).card = (PR i).card := fun i => congrArg Finset.card (congrFun hPerR i)
      have h2 : ∀ i, ((P true i).erase i).card = (PC i).card := fun i => congrArg Finset.card (congrFun hPerC i)
      simp only [h1, h2]
      exact hcost
    · refine (hvalid_iff P M).2 ⟨fun b i => by cases b <;> exact Finset.mem_insert_self i _, ?_⟩
      rw [hPerR, hPerC, hMerR, hMerC]
      exact hoff
    · intro M' hM'v
      obtain ⟨hM'diag, hoff'⟩ := (hvalid_iff P M').1 hM'v
      rw [hPerR, hPerC] at hoff'
      obtain ⟨hReq, hCeq⟩ := huniq_off _ _ hoff'
      funext b i
      cases b
      · have h1 := congrFun hReq i
        simp only [M]
        rw [← h1, Finset.insert_erase (hM'diag false i)]
      · have h2 := congrFun hCeq i
        simp only [M]
        rw [← h2, Finset.insert_erase (hM'diag true i)]

end PEqualNP.Outside.L_lib_1931_aux

theorem PEqualNP.Outside.L_lib_1931 : (∀ n : Nat, 1 ≤ n →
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
  ∀ d h : Nat, d < n → n ≤ 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (P M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ P b i ⊆ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let cost := fun (P : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n => ((P false i).erase i).card + ((P true i).erase i).card)
    let k := (2*n*d - n*(n-1)) + ((d+1)^2-n)
    (∀ P, (∃! M, valid P M) → k ≤ cost P) ∧
      ∃ P, cost P = k ∧ ∃! M, valid P M) :=
  PEqualNP.Outside.L_lib_1931_aux.main_proof
