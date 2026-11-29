import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1941_aux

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
  simp only [oneHot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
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
    rw [ite_eq_right (by omega)]
    exact hok.1 w hw
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hok.2.1 g hg
    · rw [List.mem_singleton.1 hg]; exact ⟨rfl, rfl⟩
  · intro j hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt]
      dsimp only
      rw [ite_eq_right (by omega)]
      refine ⟨(hok.2.2 j hlt).1, fun w hw => ?_⟩
      have ⟨hw1, hw2⟩ := (hok.2.2 j hlt).2 w hw
      rw [ite_eq_right (by omega)]
      exact ⟨hw1, hw2⟩
    · have hjeq : j = gs.length := by simp at hj; omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      refine ⟨hd, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [ite_eq_right (by omega)]; exact ⟨hu, hlu⟩
      · rw [ite_eq_right (by omega)]; exact ⟨hv, hlv⟩
  · intro w hw; exact ite_eq_right (by omega)
  · exact ite_eq_left rfl
  · intro x hx
    rw [wires_snoc]
    have hlen : ((⟨gs, 0⟩ : Circuit).wires x).length = m + gs.length := by rw [wires_len, hx]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen, GateOp.eval]

lemma build_or_tree (m H : ℕ) :
    ∀ (d : ℕ) (_hd : d ≤ H) (gs : List Gate) (lvl : ℕ → ℕ),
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
    intro _hd gs lvl hok L hlen1 hlen2 hL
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

def Reg {n : ℕ} (d : ℕ) (R : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∉ R i) ∧
  (∀ i, (R i).card = d) ∧
  (∀ z, (Finset.univ.filter (fun i : Fin n => z ∈ R i)).card = d)

def compCol {n : ℕ} (R : Fin n → Finset (Fin n)) (z : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase z).filter (fun i => z ∉ R i)

def bankOf {n : ℕ} (R : Fin n → Finset (Fin n)) : Bool → Fin n → Finset (Fin n)
  | false, i => insert i (R i)
  | true, z => insert z (compCol R z)

lemma valid_iff_reg {n d : ℕ} (hn : n = 2 * d + 1)
    (M : Bool → Fin n → Finset (Fin n)) :
    ((∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧
     (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))) ↔
    Reg d (fun i => (M false i).erase i) ∧ M = bankOf (fun i => (M false i).erase i) := by
  classical
  let R : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let C : Fin n → Finset (Fin n) := fun z => (M true z).erase z
  constructor
  · rintro ⟨hM, hfits⟩
    have hdiag : ∀ b i, i ∈ M b i := fun b i => (hM b i).1
    have hcov := (fits_iff_cover M hdiag).1 hfits
    have hRle : ∀ i, (R i).card ≤ d := fun i => by
      have h1 := (hM false i).2
      have h2 := Finset.card_erase_of_mem (hdiag false i)
      dsimp only [R]; omega
    have hCle : ∀ z, (C z).card ≤ d := fun z => by
      have h1 := (hM true z).2
      have h2 := Finset.card_erase_of_mem (hdiag true z)
      dsimp only [C]; omega
    let Off : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    let ER : Finset (Fin n × Fin n) := Off.filter (fun p => p.2 ∈ R p.1)
    let EC : Finset (Fin n × Fin n) := Off.filter (fun p => p.1 ∈ C p.2)
    have hER_card : ER.card = ∑ i : Fin n, (R i).card := by
      have h1 : ER = Finset.univ.biUnion (fun i : Fin n => (R i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [ER, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, hz⟩; exact ⟨i, z, hz, rfl⟩
        · rintro ⟨_, _, hz, h⟩; cases h; exact ⟨fun he => Finset.notMem_erase z _ (he ▸ hz), hz⟩
      rw [h1, Finset.card_biUnion]
      · simp only [card_image_prod_right]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
    have hEC_card : EC.card = ∑ z : Fin n, (C z).card := by
      have h1 : EC = Finset.univ.biUnion (fun z : Fin n => (C z).image (fun i => (i, z))) := by
        ext ⟨i, z⟩
        simp only [EC, Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨_, hi⟩; exact ⟨z, i, hi, rfl⟩
        · rintro ⟨_, _, hi, h⟩; cases h; exact ⟨fun he => Finset.notMem_erase i _ (he.symm ▸ hi), hi⟩
      rw [h1, Finset.card_biUnion]
      · simp only [card_image_prod_left]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
    have hOff_card : Off.card = n * (2 * d) := by
      have h1 : Off = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
        constructor
        · intro h; exact ⟨i, z, ⟨h.symm, trivial⟩, rfl⟩
        · rintro ⟨_, _, ⟨h1, _⟩, h2⟩; cases h2; exact h1.symm
      rw [h1, Finset.card_biUnion]
      · simp only [card_image_prod_right, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
        have hnm : n - 1 = 2 * d := by omega
        rw [hnm]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hij (by cases h2; rfl)
    have hunion : ER ∪ EC = Off := by
      ext ⟨i, z⟩
      simp only [ER, EC, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hcov i z h with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    have hsumR_le : (∑ i : Fin n, (R i).card) ≤ n * d := by
      calc (∑ i : Fin n, (R i).card) ≤ ∑ _i : Fin n, d := Finset.sum_le_sum (fun i _ => hRle i)
        _ = n * d := by simp
    have hsumC_le : (∑ z : Fin n, (C z).card) ≤ n * d := by
      calc (∑ z : Fin n, (C z).card) ≤ ∑ _z : Fin n, d := Finset.sum_le_sum (fun z _ => hCle z)
        _ = n * d := by simp
    have hci := Finset.card_union_add_card_inter ER EC
    have h2nd : n * (2 * d) = 2 * (n * d) := by ring
    rw [hunion, hOff_card, h2nd, hER_card, hEC_card] at hci
    have hsumR_eq : (∑ i : Fin n, (R i).card) = n * d := by omega
    have hsumC_eq : (∑ z : Fin n, (C z).card) = n * d := by omega
    have hinter0 : (ER ∩ EC).card = 0 := by omega
    have hdisj : ER ∩ EC = ∅ := Finset.card_eq_zero.1 hinter0
    have hRdeg : ∀ i, (R i).card = d := by
      intro i
      by_contra hne
      have hlt : (R i).card < d := by have := hRle i; omega
      have hsum_lt : (∑ k : Fin n, (R k).card) < ∑ _k : Fin n, d :=
        Finset.sum_lt_sum (fun k _ => hRle k) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have hCdeg : ∀ z, (C z).card = d := by
      intro z
      by_contra hne
      have hlt : (C z).card < d := by have := hCle z; omega
      have hsum_lt : (∑ k : Fin n, (C k).card) < ∑ _k : Fin n, d :=
        Finset.sum_lt_sum (fun k _ => hCle k) ⟨z, Finset.mem_univ z, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have hC_eq : ∀ z, C z = compCol R z := by
      intro z
      ext i
      simp only [compCol, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hiC
        have hne : i ≠ z := fun h => Finset.notMem_erase z _ (h ▸ hiC)
        refine ⟨hne, fun hzR => ?_⟩
        have hmem : (i, z) ∈ ER ∩ EC := by
          simp only [Finset.mem_inter, ER, EC, Off, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hne, hzR⟩, ⟨hne, hiC⟩⟩
        rw [hdisj] at hmem
        exact Finset.notMem_empty _ hmem
      · rintro ⟨hne, hzNot⟩
        rcases hcov i z hne with h1 | h2
        · exact (hzNot h1).elim
        · exact h2
    have hcol_deg : ∀ z, (Finset.univ.filter (fun i : Fin n => z ∈ R i)).card = d := by
      intro z
      have hpart : (Finset.univ.filter (fun i : Fin n => z ∈ R i)).card + (compCol R z).card = 2 * d := by
        have hdisj_z : Disjoint (Finset.univ.filter (fun i : Fin n => z ∈ R i)) (compCol R z) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [compCol, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
        have hun : Finset.univ.filter (fun i : Fin n => z ∈ R i) ∪ compCol R z = Finset.univ.erase z := by
          ext i
          simp only [compCol, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact fun heq => Finset.notMem_erase z _ (heq ▸ h)
            · exact hne
          · intro hne; by_cases h : z ∈ R i
            · exact Or.inl h
            · exact Or.inr ⟨hne, h⟩
        rw [← Finset.card_union_of_disjoint hdisj_z, hun, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hc := hCdeg z
      rw [hC_eq z] at hc
      omega
    refine ⟨⟨fun i => Finset.notMem_erase i _, hRdeg, hcol_deg⟩, ?_⟩
    funext b i
    cases b
    · simp only [bankOf, R, Finset.insert_erase (hdiag false i)]
    · change M true i = insert i (compCol R i)
      rw [← hC_eq i]
      exact (Finset.insert_erase (hdiag true i)).symm
  · rintro ⟨hreg, hMeq⟩
    have hMdiag : ∀ b i, i ∈ M b i := by
      intro b i; rw [hMeq]; cases b <;> exact Finset.mem_insert_self i _
    have hcomp_card : ∀ z, (compCol R z).card = d := by
      intro z
      have hdisj_z : Disjoint (Finset.univ.filter (fun i : Fin n => z ∈ R i)) (compCol R z) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [compCol, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hun : Finset.univ.filter (fun i : Fin n => z ∈ R i) ∪ compCol R z = Finset.univ.erase z := by
        ext i
        simp only [compCol, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact fun heq => hreg.1 z (heq ▸ h)
          · exact hne
        · intro hne; by_cases h : z ∈ R i
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      have htot := Finset.card_union_of_disjoint hdisj_z
      rw [hun, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin, hreg.2.2 z] at htot
      omega
    refine ⟨?_, ?_⟩
    · intro b i
      refine ⟨hMdiag b i, ?_⟩
      rw [hMeq]
      cases b
      · simp only [bankOf]
        rw [Finset.card_insert_of_notMem (hreg.1 i), hreg.2.1 i]
      · simp only [bankOf]
        have hnot : i ∉ compCol R i := by simp [compCol]
        rw [Finset.card_insert_of_notMem hnot, hcomp_card i]
    · rw [fits_iff_cover M hMdiag]
      intro i z hne
      by_cases h : z ∈ R i
      · exact Or.inl h
      · right
        rw [hMeq]
        simp only [bankOf]
        have hnot : z ∉ compCol R z := by simp [compCol]
        rw [Finset.erase_insert hnot]
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩, h⟩

lemma lost_eq_two_diff {n d : ℕ} (hn : n = 2 * d + 1)
    (R R' : Fin n → Finset (Fin n)) (hR : Reg d R) (hR' : Reg d R') :
    (∑ i : Fin n, ((bankOf R false i \ bankOf R' false i).card + (bankOf R true i \ bankOf R' true i).card)) =
      2 * (∑ i : Fin n, (R i \ R' i).card) := by
  classical
  have h1 : ∀ i, (bankOf R false i \ bankOf R' false i).card = (R i \ R' i).card := by
    intro i
    simp only [bankOf]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hx, hnot⟩
      exact ⟨Or.inr hx, fun h => by rcases h with rfl | h; exact hR.1 x hx; exact hnot h⟩
  have h2 : ∀ z, (bankOf R true z \ bankOf R' true z).card = (compCol R z \ compCol R' z).card := by
    intro z
    simp only [bankOf]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact ⟨hx, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hx, hnot⟩
      exact ⟨Or.inr hx, fun h => by rcases h with rfl | h; simp [compCol] at hx; exact hnot h⟩
  simp_rw [h1, h2]
  rw [Finset.sum_add_distrib]
  have hcol_eq : (∑ z : Fin n, (compCol R z \ compCol R' z).card) = ∑ i : Fin n, (R' i \ R i).card := by
    let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ R' p.1 ∧ p.2 ∉ R p.1)
    have hS1 : S.card = ∑ i : Fin n, (R' i \ R i).card := by
      have heq : S = Finset.univ.biUnion (fun i : Fin n => (R' i \ R i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · intro h; exact ⟨i, z, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; cases heq; exact h
      rw [heq, Finset.card_biUnion]
      · simp only [card_image_prod_right]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p ha hb; simp only [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb⟩ := hb; exact hij (by cases hb; rfl)
    have hS2 : S.card = ∑ z : Fin n, (compCol R z \ compCol R' z).card := by
      have heq : S = Finset.univ.biUnion (fun z : Fin n => (compCol R z \ compCol R' z).image (fun i => (i, z))) := by
        ext ⟨i, z⟩
        simp only [S, compCol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨hzR', hzNotR⟩
          have hne : i ≠ z := fun h => hR'.1 z (h ▸ hzR')
          exact ⟨z, i, ⟨⟨hne, hzNotR⟩, fun h => h.2 hzR'⟩, rfl⟩
        · rintro ⟨_, _, ⟨⟨hne, hzNotR⟩, hnot⟩, heq⟩
          cases heq
          refine ⟨?_, hzNotR⟩
          by_contra hnr
          exact hnot ⟨hne, hnr⟩
      rw [heq, Finset.card_biUnion]
      · simp only [card_image_prod_left]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p ha hb; simp only [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb⟩ := hb; exact hij (by cases hb; rfl)
    omega
  have hsym : ∀ i : Fin n, (R' i \ R i).card = (R i \ R' i).card := by
    intro i
    have ha := Finset.card_inter_add_card_sdiff (R i) (R' i)
    have hb := Finset.card_inter_add_card_sdiff (R' i) (R i)
    rw [Finset.inter_comm] at hb
    rw [hR.2.1 i] at ha
    rw [hR'.2.1 i] at hb
    omega
  rw [hcol_eq]
  simp_rw [hsym]
  omega

def swapR {n : ℕ} (R : Fin n → Finset (Fin n)) (i j z1 z2 : Fin n) : Fin n → Finset (Fin n) :=
  fun k =>
    if k = i then insert z2 ((R i).erase z1)
    else if k = j then insert z1 ((R j).erase z2)
    else R k

lemma swapR_reg {n d : ℕ} (R : Fin n → Finset (Fin n)) (hR : Reg d R)
    (i j z1 z2 : Fin n) (hij : i ≠ j)
    (hz1 : z1 ∈ ((R i \ R j).erase j)) (hz2 : z2 ∈ ((R j \ R i).erase i)) :
    Reg d (swapR R i j z1 z2) ∧
    (∑ k : Fin n, (R k \ swapR R i j z1 z2 k).card) = 2 := by
  classical
  have ⟨hz1j, hz1_diff⟩ := Finset.mem_erase.1 hz1
  have ⟨hz1Ri, hz1NotRj⟩ := Finset.mem_sdiff.1 hz1_diff
  have ⟨hz2i, hz2_diff⟩ := Finset.mem_erase.1 hz2
  have ⟨hz2Rj, hz2NotRi⟩ := Finset.mem_sdiff.1 hz2_diff
  have hz1i : z1 ≠ i := fun h => hR.1 i (h ▸ hz1Ri)
  have hz2j : z2 ≠ j := fun h => hR.1 j (h ▸ hz2Rj)
  have hz12 : z1 ≠ z2 := fun h => hz2NotRi (h ▸ hz1Ri)
  have hnot_i : z2 ∉ (R i).erase z1 := fun h => hz2NotRi (Finset.mem_of_mem_erase h)
  have hnot_j : z1 ∉ (R j).erase z2 := fun h => hz1NotRj (Finset.mem_of_mem_erase h)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    simp only [swapR]
    split_ifs with h1 h2
    · subst h1; simp [hz2i.symm, hR.1 k]
    · subst h2; simp [hz1j.symm, hR.1 k]
    · exact hR.1 k
  · intro k
    simp only [swapR]
    split_ifs with h1 h2
    · subst h1
      rw [Finset.card_insert_of_notMem hnot_i, Finset.card_erase_of_mem hz1Ri, hR.2.1 k]
      have hpos : 1 ≤ (R k).card := Finset.card_pos.2 ⟨z1, hz1Ri⟩
      rw [hR.2.1 k] at hpos; omega
    · subst h2
      rw [Finset.card_insert_of_notMem hnot_j, Finset.card_erase_of_mem hz2Rj, hR.2.1 k]
      have hpos : 1 ≤ (R k).card := Finset.card_pos.2 ⟨z2, hz2Rj⟩
      rw [hR.2.1 k] at hpos; omega
    · exact hR.2.1 k
  · intro z
    by_cases hzz1 : z = z1
    · subst hzz1
      have heq : Finset.univ.filter (fun k : Fin n => z ∈ swapR R i j z z2 k) =
          insert j ((Finset.univ.filter (fun k : Fin n => z ∈ R k)).erase i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
        dsimp only [swapR]
        by_cases h1 : k = i
        · subst h1; simp [hij, hz12]
        · by_cases h2 : k = j
          · subst h2; simp [hij.symm]
          · simp [h1, h2]
      rw [heq]
      have hj_not : j ∉ (Finset.univ.filter (fun k : Fin n => z ∈ R k)).erase i := by
        simp [hz1NotRj]
      have hi_in : i ∈ Finset.univ.filter (fun k : Fin n => z ∈ R k) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hz1Ri⟩
      rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi_in, hR.2.2 z]
      have hpos : 1 ≤ (Finset.univ.filter (fun k : Fin n => z ∈ R k)).card := Finset.card_pos.2 ⟨i, hi_in⟩
      rw [hR.2.2 z] at hpos; omega
    · by_cases hzz2 : z = z2
      · subst hzz2
        have heq : Finset.univ.filter (fun k : Fin n => z ∈ swapR R i j z1 z k) =
            insert i ((Finset.univ.filter (fun k : Fin n => z ∈ R k)).erase j) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
          dsimp only [swapR]
          by_cases h1 : k = i
          · subst h1; simp [hij]
          · by_cases h2 : k = j
            · subst h2; simp [hij.symm, hz12.symm]
            · simp [h1, h2]
        rw [heq]
        have hi_not : i ∉ (Finset.univ.filter (fun k : Fin n => z ∈ R k)).erase j := by
          simp [hz2NotRi]
        have hj_in : j ∈ Finset.univ.filter (fun k : Fin n => z ∈ R k) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ j, hz2Rj⟩
        rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hj_in, hR.2.2 z]
        have hpos : 1 ≤ (Finset.univ.filter (fun k : Fin n => z ∈ R k)).card := Finset.card_pos.2 ⟨j, hj_in⟩
        rw [hR.2.2 z] at hpos; omega
      · have heq : Finset.univ.filter (fun k : Fin n => z ∈ swapR R i j z1 z2 k) =
            Finset.univ.filter (fun k : Fin n => z ∈ R k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [swapR]
          by_cases h1 : k = i
          · subst h1; simp [hzz1, hzz2]
          · by_cases h2 : k = j
            · subst h2; simp [hij.symm, hzz1, hzz2]
            · simp [h1, h2]
        rw [heq, hR.2.2 z]
  · have hterm : ∀ k : Fin n, (R k \ swapR R i j z1 z2 k).card = if k = i ∨ k = j then 1 else 0 := by
      intro k
      dsimp only [swapR]
      by_cases h1 : k = i
      · subst h1
        rw [if_pos rfl, if_pos (Or.inl rfl)]
        have hs : R k \ insert z2 ((R k).erase z1) = {z1} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hnot⟩
            by_contra hne; exact hnot (Or.inr ⟨hne, hx⟩)
          · rintro rfl; exact ⟨hz1Ri, fun h => by rcases h with h | ⟨h, _⟩; exact hz12 h; exact h rfl⟩
        rw [hs, Finset.card_singleton]
      · by_cases h2 : k = j
        · subst h2
          rw [if_neg h1, if_pos rfl, if_pos (Or.inr rfl)]
          have hs : R k \ insert z1 ((R k).erase z2) = {z2} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, hnot⟩
              by_contra hne; exact hnot (Or.inr ⟨hne, hx⟩)
            · rintro rfl; exact ⟨hz2Rj, fun h => by rcases h with h | ⟨h, _⟩; exact hz12.symm h; exact h rfl⟩
          rw [hs, Finset.card_singleton]
        · rw [if_neg h1, if_neg h2, if_neg (by tauto)]
          simp
    simp_rw [hterm]
    have hf : Finset.univ.filter (fun k : Fin n => k = i ∨ k = j) = {i, j} := by
      ext k; simp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hf, Finset.sum_const, Finset.card_pair hij]
    rfl

lemma reg_diff2_iff {n d : ℕ} (R R' : Fin n → Finset (Fin n)) (hR : Reg d R) (hR' : Reg d R') :
    (∑ k : Fin n, (R k \ R' k).card) = 2 ↔
      ∃ i j z1 z2 : Fin n, i < j ∧
        z1 ∈ ((R i \ R j).erase j) ∧ z2 ∈ ((R j \ R i).erase i) ∧
        R' = swapR R i j z1 z2 := by
  classical
  constructor
  · intro hsum
    let Dm : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ R p.1 \ R' p.1)
    let Dp : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 ∈ R' p.1 \ R p.1)
    have hDm_card : Dm.card = 2 := by
      have heq : Dm = Finset.univ.biUnion (fun i : Fin n => (R i \ R' i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [Dm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro h; exact ⟨i, z, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; cases heq; exact h
      rw [heq, Finset.card_biUnion]
      · simp only [card_image_prod_right, hsum]
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p ha hb; simp only [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb⟩ := hb; exact hij (by cases hb; rfl)
    have hrow_eq : ∀ k : Fin n, (R k \ R' k).card = (R' k \ R k).card := by
      intro k
      have ha := Finset.card_inter_add_card_sdiff (R k) (R' k)
      have hb := Finset.card_inter_add_card_sdiff (R' k) (R k)
      rw [Finset.inter_comm] at hb
      rw [hR.2.1 k] at ha; rw [hR'.2.1 k] at hb; omega
    have hcol_eq : ∀ z : Fin n,
        (Finset.univ.filter (fun k : Fin n => z ∈ R k \ R' k)).card =
        (Finset.univ.filter (fun k : Fin n => z ∈ R' k \ R k)).card := by
      intro z
      let A := Finset.univ.filter (fun k : Fin n => z ∈ R k)
      let B := Finset.univ.filter (fun k : Fin n => z ∈ R' k)
      have h1 : Finset.univ.filter (fun k : Fin n => z ∈ R k \ R' k) = A \ B := by
        ext k; simp [A, B]
      have h2 : Finset.univ.filter (fun k : Fin n => z ∈ R' k \ R k) = B \ A := by
        ext k; simp [A, B]
      rw [h1, h2]
      have ha := Finset.card_inter_add_card_sdiff A B
      have hb := Finset.card_inter_add_card_sdiff B A
      rw [Finset.inter_comm] at hb
      have hAc : A.card = d := hR.2.2 z
      have hBc : B.card = d := hR'.2.2 z
      omega
    have hDp_card : Dp.card = 2 := by
      have heq : Dp = Finset.univ.biUnion (fun i : Fin n => (R' i \ R i).image (fun z => (i, z))) := by
        ext ⟨i, z⟩
        simp only [Dp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro h; exact ⟨i, z, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; cases heq; exact h
      rw [heq, Finset.card_biUnion]
      · simp only [card_image_prod_right]
        simp_rw [← hrow_eq]
        exact hsum
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p ha hb; simp only [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb⟩ := hb; exact hij (by cases hb; rfl)
    obtain ⟨p1, p2, hpne, hDm_eq⟩ := Finset.card_eq_two.1 hDm_card
    rcases p1 with ⟨i1, z1⟩
    rcases p2 with ⟨i2, z2⟩
    have hdisj_pm : Disjoint Dm Dp := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Dm, Dp, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.2.2 h2.2.1
    have hrow_ne : i1 ≠ i2 := by
      intro heq; subst heq
      have hR1 : (R i1 \ R' i1).card = 2 := by
        have h1 : (R i1 \ R' i1).image (fun z => (i1, z)) = Dm := by
          ext ⟨k, z⟩
          rw [hDm_eq]
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨z', hz', h⟩
            cases h
            have hmem : (i1, z) ∈ Dm := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'⟩
            rw [hDm_eq] at hmem; simpa using hmem
          · rintro (h | h)
            · cases h
              have hmem : (i1, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
              exact ⟨z1, (Finset.mem_filter.1 hmem).2, rfl⟩
            · cases h
              have hmem : (i1, z2) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact ⟨z2, (Finset.mem_filter.1 hmem).2, rfl⟩
        rw [← card_image_prod_right i1, h1, hDm_card]
      have hDp_sub : (R' i1 \ R i1).image (fun z => (i1, z)) ⊆ Dp := by
        intro p hp; simp only [Finset.mem_image] at hp
        obtain ⟨z, hz, rfl⟩ := hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
      have hDp_eq : (R' i1 \ R i1).image (fun z => (i1, z)) = Dp :=
        Finset.eq_of_subset_of_card_le hDp_sub (by rw [card_image_prod_right, ← hrow_eq, hR1, hDp_card])
      have hz1_col : 1 ≤ (Finset.univ.filter (fun k : Fin n => z1 ∈ R k \ R' k)).card := by
        have hmem : (i1, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
        exact Finset.card_pos.2 ⟨i1, Finset.mem_filter.2 ⟨Finset.mem_univ i1, (Finset.mem_filter.1 hmem).2⟩⟩
      rw [hcol_eq z1] at hz1_col
      obtain ⟨k, hk⟩ := Finset.card_pos.1 hz1_col
      have hk_in : (k, z1) ∈ Dp := Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩
      rw [← hDp_eq, Finset.mem_image] at hk_in
      obtain ⟨z', hz', hpair⟩ := hk_in
      have hki : k = i1 := (Prod.mk.inj hpair).1.symm
      subst hki
      have hmem1 : (k, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
      exact Finset.disjoint_left.1 hdisj_pm hmem1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
    have hcol_ne : z1 ≠ z2 := by
      intro heq; subst heq
      have hC1 : (Finset.univ.filter (fun k : Fin n => z1 ∈ R k \ R' k)).card = 2 := by
        have h1 : (Finset.univ.filter (fun k : Fin n => z1 ∈ R k \ R' k)).image (fun k => (k, z1)) = Dm := by
          ext ⟨k, z⟩
          rw [hDm_eq]
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k', hk', h⟩
            cases h
            have hmem : (k, z1) ∈ Dm := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩
            rw [hDm_eq] at hmem; simpa using hmem
          · rintro (h | h)
            · cases h
              have hmem : (i1, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
              exact ⟨i1, (Finset.mem_filter.1 hmem).2, rfl⟩
            · cases h
              have hmem : (i2, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact ⟨i2, (Finset.mem_filter.1 hmem).2, rfl⟩
        rw [← card_image_prod_left z1, h1, hDm_card]
      have hDp_sub : (Finset.univ.filter (fun k : Fin n => z1 ∈ R' k \ R k)).image (fun k => (k, z1)) ⊆ Dp := by
        intro p hp; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨k, hk, rfl⟩ := hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
      have hDp_eq : (Finset.univ.filter (fun k : Fin n => z1 ∈ R' k \ R k)).image (fun k => (k, z1)) = Dp :=
        Finset.eq_of_subset_of_card_le hDp_sub (by rw [card_image_prod_left, ← hcol_eq, hC1, hDp_card])
      have hi1_row : 1 ≤ (R i1 \ R' i1).card := by
        have hmem : (i1, z1) ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
        exact Finset.card_pos.2 ⟨z1, (Finset.mem_filter.1 hmem).2⟩
      rw [hrow_eq i1] at hi1_row
      obtain ⟨z', hz'⟩ := Finset.card_pos.1 hi1_row
      have hz'_in : (i1, z') ∈ Dp := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'⟩
      rw [← hDp_eq, Finset.mem_image] at hz'_in
      obtain ⟨k, _, hpair⟩ := hz'_in
      have hzz : z' = z1 := (Prod.mk.inj hpair).2.symm
      subst hzz
      have hmem1 : (i1, z') ∈ Dm := by rw [hDm_eq]; exact Finset.mem_insert_self _ _
      exact Finset.disjoint_left.1 hdisj_pm hmem1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'⟩)
    have h_order : ∀ a b za zb : Fin n, a < b → za ≠ zb → Dm = {(a, za), (b, zb)} →
        za ∈ ((R a \ R b).erase b) ∧ zb ∈ ((R b \ R a).erase a) ∧ R' = swapR R a b za zb := by
      intro a b za zb hab hzab hDab
      have hmem_a : (a, za) ∈ Dm := by rw [hDab]; exact Finset.mem_insert_self _ _
      have hmem_b : (b, zb) ∈ Dm := by rw [hDab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hza_diff : za ∈ R a \ R' a := (Finset.mem_filter.1 hmem_a).2
      have hzb_diff : zb ∈ R b \ R' b := (Finset.mem_filter.1 hmem_b).2
      have hrow_s : ∀ k, (R' k \ R k).card = if k = a ∨ k = b then 1 else 0 := by
        intro k
        rw [← hrow_eq k]
        have h1 : (R k \ R' k).image (fun z => (k, z)) = Dm.filter (fun p => p.1 = k) := by
          ext ⟨k', z⟩
          simp only [Dm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z', hz', h⟩; cases h; exact ⟨hz', rfl⟩
          · rintro ⟨hz', rfl⟩; exact ⟨z, hz', rfl⟩
        rw [← card_image_prod_right k, h1, hDab]
        by_cases hka : k = a
        · subst hka
          have hf : ({(k, za), (b, zb)} : Finset (Fin n × Fin n)).filter (fun p => p.1 = k) = {(k, za)} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hk⟩
              · rfl
              · exact (ne_of_lt hab hk.symm).elim
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [hf, Finset.card_singleton, if_pos (Or.inl rfl)]
        · by_cases hkb : k = b
          · subst hkb
            have hf : ({(a, za), (k, zb)} : Finset (Fin n × Fin n)).filter (fun p => p.1 = k) = {(k, zb)} := by
              ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hk⟩
                · exact (hka hk.symm).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
            rw [hf, Finset.card_singleton, if_pos (Or.inr rfl)]
          · have hf : ({(a, za), (b, zb)} : Finset (Fin n × Fin n)).filter (fun p => p.1 = k) = ∅ := by
              ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, hk⟩
              · exact hka hk.symm
              · exact hkb hk.symm
            rw [hf, Finset.card_empty, if_neg (by tauto)]
      have hcol_s : ∀ z, (Finset.univ.filter (fun k : Fin n => z ∈ R' k \ R k)).card = if z = za ∨ z = zb then 1 else 0 := by
        intro z
        rw [← hcol_eq z]
        have h1 : (Finset.univ.filter (fun k : Fin n => z ∈ R k \ R' k)).image (fun k => (k, z)) = Dm.filter (fun p => p.2 = z) := by
          ext ⟨k, z'⟩
          simp only [Dm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k', hk', h⟩; cases h; exact ⟨hk', rfl⟩
          · rintro ⟨hk', rfl⟩; exact ⟨k, hk', rfl⟩
        rw [← card_image_prod_left z, h1, hDab]
        by_cases hza : z = za
        · subst hza
          have hf : ({(a, z), (b, zb)} : Finset (Fin n × Fin n)).filter (fun p => p.2 = z) = {(a, z)} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hz⟩
              · rfl
              · exact (hzab hz.symm).elim
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [hf, Finset.card_singleton, if_pos (Or.inl rfl)]
        · by_cases hzb : z = zb
          · subst hzb
            have hf : ({(a, za), (b, z)} : Finset (Fin n × Fin n)).filter (fun p => p.2 = z) = {(b, z)} := by
              ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hz⟩
                · exact (hza hz.symm).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
            rw [hf, Finset.card_singleton, if_pos (Or.inr rfl)]
          · have hf : ({(a, za), (b, zb)} : Finset (Fin n × Fin n)).filter (fun p => p.2 = z) = ∅ := by
              ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, hz⟩
              · exact hza hz.symm
              · exact hzb hz.symm
            rw [hf, Finset.card_empty, if_neg (by tauto)]
      have hDp_sub : Dp ⊆ {(a, zb), (b, za)} := by
        intro ⟨k, z⟩ hp
        have hz_in : z ∈ R' k \ R k := (Finset.mem_filter.1 hp).2
        have hpos_r : 1 ≤ (R' k \ R k).card := Finset.card_pos.2 ⟨z, hz_in⟩
        rw [hrow_s k] at hpos_r
        have hkab : k = a ∨ k = b := by by_contra h; rw [if_neg h] at hpos_r; omega
        have hpos_c : 1 ≤ (Finset.univ.filter (fun k' : Fin n => z ∈ R' k' \ R k')).card :=
          Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hz_in⟩⟩
        rw [hcol_s z] at hpos_c
        have hzzab : z = za ∨ z = zb := by by_contra h; rw [if_neg h] at hpos_c; omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hkab with rfl | rfl <;> rcases hzzab with rfl | rfl
        · exfalso; exact Finset.disjoint_left.1 hdisj_pm hmem_a hp
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; exact Finset.disjoint_left.1 hdisj_pm hmem_b hp
      have hpair_ne : ((a, zb) : Fin n × Fin n) ≠ (b, za) := fun h => ne_of_lt hab (Prod.mk.inj h).1
      have hDp_eq : Dp = {(a, zb), (b, za)} :=
        Finset.eq_of_subset_of_card_le hDp_sub (by rw [Finset.card_pair hpair_ne, hDp_card])
      have hazb_mem : (a, zb) ∈ Dp := by rw [hDp_eq]; exact Finset.mem_insert_self _ _
      have hbza_mem : (b, za) ∈ Dp := by rw [hDp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hazb : zb ∈ R' a \ R a := (Finset.mem_filter.1 hazb_mem).2
      have hbza : za ∈ R' b \ R b := (Finset.mem_filter.1 hbza_mem).2
      have hza_in : za ∈ ((R a \ R b).erase b) := by
        refine Finset.mem_erase.2 ⟨fun h => hR'.1 b (h ▸ (Finset.mem_sdiff.1 hbza).1),
          Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hza_diff).1, (Finset.mem_sdiff.1 hbza).2⟩⟩
      have hzb_in : zb ∈ ((R b \ R a).erase a) := by
        refine Finset.mem_erase.2 ⟨fun h => hR'.1 a (h ▸ (Finset.mem_sdiff.1 hazb).1),
          Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hzb_diff).1, (Finset.mem_sdiff.1 hazb).2⟩⟩
      refine ⟨hza_in, hzb_in, ?_⟩
      funext k
      ext z
      have hmem_m : z ∈ R k \ R' k ↔ (k, z) = (a, za) ∨ (k, z) = (b, zb) := by
        have : z ∈ R k \ R' k ↔ (k, z) ∈ Dm := by simp [Dm]
        rw [this, hDab, Finset.mem_insert, Finset.mem_singleton]
      have hmem_p : z ∈ R' k \ R k ↔ (k, z) = (a, zb) ∨ (k, z) = (b, za) := by
        have : z ∈ R' k \ R k ↔ (k, z) ∈ Dp := by simp [Dp]
        rw [this, hDp_eq, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_sdiff] at hmem_m hmem_p
      simp only [swapR]
      split_ifs with h1 h2
      · subst h1
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hzR'
          by_cases hzR : z ∈ R k
          · right; refine ⟨fun h => ?_, hzR⟩
            subst h; exact (Finset.mem_sdiff.1 hza_diff).2 hzR'
          · left
            rcases hmem_p.1 ⟨hzR', hzR⟩ with h | h
            · exact (Prod.mk.inj h).2
            · exact (ne_of_lt hab (Prod.mk.inj h).1).elim
        · rintro (rfl | ⟨hne, hzR⟩)
          · exact (Finset.mem_sdiff.1 hazb).1
          · by_contra hnot
            rcases hmem_m.1 ⟨hzR, hnot⟩ with h | h
            · exact hne (Prod.mk.inj h).2
            · exact ne_of_lt hab (Prod.mk.inj h).1
      · subst h2
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hzR'
          by_cases hzR : z ∈ R k
          · right; refine ⟨fun h => ?_, hzR⟩
            subst h; exact (Finset.mem_sdiff.1 hzb_diff).2 hzR'
          · left
            rcases hmem_p.1 ⟨hzR', hzR⟩ with h | h
            · exact (h1 (Prod.mk.inj h).1).elim
            · exact (Prod.mk.inj h).2
        · rintro (rfl | ⟨hne, hzR⟩)
          · exact (Finset.mem_sdiff.1 hbza).1
          · by_contra hnot
            rcases hmem_m.1 ⟨hzR, hnot⟩ with h | h
            · exact h1 (Prod.mk.inj h).1
            · exact hne (Prod.mk.inj h).2
      · constructor
        · intro hzR'
          by_contra hzNot
          rcases hmem_p.1 ⟨hzR', hzNot⟩ with h | h
          · exact h1 (Prod.mk.inj h).1
          · exact h2 (Prod.mk.inj h).1
        · intro hzR
          by_contra hzNot
          rcases hmem_m.1 ⟨hzR, hzNot⟩ with h | h
          · exact h1 (Prod.mk.inj h).1
          · exact h2 (Prod.mk.inj h).1
    rcases lt_or_gt_of_ne hrow_ne with hlt | hgt
    · obtain ⟨h1, h2, h3⟩ := h_order i1 i2 z1 z2 hlt hcol_ne hDm_eq
      exact ⟨i1, i2, z1, z2, hlt, h1, h2, h3⟩
    · have hDm_swap : Dm = {(i2, z2), (i1, z1)} := by rw [hDm_eq, Finset.pair_comm]
      obtain ⟨h1, h2, h3⟩ := h_order i2 i1 z2 z1 hgt hcol_ne.symm hDm_swap
      exact ⟨i2, i1, z2, z1, hgt, h1, h2, h3⟩
  · rintro ⟨i, j, z1, z2, hij, hz1, hz2, rfl⟩
    exact (swapR_reg R hR i j z1 z2 (ne_of_lt hij) hz1 hz2).2

lemma swapR_injective {n d : ℕ} (R : Fin n → Finset (Fin n)) (hR : Reg d R)
    (i1 j1 z11 z12 i2 j2 z21 z22 : Fin n)
    (hij1 : i1 < j1) (hij2 : i2 < j2)
    (hz11 : z11 ∈ ((R i1 \ R j1).erase j1)) (hz12 : z12 ∈ ((R j1 \ R i1).erase i1))
    (hz21 : z21 ∈ ((R i2 \ R j2).erase j2)) (hz22 : z22 ∈ ((R j2 \ R i2).erase i2))
    (heq : swapR R i1 j1 z11 z12 = swapR R i2 j2 z21 z22) :
    i1 = i2 ∧ j1 = j2 ∧ z11 = z21 ∧ z12 = z22 := by
  classical
  have hdiff : ∀ (i j z1 z2 : Fin n) (hij : i < j)
      (hz1 : z1 ∈ ((R i \ R j).erase j)) (hz2 : z2 ∈ ((R j \ R i).erase i)),
      Finset.univ.filter (fun p : Fin n × Fin n => p.2 ∈ R p.1 \ swapR R i j z1 z2 p.1) = {(i, z1), (j, z2)} := by
    intro i j z1 z2 hij hz1 hz2
    have ⟨_, h1d⟩ := Finset.mem_erase.1 hz1
    have ⟨hz1Ri, _⟩ := Finset.mem_sdiff.1 h1d
    have ⟨_, h2d⟩ := Finset.mem_erase.1 hz2
    have ⟨hz2Rj, hz2NotRi⟩ := Finset.mem_sdiff.1 h2d
    have hz12 : z1 ≠ z2 := fun h => hz2NotRi (h ▸ hz1Ri)
    ext ⟨k, z⟩
    simp only [swapR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h1 h2
    · subst h1
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨hzR, hnot⟩
        left
        by_contra hne
        exact hnot (Or.inr ⟨hne, hzR⟩)
      · rintro (rfl | ⟨heq, _⟩)
        · exact ⟨hz1Ri, fun h => by rcases h with h | ⟨h, _⟩; exact hz12 h; exact h rfl⟩
        · exact (ne_of_lt hij heq).elim
    · subst h2
      simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨hzR, hnot⟩
        right
        by_contra hne
        exact hnot (Or.inr ⟨hne, hzR⟩)
      · rintro (⟨heq, _⟩ | rfl)
        · exact (h1 heq).elim
        · exact ⟨hz2Rj, fun h => by rcases h with h | ⟨h, _⟩; exact hz12.symm h; exact h rfl⟩
    · simp only [Prod.mk.injEq, h1, h2, false_and, or_self, iff_false, not_and, not_not]
      intro h; exact h
  have hS1 := hdiff i1 j1 z11 z12 hij1 hz11 hz12
  have hS2 := hdiff i2 j2 z21 z22 hij2 hz21 hz22
  rw [heq] at hS1
  have hpair_eq : ({(i1, z11), (j1, z12)} : Finset (Fin n × Fin n)) = {(i2, z21), (j2, z22)} := hS1.symm.trans hS2
  have hm1 : (i1, z11) ∈ ({(i2, z21), (j2, z22)} : Finset (Fin n × Fin n)) := by
    rw [← hpair_eq]; exact Finset.mem_insert_self _ _
  have hm2 : (j1, z12) ∈ ({(i2, z21), (j2, z22)} : Finset (Fin n × Fin n)) := by
    rw [← hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hm2 with ⟨heq1, _⟩ | ⟨rfl, rfl⟩
    · exact (ne_of_lt hij1 heq1.symm).elim
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases hm2 with ⟨rfl, rfl⟩ | ⟨heq2, _⟩
    · exfalso; exact lt_asymm hij1 hij2
    · exact (ne_of_lt hij1 heq2.symm).elim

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
        let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
        let a := fun (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) =>
          ((((M false i).erase i \ (M false j).erase j).erase j)).card
        ∀ M, valid M → ∃ F, near M F ∧
          let baseCount := (n.choose 2)*t*(t+1)
          let w := fun (p : Fin n × Fin n) => a M p.1 p.2 + a M p.2 p.1
          let agree := (pairs.filter (fun p =>
            decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2))).card
          4*F.card = 4*baseCount + pairs.sum (fun p => ((w p-d) + (d-w p))^2) + agree ∧
          (F.card = baseCount ↔ M false = M true ∧
            ∀ i j, i ≠ j → (((M false i).erase i) ∩ ((M false j).erase j)).card = t) := by
  classical
  intro n hn fits makes shallow t h ht d hnd hdh valid lost near pairs a M hMvalid
  have hvalid_iff : ∀ B, valid B ↔
      Reg d (fun i => (B false i).erase i) ∧ B = bankOf (fun i => (B false i).erase i) := by
    intro B
    constructor
    · rintro ⟨h1, h2, _⟩
      exact (valid_iff_reg hnd B).1 ⟨h1, h2⟩
    · intro hB
      have ⟨h1, h2⟩ := (valid_iff_reg hnd B).2 hB
      exact ⟨h1, h2, exists_shallow_circuit hdh B h1⟩
  obtain ⟨hR, hMeq⟩ := (hvalid_iff M).1 hMvalid
  let R : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let F : Finset (Bool → Fin n → Finset (Fin n)) :=
    Finset.univ.filter (fun B => valid B ∧ lost M B = 4)
  have hF_near : near M F := by
    intro B; simp [F]
  let idxSet : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    pairs.biUnion (fun p => (((R p.1 \ R p.2).erase p.2) ×ˢ ((R p.2 \ R p.1).erase p.1)).image (fun q => (p, q)))
  have hidx_card : idxSet.card = ∑ p ∈ pairs, a M p.1 p.2 * a M p.2 p.1 := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p _
      rw [card_image_prod_right, Finset.card_product]
    · intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
  let phi : ((Fin n × Fin n) × (Fin n × Fin n)) → (Bool → Fin n → Finset (Fin n)) :=
    fun x => bankOf (swapR R x.1.1 x.1.2 x.2.1 x.2.2)
  have hF_img : F = idxSet.image phi := by
    ext B
    rw [hF_near B, Finset.mem_image]
    constructor
    · rintro ⟨hBv, hBlost⟩
      obtain ⟨hR', hBeq⟩ := (hvalid_iff B).1 hBv
      have hlost2 : 2 * (∑ i : Fin n, (R i \ (B false i).erase i).card) = 4 := by
        have h1 := lost_eq_two_diff hnd R (fun i => (B false i).erase i) hR hR'
        rw [← hMeq, ← hBeq] at h1
        exact h1.symm.trans hBlost
      have hsum2 : (∑ i : Fin n, (R i \ (B false i).erase i).card) = 2 := by omega
      obtain ⟨i, j, z1, z2, hij, hz1, hz2, hReq⟩ := (reg_diff2_iff R _ hR hR').1 hsum2
      refine ⟨((i, j), (z1, z2)), ?_, ?_⟩
      · simp only [idxSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, (z1, z2), ⟨hz1, hz2⟩, rfl⟩
      · simp only [phi, ← hReq, ← hBeq]
    · rintro ⟨⟨⟨i, j⟩, ⟨z1, z2⟩⟩, hx, rfl⟩
      simp only [idxSet, pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨i', j'⟩, hij', ⟨z1', z2'⟩, ⟨hz1', hz2'⟩, heq⟩ := hx
      cases heq
      obtain ⟨hR', hsum2⟩ := swapR_reg R hR i j z1 z2 (ne_of_lt hij') hz1' hz2'
      have her : (fun k => (bankOf (swapR R i j z1 z2) false k).erase k) = swapR R i j z1 z2 := by
        funext k; exact Finset.erase_insert (hR'.1 k)
      have hBv : valid (bankOf (swapR R i j z1 z2)) :=
        (hvalid_iff _).2 ⟨by rw [her]; exact hR', by rw [her]⟩
      refine ⟨hBv, ?_⟩
      have hlost := lost_eq_two_diff hnd R (swapR R i j z1 z2) hR hR'
      rw [← hMeq] at hlost
      change (∑ k : Fin n, ((M false k \ bankOf (swapR R i j z1 z2) false k).card +
        (M true k \ bankOf (swapR R i j z1 z2) true k).card)) = 4
      rw [hlost, hsum2]
  have hphi_inj : Set.InjOn phi (idxSet : Set ((Fin n × Fin n) × (Fin n × Fin n))) := by
    rintro ⟨⟨i1, j1⟩, ⟨z11, z12⟩⟩ hx1 ⟨⟨i2, j2⟩, ⟨z21, z22⟩⟩ hx2 heq
    simp only [Finset.mem_coe, idxSet, pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨⟨a1, b1⟩, hab1, ⟨c1, e1⟩, ⟨hc1, he1⟩, h1⟩ := hx1
    obtain ⟨⟨a2, b2⟩, hab2, ⟨c2, e2⟩, ⟨hc2, he2⟩, h2⟩ := hx2
    cases h1
    cases h2
    have hR1 := (swapR_reg R hR i1 j1 z11 z12 (ne_of_lt hab1) hc1 he1).1
    have hR2 := (swapR_reg R hR i2 j2 z21 z22 (ne_of_lt hab2) hc2 he2).1
    have hswap_eq : swapR R i1 j1 z11 z12 = swapR R i2 j2 z21 z22 := by
      funext k
      have hk := congrFun (congrFun heq false) k
      simp only [phi, bankOf] at hk
      have he1' := Finset.erase_insert (hR1.1 k)
      have he2' := Finset.erase_insert (hR2.1 k)
      rw [← he1', ← he2', hk]
    obtain ⟨rfl, rfl, rfl, rfl⟩ := swapR_injective R hR i1 j1 z11 z12 i2 j2 z21 z22 hab1 hab2 hc1 he1 hc2 he2 hswap_eq
    rfl
  have hF_card : F.card = ∑ p ∈ pairs, a M p.1 p.2 * a M p.2 p.1 := by
    rw [hF_img, Finset.card_image_of_injOn hphi_inj, hidx_card]
  have hpairs_card : pairs.card = n.choose 2 := by
    have h1 : 2 * pairs.card = n * (n - 1) := by
      let Off := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
      let pairs2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
      have hdisj : Disjoint pairs pairs2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs, pairs2, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      have hun : pairs ∪ pairs2 = Off := by
        ext ⟨i, j⟩
        simp only [pairs, pairs2, Off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rcases h with h | h; exact ne_of_lt h; exact ne_of_gt h, fun h => lt_or_gt_of_ne h⟩
      have hbij : pairs2.card = pairs.card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp; simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp; exact ⟨(p.2, p.1), by simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
      have hOffc : Off.card = n * (n - 1) := by
        have heq : Off = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun j => (i, j))) := by
          ext ⟨i, j⟩
          simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
          constructor
          · intro h; exact ⟨i, j, ⟨h.symm, trivial⟩, rfl⟩
          · rintro ⟨_, _, ⟨h1, _⟩, h2⟩; cases h2; exact h1.symm
        rw [heq, Finset.card_biUnion]
        · simp only [card_image_prod_right, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
        · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p ha hb; simp only [Finset.mem_image] at ha hb
          obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, hb⟩ := hb; exact hij (by cases hb; rfl)
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hun, hbij, hOffc] at hc
      omega
    rw [Nat.choose_two_right]
    omega
  have hpairs_nd : pairs.card = n * d := by
    rw [hpairs_card, Nat.choose_two_right, hnd]
    have : (2 * d + 1) * (2 * d + 1 - 1) = 2 * ((2 * d + 1) * d) := by
      have : 2 * d + 1 - 1 = 2 * d := by omega
      rw [this]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  let w := fun (p : Fin n × Fin n) => a M p.1 p.2 + a M p.2 p.1
  let agree := (pairs.filter (fun p =>
    decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2))).card
  have hsum_w : (∑ p ∈ pairs, w p) = n * (d * d) := by
    let T : Finset ((Fin n × Fin n) × Fin n) :=
      (pairs ×ˢ (Finset.univ : Finset (Fin n))).filter (fun x =>
        x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2 ∧ (x.2 ∈ R x.1.1 ↔ x.2 ∉ R x.1.2))
    have hT1 : T.card = ∑ p ∈ pairs, w p := by
      have heq : T = pairs.biUnion (fun p =>
          (((R p.1 \ R p.2).erase p.2) ∪ ((R p.2 \ R p.1).erase p.1)).image (fun k => (p, k))) := by
        ext ⟨p, k⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ⟨hp, hk1, hk2, hiff⟩
          refine ⟨p, hp, k, ?_, rfl⟩
          by_cases h1 : k ∈ R p.1
          · exact Or.inl ⟨hk2, h1, hiff.1 h1⟩
          · exact Or.inr ⟨hk1, by by_contra h2; exact h1 (hiff.2 h2), h1⟩
        · rintro ⟨p', hp', k', hk', hpair⟩
          cases hpair
          rcases hk' with ⟨hk2, hkR1, hkNotR2⟩ | ⟨hk1, hkR2, hkNotR1⟩
          · exact ⟨hp', fun h => hR.1 p.1 (h ▸ hkR1), hk2, ⟨fun _ => hkNotR2, fun _ => hkR1⟩⟩
          · exact ⟨hp', hk1, fun h => hR.1 p.2 (h ▸ hkR2), ⟨fun h => (hkNotR1 h).elim, fun h => (h hkR2).elim⟩⟩
      rw [heq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro p _
        have hdisj : Disjoint ((R p.1 \ R p.2).erase p.2) ((R p.2 \ R p.1).erase p.1) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_erase, Finset.mem_sdiff] at h1 h2; exact h1.2.2 h2.2.1
        rw [card_image_prod_right, Finset.card_union_of_disjoint hdisj]
      · intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (Prod.mk.inj h2).1.symm
    have hT2 : T.card = n * (d * d) := by
      have heq : T = Finset.univ.biUnion (fun k : Fin n =>
          ((Finset.univ.filter (fun i : Fin n => k ∈ R i)) ×ˢ (compCol R k)).image
            (fun q => (if q.1 < q.2 then (q.1, q.2) else (q.2, q.1), k))) := by
        ext ⟨⟨i, j⟩, k⟩
        simp only [T, pairs, compCol, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨hij, hki, hkj, hiff⟩
          by_cases h1 : k ∈ R i
          · refine ⟨k, (i, j), ⟨h1, hkj.symm, hiff.1 h1⟩, ?_⟩
            simp [hij]
          · have h2 : k ∈ R j := by by_contra h; exact h1 (hiff.2 h)
            refine ⟨k, (j, i), ⟨h2, hki.symm, h1⟩, ?_⟩
            simp [not_lt_of_gt hij]
        · rintro ⟨k', ⟨u, v⟩, ⟨huR, hvk, hvNotR⟩, hpair⟩
          rcases Prod.mk.inj hpair with ⟨hp, rfl⟩
          have huk : u ≠ k' := fun h => hR.1 k' (h ▸ huR)
          have huv : u ≠ v := fun h => hvNotR (h ▸ huR)
          split_ifs at hp with hlt
          · cases hp
            exact ⟨hlt, huk.symm, hvk.symm, ⟨fun _ => hvNotR, fun _ => huR⟩⟩
          · cases hp
            have hlt' : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
            exact ⟨hlt', hvk.symm, huk.symm, ⟨fun h => (hvNotR h).elim, fun h => (h huR).elim⟩⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ k : Fin n,
            (((Finset.univ.filter (fun i : Fin n => k ∈ R i)) ×ˢ (compCol R k)).image
              (fun q => (if q.1 < q.2 then (q.1, q.2) else (q.2, q.1), k))).card = d * d := by
          intro k
          have hinj : Set.InjOn (fun q : Fin n × Fin n => (if q.1 < q.2 then (q.1, q.2) else (q.2, q.1), k))
              (((Finset.univ.filter (fun i : Fin n => k ∈ R i)) ×ˢ (compCol R k) : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
            rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hpair
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, compCol, Finset.mem_erase,
              Finset.mem_univ, true_and, and_true] at h1 h2
            have hp := (Prod.mk.inj hpair).1
            split_ifs at hp with c1 c2
            · exact Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2
            · exfalso
              have h1' : u1 = v2 := (Prod.mk.inj hp).1
              exact h2.2.2 (h1' ▸ h1.1)
            · exfalso
              have h1' : v1 = u2 := (Prod.mk.inj hp).1
              exact h1.2.2 (h1' ▸ h2.1)
            · exact Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1
          rw [Finset.card_image_of_injOn hinj, Finset.card_product, hR.2.2 k]
          have hcc : (compCol R k).card = d := by
            have hdisj_k : Disjoint (Finset.univ.filter (fun i : Fin n => k ∈ R i)) (compCol R k) := by
              rw [Finset.disjoint_left]; intro i ha hb
              simp only [compCol, Finset.mem_filter] at ha hb; exact hb.2 ha.2
            have hun : Finset.univ.filter (fun i : Fin n => k ∈ R i) ∪ compCol R k = Finset.univ.erase k := by
              ext i
              simp only [compCol, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
              constructor
              · rintro (h | ⟨hne, _⟩); exact fun heq => hR.1 k (heq ▸ h); exact hne
              · intro hne; by_cases h : k ∈ R i; exact Or.inl h; exact Or.inr ⟨hne, h⟩
            have htot := Finset.card_union_of_disjoint hdisj_k
            rw [hun, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, hR.2.2 k] at htot
            omega
          rw [hcc]
        simp_rw [hterm]
        simp [Finset.sum_const, smul_eq_mul]
      · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (Prod.mk.inj h2).2.symm
    omega
  have hrow_decomp : ∀ i j : Fin n, i ≠ j →
      (R i ∩ R j).card + a M i j + (if j ∈ M false i then 1 else 0) = d := by
    intro i j hij
    have hj_iff : j ∈ M false i ↔ j ∈ R i := by
      simp only [R, Finset.mem_erase, hij.symm, ne_eq, not_false_eq_true, true_and]
    have hsplit : (R i ∩ R j).card + (R i \ R j).card = d := by
      rw [Finset.card_inter_add_card_sdiff, hR.2.1 i]
    have her : ((R i \ R j).erase j).card + (if j ∈ M false i then 1 else 0) = (R i \ R j).card := by
      by_cases hj : j ∈ M false i
      · rw [if_pos hj]
        have hj_in : j ∈ R i \ R j := Finset.mem_sdiff.2 ⟨hj_iff.1 hj, hR.1 j⟩
        rw [Finset.card_erase_of_mem hj_in]
        have hpos : 1 ≤ (R i \ R j).card := Finset.card_pos.2 ⟨j, hj_in⟩
        omega
      · rw [if_neg hj, add_zero]
        have hj_not : j ∉ R i \ R j := fun h => hj (hj_iff.2 (Finset.mem_sdiff.1 h).1)
        rw [Finset.erase_eq_of_notMem hj_not]
    change (R i ∩ R j).card + ((R i \ R j).erase j).card + (if j ∈ M false i then 1 else 0) = d
    omega
  have hpair_id : ∀ p ∈ pairs,
      (4 : ℤ) * (a M p.1 p.2 * a M p.2 p.1 : ℤ) =
        (4 : ℤ) * (t * (t + 1) : ℤ) +
        (((w p - d) + (d - w p) : ℕ) : ℤ) ^ 2 +
        (2 : ℤ) * (d : ℤ) * ((w p : ℤ) - (d : ℤ)) +
        (if decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2) then (1 : ℤ) else 0) := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.1 hp).2
    have h1 := hrow_decomp p.1 p.2 hne
    have h2 := hrow_decomp p.2 p.1 hne.symm
    rw [Finset.inter_comm] at h2
    have hab : ((a M p.1 p.2 : ℤ) - (a M p.2 p.1 : ℤ)) ^ 2 =
        1 - (if decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2) then (1 : ℤ) else 0) := by
      by_cases hA : p.2 ∈ M false p.1 <;> by_cases hB : p.1 ∈ M false p.2
      · simp only [hA, hB, if_true, decide_true, sub_self] at h1 h2 ⊢
        have hd : (a M p.1 p.2 : ℤ) - (a M p.2 p.1 : ℤ) = 0 := by omega
        rw [hd]; ring
      · simp only [hA, hB, if_true, if_false, decide_true, decide_false, Bool.true_eq_false, sub_zero] at h1 h2 ⊢
        have hd : (a M p.1 p.2 : ℤ) - (a M p.2 p.1 : ℤ) = -1 := by omega
        rw [hd]; ring
      · simp only [hA, hB, if_true, if_false, decide_true, decide_false, Bool.false_eq_true, sub_zero] at h1 h2 ⊢
        have hd : (a M p.1 p.2 : ℤ) - (a M p.2 p.1 : ℤ) = 1 := by omega
        rw [hd]; ring
      · simp only [hA, hB, if_false, decide_false, if_true, sub_self] at h1 h2 ⊢
        have hd : (a M p.1 p.2 : ℤ) - (a M p.2 p.1 : ℤ) = 0 := by omega
        rw [hd]; ring
    have hdiff_sq : (((w p - d) + (d - w p) : ℕ) : ℤ) ^ 2 = ((w p : ℤ) - (d : ℤ)) ^ 2 := by
      by_cases hle : d ≤ w p
      · have : (w p - d) + (d - w p) = w p - d := by omega
        rw [this, Nat.cast_sub hle]
      · have hle' : w p ≤ d := by omega
        have : (w p - d) + (d - w p) = d - w p := by omega
        rw [this, Nat.cast_sub hle']; ring
    have hd_sq : (d : ℤ) ^ 2 = 4 * (t * (t + 1) : ℤ) + 1 := by
      dsimp only [d]; push_cast; ring
    have hw_def : (w p : ℤ) = (a M p.1 p.2 : ℤ) + (a M p.2 p.1 : ℤ) := by
      dsimp only [w]; push_cast; rfl
    rw [hdiff_sq]
    nlinarith [hab, hd_sq, hw_def]
  have hmain_eq : 4 * F.card = 4 * ((n.choose 2) * t * (t + 1)) +
      (∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2) + agree := by
    have hZ : (4 : ℤ) * (F.card : ℤ) =
        (4 : ℤ) * (((n.choose 2) * t * (t + 1) : ℕ) : ℤ) +
        ((∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2 : ℕ) : ℤ) +
        (agree : ℤ) := by
      rw [hF_card, Nat.cast_sum, Finset.mul_sum]
      have hcongr : (∑ p ∈ pairs, (4 : ℤ) * ((a M p.1 p.2 * a M p.2 p.1 : ℕ) : ℤ)) =
          ∑ p ∈ pairs, ((4 : ℤ) * (t * (t + 1) : ℤ) +
            (((w p - d) + (d - w p) : ℕ) : ℤ) ^ 2 +
            (2 : ℤ) * (d : ℤ) * ((w p : ℤ) - (d : ℤ)) +
            (if decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2) then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro p hp
        simpa [Nat.cast_mul] using hpair_id p hp
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ _p ∈ pairs, (4 : ℤ) * (t * (t + 1) : ℤ)) =
          (4 : ℤ) * (((n.choose 2) * t * (t + 1) : ℕ) : ℤ) := by
        rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]
        push_cast; ring
      have h2 : (∑ p ∈ pairs, (((w p - d) + (d - w p) : ℕ) : ℤ) ^ 2) =
          ((∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2 : ℕ) : ℤ) := by
        push_cast; rfl
      have h3 : (∑ p ∈ pairs, (2 : ℤ) * (d : ℤ) * ((w p : ℤ) - (d : ℤ))) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum_w,
          Finset.sum_const, hpairs_nd, nsmul_eq_mul]
        push_cast; ring
      have h4 : (∑ p ∈ pairs, if decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2) then (1 : ℤ) else 0) =
          (agree : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, h2, h3, h4, add_zero]
    exact_mod_cast hZ
  refine ⟨F, hF_near, hmain_eq, ?_⟩
  constructor
  · intro hFeq
    have hzero : (∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2) + agree = 0 := by omega
    have hsum0 : (∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2) = 0 := by omega
    have hagr0 : agree = 0 := by omega
    have hne_dec : ∀ p ∈ pairs, decide (p.2 ∈ M false p.1) ≠ decide (p.1 ∈ M false p.2) := by
      intro p hp heq
      have hmem : p ∈ pairs.filter (fun p => decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2)) :=
        Finset.mem_filter.2 ⟨hp, heq⟩
      have hpos : 0 < agree := Finset.card_pos.2 ⟨p, hmem⟩
      omega
    have hsym_neg : ∀ i j : Fin n, i ≠ j → (j ∈ R i ↔ i ∉ R j) := by
      intro i j hij
      have hdec : decide (j ∈ M false i) ≠ decide (i ∈ M false j) := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hne_dec (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        · exact (hne_dec (j, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)).symm
      have hi_iff : j ∈ M false i ↔ j ∈ R i := by
        simp only [R, Finset.mem_erase, hij.symm, ne_eq, not_false_eq_true, true_and]
      have hj_iff : i ∈ M false j ↔ i ∈ R j := by
        simp only [R, Finset.mem_erase, hij, ne_eq, not_false_eq_true, true_and]
      by_cases h1 : j ∈ R i
      · have h1m : j ∈ M false i := hi_iff.2 h1
        refine ⟨fun _ h2 => ?_, fun _ => h1⟩
        have h2m : i ∈ M false j := hj_iff.2 h2
        exact hdec (by simp [h1m, h2m])
      · have h1m : j ∉ M false i := fun h => h1 (hi_iff.1 h)
        refine ⟨fun h => (h1 h).elim, fun h2 => ?_⟩
        have h2m : i ∉ M false j := fun h => h2 (hj_iff.1 h)
        exact (hdec (by simp [h1m, h2m])).elim
    have hM_eq : M false = M true := by
      funext i
      rw [hMeq]
      simp only [bankOf]
      congr 1
      change R i = compCol R i
      ext j
      constructor
      · intro hjR
        have hne : j ≠ i := fun h => hR.1 i (h ▸ hjR)
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩, (hsym_neg i j hne.symm).1 hjR⟩
      · intro hjC
        have h1 := Finset.mem_filter.1 hjC
        have hne : j ≠ i := (Finset.mem_erase.1 h1.1).1
        exact (hsym_neg i j hne.symm).2 h1.2
    refine ⟨hM_eq, ?_⟩
    intro i j hij
    have hw_eq : w (if i < j then (i, j) else (j, i)) = d := by
      have hp : (if i < j then (i, j) else (j, i)) ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
      have h0 := Finset.sum_eq_zero_iff.1 hsum0 _ hp
      have hsq0 : (w (if i < j then (i, j) else (j, i)) - d) + (d - w (if i < j then (i, j) else (j, i))) = 0 := by
        nlinarith only [h0]
      omega
    have hw_ij : a M i j + a M j i = d := by
      by_cases hlt : i < j
      · simpa [w, hlt] using hw_eq
      · have := by simpa [w, hlt] using hw_eq
        omega
    have h1 := hrow_decomp i j hij
    have h2 := hrow_decomp j i hij.symm
    rw [Finset.inter_comm] at h2
    have hrec : (if j ∈ M false i then 1 else 0) + (if i ∈ M false j then 1 else 0) = 1 := by
      have hi_iff : j ∈ M false i ↔ j ∈ R i := by
        simp only [R, Finset.mem_erase, hij.symm, ne_eq, not_false_eq_true, true_and]
      have hj_iff : i ∈ M false j ↔ i ∈ R j := by
        simp only [R, Finset.mem_erase, hij, ne_eq, not_false_eq_true, true_and]
      by_cases hA : j ∈ R i
      · have hB : i ∉ R j := (hsym_neg i j hij).1 hA
        rw [if_pos (hi_iff.2 hA), if_neg (fun h => hB (hj_iff.1 h))]
      · have hB : i ∈ R j := by by_contra h; exact hA ((hsym_neg i j hij).2 h)
        rw [if_neg (fun h => hA (hi_iff.1 h)), if_pos (hj_iff.2 hB)]
    change (R i ∩ R j).card = t
    omega
  · rintro ⟨hM_eq, hinter_t⟩
    have hsym_neg : ∀ i j : Fin n, i ≠ j → (j ∈ R i ↔ i ∉ R j) := by
      intro i j hij
      have hCi : compCol R i = R i := by
        have h1 := congrFun hM_eq i
        rw [hMeq] at h1
        simp only [bankOf] at h1
        have he1 : (insert i (R i)).erase i = R i := Finset.erase_insert (hR.1 i)
        have hnot : i ∉ compCol R i := by simp [compCol]
        have he2 : (insert i (compCol R i)).erase i = compCol R i := Finset.erase_insert hnot
        rw [← he2, ← h1, he1]
      have hmem : j ∈ R i ↔ j ∈ compCol R i := by rw [hCi]
      rw [hmem]
      simp only [compCol, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hij.symm, ne_eq, not_false_eq_true, true_and]
    have hagr0 : agree = 0 := by
      apply Finset.card_eq_zero.2
      ext ⟨i, j⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hij heq
      have hne : i ≠ j := ne_of_lt hij
      have hi_iff : j ∈ M false i ↔ j ∈ R i := by
        simp only [R, Finset.mem_erase, hne.symm, ne_eq, not_false_eq_true, true_and]
      have hj_iff : i ∈ M false j ↔ i ∈ R j := by
        simp only [R, Finset.mem_erase, hne, ne_eq, not_false_eq_true, true_and]
      by_cases hA : j ∈ R i
      · have hB : i ∉ R j := (hsym_neg i j hne).1 hA
        have hAm : j ∈ M false i := hi_iff.2 hA
        have hBm : i ∉ M false j := fun h => hB (hj_iff.1 h)
        simp [hAm, hBm] at heq
      · have hB : i ∈ R j := by by_contra h; exact hA ((hsym_neg i j hne).2 h)
        have hAm : j ∉ M false i := fun h => hA (hi_iff.1 h)
        have hBm : i ∈ M false j := hj_iff.2 hB
        simp [hAm, hBm] at heq
    have hsum0 : (∑ p ∈ pairs, ((w p - d) + (d - w p)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro ⟨i, j⟩ hp
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.1 hp).2
      have h1 := hrow_decomp i j hij
      have h2 := hrow_decomp j i hij.symm
      rw [Finset.inter_comm] at h2
      have ht_eq : (R i ∩ R j).card = t := hinter_t i j hij
      have hrec : (if j ∈ M false i then 1 else 0) + (if i ∈ M false j then 1 else 0) = 1 := by
        have hi_iff : j ∈ M false i ↔ j ∈ R i := by
          simp only [R, Finset.mem_erase, hij.symm, ne_eq, not_false_eq_true, true_and]
        have hj_iff : i ∈ M false j ↔ i ∈ R j := by
          simp only [R, Finset.mem_erase, hij, ne_eq, not_false_eq_true, true_and]
        by_cases hA : j ∈ R i
        · have hB : i ∉ R j := (hsym_neg i j hij).1 hA
          rw [if_pos (hi_iff.2 hA), if_neg (fun h => hB (hj_iff.1 h))]
        · have hB : i ∈ R j := by by_contra h; exact hA ((hsym_neg i j hij).2 h)
          rw [if_neg (fun h => hA (hi_iff.1 h)), if_pos (hj_iff.2 hB)]
      have hw_d : w (i, j) = d := by
        dsimp only [w]
        omega
      rw [hw_d]
      simp
    omega

end PEqualNP.Outside.L_lib_1941_aux

theorem PEqualNP.Outside.L_lib_1941 : (∀ n : Nat, 1 ≤ n →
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
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    let a := fun (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) =>
      ((((M false i).erase i \ (M false j).erase j).erase j)).card
    ∀ M, valid M → ∃ F, near M F ∧
      let baseCount := (n.choose 2)*t*(t+1)
      let w := fun (p : Fin n × Fin n) => a M p.1 p.2 + a M p.2 p.1
      let agree := (pairs.filter (fun p =>
        decide (p.2 ∈ M false p.1) = decide (p.1 ∈ M false p.2))).card
      4*F.card = 4*baseCount + pairs.sum (fun p => ((w p-d) + (d-w p))^2) + agree ∧
      (F.card = baseCount ↔ M false = M true ∧
        ∀ i j, i ≠ j → (((M false i).erase i) ∩ ((M false j).erase j)).card = t)) :=
  PEqualNP.Outside.L_lib_1941_aux.main_proof
