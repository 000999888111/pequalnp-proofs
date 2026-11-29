import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1843

namespace L1842

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma circuit_wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = wiresFrom C.gates x := rfl

lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    · exact getD_append_left _ _ k false hk
    · simp; omega

lemma gateAt_eq_getElem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma wiresFrom_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wiresFrom gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (wiresFrom (gs.take j) w).getD i false) := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by
    have h1 : gs.take j ++ gs.drop j = gs := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1.symm
  conv_lhs => rw [hsplit]
  rw [wiresFrom_append, wiresFrom_cons]
  have hlen : (wiresFrom (gs.take j) w).length = w.length + j := by
    rw [wiresFrom_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  rw [wiresFrom_getD_lt _ _ (w.length + j) (by simp [hlen])]
  rw [getD_append_right _ _ (w.length + j) false (by omega)]
  simp [hlen]

lemma wiresFrom_getD_gate_readsBack (gs : List Gate) (w : List Bool)
    (hrb : ReadsBack w.length ⟨gs, 0⟩) (j : ℕ) (hj : j < gs.length) :
    (wiresFrom gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (wiresFrom gs w).getD i false) := by
  rw [wiresFrom_getD_gate gs w j hj]
  congr 1
  refine List.map_congr_left (fun i hi => ?_)
  have hi_lt : i < w.length + j := by
    have h := hrb j hj
    rw [gateAt_eq_getElem _ j hj] at h
    exact h i hi
  have hsplit : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
  conv_rhs => rw [hsplit, wiresFrom_append]
  have hlen : (wiresFrom (gs.take j) w).length = w.length + j := by
    rw [wiresFrom_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  symm
  exact wiresFrom_getD_lt (gs.drop j) (wiresFrom (gs.take j) w) i (by omega)

def onW (C : Circuit) (n w l : ℕ) : Bool :=
  (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false

def S (C : Circuit) (n w : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter (fun l => onW C n w l = true)

lemma on_input (C : Circuit) (n w l : ℕ) (hw : w < 2*n) : onW C n w l = decide (w = l) := by
  unfold onW
  rw [circuit_wires_eq, wiresFrom_getD_lt _ _ w (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

lemma on_gate (C : Circuit) (n g l a b : ℕ) (hrb : ReadsBack (2*n) C) (hg : g < C.gates.length)
    (hop : (gateAt C g).op = GateOp.or) (hin : (gateAt C g).inputs = [a, b]) :
    onW C n (2*n+g) l = (onW C n a l || onW C n b l) := by
  unfold onW
  generalize hx : List.ofFn (fun i : Fin (2*n) => decide (i.val = l)) = x
  have hlen : x.length = 2*n := by rw [← hx]; simp
  have hrb' : ReadsBack x.length ⟨C.gates, 0⟩ := by rw [hlen]; exact hrb
  have key := wiresFrom_getD_gate_readsBack C.gates x hrb' g hg
  rw [hlen] at key
  rw [gateAt_eq_getElem C g hg] at hop hin
  rw [circuit_wires_eq, key, hop, hin]
  simp [GateOp.eval]

lemma on_fin (C : Circuit) (n w l : ℕ) (hl : l < 2*n) :
    (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = (⟨l, hl⟩ : Fin (2*n)))))).getD w false
      = onW C n w l := by
  unfold onW
  have e : (fun h : Fin (2*n) => decide (h = (⟨l, hl⟩ : Fin (2*n))))
      = (fun i : Fin (2*n) => decide (i.val = l)) := by
    funext x; simp [Fin.ext_iff]
  rw [e]

lemma S_input (C : Circuit) (n w : ℕ) (hw : w < 2*n) : S C n w = {w} := by
  ext l
  simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, on_input C n w l hw,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · rintro rfl; exact ⟨hw, rfl⟩

lemma S_gate (C : Circuit) (n g a b : ℕ) (hrb : ReadsBack (2*n) C) (hg : g < C.gates.length)
    (hop : (gateAt C g).op = GateOp.or) (hin : (gateAt C g).inputs = [a, b]) :
    S C n (2*n+g) = S C n a ∪ S C n b := by
  ext l
  simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
    on_gate C n g l a b hrb hg hop hin, Bool.or_eq_true]
  tauto

lemma tree (W0 size : ℕ) (S : ℕ → Finset ℕ) (level : ℕ → ℕ)
    (hin : ∀ w < W0, (S w).card ≤ 1)
    (hg : ∀ g < size, ∃ a b, a < W0+g ∧ b < W0+g ∧ S (W0+g) = S a ∪ S b ∧
      level a < level (W0+g) ∧ level b < level (W0+g)) :
    ∀ k w, w < W0+size → level w ≤ k → (S w).card ≤ 2^k ∧
      ((S w).card = 2^k → ∀ l ∈ S w, ∀ j, 1 ≤ j → j ≤ k →
        ∃ g < size, l ∈ S (W0+g) ∧ S (W0+g) ⊆ S w ∧ (S (W0+g)).card = 2^j) := by
  intro k
  induction k with
  | zero =>
    intro w hw hl
    by_cases hw0 : w < W0
    · refine ⟨by simpa using hin w hw0, ?_⟩
      intro _ l _ j h1 h2; omega
    · obtain ⟨a, b, _, _, _, ha, _⟩ := hg (w - W0) (by omega)
      rw [show W0 + (w - W0) = w by omega] at ha
      omega
  | succ k ih =>
    intro w hw hl
    have hp : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    have h1k : 1 ≤ 2^k := Nat.one_le_two_pow
    by_cases hw0 : w < W0
    · have h1 := hin w hw0
      refine ⟨by omega, ?_⟩
      intro hc; omega
    · obtain ⟨a, b, ha, hb, hS, hla, hlb⟩ := hg (w - W0) (by omega)
      have hww : W0 + (w - W0) = w := by omega
      rw [hww] at hS hla hlb ha hb
      obtain ⟨ca, fa⟩ := ih a (by omega) (by omega)
      obtain ⟨cb, fb⟩ := ih b (by omega) (by omega)
      have hu : (S w).card ≤ (S a).card + (S b).card := by
        rw [hS]; exact Finset.card_union_le _ _
      refine ⟨by omega, ?_⟩
      intro hc l hl' j hj1 hj2
      by_cases hj : j = k+1
      · refine ⟨w - W0, by omega, ?_⟩
        rw [hww]
        exact ⟨hl', subset_rfl, by rw [hc, hj]⟩
      · have hl'' := hl'
        rw [hS, Finset.mem_union] at hl''
        rcases hl'' with h | h
        · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := fa (by omega) l h j hj1 (by omega)
          refine ⟨g, hg1, hg2, hg3.trans ?_, hg4⟩
          rw [hS]; exact Finset.subset_union_left
        · obtain ⟨g, hg1, hg2, hg3, hg4⟩ := fb (by omega) l h j hj1 (by omega)
          refine ⟨g, hg1, hg2, hg3.trans ?_, hg4⟩
          rw [hS]; exact Finset.subset_union_right

lemma sum_range_two (f : ℕ → ℕ) (n : ℕ) :
    ∑ l ∈ Finset.range (2*n), f l
      = ∑ i ∈ Finset.range n, f (2*i) + ∑ i ∈ Finset.range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma card_split (C : Circuit) (n w : ℕ) :
    (S C n w).card
      = (Finset.univ.filter (fun i : Fin n => onW C n w (2*i.val+0) = true)).card
        + (Finset.univ.filter (fun i : Fin n => onW C n w (2*i.val+1) = true)).card := by
  unfold S
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, sum_range_two,
    Fin.sum_univ_eq_sum_range (fun i => if onW C n w (2*i+0) = true then 1 else 0) n,
    Fin.sum_univ_eq_sum_range (fun i => if onW C n w (2*i+1) = true then 1 else 0) n]
  simp

def enc (n : ℕ) (i j : Fin n) : ℕ := 2*j.val + (if j = i then 1 else 0)

lemma enc_inj (n : ℕ) (i : Fin n) : Function.Injective (enc n i) := by
  intro a b hab
  unfold enc at hab
  apply Fin.ext
  split_ifs at hab <;> omega

lemma sum_mem (n : ℕ) (A : Finset (Fin n)) :
    ∑ i : Fin n, (if i ∈ A then (1 : ℕ) else 0) = A.card := by
  simp

lemma main (n h : ℕ) (hh : 2 ≤ h) (hnh : n+1 = 2^(h+1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))
    (hrb : ReadsBack (2*n) C)
    (hgates : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hw : ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hl0 : ∀ w < 2*n, level w = 0)
    (hl : ∀ j < C.size, level (2*n+j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j))
    (j : ℕ) (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    n + (Finset.univ.filter (fun i : Fin n =>
      ((M false i) ∩ (M true i)).card < 2^j)).card ≤
    (Finset.univ.filter (fun g : Fin C.size =>
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+1) = true)).card = 1 ∧
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+0) = true)).card + 1
        = 2^j)).card := by
  have hsz : C.size = C.gates.length := rfl
  have hT : ∀ b i, ∃ w < 2*n + C.size, S C n w = (M b i).image (enc n i) := by
    intro b i
    obtain ⟨w, hwlt, hwv⟩ := hw b i
    refine ⟨w, hwlt, ?_⟩
    ext l
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hl, hon⟩
      have h1 := hwv ⟨l, hl⟩
      rw [on_fin C n w l hl, hon] at h1
      obtain ⟨j', hj', hjl⟩ := of_decide_eq_true h1.symm
      exact ⟨j', hj', hjl.symm⟩
    · rintro ⟨j', hj', rfl⟩
      have hlt : enc n i j' < 2*n := by
        have := j'.isLt
        unfold enc; split_ifs <;> omega
      refine ⟨hlt, ?_⟩
      have h1 := hwv ⟨enc n i j', hlt⟩
      rw [on_fin C n w _ hlt] at h1
      rw [h1]
      exact decide_eq_true ⟨j', hj', rfl⟩
  have htree := tree (2*n) C.size (S C n) level
    (fun w hw => by rw [S_input C n w hw]; simp) (by
      intro g hg
      have hg' : g < C.gates.length := hg
      have hmem : gateAt C g ∈ C.gates := by
        rw [gateAt_eq_getElem C g hg']; exact List.getElem_mem _
      obtain ⟨hop, hlen⟩ := hgates _ hmem
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
      have ha := hrb g hg' a (by rw [hab]; simp)
      have hb := hrb g hg' b (by rw [hab]; simp)
      have hla := (hl g hg).2 a (by rw [hab]; simp)
      have hlb := (hl g hg).2 b (by rw [hab]; simp)
      exact ⟨a, b, ha, hb, S_gate C n g a b hrb hg' hop hab, hla, hlb⟩)
  have hlev : ∀ w, w < 2*n + C.size → level w ≤ h := by
    intro w hw
    by_cases h0 : w < 2*n
    · rw [hl0 w h0]; omega
    · have := (hl (w - 2*n) (by omega)).1
      rwa [show 2*n + (w - 2*n) = w by omega] at this
  have hA : ∀ b i, (M b i).card ≤ 2^h := by
    intro b i
    obtain ⟨w, hwlt, hS⟩ := hT b i
    have := (htree h w hwlt (hlev w hwlt)).1
    rwa [hS, Finset.card_image_of_injective _ (enc_inj n i)] at this
  have h4 : 4 ≤ 2^h := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hp : 2^(h+1) = 2 * 2^h := by rw [pow_succ]; ring
  have hnX : n + 1 = 2 * 2^h := by rw [hnh, hp]
  have hBf : ∀ i, i ∈ M false i := by
    intro i
    by_contra hni
    have hsub : Finset.univ.erase i ⊆ M false i := by
      intro z hz
      have hzi : z ≠ i := Finset.ne_of_mem_erase hz
      obtain ⟨j', hj1', hj2', hj3'⟩ := hfits i z (Ne.symm hzi)
      by_cases hji : j' = i
      · exact absurd (hji ▸ hj1') hni
      · have hjz : j' = z := by
          by_contra hjz; exact hji (hj3'.mpr hjz)
        exact hjz ▸ hj1'
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
    have := hA false i
    omega
  have hBt : ∀ z, z ∈ M true z := by
    intro z
    by_contra hnz
    have hsub : Finset.univ.erase z ⊆ M true z := by
      intro i hi
      have hiz : i ≠ z := Finset.ne_of_mem_erase hi
      obtain ⟨j', hj1', hj2', hj3'⟩ := hfits i z hiz
      by_cases hji : j' = i
      · exact hji ▸ hj2'
      · have hjz : j' = z := by
          by_contra hjz; exact hji (hj3'.mpr hjz)
        exact absurd (hjz ▸ hj2') hnz
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at hc
    have := hA true z
    omega
  have hpair : ∀ i z : Fin n, i ≠ z → i ∈ M true z ∨ z ∈ M false i := by
    intro i z hiz
    obtain ⟨j', hj1', hj2', hj3'⟩ := hfits i z hiz
    by_cases hji : j' = i
    · exact Or.inl (hji ▸ hj2')
    · have hjz : j' = z := by
        by_contra hjz; exact hji (hj3'.mpr hjz)
      exact Or.inr (hjz ▸ hj1')
  have hsum : ∑ i : Fin n, ∑ z : Fin n, ((1 : ℕ) + if z = i then 1 else 0)
      ≤ ∑ i : Fin n, ∑ z : Fin n,
        ((if i ∈ M true z then (1 : ℕ) else 0) + (if z ∈ M false i then (1 : ℕ) else 0)) := by
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro z _
    by_cases hiz : z = i
    · subst hiz; simp [hBt z, hBf z]
    · rcases hpair i z (Ne.symm hiz) with h' | h' <;> simp [h', hiz]
  have hRval : ∑ i : Fin n, ∑ z : Fin n, ((1 : ℕ) + if z = i then 1 else 0) = n * (n+1) := by
    simp [Finset.sum_add_distrib]
  have hL : ∑ i : Fin n, ∑ z : Fin n,
        ((if i ∈ M true z then (1 : ℕ) else 0) + (if z ∈ M false i then (1 : ℕ) else 0))
      = ∑ i : Fin n, ((M true i).card + (M false i).card) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [sum_mem]
  have hC : ∀ b i, (M b i).card = 2^h := by
    by_contra hne
    push Not at hne
    obtain ⟨b0, i0, hne⟩ := hne
    have hlt : (M b0 i0).card < 2^h := lt_of_le_of_ne (hA b0 i0) hne
    have hlt2 : ∑ i : Fin n, ((M true i).card + (M false i).card)
        < ∑ _i : Fin n, (2^h + 2^h) := by
      apply Finset.sum_lt_sum
      · intro i _
        have := hA true i
        have := hA false i
        omega
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        have := hA true i0
        have := hA false i0
        cases b0 <;> omega
    have hR : ∑ _i : Fin n, (2^h + 2^h) = n * (n+1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hnX]; ring
    rw [hL, hRval] at hsum
    rw [hR] at hlt2
    exact (not_le.mpr hlt2) hsum
  have hD : ∀ b i, ∃ g : Fin C.size, (2*i.val+1) ∈ S C n (2*n+g.val) ∧
      S C n (2*n+g.val) ⊆ (M b i).image (enc n i) ∧ (S C n (2*n+g.val)).card = 2^j := by
    intro b i
    obtain ⟨w, hwlt, hS⟩ := hT b i
    have hcard : (S C n w).card = 2^h := by
      rw [hS, Finset.card_image_of_injective _ (enc_inj n i), hC]
    have hii : i ∈ M b i := by
      cases b
      · exact hBf i
      · exact hBt i
    have hmem : (2*i.val+1) ∈ S C n w := by
      rw [hS]; exact Finset.mem_image.mpr ⟨i, hii, by simp [enc]⟩
    obtain ⟨g, hg, h1, h2, h3⟩ := (htree h w hwlt (hlev w hwlt)).2 hcard _ hmem j hj1 hjh
    exact ⟨⟨g, hg⟩, h1, hS ▸ h2, h3⟩
  have hpos : ∀ b (i i' : Fin n) (T : Finset ℕ), T ⊆ (M b i).image (enc n i) →
      (2*i'.val+1) ∈ T → i' = i := by
    intro b i i' T hT' hm
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (hT' hm)
    unfold enc at hj'
    split_ifs at hj' with hji
    · apply Fin.ext
      have := congrArg Fin.val hji
      omega
    · omega
  have hE : ∀ b i (g : Fin C.size), (2*i.val+1) ∈ S C n (2*n+g.val) →
      S C n (2*n+g.val) ⊆ (M b i).image (enc n i) → (S C n (2*n+g.val)).card = 2^j →
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+1) = true)).card = 1 ∧
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+0) = true)).card + 1
        = 2^j := by
    intro b i g h1 h2 h3
    have hone : (Finset.univ.filter
        (fun i' : Fin n => onW C n (2*n+g.val) (2*i'.val+1) = true)) = {i} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hon
        refine hpos b i i' _ h2 ?_
        simp only [S, Finset.mem_filter, Finset.mem_range]
        have := i'.isLt
        exact ⟨by omega, hon⟩
      · intro hii
        rw [hii]
        have h1' := h1
        simp only [S, Finset.mem_filter] at h1'
        exact h1'.2
    have hsplit := card_split C n (2*n+g.val)
    rw [hone] at hsplit ⊢
    rw [Finset.card_singleton] at hsplit ⊢
    refine ⟨rfl, ?_⟩
    omega
  choose G hG1 hG2 hG3 using hD
  have hGinj : ∀ b, Function.Injective (G b) := by
    intro b i i' hii
    have hm := hG1 b i
    rw [hii] at hm
    exact hpos b i' i _ (hG2 b i') hm
  have hsub : Finset.univ.image (G false) ∪
      (Finset.univ.filter (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)).image (G true)
      ⊆ (Finset.univ.filter (fun g : Fin C.size =>
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+1) = true)).card = 1 ∧
      (Finset.univ.filter (fun i : Fin n => onW C n (2*n+g.val) (2*i.val+0) = true)).card + 1
        = 2^j)) := by
    intro g hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hg with h' | h'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h'
      exact hE false i _ (hG1 false i) (hG2 false i) (hG3 false i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h'
      exact hE true i _ (hG1 true i) (hG2 true i) (hG3 true i)
  have hdisj : Disjoint (Finset.univ.image (G false))
      ((Finset.univ.filter
        (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)).image (G true)) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i', hi', he⟩ := Finset.mem_image.mp h2
    have hm := hG1 false i
    rw [← he] at hm
    have hii : i = i' := hpos true i' i _ (hG2 true i') hm
    subst hii
    have hbad := (Finset.mem_filter.mp hi').2
    have ht := hG2 true i
    rw [he] at ht
    have hsubS : S C n (2*n+(G false i).val) ⊆ ((M false i) ∩ (M true i)).image (enc n i) := by
      rw [Finset.image_inter _ _ (enc_inj n i)]
      exact Finset.subset_inter (hG2 false i) ht
    have hc := Finset.card_le_card hsubS
    rw [hG3, Finset.card_image_of_injective _ (enc_inj n i)] at hc
    omega
  calc n + (Finset.univ.filter (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)).card
      = (Finset.univ.image (G false)).card +
        ((Finset.univ.filter
          (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)).image (G true)).card := by
        rw [Finset.card_image_of_injective _ (hGinj false),
          Finset.card_image_of_injective _ (hGinj true), Finset.card_univ, Fintype.card_fin]
    _ = (Finset.univ.image (G false) ∪
        (Finset.univ.filter
          (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)).image (G true)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

end L1842

namespace L1825

open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) : ∀ x : List Bool,
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [stp]
    omega

theorem fold_prefix (gs : List Gate) : ∀ (x : List Bool) (i : ℕ), i < x.length →
    (gs.foldl stp x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; rfl
  | cons g gs ih =>
    intro x i hi
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem fold_gate (pre post : List Gate) (g : Gate) (x : List Bool)
    (hr : ∀ i ∈ g.inputs, i < x.length + pre.length) :
    ((pre ++ g :: post).foldl stp x).getD (x.length + pre.length) false
      = g.op.eval (g.inputs.map fun i => ((pre ++ g :: post).foldl stp x).getD i false) := by
  have hlen := fold_length pre x
  simp only [List.foldl_append, List.foldl_cons]
  have hA : ∀ i, i < x.length + pre.length →
      (post.foldl stp (stp (pre.foldl stp x) g)).getD i false = (pre.foldl stp x).getD i false := by
    intro i hi
    rw [fold_prefix post _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ (by omega)
  have hm : (g.inputs.map fun i => (post.foldl stp (stp (pre.foldl stp x) g)).getD i false)
      = (g.inputs.map fun i => (pre.foldl stp x).getD i false) :=
    List.map_congr_left (fun i hi => hA i (hr i hi))
  rw [hm, fold_prefix post _ _ (by simp [stp]; omega), ← hlen]
  simp [stp, List.getD_eq_getElem?_getD]

def V (C : Circuit) (n w l : ℕ) : Bool :=
  (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false

def S (C : Circuit) (n w : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter (fun l => V C n w l = true)

theorem mem_S (C : Circuit) (n w l : ℕ) : l ∈ S C n w ↔ l < 2*n ∧ V C n w l = true := by
  simp [S]

theorem V_input (C : Circuit) (n w l : ℕ) (hw : w < 2*n) : V C n w l = decide (w = l) := by
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = C.gates.foldl stp (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := rfl
  unfold V
  rw [e, fold_prefix _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem V_gate (C : Circuit) (n j l a b : ℕ) (hj : j < C.gates.length)
    (hop : (C.gates[j]).op = GateOp.or) (hin : (C.gates[j]).inputs = [a, b])
    (ha : a < 2*n+j) (hb : b < 2*n+j) :
    V C n (2*n+j) l = (V C n a l || V C n b l) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hpl : (C.gates.take j).length = j := by
    rw [List.length_take]; omega
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = (C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1)).foldl stp
          (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := by
    rw [← hsplit]; rfl
  have h := fold_gate (C.gates.take j) (C.gates.drop (j+1)) (C.gates[j])
    (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
    (by
      intro i hi
      rw [hin] at hi
      simp only [List.length_ofFn, hpl]
      simp at hi
      omega)
  rw [← e] at h
  simp only [List.length_ofFn, hpl] at h
  unfold V
  rw [h, hop, hin]
  simp [GateOp.eval]

theorem S_input (C : Circuit) (n w : ℕ) (hw : w < 2*n) : S C n w = {w} := by
  ext l
  rw [mem_S, V_input C n w l hw, Finset.mem_singleton, decide_eq_true_iff]
  constructor
  · intro h; exact h.2.symm
  · intro h; subst h; exact ⟨hw, rfl⟩

def Good (C : Circuit) (n : ℕ) (level : ℕ → ℕ) : Prop :=
  (∀ w < 2*n, level w = 0) ∧
  ∀ j < C.gates.length, ∃ a b, a < 2*n+j ∧ b < 2*n+j ∧ level a < level (2*n+j) ∧
    level b < level (2*n+j) ∧ S C n (2*n+j) = S C n a ∪ S C n b

theorem card_le (C : Circuit) (n : ℕ) (level : ℕ → ℕ) (G : Good C n level) :
    ∀ w, w < 2*n+C.gates.length → (S C n w).card ≤ 2^(level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h : w < 2*n
    · rw [S_input C n w h, Finset.card_singleton]
      exact Nat.one_le_two_pow
    · obtain ⟨j, rfl⟩ : ∃ j, w = 2*n+j := ⟨w - 2*n, by omega⟩
      obtain ⟨a, b, ha, hb, la, lb, hS⟩ := G.2 j (by omega)
      have h1 := ih a ha (by omega)
      have h2 := ih b hb (by omega)
      obtain ⟨k, hk⟩ : ∃ k, level (2*n+j) = k+1 := ⟨level (2*n+j) - 1, by omega⟩
      have p1 : 2^(level a) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have p2 : 2^(level b) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have := Finset.card_union_le (S C n a) (S C n b)
      rw [hS, hk, pow_succ]
      omega

def Blocks (C : Circuit) (n u m : ℕ) (F : Finset ℕ) : Prop :=
  (∀ v ∈ F, v < 2*n+C.gates.length ∧ (S C n v).card = 2^m ∧ S C n v ⊆ S C n u) ∧
  (∀ l ∈ S C n u, ∃ v ∈ F, l ∈ S C n v) ∧
  (∀ v ∈ F, ∀ v' ∈ F, ∀ l, l ∈ S C n v → l ∈ S C n v' → v = v')

theorem blocks (C : Circuit) (n : ℕ) (level : ℕ → ℕ) (G : Good C n level) (m : ℕ) :
    ∀ k u, m ≤ k → u < 2*n+C.gates.length → level u ≤ k → (S C n u).card = 2^k →
      ∃ F, Blocks C n u m F := by
  intro k
  induction k with
  | zero =>
    intro u hm hu _ hc
    have : m = 0 := by omega
    subst this
    refine ⟨{u}, ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨hu, hc, Finset.Subset.refl _⟩
    · intro l hl
      exact ⟨u, Finset.mem_singleton_self _, hl⟩
    · intro v hv v' hv' l _ _
      rw [Finset.mem_singleton] at hv hv'
      rw [hv, hv']
  | succ k ih =>
    intro u hm hu hl hc
    by_cases hmk : m = k+1
    · refine ⟨{u}, ?_, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton] at hv
        subst hv
        rw [hmk]
        exact ⟨hu, hc, Finset.Subset.refl _⟩
      · intro l hl
        exact ⟨u, Finset.mem_singleton_self _, hl⟩
      · intro v hv v' hv' l _ _
        rw [Finset.mem_singleton] at hv hv'
        rw [hv, hv']
    have hu2 : ¬ u < 2*n := by
      intro h
      rw [S_input C n u h, Finset.card_singleton, pow_succ] at hc
      have : 1 ≤ 2^k := Nat.one_le_two_pow
      omega
    obtain ⟨j, rfl⟩ : ∃ j, u = 2*n+j := ⟨u - 2*n, by omega⟩
    obtain ⟨a, b, ha, hb, la, lb, hS⟩ := G.2 j (by omega)
    have h1 := card_le C n level G a (by omega)
    have h2 := card_le C n level G b (by omega)
    have p1 : 2^(level a) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
    have p2 : 2^(level b) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := Finset.card_union_add_card_inter (S C n a) (S C n b)
    rw [← hS, hc, pow_succ] at h3
    have ca : (S C n a).card = 2^k := by omega
    have cb : (S C n b).card = 2^k := by omega
    have ci : S C n a ∩ S C n b = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨Fa, A1, A2, A3⟩ := ih a (by omega) (by omega) (by omega) ca
    obtain ⟨Fb, B1, B2, B3⟩ := ih b (by omega) (by omega) (by omega) cb
    have disj : ∀ l, l ∈ S C n a → l ∈ S C n b → False := by
      intro l x y
      have : l ∈ S C n a ∩ S C n b := Finset.mem_inter.mpr ⟨x, y⟩
      rw [ci] at this
      simp at this
    refine ⟨Fa ∪ Fb, ?_, ?_, ?_⟩
    · intro v hv
      rw [hS]
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨(A1 v h).1, (A1 v h).2.1, (A1 v h).2.2.trans Finset.subset_union_left⟩
      · exact ⟨(B1 v h).1, (B1 v h).2.1, (B1 v h).2.2.trans Finset.subset_union_right⟩
    · intro l hl
      rw [hS] at hl
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨v, hv, x⟩ := A2 l h
        exact ⟨v, Finset.mem_union_left _ hv, x⟩
      · obtain ⟨v, hv, x⟩ := B2 l h
        exact ⟨v, Finset.mem_union_right _ hv, x⟩
    · intro v hv v' hv' l x y
      rcases Finset.mem_union.mp hv with h | h <;> rcases Finset.mem_union.mp hv' with h' | h'
      · exact A3 v h v' h' l x y
      · exact (disj l ((A1 v h).2.2 x) ((B1 v' h').2.2 y)).elim
      · exact (disj l ((A1 v' h').2.2 y) ((B1 v h).2.2 x)).elim
      · exact B3 v h v' h' l x y

theorem sum_levels : ∀ d a : ℕ,
    (∑ j ∈ Finset.Ico a (a+d), (2^(a+d+1-j) - 1)) + d + 4 = 2^(d+2) := by
  intro d
  induction d with
  | zero => intro a; simp
  | succ d ih =>
    intro a
    have h := ih (a+1)
    have e : a+1+d = a+(d+1) := by omega
    rw [e] at h
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a+(d+1))]
    have e2 : a+(d+1)+1-a = d+2 := by omega
    rw [e2]
    have : 1 ≤ 2^(d+2) := Nat.one_le_two_pow
    have e3 : 2^(d+1+2) = 2 * 2^(d+2) := by rw [pow_succ]; ring
    omega

theorem pure_arith (n t d K U q h j : ℕ) (hn : n = 2*t+1) (ht : t+1 = 2^h)
    (hd : d = 2^j) (hj : j < h) (hj1 : 1 ≤ j) (hq : q = h+1-j)
    (hU : U * (2*t) ≤ 2*n*(d-1)) (hK : n ≤ U + K*d) : n / d ≤ K := by
  have hd2 : 2 ≤ d := by
    rw [hd]
    calc 2 = 2^1 := rfl
      _ ≤ 2^j := Nat.pow_le_pow_right (by omega) hj1
  have hdt : d ≤ t := by
    have h1 : 2^j * 2 ≤ 2^h := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hU2 : U + 2 ≤ 2*d := by
    by_contra hc
    have h1 : (2*d-1) * t ≤ U * t := Nat.mul_le_mul_right t (by omega)
    have h2 : U * t ≤ n*(d-1) := by nlinarith
    obtain ⟨e, he⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
    have e1 : 2*d-1 = 2*e+1 := by omega
    have e2 : d-1 = e := by omega
    rw [e1] at h1
    rw [e2, hn] at h2
    nlinarith
  have hpow : 2^q * d = 2*t+2 := by
    rw [hd, hq, ← pow_add]
    have : h+1-j+j = h+1 := by omega
    rw [this, pow_succ]; omega
  have h3 : 2^q * d < (K+2) * d := by
    rw [hpow]
    nlinarith
  have h4 : 2^q < K+2 := Nat.lt_of_mul_lt_mul_right h3
  have h5 : n / d < 2^q := by
    rw [Nat.div_lt_iff_lt_mul (by omega), hpow]
    omega
  omega

theorem top : ∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 2 ≤ h → n+1 = 2^(h+1) →
  ∀ M C, fits M → makes M C → shallow C h →
    let on := fun (w l : Nat) => (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false
    let count := fun (g : Fin C.size) (b : Nat) =>
      (Finset.univ.filter (fun i : Fin n => on (2*n+g.val) (2*i.val+b) = true)).card
    n*h ≤ (Finset.univ.filter (fun g : Fin C.size => count g 1 = 1)).card ∧
    (∀ j : Nat, 1 ≤ j → j < h →
      n / 2^j ≤ (Finset.univ.filter (fun g : Fin C.size =>
        count g 1 = 0 ∧ count g 0 = 2^j)).card) ∧
    n*h+n ≤ C.size+h+2 := by
  intro n hn3 fits makes shallow h hh hn M C hf hm hs onw cnt
  obtain ⟨hrb, hor, hword⟩ := hm
  obtain ⟨level, hl0, hlev⟩ := hs
  have hsize : C.size = C.gates.length := rfl
  have G : Good C n level := by
    refine ⟨hl0, fun j hj => ?_⟩
    have hg : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    have ho := hor _ (List.getElem_mem hj)
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ho.2
    have hr := hrb j hj
    have hlv := (hlev j hj).2
    rw [hg, hab] at hr hlv
    have ha : a < 2*n+j := hr a (by simp)
    have hb : b < 2*n+j := hr b (by simp)
    refine ⟨a, b, ha, hb, hlv a (by simp), hlv b (by simp), ?_⟩
    ext l
    rw [Finset.mem_union, mem_S, mem_S, mem_S, V_gate C n j l a b hj ho.1 hab ha hb,
      Bool.or_eq_true]
    tauto
  have hlevh : ∀ w, w < 2*n+C.gates.length → level w ≤ h := by
    intro w hw
    by_cases hw2 : w < 2*n
    · rw [hl0 w hw2]; omega
    · have := (hlev (w - 2*n) (by omega)).1
      have e : 2*n+(w-2*n) = w := by omega
      rwa [e] at this
  obtain ⟨t, ht⟩ : ∃ t, t+1 = 2^h := ⟨2^h - 1, by
    have : 1 ≤ 2^h := Nat.one_le_two_pow
    omega⟩
  have hnt : n = 2*t+1 := by rw [pow_succ] at hn; omega
  have ht3 : 3 ≤ t := by
    have : 2^2 ≤ 2^h := Nat.pow_le_pow_right (by omega) hh
    omega

  let lit : Fin n → Fin n → ℕ := fun i j => 2*j.val + (if j = i then 1 else 0)
  have lit_inj : ∀ i, Function.Injective (lit i) := by
    intro i x y e
    apply Fin.ext
    simp only [lit] at e
    split_ifs at e <;> omega
  choose W hW hWon using hword
  have hWS : ∀ b i, S C n (W b i) = (M b i).image (lit i) := by
    intro b i
    ext l
    rw [mem_S, Finset.mem_image]
    have key : ∀ hl : l < 2*n, V C n (W b i) l
        = decide (∃ j ∈ M b i, l = 2*j.val + (if j = i then 1 else 0)) := by
      intro hl
      have := hWon b i ⟨l, hl⟩
      have e : (fun h : Fin (2*n) => decide (h = ⟨l, hl⟩))
          = (fun h : Fin (2*n) => decide (h.val = l)) := by
        funext x
        simp [Fin.ext_iff]
      rw [e] at this
      exact this
    constructor
    · rintro ⟨hl, hv⟩
      rw [key hl, decide_eq_true_iff] at hv
      obtain ⟨j, hj, e⟩ := hv
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩
      have hl : l < 2*n := by
        have := j.isLt
        simp only [lit] at e
        split_ifs at e <;> omega
      refine ⟨hl, ?_⟩
      rw [key hl, decide_eq_true_iff]
      exact ⟨j, hj, e.symm⟩
  have hWc : ∀ b i, (S C n (W b i)).card = (M b i).card := by
    intro b i
    rw [hWS, Finset.card_image_of_injective _ (lit_inj i)]
  have hMle : ∀ b i, (M b i).card ≤ t+1 := by
    intro b i
    rw [← hWc, ht]
    exact (card_le C n level G _ (hW b i)).trans
      (Nat.pow_le_pow_right (by omega) (hlevh _ (hW b i)))
  have hpos : ∀ b i, i ∈ M b i := by
    intro b i
    by_contra hc
    have hsub : Finset.univ.erase i ⊆ M b i := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      cases b with
      | false =>
        obtain ⟨j, h1, h2, h3⟩ := hf i z hzi.symm
        by_cases e : j = i
        · exact (hc (e ▸ h1)).elim
        · have : j = z := by
            by_contra e2
            exact e (h3.mpr e2)
          exact this ▸ h1
      | true =>
        obtain ⟨j, h1, h2, h3⟩ := hf z i hzi
        by_cases e : j = i
        · exact (hc (e ▸ h2)).elim
        · have : j = z := by
            by_contra e2
            exact e2 (by
              by_contra e3
              exact e (by
                by_contra _
                exact e3 (h3.mpr e)))
          exact this ▸ h2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have := hMle b i
    omega
  let N : Bool → Fin n → Finset (Fin n) := fun b i => (M b i).erase i
  have hNle : ∀ b i, (N b i).card ≤ t := by
    intro b i
    simp only [N]
    rw [Finset.card_erase_of_mem (hpos b i)]
    have := hMle b i
    omega
  have hcover : ∀ i z : Fin n, i ≠ z → i ∈ N true z ∨ z ∈ N false i := by
    intro i z hiz
    obtain ⟨j, h1, h2, h3⟩ := hf i z hiz
    by_cases e : j = i
    · left
      exact Finset.mem_erase.mpr ⟨hiz, e ▸ h2⟩
    · right
      have : j = z := by
        by_contra e2
        exact e (h3.mpr e2)
      exact Finset.mem_erase.mpr ⟨hiz.symm, this ▸ h1⟩
  let d : Bool → Fin n → ℕ := fun b c => (Finset.univ.filter (fun i => c ∈ N b i)).card
  have hsum : ∀ b, (∑ c, d b c) = ∑ i, (N b i).card := by
    intro b
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
      (fun c i => c ∈ N b i)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_univ_mem] at this
    exact this
  have hsumle : ∀ b, (∑ c, d b c) ≤ ∑ _c : Fin n, t := by
    intro b
    rw [hsum]
    exact Finset.sum_le_sum (fun i _ => hNle b i)
  have herase : ∀ i : Fin n, (Finset.univ.erase i).card = 2*t := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hd1 : ∀ i, t ≤ d true i := by
    intro i
    have hsub : Finset.univ.erase i ⊆ N false i ∪ Finset.univ.filter (fun z => i ∈ N true z) := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      rcases hcover i z hzi.symm with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_left _ h
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle false i
    simp only [d]
    omega
  have hd0 : ∀ z, t ≤ d false z := by
    intro z
    have hsub : Finset.univ.erase z ⊆ N true z ∪ Finset.univ.filter (fun i => z ∈ N false i) := by
      intro i hi
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      rcases hcover i z hiz with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle true z
    simp only [d]
    omega
  have hNeq : ∀ b i, (N b i).card = t := by
    intro b i
    have hdb : ∀ c, t ≤ d b c := by
      cases b
      · exact hd0
      · exact hd1
    have h1 : (∑ _c : Fin n, t) ≤ ∑ c, d b c := Finset.sum_le_sum (fun c _ => hdb c)
    rw [hsum] at h1
    by_contra hc
    have : (∑ i, (N b i).card) < ∑ _c : Fin n, t :=
      Finset.sum_lt_sum (fun i _ => hNle b i)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hNle b i) hc⟩
    omega
  have hMeq : ∀ b i, (S C n (W b i)).card = 2^h := by
    intro b i
    have := hNeq b i
    simp only [N] at this
    rw [Finset.card_erase_of_mem (hpos b i)] at this
    have : 1 ≤ (M b i).card := Finset.card_pos.mpr ⟨i, hpos b i⟩
    rw [hWc]
    omega
  have hF : ∀ (m : ℕ), m ≤ h → ∀ b i, ∃ F, Blocks C n (W b i) m F := by
    intro m hm b i
    exact blocks C n level G m h (W b i) hm (hW b i) (hlevh _ (hW b i)) (hMeq b i)
  have hodd : ∀ b i, 2*i.val+1 ∈ S C n (W b i) := by
    intro b i
    rw [hWS]
    exact Finset.mem_image.mpr ⟨i, hpos b i, by simp [lit]⟩
  have honly : ∀ b (i c : Fin n), 2*c.val+1 ∈ S C n (W b i) → c = i := by
    intro b i c hc
    rw [hWS] at hc
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp hc
    simp only [lit] at e
    split_ifs at e with hji
    · rw [← hji]; apply Fin.ext; omega
    · omega
  have hcnt : ∀ (g : Fin C.size) (e : ℕ), e < 2 →
      cnt g e = (Finset.univ.filter (fun i : Fin n => 2*i.val+e ∈ S C n (2*n+g.val))).card := by
    intro g e he
    simp only [cnt]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [mem_S]
    have := i.isLt
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  have hcnt1 : ∀ (g : Fin C.size) b (i : Fin n), S C n (2*n+g.val) ⊆ S C n (W b i) →
      2*i.val+1 ∈ S C n (2*n+g.val) → cnt g 1 = 1 := by
    intro g b i hsub hi
    rw [hcnt g 1 (by omega), Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext c
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩
      exact honly b i c (hsub hc)
    · intro e
      subst e
      exact ⟨Finset.mem_univ _, hi⟩

  have hP1 : n*h ≤ (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1)).card := by
    have hch : ∀ p : Fin n × Fin h, ∃ g : Fin C.size, cnt g 1 = 1 ∧
        2*p.1.val+1 ∈ S C n (2*n+g.val) ∧ (S C n (2*n+g.val)).card = 2^(p.2.val+1) := by
      rintro ⟨i, m⟩
      obtain ⟨F, F1, F2, _⟩ := hF (m.val+1) m.isLt false i
      obtain ⟨v, hv, hiv⟩ := F2 _ (hodd false i)
      obtain ⟨v1, v2, v3⟩ := F1 v hv
      have hv2 : ¬ v < 2*n := by
        intro hlt
        rw [S_input C n v hlt, Finset.card_singleton, pow_succ] at v2
        have : 1 ≤ 2^m.val := Nat.one_le_two_pow
        omega
      have e : 2*n+(v-2*n) = v := by omega
      refine ⟨⟨v - 2*n, by omega⟩, ?_, ?_, ?_⟩
      · exact hcnt1 _ false i (by simp only [e]; exact v3) (by simp only [e]; exact hiv)
      · simp only [e]; exact hiv
      · simp only [e]; exact v2
    choose f f1 f2 f3 using hch
    have hinj : Function.Injective f := by
      intro p q e
      have hm : p.2 = q.2 := by
        have a := f3 p
        have b := f3 q
        rw [e, b] at a
        have := Nat.pow_right_injective (le_refl 2) a
        apply Fin.ext
        omega
      have hi : p.1 = q.1 := by
        have a := f1 p
        rw [hcnt _ 1 (by omega), Finset.card_eq_one] at a
        obtain ⟨x, hx⟩ := a
        have hp : p.1 ∈ ({x} : Finset (Fin n)) := by
          rw [← hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f2 p⟩
        have hq : q.1 ∈ ({x} : Finset (Fin n)) := by
          rw [← hx, e]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f2 q⟩
        rw [Finset.mem_singleton] at hp hq
        rw [hp, hq]
      exact Prod.ext hi hm
    have := Finset.card_le_card_of_injOn f (s := Finset.univ)
      (t := Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f1 p⟩) hinj.injOn
    simpa using this

  have hP2 : ∀ j : Nat, 1 ≤ j → j < h →
      n / 2^j ≤ (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j)).card := by
    intro j hj1 hjh
    set P := Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j) with hP
    set E : Fin C.size → Finset (Fin n) := fun g =>
      Finset.univ.filter (fun c : Fin n => 2*c.val+0 ∈ S C n (2*n+g.val)) with hE
    set Cov := P.biUnion E with hCov
    have hCovle : Cov.card ≤ P.card * 2^j := by
      refine Finset.card_biUnion_le_card_mul _ _ _ (fun g hg => ?_)
      have := (Finset.mem_filter.mp hg).2.2
      rw [hcnt g 0 (by omega)] at this
      exact this.le
    set U := Finset.univ \ Cov with hUdef
    have hUC : n ≤ U.card + Cov.card := by
      have := Finset.card_sdiff_add_card (Finset.univ : Finset (Fin n)) Cov
      have h2 := Finset.card_le_card
        (Finset.subset_union_left (s₁ := (Finset.univ : Finset (Fin n))) (s₂ := Cov))
      rw [Finset.card_univ, Fintype.card_fin] at h2
      rw [hUdef]
      omega
    have hH : ∀ p : Bool × Fin n, ∃ H : Finset (Fin n), H.card ≤ 2^j - 1 ∧
        ∀ c ∈ U, c ∈ N p.1 p.2 → c ∈ H := by
      rintro ⟨b, i⟩
      obtain ⟨F, F1, F2, F3⟩ := hF j (by omega) b i
      obtain ⟨v, hv, hiv⟩ := F2 _ (hodd b i)
      obtain ⟨v1, v2, v3⟩ := F1 v hv
      refine ⟨Finset.univ.filter (fun c : Fin n => c ≠ i ∧ 2*c.val ∈ S C n v), ?_, ?_⟩
      · have hmap : (Finset.univ.filter (fun c : Fin n => c ≠ i ∧ 2*c.val ∈ S C n v)).card
            ≤ ((S C n v).erase (2*i.val+1)).card := by
          refine Finset.card_le_card_of_injOn (fun c : Fin n => 2*c.val) (fun c hc => ?_) ?_
          · have := (Finset.mem_filter.mp hc).2.2
            have ne : 2*c.val ≠ 2*i.val+1 := by omega
            exact Finset.mem_erase.mpr ⟨ne, this⟩
          · intro x _ y _ e
            apply Fin.ext
            simp only at e
            omega
        rw [Finset.card_erase_of_mem hiv, v2] at hmap
        exact hmap
      · intro c hcU hcN
        obtain ⟨hci, hcM⟩ := Finset.mem_erase.mp hcN
        have hcS : 2*c.val ∈ S C n (W b i) := by
          rw [hWS]
          exact Finset.mem_image.mpr ⟨c, hcM, by simp [lit, hci]⟩
        obtain ⟨u, hu, hcu⟩ := F2 _ hcS
        obtain ⟨u1, u2, u3⟩ := F1 u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, ?_⟩
        by_cases huv : u = v
        · rw [← huv]; exact hcu
        exfalso
        have hu2 : ¬ u < 2*n := by
          intro hlt
          rw [S_input C n u hlt, Finset.card_singleton] at u2
          have : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by omega) hj1
          omega
        have e : 2*n+(u-2*n) = u := by omega
        let g : Fin C.size := ⟨u - 2*n, by omega⟩
        have hge : 2*n+g.val = u := e
        have g1 : cnt g 1 = 0 := by
          rw [hcnt g 1 (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hx
          rw [hge] at hx
          have := honly b i x (u3 hx)
          subst this
          exact huv (F3 u hu v hv _ hx hiv)
        have g0 : cnt g 0 = 2^j := by
          rw [hcnt g 0 (by omega), hge, ← u2]
          refine Finset.card_bij (fun c _ => 2*c.val) (fun c hc => ?_) ?_ ?_
          · exact (Finset.mem_filter.mp hc).2
          · intro x _ y _ e
            apply Fin.ext
            omega
          · intro l hl
            have hlW := u3 hl
            rw [hWS] at hlW
            obtain ⟨y, _, ey⟩ := Finset.mem_image.mp hlW
            simp only [lit] at ey
            split_ifs at ey with hyi
            · exfalso
              subst hyi
              rw [← ey] at hl
              exact huv (F3 u hu v hv _ hl hiv)
            · have el : 2*y.val = l := by omega
              refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, el⟩
              rw [Nat.add_zero, el]
              exact hl
        have hgP : g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g1, g0⟩
        have hcCov : c ∈ Cov := by
          refine Finset.mem_biUnion.mpr ⟨g, hgP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [Nat.add_zero, hge]
          exact hcu
        exact (Finset.mem_sdiff.mp hcU).2 hcCov
    choose H hHc hHm using hH
    have hcount : U.card * (2*t) ≤ 2*n*(2^j-1) := by
      have h1 : ∀ c ∈ U, 2*t ≤ (Finset.univ.filter (fun p : Bool × Fin n => c ∈ H p)).card := by
        intro c hc
        let A := Finset.univ.filter (fun i => c ∈ N false i)
        let B := Finset.univ.filter (fun i => c ∈ N true i)
        have hsub : A.image (Prod.mk false) ∪ B.image (Prod.mk true)
            ⊆ Finset.univ.filter (fun p : Bool × Fin n => c ∈ H p) := by
          intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hHm _ c hc (Finset.mem_filter.mp hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hHm _ c hc (Finset.mem_filter.mp hi).2
        have hdis : Disjoint (A.image (Prod.mk false)) (B.image (Prod.mk true)) := by
          rw [Finset.disjoint_left]
          intro p hp hq
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨k, _, e⟩ := Finset.mem_image.mp hq
          simp at e
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdis,
          Finset.card_image_of_injective _ (Prod.mk_right_injective false),
          Finset.card_image_of_injective _ (Prod.mk_right_injective true)] at this
        have a : t ≤ A.card := hd0 c
        have b : t ≤ B.card := hd1 c
        omega
      have h2 := Finset.card_mul_le_card_mul (fun (c : Fin n) (p : Bool × Fin n) => c ∈ H p)
        (s := U) (t := Finset.univ) (m := 2*t) (n := 2^j-1)
        (fun c hc => h1 c hc)
        (fun p _ => by
          refine (Finset.card_le_card ?_).trans (hHc p)
          intro c hc
          exact (Finset.mem_filter.mp hc).2)
      simpa [Finset.card_univ, Fintype.card_prod] using h2
    exact pure_arith n t (2^j) P.card U.card (h+1-j) h j hnt ht rfl hjh hj1 rfl hcount
      (by omega)
  refine ⟨hP1, hP2, ?_⟩
  let Q : ℕ → Finset (Fin C.size) := fun j =>
    Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j)
  have hdisj : (↑(Finset.Ico 1 h) : Set ℕ).PairwiseDisjoint Q := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro g hx hy
    have a := (Finset.mem_filter.mp hx).2.2
    have b := (Finset.mem_filter.mp hy).2.2
    rw [a] at b
    exact hxy (Nat.pow_right_injective (le_refl 2) b)
  have hdis2 : Disjoint (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1))
      ((Finset.Ico 1 h).biUnion Q) := by
    rw [Finset.disjoint_left]
    intro g hg hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    have a := (Finset.mem_filter.mp hg).2
    have b := (Finset.mem_filter.mp hj).2.1
    omega
  have htot := Finset.card_le_univ
    (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1) ∪ (Finset.Ico 1 h).biUnion Q)
  rw [Finset.card_union_of_disjoint hdis2, Finset.card_biUnion hdisj, Fintype.card_fin] at htot
  have hQ : (∑ j ∈ Finset.Ico 1 h, (2^(h+1-j) - 1)) ≤ ∑ j ∈ Finset.Ico 1 h, (Q j).card := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hj
    have e : n / 2^j = 2^(h+1-j) - 1 := by
      have hm : 2^(h+1-j) * 2^j = n+1 := by
        rw [← pow_add, hn]
        congr 1
        omega
      have p : 2 ≤ 2^j := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^j := Nat.pow_le_pow_right (by omega) a
      obtain ⟨q, hq⟩ : ∃ q, 2^(h+1-j) = q+1 := ⟨2^(h+1-j) - 1, by
        have : 1 ≤ 2^(h+1-j) := Nat.one_le_two_pow
        omega⟩
      rw [hq] at hm ⊢
      rw [Nat.add_sub_cancel]
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [← e]
    exact hP2 j a b
  have hs := sum_levels (h-1) 1
  have e1 : 1+(h-1) = h := by omega
  have e2 : h-1+2 = h+1 := by omega
  rw [e1, e2, ← hn] at hs
  omega

end L1825

namespace L1825

open PEqualNP.CircuitLowerBounds

theorem sat : ∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 2 ≤ h → n+1 = 2^(h+1) →
  ∀ M C, fits M → makes M C → shallow C h →
    ∃ t, t+1 = 2^h ∧ n = 2*t+1 ∧ (∀ b i, i ∈ M b i) ∧
      (∀ b i, ((M b i).erase i).card = t) ∧
      (∀ b c, (Finset.univ.filter (fun i : Fin n => c ∈ (M b i).erase i)).card = t) := by
  intro n hn3 fits makes shallow h hh hn M C hf hm hs
  obtain ⟨hrb, hor, hword⟩ := hm
  obtain ⟨level, hl0, hlev⟩ := hs
  have hsize : C.size = C.gates.length := rfl
  have G : Good C n level := by
    refine ⟨hl0, fun j hj => ?_⟩
    have hg : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    have ho := hor _ (List.getElem_mem hj)
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ho.2
    have hr := hrb j hj
    have hlv := (hlev j hj).2
    rw [hg, hab] at hr hlv
    have ha : a < 2*n+j := hr a (by simp)
    have hb : b < 2*n+j := hr b (by simp)
    refine ⟨a, b, ha, hb, hlv a (by simp), hlv b (by simp), ?_⟩
    ext l
    rw [Finset.mem_union, mem_S, mem_S, mem_S, V_gate C n j l a b hj ho.1 hab ha hb,
      Bool.or_eq_true]
    tauto
  have hlevh : ∀ w, w < 2*n+C.gates.length → level w ≤ h := by
    intro w hw
    by_cases hw2 : w < 2*n
    · rw [hl0 w hw2]; omega
    · have := (hlev (w - 2*n) (by omega)).1
      have e : 2*n+(w-2*n) = w := by omega
      rwa [e] at this
  obtain ⟨t, ht⟩ : ∃ t, t+1 = 2^h := ⟨2^h - 1, by
    have : 1 ≤ 2^h := Nat.one_le_two_pow
    omega⟩
  have hnt : n = 2*t+1 := by rw [pow_succ] at hn; omega
  have ht3 : 3 ≤ t := by
    have : 2^2 ≤ 2^h := Nat.pow_le_pow_right (by omega) hh
    omega

  let lit : Fin n → Fin n → ℕ := fun i j => 2*j.val + (if j = i then 1 else 0)
  have lit_inj : ∀ i, Function.Injective (lit i) := by
    intro i x y e
    apply Fin.ext
    simp only [lit] at e
    split_ifs at e <;> omega
  choose W hW hWon using hword
  have hWS : ∀ b i, S C n (W b i) = (M b i).image (lit i) := by
    intro b i
    ext l
    rw [mem_S, Finset.mem_image]
    have key : ∀ hl : l < 2*n, V C n (W b i) l
        = decide (∃ j ∈ M b i, l = 2*j.val + (if j = i then 1 else 0)) := by
      intro hl
      have := hWon b i ⟨l, hl⟩
      have e : (fun h : Fin (2*n) => decide (h = ⟨l, hl⟩))
          = (fun h : Fin (2*n) => decide (h.val = l)) := by
        funext x
        simp [Fin.ext_iff]
      rw [e] at this
      exact this
    constructor
    · rintro ⟨hl, hv⟩
      rw [key hl, decide_eq_true_iff] at hv
      obtain ⟨j, hj, e⟩ := hv
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩
      have hl : l < 2*n := by
        have := j.isLt
        simp only [lit] at e
        split_ifs at e <;> omega
      refine ⟨hl, ?_⟩
      rw [key hl, decide_eq_true_iff]
      exact ⟨j, hj, e.symm⟩
  have hWc : ∀ b i, (S C n (W b i)).card = (M b i).card := by
    intro b i
    rw [hWS, Finset.card_image_of_injective _ (lit_inj i)]
  have hMle : ∀ b i, (M b i).card ≤ t+1 := by
    intro b i
    rw [← hWc, ht]
    exact (card_le C n level G _ (hW b i)).trans
      (Nat.pow_le_pow_right (by omega) (hlevh _ (hW b i)))
  have hpos : ∀ b i, i ∈ M b i := by
    intro b i
    by_contra hc
    have hsub : Finset.univ.erase i ⊆ M b i := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      cases b with
      | false =>
        obtain ⟨j, h1, h2, h3⟩ := hf i z hzi.symm
        by_cases e : j = i
        · exact (hc (e ▸ h1)).elim
        · have : j = z := by
            by_contra e2
            exact e (h3.mpr e2)
          exact this ▸ h1
      | true =>
        obtain ⟨j, h1, h2, h3⟩ := hf z i hzi
        by_cases e : j = i
        · exact (hc (e ▸ h2)).elim
        · have : j = z := by
            by_contra e2
            exact e2 (by
              by_contra e3
              exact e (by
                by_contra _
                exact e3 (h3.mpr e)))
          exact this ▸ h2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have := hMle b i
    omega
  let N : Bool → Fin n → Finset (Fin n) := fun b i => (M b i).erase i
  have hNle : ∀ b i, (N b i).card ≤ t := by
    intro b i
    simp only [N]
    rw [Finset.card_erase_of_mem (hpos b i)]
    have := hMle b i
    omega
  have hcover : ∀ i z : Fin n, i ≠ z → i ∈ N true z ∨ z ∈ N false i := by
    intro i z hiz
    obtain ⟨j, h1, h2, h3⟩ := hf i z hiz
    by_cases e : j = i
    · left
      exact Finset.mem_erase.mpr ⟨hiz, e ▸ h2⟩
    · right
      have : j = z := by
        by_contra e2
        exact e (h3.mpr e2)
      exact Finset.mem_erase.mpr ⟨hiz.symm, this ▸ h1⟩
  let d : Bool → Fin n → ℕ := fun b c => (Finset.univ.filter (fun i => c ∈ N b i)).card
  have hsum : ∀ b, (∑ c, d b c) = ∑ i, (N b i).card := by
    intro b
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
      (fun c i => c ∈ N b i)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_univ_mem] at this
    exact this
  have hsumle : ∀ b, (∑ c, d b c) ≤ ∑ _c : Fin n, t := by
    intro b
    rw [hsum]
    exact Finset.sum_le_sum (fun i _ => hNle b i)
  have herase : ∀ i : Fin n, (Finset.univ.erase i).card = 2*t := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hd1 : ∀ i, t ≤ d true i := by
    intro i
    have hsub : Finset.univ.erase i ⊆ N false i ∪ Finset.univ.filter (fun z => i ∈ N true z) := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      rcases hcover i z hzi.symm with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_left _ h
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle false i
    simp only [d]
    omega
  have hd0 : ∀ z, t ≤ d false z := by
    intro z
    have hsub : Finset.univ.erase z ⊆ N true z ∪ Finset.univ.filter (fun i => z ∈ N false i) := by
      intro i hi
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      rcases hcover i z hiz with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle true z
    simp only [d]
    omega
  have hNeq : ∀ b i, (N b i).card = t := by
    intro b i
    have hdb : ∀ c, t ≤ d b c := by
      cases b
      · exact hd0
      · exact hd1
    have h1 : (∑ _c : Fin n, t) ≤ ∑ c, d b c := Finset.sum_le_sum (fun c _ => hdb c)
    rw [hsum] at h1
    by_contra hc
    have : (∑ i, (N b i).card) < ∑ _c : Fin n, t :=
      Finset.sum_lt_sum (fun i _ => hNle b i)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hNle b i) hc⟩
    omega
  have hdeq : ∀ b c, d b c = t := by
    intro b c
    have hdb : ∀ c, t ≤ d b c := by
      cases b
      · exact hd0
      · exact hd1
    have h2 : (∑ c, d b c) = ∑ _c : Fin n, t := by
      rw [hsum]; exact Finset.sum_congr rfl (fun i _ => hNeq b i)
    by_contra hc
    have : (∑ _c : Fin n, t) < ∑ c, d b c :=
      Finset.sum_lt_sum (fun c _ => hdb c)
        ⟨c, Finset.mem_univ _, lt_of_le_of_ne (hdb c) (Ne.symm hc)⟩
    omega
  exact ⟨t, ht, hnt, hpos, hNeq, hdeq⟩

end L1825

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Up

open L1842

lemma onW_snoc_lt (C : Circuit) (g : Gate) (n w l : ℕ) (hw : w < 2*n + C.gates.length) :
    onW ⟨C.gates ++ [g], C.output⟩ n w l = onW C n w l := by
  unfold onW
  rw [circuit_wires_eq, circuit_wires_eq]
  show (wiresFrom (C.gates ++ [g]) _).getD w false = _
  rw [wiresFrom_append]
  apply wiresFrom_getD_lt
  rw [wiresFrom_length]
  simpa using hw

lemma gateAt_snoc_lt (C : Circuit) (g : Gate) (j : ℕ) (hj : j < C.gates.length) :
    gateAt ⟨C.gates ++ [g], C.output⟩ j = gateAt C j := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma gateAt_snoc_eq (C : Circuit) (g : Gate) :
    gateAt ⟨C.gates ++ [g], C.output⟩ C.gates.length = g := by
  simp [gateAt, List.getD_eq_getElem?_getD]

def OkOp {ι : Type} (n : ℕ) (I : Finset ι) (set : ι → Finset ℕ) (lv : ι → ℕ) (x : ι)
    (A : Finset ℕ) : Prop :=
  (∃ l < 2*n, A = {l}) ∨ (∃ y ∈ I, lv y < lv x ∧ A = set y)

theorem build (n h : ℕ) {ι : Type} [DecidableEq ι] (set : ι → Finset ℕ) (lv : ι → ℕ) :
    ∀ (k : ℕ) (I : Finset ι), I.card = k →
    (∀ x ∈ I, 1 ≤ lv x ∧ lv x ≤ h ∧ ∃ A B : Finset ℕ, set x = A ∪ B ∧
      OkOp n I set lv x A ∧ OkOp n I set lv x B) →
    ∃ (C : Circuit) (level : ℕ → ℕ), ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧ C.gates.length = k ∧
      (∀ w < 2*n, level w = 0) ∧
      (∀ j < C.gates.length, level (2*n+j) ≤ h ∧
        ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) ∧
      ∀ x ∈ I, ∃ w < 2*n + C.gates.length, level w = lv x ∧
        ∀ l, onW C n w l = decide (l ∈ set x) := by
  intro k
  induction k with
  | zero =>
    intro I hI _
    refine ⟨⟨[], 0⟩, fun _ => 0, ?_, ?_, rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro j hj; simp at hj
    · intro g hg; simp at hg
    · intro j hj; simp at hj
    · intro x hx; rw [Finset.card_eq_zero.mp hI] at hx; simp at hx
  | succ k ih =>
    intro I hI hyp
    have hne : I.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image I lv hne
    have hI' : (I.erase x0).card = k := by
      rw [Finset.card_erase_of_mem hx0]; omega
    have hyp' : ∀ x ∈ I.erase x0, 1 ≤ lv x ∧ lv x ≤ h ∧ ∃ A B : Finset ℕ, set x = A ∪ B ∧
        OkOp n (I.erase x0) set lv x A ∧ OkOp n (I.erase x0) set lv x B := by
      intro x hx
      have hxI := Finset.mem_of_mem_erase hx
      obtain ⟨h1, h2, A, B, hAB, hA, hB⟩ := hyp x hxI
      have conv : ∀ A, OkOp n I set lv x A → OkOp n (I.erase x0) set lv x A := by
        intro A hA
        rcases hA with hA | ⟨y, hy, hlt, hAy⟩
        · exact Or.inl hA
        · refine Or.inr ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, hlt, hAy⟩
          rintro rfl
          have := hmax x hxI
          omega
      exact ⟨h1, h2, A, B, hAB, conv A hA, conv B hB⟩
    obtain ⟨C, level, hrb, hor, hlen, hl0, hlev, hw⟩ := ih (I.erase x0) hI' hyp'
    obtain ⟨h1, h2, A, B, hAB, hA, hB⟩ := hyp x0 hx0
    have opw : ∀ A, OkOp n I set lv x0 A → ∃ a < 2*n + C.gates.length, level a < lv x0 ∧
        ∀ l, onW C n a l = decide (l ∈ A) := by
      intro A hA
      rcases hA with ⟨l0, hl0', rfl⟩ | ⟨y, hy, hlt, rfl⟩
      · refine ⟨l0, by omega, by rw [hl0 l0 hl0']; omega, fun l => ?_⟩
        rw [on_input C n l0 l hl0']
        simp [eq_comm]
      · have hyI : y ∈ I.erase x0 := by
          refine Finset.mem_erase.mpr ⟨?_, hy⟩
          rintro rfl; omega
        obtain ⟨w, hwlt, hwl, hwv⟩ := hw y hyI
        exact ⟨w, hwlt, by omega, hwv⟩
    obtain ⟨a, ha, hla, hva⟩ := opw A hA
    obtain ⟨b, hb, hlb, hvb⟩ := opw B hB
    let g : Gate := ⟨GateOp.or, [a, b]⟩
    let C' : Circuit := ⟨C.gates ++ [g], C.output⟩
    let level' : ℕ → ℕ := fun w => if w = 2*n + C.gates.length then lv x0 else level w
    have hrb' : ReadsBack (2*n) C' := by
      intro j hj i hi
      have hj' : j < C.gates.length + 1 := by simpa [C'] using hj
      by_cases hjj : j < C.gates.length
      · rw [gateAt_snoc_lt C g j hjj] at hi
        exact hrb j hjj i hi
      · have : j = C.gates.length := by omega
        subst this
        rw [gateAt_snoc_eq] at hi
        simp [g] at hi
        rcases hi with rfl | rfl <;> omega
    refine ⟨C', level', hrb', ?_, ?_, ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.mp hg' with h' | h'
      · exact hor g' h'
      · simp at h'; subst h'; exact ⟨rfl, rfl⟩
    · simp [C', hlen]
    · intro w hw'
      simp only [level']
      rw [if_neg (by omega)]
      exact hl0 w hw'
    · intro j hj
      have hj' : j < C.gates.length + 1 := by simpa [C'] using hj
      by_cases hjj : j < C.gates.length
      · rw [gateAt_snoc_lt C g j hjj]
        obtain ⟨hh1, hh2⟩ := hlev j hjj
        simp only [level']
        rw [if_neg (by omega)]
        refine ⟨hh1, fun w hw' => ?_⟩
        have := hrb j hjj w hw'
        rw [if_neg (by omega)]
        exact hh2 w hw'
      · have : j = C.gates.length := by omega
        subst this
        rw [gateAt_snoc_eq]
        simp only [level', if_true]
        refine ⟨h2, fun w hw' => ?_⟩
        simp [g] at hw'
        rcases hw' with rfl | rfl
        · rw [if_neg (by omega)]; exact hla
        · rw [if_neg (by omega)]; exact hlb
    · intro x hx
      have hC'len : C'.gates.length = C.gates.length + 1 := by simp [C']
      by_cases hxx : x = x0
      · subst hxx
        refine ⟨2*n + C.gates.length, by omega, by simp [level'], fun l => ?_⟩
        have hg' : C.gates.length < C'.gates.length := by omega
        have e := on_gate C' n C.gates.length l a b hrb' hg'
          (by rw [gateAt_snoc_eq]) (by rw [gateAt_snoc_eq])
        rw [e, onW_snoc_lt C g n a l ha, onW_snoc_lt C g n b l hb, hva, hvb, hAB]
        simp
      · obtain ⟨w, hwlt, hwl, hwv⟩ := hw x (Finset.mem_erase.mpr ⟨hxx, hx⟩)
        refine ⟨w, by omega, ?_, fun l => ?_⟩
        · simp only [level']; rw [if_neg (by omega)]; exact hwl
        · rw [onW_snoc_lt C g n w l hwlt]; exact hwv l

end Up

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Up

def sib (w : ℕ) : ℕ := w + 1 - 2 * (w % 2)

def lab (H c p : ℕ) : ℕ :=
  if c = 0 then p
  else if c = 1 then p - 1
  else if c = 2 then (if p = H - 1 then H - 1 else H + p)
  else if c = 3 then H + p - 1
  else if c = 4 then (if p ≤ 1 then 0 else if p % 2 = 0 then p - 1 else H + p - 2)
  else (if p ≤ 1 then 0 else if p % 2 = 0 then p else H + p - 1)

def dset (H c k a : ℕ) : Finset ℕ :=
  ((Finset.range H).filter (fun p => p / 2^k = a)).image (fun p => 2 * lab H c p)

lemma mem_dset (H c k a l : ℕ) :
    l ∈ dset H c k a ↔ ∃ p < H, p / 2^k = a ∧ l = 2 * lab H c p := by
  simp only [dset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hp, hpa⟩, rfl⟩; exact ⟨p, hp, hpa, rfl⟩
  · rintro ⟨p, hp, hpa, rfl⟩; exact ⟨p, ⟨hp, hpa⟩, rfl⟩

lemma div_succ (x k : ℕ) : x / 2^(k+1) = (x / 2^k) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

lemma dset_split (H c k a : ℕ) :
    dset H c (k+1) a = dset H c k (2*a) ∪ dset H c k (2*a+1) := by
  ext l
  simp only [Finset.mem_union, mem_dset, div_succ]
  constructor
  · rintro ⟨p, hp, hpa, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one (p / 2^k) with h | h
    · exact Or.inl ⟨p, hp, by omega, rfl⟩
    · exact Or.inr ⟨p, hp, by omega, rfl⟩
  · rintro (⟨p, hp, hpa, rfl⟩ | ⟨p, hp, hpa, rfl⟩) <;> exact ⟨p, hp, by omega, rfl⟩

lemma dset_zero (H c a : ℕ) (ha : a < H) : dset H c 0 a = {2 * lab H c a} := by
  ext l
  simp only [mem_dset, pow_zero, Nat.div_one, Finset.mem_singleton]
  constructor
  · rintro ⟨p, _, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨a, ha, rfl, rfl⟩

lemma lab_lt (H c p : ℕ) (hH : 4 ≤ H) (hp : p < H) : lab H c p < 2*H - 1 := by
  unfold lab; split_ifs <;> omega

lemma sib_iff (K q p : ℕ) :
    (∃ k < K, p / 2^k = sib (q / 2^k)) ↔ (p ≠ q ∧ p / 2^K = q / 2^K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : (∃ k < K+1, p / 2^k = sib (q / 2^k)) ↔
        (∃ k < K, p / 2^k = sib (q / 2^k)) ∨ p / 2^K = sib (q / 2^K) := by
      constructor
      · rintro ⟨k, hk, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
        · exact Or.inl ⟨k, h', h⟩
        · exact Or.inr h
      · rintro (⟨k, hk, h⟩ | h)
        · exact ⟨k, by omega, h⟩
        · exact ⟨K, by omega, h⟩
    rw [e, ih, div_succ, div_succ]
    unfold sib
    have hpq : p = q → p / 2^K = q / 2^K := fun h => by rw [h]
    clear e ih
    generalize p / 2^K = u at *
    generalize q / 2^K = w at *
    omega

lemma single_union (H h c q l : ℕ) (hH : H = 2^h) (hq : q < H) :
    l ∈ (Finset.range h).biUnion (fun k => dset H c k (sib (q / 2^k))) ↔
      ∃ p < H, p ≠ q ∧ l = 2 * lab H c p := by
  subst hH
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_dset]
  constructor
  · rintro ⟨k, hk, p, hp, hpk, rfl⟩
    exact ⟨p, hp, ((sib_iff h q p).mp ⟨k, hk, hpk⟩).1, rfl⟩
  · rintro ⟨p, hp, hpq, rfl⟩
    have : p / 2^h = q / 2^h := by rw [Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq]
    obtain ⟨k, hk, hpk⟩ := (sib_iff h q p).mpr ⟨hpq, this⟩
    exact ⟨k, hk, p, hp, hpk, rfl⟩

lemma succ_div_even (q K : ℕ) (hqe : q % 2 = 0) (hK : 1 ≤ K) : (q+1) / 2^K = q / 2^K := by
  rw [Nat.succ_div]
  have : ¬ (2^K ∣ q + 1) := by
    intro hd
    have h2 : 2 ∣ 2^K := dvd_pow_self 2 (by omega)
    have := Nat.dvd_trans h2 hd
    omega
  simp [this]

lemma mat_iff (q y : ℕ) (hqe : q % 2 = 0) (K : ℕ) (hK : 1 ≤ K) :
    (∃ k, 1 ≤ k ∧ k < K ∧ (((q / 2^k) % 2 = 1 ∧ y / 2^k = q / 2^k - 1) ∨
        ((q / 2^k) % 2 = 0 ∧ (y+1) / 2^k = q / 2^k + 1))) ↔
      (y ≠ q ∧ y / 2^K = q / 2^K ∧ (y+1) / 2^K = q / 2^K) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [pow_one]
    constructor
    · rintro ⟨k, h1, h2, _⟩; omega
    · rintro ⟨h1, h2, h3⟩; omega
  | succ K hK ih =>
    have e : (∃ k, 1 ≤ k ∧ k < K+1 ∧ (((q / 2^k) % 2 = 1 ∧ y / 2^k = q / 2^k - 1) ∨
        ((q / 2^k) % 2 = 0 ∧ (y+1) / 2^k = q / 2^k + 1))) ↔
        (∃ k, 1 ≤ k ∧ k < K ∧ (((q / 2^k) % 2 = 1 ∧ y / 2^k = q / 2^k - 1) ∨
        ((q / 2^k) % 2 = 0 ∧ (y+1) / 2^k = q / 2^k + 1))) ∨
        (((q / 2^K) % 2 = 1 ∧ y / 2^K = q / 2^K - 1) ∨
        ((q / 2^K) % 2 = 0 ∧ (y+1) / 2^K = q / 2^K + 1)) := by
      constructor
      · rintro ⟨k, hk1, hk, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
        · exact Or.inl ⟨k, hk1, h', h⟩
        · exact Or.inr h
      · rintro (⟨k, hk1, hk, h⟩ | h)
        · exact ⟨k, hk1, by omega, h⟩
        · exact ⟨K, hK, by omega, h⟩
    rw [e, ih]
    simp only [div_succ]
    have hqq : (q+1) / 2^K = q / 2^K := succ_div_even q K hqe hK
    have h1 : y / 2^K ≤ (y+1) / 2^K := Nat.div_le_div_right (by omega)
    have h2 : (y+1) / 2^K ≤ y / 2^K + 1 := by
      rw [Nat.succ_div]; split_ifs <;> omega
    have hyq : y = q → y / 2^K = q / 2^K ∧ (y+1) / 2^K = q / 2^K := fun h => by
      rw [h]; exact ⟨rfl, hqq⟩
    clear e ih hqq
    generalize y / 2^K = u at *
    generalize (y+1) / 2^K = u' at *
    generalize q / 2^K = w at *
    omega

def specS (c q k : ℕ) : ℕ × ℕ := (c, sib (q / 2^k))

def specM (c q c0 k : ℕ) : ℕ × ℕ :=
  if k = 0 then (c0, q)
  else if (q / 2^k) % 2 = 1 then (c, q / 2^k - 1) else (c+1, q / 2^k + 1)

lemma matched_union (H h c q c0 off l : ℕ) (hH : H = 2^h) (hh : 1 ≤ h) (hq : q < H - 1)
    (hqe : q % 2 = 0)
    (hlab : ∀ p < H - 1, lab H c p = off + p)
    (hlab' : ∀ p, 1 ≤ p → p < H → lab H (c+1) p = off + p - 1) :
    l ∈ (Finset.range h).biUnion (fun k => dset H (specM c q c0 k).1 k (specM c q c0 k).2) ↔
      (l = 2 * lab H c0 q ∨ ∃ y < H - 1, y ≠ q ∧ l = 2 * (off + y)) := by
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_dset]
  have hq0 : q / 2^h = 0 := Nat.div_eq_of_lt (by omega)
  have hpos : 0 < 2^h := by positivity
  constructor
  · rintro ⟨k, hk, p, hp, hpk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hs : specM c q c0 0 = (c0, q) := by simp [specM]
      rw [hs] at hpk ⊢
      simp only [pow_zero, Nat.div_one] at hpk
      left; rw [hpk]
    · by_cases hodd : (q / 2^k) % 2 = 1
      · have hs : specM c q c0 k = (c, q / 2^k - 1) := by simp [specM, hk0, hodd]
        rw [hs] at hpk ⊢
        simp only at hpk ⊢
        have key := (mat_iff q p hqe h hh).mp ⟨k, by omega, hk, Or.inl ⟨hodd, hpk⟩⟩
        have hp1 : p + 1 < 2^h := by
          by_contra hge
          have : 0 < (p+1) / 2^h := Nat.div_pos (by omega) hpos
          omega
        right
        exact ⟨p, by omega, key.1, by rw [hlab p (by omega)]⟩
      · have hs : specM c q c0 k = (c+1, q / 2^k + 1) := by simp [specM, hk0, hodd]
        rw [hs] at hpk ⊢
        simp only at hpk ⊢
        have hp1 : 1 ≤ p := by
          by_contra h0
          have : p = 0 := by omega
          subst this
          simp at hpk
        have hpe : p - 1 + 1 = p := by omega
        have key := (mat_iff q (p-1) hqe h hh).mp
          ⟨k, by omega, hk, Or.inr ⟨by omega, by rw [hpe]; exact hpk⟩⟩
        right
        exact ⟨p - 1, by omega, key.1, by rw [hlab' p hp1 hp]; omega⟩
  · rintro (rfl | ⟨y, hy, hyq, rfl⟩)
    · exact ⟨0, by omega, q, by omega, by simp [specM], by simp [specM]⟩
    · have hy0 : y / 2^h = 0 := Nat.div_eq_of_lt (by omega)
      have hy1 : (y+1) / 2^h = 0 := Nat.div_eq_of_lt (by omega)
      obtain ⟨k, hk1, hk, hc | hc⟩ := (mat_iff q y hqe h hh).mpr ⟨hyq, by omega, by omega⟩
      · have hs : specM c q c0 k = (c, q / 2^k - 1) := by
          simp [specM, show k ≠ 0 by omega, hc.1]
        refine ⟨k, hk, y, by omega, ?_, ?_⟩
        · rw [hs]; exact hc.2
        · rw [hs]; simp only; rw [hlab y hy]
      · have hs : specM c q c0 k = (c+1, q / 2^k + 1) := by
          simp [specM, show k ≠ 0 by omega, hc.1]
        refine ⟨k, hk, y+1, by omega, ?_, ?_⟩
        · rw [hs]; exact hc.2
        · rw [hs]; simp only; rw [hlab' (y+1) (by omega) (by omega)]; omega

end Up

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Up

def adj (H i j : ℕ) : Bool :=
  decide (i ≠ j ∧
   ((i < H - 1 ∧ i % 2 = 1 ∧ j < H) ∨
    (i < H - 1 ∧ i % 2 = 0 ∧ (j < H - 1 ∨ j = i + H)) ∨
    (i = H - 1 ∧ (j = 0 ∨ (j < H - 1 ∧ j % 2 = 1) ∨ (H ≤ j ∧ (j - H) % 2 = 1))) ∨
    (H ≤ i ∧ ((i - H) % 2 = 1 ∨ i = H) ∧ H - 1 ≤ j) ∨
    (H < i ∧ (i - H) % 2 = 0 ∧ (H ≤ j ∨ j + H = i))))

def nb (H : ℕ) : Bool → ℕ → ℕ → Bool
  | false, i, j => adj H i j
  | true, i, j => !(adj H j i)

def spec (H : ℕ) (b : Bool) (i k : ℕ) : ℕ × ℕ :=
  if b = false then
    if i < H - 1 then (if i % 2 = 1 then specS 0 i k else specM 0 i 2 k)
    else if i = H - 1 then specS 4 0 k
    else (if (i - H) % 2 = 1 ∨ i = H then specS 2 (i - H) k else specM 2 (i - H) 0 k)
  else
    if i < H - 1 then (if i % 2 = 1 ∨ i = 0 then specS 2 (H-1) k else specS 2 i k)
    else if i = H - 1 then specS 5 0 k
    else (if (i - H) % 2 = 1 then specS 0 (H-1) k else specS 0 (i - H) k)

def blk (H : ℕ) (b : Bool) (i k : ℕ) : Finset ℕ :=
  dset H (spec H b i k).1 k (spec H b i k).2

lemma single_case (H n c q i : ℕ) (b : Bool) (l : ℕ)
    (h1 : ∀ p < H, p ≠ q → lab H c p < n ∧ lab H c p ≠ i ∧ nb H b i (lab H c p) = true)
    (h2 : ∀ j < n, j ≠ i → nb H b i j = true → ∃ p < H, p ≠ q ∧ lab H c p = j) :
    (∃ p < H, p ≠ q ∧ l = 2 * lab H c p) ↔ ∃ j < n, j ≠ i ∧ nb H b i j = true ∧ l = 2*j := by
  constructor
  · rintro ⟨p, hp, hpq, rfl⟩
    obtain ⟨a, b', c'⟩ := h1 p hp hpq
    exact ⟨_, a, b', c', rfl⟩
  · rintro ⟨j, hj, hji, hnb, rfl⟩
    obtain ⟨p, a, b', c'⟩ := h2 j hj hji hnb
    exact ⟨p, a, b', by rw [c']⟩

lemma lab0 (H p : ℕ) : lab H 0 p = p := by simp [lab]

lemma lab2_spec (H p : ℕ) :
    (p = H - 1 ∧ lab H 2 p = H - 1) ∨ (p ≠ H - 1 ∧ lab H 2 p = H + p) := by
  by_cases h : p = H - 1
  · left; exact ⟨h, by simp [lab, h]⟩
  · right; exact ⟨h, by simp [lab, h]⟩

lemma lab4_spec (H p : ℕ) :
    (p ≤ 1 ∧ lab H 4 p = 0) ∨ (1 < p ∧ p % 2 = 0 ∧ lab H 4 p = p - 1) ∨
      (1 < p ∧ p % 2 = 1 ∧ lab H 4 p = H + p - 2) := by
  by_cases h1 : p ≤ 1
  · left; exact ⟨h1, by simp [lab, h1]⟩
  · by_cases h2 : p % 2 = 0
    · right; left; exact ⟨by omega, h2, by simp [lab, h1, h2]⟩
    · right; right; exact ⟨by omega, by omega, by simp [lab, h1, h2]⟩

lemma lab5_spec (H p : ℕ) :
    (p ≤ 1 ∧ lab H 5 p = 0) ∨ (1 < p ∧ p % 2 = 0 ∧ lab H 5 p = p) ∨
      (1 < p ∧ p % 2 = 1 ∧ lab H 5 p = H + p - 1) := by
  by_cases h1 : p ≤ 1
  · left; exact ⟨h1, by simp [lab, h1]⟩
  · by_cases h2 : p % 2 = 0
    · right; left; exact ⟨by omega, h2, by simp [lab, h1, h2]⟩
    · right; right; exact ⟨by omega, by omega, by simp [lab, h1, h2]⟩

set_option maxHeartbeats 1000000 in
lemma case_ra (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : i < H - 1) (c2 : i % 2 = 1) :
    (∃ p < H, p ≠ i ∧ l = 2 * lab H 0 p) ↔
      ∃ j < n, j ≠ i ∧ nb H false i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab0 H p
    generalize lab H 0 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    exact ⟨j, by omega, by omega, by have hv := lab0 H (j); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_rv (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c2 : i = H - 1) :
    (∃ p < H, p ≠ 0 ∧ l = 2 * lab H 4 p) ↔
      ∃ j < n, j ≠ i ∧ nb H false i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab4_spec H p
    generalize lab H 4 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    by_cases hc4 : j = 0
    · exact ⟨1, by omega, by omega, by have hv := lab4_spec H (1); omega⟩
    · by_cases hc6 : j < H
      · exact ⟨j + 1, by omega, by omega, by have hv := lab4_spec H (j + 1); omega⟩
      · exact ⟨j - H + 2, by omega, by omega, by have hv := lab4_spec H (j - H + 2); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_rb (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : ¬ i < H - 1) (c2 : ¬ i = H - 1) (c3 : (i - H) % 2 = 1 ∨ i = H) :
    (∃ p < H, p ≠ (i - H) ∧ l = 2 * lab H 2 p) ↔
      ∃ j < n, j ≠ i ∧ nb H false i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab2_spec H p
    generalize lab H 2 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    by_cases hc4 : j = H - 1
    · exact ⟨H - 1, by omega, by omega, by have hv := lab2_spec H (H - 1); omega⟩
    · exact ⟨j - H, by omega, by omega, by have hv := lab2_spec H (j - H); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_ca (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : i < H - 1) (c2 : i % 2 = 1 ∨ i = 0) :
    (∃ p < H, p ≠ (H - 1) ∧ l = 2 * lab H 2 p) ↔
      ∃ j < n, j ≠ i ∧ nb H true i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab2_spec H p
    generalize lab H 2 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    exact ⟨j - H, by omega, by omega, by have hv := lab2_spec H (j - H); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_cm (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : i < H - 1) (c2 : ¬ (i % 2 = 1 ∨ i = 0)) :
    (∃ p < H, p ≠ i ∧ l = 2 * lab H 2 p) ↔
      ∃ j < n, j ≠ i ∧ nb H true i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab2_spec H p
    generalize lab H 2 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    by_cases hc4 : j = H - 1
    · exact ⟨H - 1, by omega, by omega, by have hv := lab2_spec H (H - 1); omega⟩
    · exact ⟨j - H, by omega, by omega, by have hv := lab2_spec H (j - H); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_cv (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c2 : i = H - 1) :
    (∃ p < H, p ≠ 0 ∧ l = 2 * lab H 5 p) ↔
      ∃ j < n, j ≠ i ∧ nb H true i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab5_spec H p
    generalize lab H 5 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    by_cases hc4 : j = 0
    · exact ⟨1, by omega, by omega, by have hv := lab5_spec H (1); omega⟩
    · by_cases hc6 : j < H
      · exact ⟨j, by omega, by omega, by have hv := lab5_spec H (j); omega⟩
      · exact ⟨j - H + 1, by omega, by omega, by have hv := lab5_spec H (j - H + 1); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_cb (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : ¬ i < H - 1) (c2 : ¬ i = H - 1) (c3 : (i - H) % 2 = 1) :
    (∃ p < H, p ≠ (H - 1) ∧ l = 2 * lab H 0 p) ↔
      ∃ j < n, j ≠ i ∧ nb H true i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab0 H p
    generalize lab H 0 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    exact ⟨j, by omega, by omega, by have hv := lab0 H (j); omega⟩

set_option maxHeartbeats 1000000 in
lemma case_cn (H n i l : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2 * H) (hi : i < n)
    (c1 : ¬ i < H - 1) (c2 : ¬ i = H - 1) (c3 : ¬ (i - H) % 2 = 1) :
    (∃ p < H, p ≠ (i - H) ∧ l = 2 * lab H 0 p) ↔
      ∃ j < n, j ≠ i ∧ nb H true i j = true ∧ l = 2*j := by
  apply single_case
  · intro p hp hpq
    have hv := lab0 H p
    generalize lab H 0 p = v at hv ⊢
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro j hj hji hnb
    simp only [nb, adj, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hnb
    exact ⟨j, by omega, by omega, by have hv := lab0 H (j); omega⟩

end Up

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Up

lemma case_rm (H h n i l : ℕ) (hH : H = 2^h) (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hn : n + 1 = 2 * H)
    (c1 : i < H - 1) (c2 : ¬ i % 2 = 1) :
    l ∈ (Finset.range h).biUnion (fun k => dset H (specM 0 i 2 k).1 k (specM 0 i 2 k).2) ↔
      ∃ j < n, j ≠ i ∧ nb H false i j = true ∧ l = 2 * j := by
  rw [matched_union H h 0 i 2 0 l hH (by omega) c1 (by omega)
    (by intro p hp; simp [lab]) (by intro p hp1 hp; simp [lab])]
  have hl2 : lab H 2 i = H + i := by simp [lab]; omega
  rw [hl2]
  constructor
  · rintro (rfl | ⟨y, hy, hyq, rfl⟩)
    · refine ⟨H + i, by omega, by omega, ?_, rfl⟩
      simp only [nb, adj, decide_eq_true_eq]; omega
    · refine ⟨y, by omega, hyq, ?_, by omega⟩
      simp only [nb, adj, decide_eq_true_eq]; omega
  · rintro ⟨j, hj, hji, hnb, rfl⟩
    simp only [nb, adj, decide_eq_true_eq] at hnb
    by_cases hjp : j = H + i
    · left; rw [hjp]
    · right; exact ⟨j, by omega, hji, by omega⟩

lemma case_rn (H h n i l : ℕ) (hH : H = 2^h) (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hn : n + 1 = 2 * H)
    (hi : i < n) (c1 : ¬ i < H - 1) (c2 : ¬ i = H - 1) (c3 : ¬ ((i - H) % 2 = 1 ∨ i = H)) :
    l ∈ (Finset.range h).biUnion (fun k => dset H (specM 2 (i - H) 0 k).1 k (specM 2 (i - H) 0 k).2) ↔
      ∃ j < n, j ≠ i ∧ nb H false i j = true ∧ l = 2 * j := by
  rw [matched_union H h 2 (i - H) 0 H l hH (by omega) (by omega) (by omega)
    (by intro p hp; simp [lab]; omega) (by intro p hp1 hp; simp [lab])]
  have hl2 : lab H 0 (i - H) = i - H := by simp [lab]
  rw [hl2]
  constructor
  · rintro (rfl | ⟨y, hy, hyq, rfl⟩)
    · refine ⟨i - H, by omega, by omega, ?_, rfl⟩
      simp only [nb, adj, decide_eq_true_eq]; omega
    · refine ⟨H + y, by omega, by omega, ?_, by omega⟩
      simp only [nb, adj, decide_eq_true_eq]; omega
  · rintro ⟨j, hj, hji, hnb, rfl⟩
    simp only [nb, adj, decide_eq_true_eq] at hnb
    by_cases hjp : j = i - H
    · left; rw [hjp]
    · right; exact ⟨j - H, by omega, by omega, by omega⟩

lemma blk_union (H h n : ℕ) (hH : H = 2^h) (hh : 2 ≤ h) (hn : n + 1 = 2 * H) (b : Bool)
    (i : ℕ) (hi : i < n) (l : ℕ) :
    l ∈ (Finset.range h).biUnion (blk H b i) ↔
      ∃ j < n, j ≠ i ∧ nb H b i j = true ∧ l = 2 * j := by
  have hH4 : 4 ≤ H := by
    rw [hH]
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hHe : H % 2 = 0 := by
    rw [hH, show h = (h-1)+1 by omega, pow_succ]; omega
  show l ∈ (Finset.range h).biUnion (fun k => dset H (spec H b i k).1 k (spec H b i k).2) ↔ _
  cases b
  · by_cases c1 : i < H - 1
    · by_cases c2 : i % 2 = 1
      · have hs : ∀ k, spec H false i k = specS 0 i k := fun k => by simp [spec, c1, c2]
        simp only [hs, specS]
        rw [single_union H h 0 i l hH (by omega)]
        exact case_ra H n i l hH4 hHe hn hi c1 c2
      · have hs : ∀ k, spec H false i k = specM 0 i 2 k := fun k => by simp [spec, c1, c2]
        simp only [hs]
        exact case_rm H h n i l hH hh hH4 hn c1 c2
    · by_cases c2 : i = H - 1
      · have hs : ∀ k, spec H false i k = specS 4 0 k := fun k => by simp [spec, c1, c2]
        simp only [hs, specS]
        rw [single_union H h 4 0 l hH (by omega)]
        exact case_rv H n i l hH4 hHe hn hi c2
      · by_cases c3 : (i - H) % 2 = 1 ∨ i = H
        · have hs : ∀ k, spec H false i k = specS 2 (i - H) k := fun k => by
            simp [spec, c1, c2, c3]
          simp only [hs, specS]
          rw [single_union H h 2 (i - H) l hH (by omega)]
          exact case_rb H n i l hH4 hHe hn hi c1 c2 c3
        · have hs : ∀ k, spec H false i k = specM 2 (i - H) 0 k := fun k => by
            simp [spec, c1, c2, c3]
          simp only [hs]
          exact case_rn H h n i l hH hh hH4 hn hi c1 c2 c3
  · by_cases c1 : i < H - 1
    · by_cases c2 : i % 2 = 1 ∨ i = 0
      · have hs : ∀ k, spec H true i k = specS 2 (H-1) k := fun k => by simp [spec, c1, c2]
        simp only [hs, specS]
        rw [single_union H h 2 (H-1) l hH (by omega)]
        exact case_ca H n i l hH4 hHe hn hi c1 c2
      · have hs : ∀ k, spec H true i k = specS 2 i k := fun k => by simp [spec, c1, c2]
        simp only [hs, specS]
        rw [single_union H h 2 i l hH (by omega)]
        exact case_cm H n i l hH4 hHe hn hi c1 c2
    · by_cases c2 : i = H - 1
      · have hs : ∀ k, spec H true i k = specS 5 0 k := fun k => by simp [spec, c1, c2]
        simp only [hs, specS]
        rw [single_union H h 5 0 l hH (by omega)]
        exact case_cv H n i l hH4 hHe hn hi c2
      · by_cases c3 : (i - H) % 2 = 1
        · have hs : ∀ k, spec H true i k = specS 0 (H-1) k := fun k => by
            simp [spec, c1, c2, c3]
          simp only [hs, specS]
          rw [single_union H h 0 (H-1) l hH (by omega)]
          exact case_cb H n i l hH4 hHe hn hi c1 c2 c3
        · have hs : ∀ k, spec H true i k = specS 0 (i - H) k := fun k => by
            simp [spec, c1, c2, c3]
          simp only [hs, specS]
          rw [single_union H h 0 (i - H) l hH (by omega)]
          exact case_cn H n i l hH4 hHe hn hi c1 c2 c3

lemma div_lt_pow (q h k : ℕ) (hq : q < 2^h) (hk : k ≤ h) : q / 2^k < 2^(h-k) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show k + (h - k) = h by omega]
  exact hq

lemma pow_sub_even (h k : ℕ) (hk : k < h) : 2^(h-k) % 2 = 0 := by
  rw [show h - k = (h-k-1)+1 by omega, pow_succ]; omega

lemma specS_ok (H h c q k : ℕ) (hH : H = 2^h) (hc : c < 6) (hq : q < H) (hk : k < h) :
    (specS c q k).1 < 6 ∧ (specS c q k).2 < 2^(h-k) := by
  subst hH
  have h1 := div_lt_pow q h k hq (by omega)
  have h2 := pow_sub_even h k hk
  refine ⟨hc, ?_⟩
  show sib (q / 2^k) < 2^(h-k)
  unfold sib
  generalize q / 2^k = w at *
  generalize 2^(h-k) = P at *
  omega

lemma specM_ok (H h c q c0 k : ℕ) (hH : H = 2^h) (hc : c + 1 < 6) (hc0 : c0 < 6) (hq : q < H)
    (hk : k < h) :
    (specM c q c0 k).1 < 6 ∧ (specM c q c0 k).2 < 2^(h-k) := by
  subst hH
  have h1 := div_lt_pow q h k hq (by omega)
  have h2 := pow_sub_even h k hk
  unfold specM
  by_cases h0 : k = 0
  · subst h0; simp only [if_true]; exact ⟨hc0, by simpa using hq⟩
  · rw [if_neg h0]
    generalize q / 2^k = w at *
    generalize 2^(h-k) = P at *
    split_ifs with h3
    · exact ⟨by omega, by show w - 1 < P; omega⟩
    · exact ⟨hc, by show w + 1 < P; omega⟩

lemma spec_ok (H h n : ℕ) (hH : H = 2^h) (hn : n + 1 = 2 * H) (b : Bool) (i k : ℕ)
    (hi : i < n) (hk : k < h) :
    (spec H b i k).1 < 6 ∧ (spec H b i k).2 < 2^(h-k) := by
  have hpos : 0 < H := by rw [hH]; positivity
  unfold spec
  split_ifs <;> first
    | exact specS_ok H h _ _ k hH (by omega) (by omega) hk
    | exact specM_ok H h _ _ _ k hH (by omega) (by omega) (by omega) hk

end Up

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Up

def gset (H : ℕ) : (ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ) → Finset ℕ
  | Sum.inl (c, k, a) => dset H c k a
  | Sum.inr (b, i, k) => insert (2*i+1) ((Finset.range k).biUnion (blk H b i))

def glv : (ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ) → ℕ
  | Sum.inl (_, k, _) => k
  | Sum.inr (_, _, k) => k

def Jset (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range h).biUnion (fun d => (Finset.range (2^d)).image (fun a => (h - d, a)))

def Iset (n h : ℕ) : Finset ((ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ)) :=
  ((Finset.range 6) ×ˢ Jset h).disjSum
    ((Finset.univ : Finset Bool) ×ˢ (Finset.range n ×ˢ Finset.Icc 1 h))

lemma mem_J (h k a : ℕ) : (k, a) ∈ Jset h ↔ 1 ≤ k ∧ k ≤ h ∧ a < 2^(h-k) := by
  simp only [Jset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, a', ha', rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [show h - (h - d) = d by omega]; exact ha'
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h - k, by omega, a, h3, by omega, rfl⟩

lemma geom (h : ℕ) : ∑ d ∈ Finset.range h, 2^d + 1 = 2^h := by
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_J (h : ℕ) : (Jset h).card ≤ 2^h := by
  have h1 : (Jset h).card ≤ ∑ d ∈ Finset.range h, 2^d := by
    unfold Jset
    refine le_trans Finset.card_biUnion_le ?_
    apply Finset.sum_le_sum
    intro d _
    exact le_trans Finset.card_image_le (by simp)
  have := geom h
  omega

lemma mem_I_inl (n h c k a : ℕ) :
    (Sum.inl (c, k, a) : (ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ)) ∈ Iset n h ↔
      c < 6 ∧ 1 ≤ k ∧ k ≤ h ∧ a < 2^(h-k) := by
  simp [Iset, mem_J]

lemma mem_I_inr (n h : ℕ) (b : Bool) (i k : ℕ) :
    (Sum.inr (b, i, k) : (ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ)) ∈ Iset n h ↔
      i < n ∧ 1 ≤ k ∧ k ≤ h := by
  simp [Iset]

lemma card_I (n h : ℕ) : (Iset n h).card ≤ 6 * 2^h + 2 * (n * h) := by
  unfold Iset
  rw [Finset.card_disjSum, Finset.card_product, Finset.card_product, Finset.card_product]
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
  have := card_J h
  have e : h + 1 - 1 = h := by omega
  rw [e]
  omega

lemma okD (H h n : ℕ) (hH : H = 2^h) (hH4 : 4 ≤ H) (hn : n + 1 = 2 * H) (c k a : ℕ)
    (x : (ℕ × ℕ × ℕ) ⊕ (Bool × ℕ × ℕ)) (hc : c < 6) (hk : k < glv x) (hkh : k ≤ h)
    (ha : a < 2^(h-k)) : OkOp n (Iset n h) (gset H) glv x (dset H c k a) := by
  by_cases hk0 : k = 0
  · subst hk0
    have ha' : a < H := by rw [hH]; simpa using ha
    left
    refine ⟨2 * lab H c a, ?_, dset_zero H c a ha'⟩
    have := lab_lt H c a hH4 ha'
    omega
  · right
    exact ⟨Sum.inl (c, k, a), (mem_I_inl n h c k a).mpr ⟨hc, by omega, hkh, ha⟩, hk, rfl⟩

lemma family_ok (H h n : ℕ) (hH : H = 2^h) (hH4 : 4 ≤ H) (hn : n + 1 = 2 * H) :
    ∀ x ∈ Iset n h, 1 ≤ glv x ∧ glv x ≤ h ∧ ∃ A B : Finset ℕ, gset H x = A ∪ B ∧
      OkOp n (Iset n h) (gset H) glv x A ∧ OkOp n (Iset n h) (gset H) glv x B := by
  rintro (⟨c, k, a⟩ | ⟨b, i, k⟩) hx
  · rw [mem_I_inl] at hx
    obtain ⟨hc, hk1, hkh, ha⟩ := hx
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp : 2^(h - k') = 2 * 2^(h - (k'+1)) := by
      rw [show h - k' = (h - (k'+1)) + 1 by omega, pow_succ]; ring
    refine ⟨hk1, hkh, dset H c k' (2*a), dset H c k' (2*a+1), dset_split H c k' a, ?_, ?_⟩
    · exact okD H h n hH hH4 hn c k' (2*a) _ hc (by show k' < k'+1; omega) (by omega) (by omega)
    · exact okD H h n hH hH4 hn c k' (2*a+1) _ hc (by show k' < k'+1; omega) (by omega) (by omega)
  · rw [mem_I_inr] at hx
    obtain ⟨hi, hk1, hkh⟩ := hx
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨hk1, hkh, insert (2*i+1) ((Finset.range k').biUnion (blk H b i)), blk H b i k',
      ?_, ?_, ?_⟩
    · show insert (2*i+1) ((Finset.range (k'+1)).biUnion (blk H b i)) = _
      rw [Finset.range_add_one, Finset.biUnion_insert]
      ext l
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    · by_cases hk0 : k' = 0
      · subst hk0
        left; exact ⟨2*i+1, by omega, by simp⟩
      · right
        exact ⟨Sum.inr (b, i, k'), (mem_I_inr n h b i k').mpr ⟨hi, by omega, by omega⟩,
          by show k' < k'+1; omega, rfl⟩
    · obtain ⟨hc, ha⟩ := spec_ok H h n hH hn b i k' hi (by omega)
      exact okD H h n hH hH4 hn _ k' _ _ hc (by show k' < k'+1; omega) (by omega) ha

set_option maxHeartbeats 4000000 in
lemma single_arc (H i j : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) :
    (adj H i j = true ∧ adj H j i = false) ↔
      ((i = 0 ∧ j = H) ∨ (i = H ∧ j = H - 1) ∨ (i = H - 1 ∧ j = 0)) := by
  simp only [adj, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

lemma sum_ite_val (n c : ℕ) (hc : c < n) :
    ∑ i : Fin n, (if i.val = c then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨c, hc⟩ : Fin n)]
  · simp
  · intro b _ hb
    have : b.val ≠ c := fun e => hb (Fin.ext e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

def Mm (H n : ℕ) (b : Bool) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j = i ∨ nb H b i.val j.val = true)

lemma mem_Mm (H n : ℕ) (b : Bool) (i j : Fin n) :
    j ∈ Mm H n b i ↔ (j = i ∨ nb H b i.val j.val = true) := by
  unfold Mm
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma mem_ov (H n : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2*H) (i j : Fin n) :
    j ∈ ((Mm H n false i) ∩ (Mm H n true i)).erase i ↔
      ((i.val = 0 ∧ j.val = H) ∨ (i.val = H ∧ j.val = H - 1) ∨ (i.val = H - 1 ∧ j.val = 0)) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [← single_arc H i.val j.val hH4 hHe]
  rw [Finset.mem_erase, Finset.mem_inter, mem_Mm, mem_Mm]
  simp only [nb, Bool.not_eq_true']
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨h1.resolve_left hne, h2.resolve_left hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Or.inr h1, Or.inr h2⟩
    rintro rfl
    simp [adj] at h1

lemma overlap3 (H n : ℕ) (hH4 : 4 ≤ H) (hHe : H % 2 = 0) (hn : n + 1 = 2*H) :
    ∑ i : Fin n, (((Mm H n false i) ∩ (Mm H n true i)).erase i).card = 3 := by
  have key : ∀ i : Fin n, (((Mm H n false i) ∩ (Mm H n true i)).erase i).card =
      (if i.val = 0 then 1 else 0) + (if i.val = H then 1 else 0)
        + (if i.val = H - 1 then 1 else 0) := by
    intro i
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_neg (by omega), if_neg (by omega), Finset.card_eq_one]
      refine ⟨⟨H, by omega⟩, ?_⟩
      ext j
      rw [mem_ov H n hH4 hHe hn, Finset.mem_singleton, Fin.ext_iff]
      show _ ↔ j.val = H
      omega
    · by_cases h1 : i.val = H
      · rw [if_neg h0, if_pos h1, if_neg (by omega), Finset.card_eq_one]
        refine ⟨⟨H - 1, by omega⟩, ?_⟩
        ext j
        rw [mem_ov H n hH4 hHe hn, Finset.mem_singleton, Fin.ext_iff]
        show _ ↔ j.val = H - 1
        omega
      · by_cases h2 : i.val = H - 1
        · rw [if_neg h0, if_neg h1, if_pos h2, Finset.card_eq_one]
          refine ⟨⟨0, by omega⟩, ?_⟩
          ext j
          rw [mem_ov H n hH4 hHe hn, Finset.mem_singleton, Fin.ext_iff]
          show _ ↔ j.val = 0
          omega
        · rw [if_neg h0, if_neg h1, if_neg h2, Finset.card_eq_zero]
          ext j
          simp only [Finset.notMem_empty, iff_false]
          rw [mem_ov H n hH4 hHe hn]
          omega
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ite_val n 0 (by omega), sum_ite_val n H (by omega), sum_ite_val n (H-1) (by omega)]

theorem upper (n h : ℕ) (hh : 2 ≤ h) (hn : n + 1 = 2^(h+1)) :
    ∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
      (ReadsBack (2*n) C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧ ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) ∧
      Finset.univ.sum (fun i : Fin n => (((M false i) ∩ (M true i)).erase i).card) = 3 ∧
      C.size ≤ 2*n*h+6*n := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2^h := ⟨_, rfl⟩
  have hn' : n + 1 = 2 * H := by rw [hH, hn, pow_succ]; ring
  have hH4 : 4 ≤ H := by
    rw [hH]
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hHe : H % 2 = 0 := by
    rw [hH, show h = (h-1)+1 by omega, pow_succ]; omega
  obtain ⟨C, level, hrb, hor, hlen, hl0, hlev, hw⟩ :=
    build n h (gset H) glv (Iset n h).card (Iset n h) rfl (family_ok H h n hH hH4 hn')
  refine ⟨Mm H n, C, ?_, ⟨hrb, hor, ?_⟩, ⟨level, hl0, hlev⟩, overlap3 H n hH4 hHe hn', ?_⟩
  · intro i z hiz
    by_cases ha : adj H i.val z.val = true
    · refine ⟨z, ?_, ?_, ?_⟩
      · exact (mem_Mm H n false i z).mpr (Or.inr (by simpa [nb] using ha))
      · exact (mem_Mm H n true z z).mpr (Or.inl rfl)
      · exact ⟨fun e => absurd e.symm hiz, fun e => absurd rfl e⟩
    · refine ⟨i, ?_, ?_, ?_⟩
      · exact (mem_Mm H n false i i).mpr (Or.inl rfl)
      · exact (mem_Mm H n true z i).mpr (Or.inr (by simpa [nb] using ha))
      · exact ⟨fun _ => hiz, fun _ => rfl⟩
  · intro b i
    obtain ⟨w, hwlt, _, hwv⟩ := hw (Sum.inr (b, i.val, h))
      ((mem_I_inr n h b i.val h).mpr ⟨i.isLt, by omega, le_refl h⟩)
    refine ⟨w, hwlt, fun l => ?_⟩
    have e1 := L1842.on_fin C n w l.val l.isLt
    simp only [Fin.eta] at e1
    rw [e1, hwv, decide_eq_decide]
    show l.val ∈ insert (2*i.val+1) ((Finset.range h).biUnion (blk H b i.val)) ↔ _
    rw [Finset.mem_insert, blk_union H h n hH hh hn' b i.val i.isLt l.val]
    constructor
    · rintro (h1 | ⟨j, hj, hji, hnb, h2⟩)
      · exact ⟨i, (mem_Mm H n b i i).mpr (Or.inl rfl), by simp [h1]⟩
      · have hne : (⟨j, hj⟩ : Fin n) ≠ i := fun e => hji (by rw [← e])
        exact ⟨⟨j, hj⟩, (mem_Mm H n b i ⟨j, hj⟩).mpr (Or.inr hnb), by simp [hne, h2]⟩
    · rintro ⟨j, hjM, hl⟩
      by_cases hji : j = i
      · left; subst hji; simpa using hl
      · right
        refine ⟨j.val, j.isLt, fun e => hji (Fin.ext e), ?_, by simpa [hji] using hl⟩
        exact ((mem_Mm H n b i j).mp hjM).resolve_left hji
  · show C.gates.length ≤ _
    rw [hlen]
    have := card_I n h
    have e : 2*n*h = 2*(n*h) := by ring
    rw [← hH] at this
    omega

end Up

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Low

lemma tri (n t : ℕ) (hn : n = 2*t+1) (ht : t % 2 = 1) (A : Fin n → Fin n → Prop)
    [DecidableRel A] (hirr : ∀ i, ¬ A i i)
    (hout : ∀ i, (Finset.univ.filter (fun z => A i z)).card = t)
    (hin : ∀ z, (Finset.univ.filter (fun i => A i z)).card = t) :
    3 ≤ ∑ i, (Finset.univ.filter (fun z => A i z ∧ ¬ A z i)).card := by
  have hso : ∀ i, (Finset.univ.filter (fun z => A i z ∧ A z i)).card
      + (Finset.univ.filter (fun z => A i z ∧ ¬ A z i)).card = t := by
    intro i
    rw [← hout i, ← Finset.filter_filter, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not _
  have hsi : ∀ i, (Finset.univ.filter (fun z => A i z ∧ A z i)).card
      + (Finset.univ.filter (fun z => A z i ∧ ¬ A i z)).card = t := by
    intro i
    rw [← hin i]
    have e : Finset.univ.filter (fun z => A i z ∧ A z i)
        = Finset.univ.filter (fun z => A z i ∧ A i z) := by
      apply Finset.filter_congr; intro z _; exact and_comm
    rw [e, ← Finset.filter_filter, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not _
  have heq : ∀ i, (Finset.univ.filter (fun z => A i z ∧ ¬ A z i)).card
      = (Finset.univ.filter (fun z => A z i ∧ ¬ A i z)).card := fun i => by
    have := hso i; have := hsi i; omega
  have hex : ∃ i z, A i z ∧ ¬ A z i := by
    by_contra hno
    have hsym : ∀ i z, A i z → A z i := by
      intro i z h
      by_contra h2
      exact hno ⟨i, z, h, h2⟩
    classical
    let G : SimpleGraph (Fin n) := SimpleGraph.fromRel A
    have hnb : ∀ v, G.neighborFinset v = Finset.univ.filter (fun z => A v z) := by
      intro v; ext z
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromRel_adj, Finset.mem_filter]
      constructor
      · rintro ⟨_, h | h⟩
        · exact ⟨Finset.mem_univ _, h⟩
        · exact ⟨Finset.mem_univ _, hsym z v h⟩
      · rintro ⟨_, h⟩
        refine ⟨?_, Or.inl h⟩
        rintro rfl
        exact hirr v h
    have hdeg : ∀ v, G.degree v = t := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, hout]
    have hev := SimpleGraph.even_card_odd_degree_vertices G
    rw [Finset.filter_true_of_mem (fun v _ => by rw [hdeg]; exact Nat.odd_iff.mpr ht),
      Finset.card_univ, Fintype.card_fin, Nat.even_iff] at hev
    omega
  obtain ⟨i, z, hiz, hzi⟩ := hex
  have pos_out : ∀ a b, A a b → ¬ A b a →
      1 ≤ (Finset.univ.filter (fun z => A a z ∧ ¬ A z a)).card := by
    intro a b h1 h2
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have pos_in : ∀ a b, A a b → ¬ A b a →
      1 ≤ (Finset.univ.filter (fun z => A b z ∧ ¬ A z b)).card := by
    intro a b h1 h2
    rw [heq b]
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have h1 := pos_out i z hiz hzi
  have h2 := pos_in i z hiz hzi
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
  rw [Finset.mem_filter] at hw
  obtain ⟨_, hzw, hwz⟩ := hw
  have h3 := pos_in z w hzw hwz
  have niz : i ≠ z := by rintro rfl; exact hirr i hiz
  have nzw : z ≠ w := by rintro rfl; exact hirr z hzw
  have niw : i ≠ w := by rintro rfl; exact hzi hzw
  have hsub := Finset.sum_le_sum_of_subset (f := fun i =>
    (Finset.univ.filter (fun z => A i z ∧ ¬ A z i)).card)
    (Finset.subset_univ ({i, z, w} : Finset (Fin n)))
  rw [Finset.sum_insert (by simp [niz, niw]), Finset.sum_insert (by simp [nzw]),
    Finset.sum_singleton] at hsub
  omega

lemma count_core (n h sz : ℕ) (hh : 2 ≤ h) (hn : n+1 = 2^(h+1)) (c1 c0 : Fin sz → ℕ)
    (good bad : ℕ → ℕ)
    (hgb : ∀ j, good j + bad j = n) (hbad : ∑ j ∈ Finset.Icc 1 h, bad j ≤ 3)
    (hP : ∀ j, 1 ≤ j → j ≤ h → n + good j ≤
      (Finset.univ.filter (fun g : Fin sz => c1 g = 1 ∧ c0 g + 1 = 2^j)).card)
    (hQ : ∀ j, 1 ≤ j → j < h → n / 2^j ≤
      (Finset.univ.filter (fun g : Fin sz => c1 g = 0 ∧ c0 g = 2^j)).card) :
    2*n*h + n ≤ sz + h + 5 := by
  let P : ℕ → Finset (Fin sz) := fun j =>
    Finset.univ.filter (fun g : Fin sz => c1 g = 1 ∧ c0 g + 1 = 2^j)
  let Q : ℕ → Finset (Fin sz) := fun j =>
    Finset.univ.filter (fun g : Fin sz => c1 g = 0 ∧ c0 g = 2^j)
  have hdP : (↑(Finset.Icc 1 h) : Set ℕ).PairwiseDisjoint P := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro g hx hy
    have a := (Finset.mem_filter.mp hx).2.2
    have b := (Finset.mem_filter.mp hy).2.2
    rw [a] at b
    exact hxy (Nat.pow_right_injective (le_refl 2) b)
  have hdQ : (↑(Finset.Ico 1 h) : Set ℕ).PairwiseDisjoint Q := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro g hx hy
    have a := (Finset.mem_filter.mp hx).2.2
    have b := (Finset.mem_filter.mp hy).2.2
    rw [a] at b
    exact hxy (Nat.pow_right_injective (le_refl 2) b)
  have hdPQ : Disjoint ((Finset.Icc 1 h).biUnion P) ((Finset.Ico 1 h).biUnion Q) := by
    rw [Finset.disjoint_left]
    intro g hg hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hq
    have a := (Finset.mem_filter.mp hj).2.1
    have b := (Finset.mem_filter.mp hj').2.1
    omega
  have htot := Finset.card_le_univ ((Finset.Icc 1 h).biUnion P ∪ (Finset.Ico 1 h).biUnion Q)
  rw [Finset.card_union_of_disjoint hdPQ, Finset.card_biUnion hdP, Finset.card_biUnion hdQ,
    Fintype.card_fin] at htot
  have hQs : (∑ j ∈ Finset.Ico 1 h, (2^(h+1-j) - 1)) ≤ ∑ j ∈ Finset.Ico 1 h, (Q j).card := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hj
    have e : n / 2^j = 2^(h+1-j) - 1 := by
      have hm : 2^(h+1-j) * 2^j = n+1 := by
        rw [← pow_add, hn]
        congr 1
        omega
      have p : 2 ≤ 2^j := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^j := Nat.pow_le_pow_right (by omega) a
      obtain ⟨q, hq⟩ : ∃ q, 2^(h+1-j) = q+1 := ⟨2^(h+1-j) - 1, by
        have : 1 ≤ 2^(h+1-j) := Nat.one_le_two_pow
        omega⟩
      rw [hq] at hm ⊢
      rw [Nat.add_sub_cancel]
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [← e]
    exact hQ j a b
  have hs := L1825.sum_levels (h-1) 1
  have e1 : 1+(h-1) = h := by omega
  have e2 : h-1+2 = h+1 := by omega
  rw [e1, e2, ← hn] at hs
  have hPs : (∑ j ∈ Finset.Icc 1 h, (n + good j)) ≤ ∑ j ∈ Finset.Icc 1 h, (P j).card := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp hj
    exact hP j a b
  have hsum1 : (∑ j ∈ Finset.Icc 1 h, (n + good j)) + ∑ j ∈ Finset.Icc 1 h, bad j = 2*n*h := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j _ => show n + good j + bad j = 2*n by have := hgb j; omega),
      Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : h + 1 - 1 = h := by omega
    rw [this]; ring
  omega

end Low

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

namespace Low

theorem lower (n h : ℕ) (hn3 : 3 ≤ n) (hh : 2 ≤ h) (hn : n+1 = 2^(h+1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hf : ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))
    (hrb : ReadsBack (2*n) C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hword : ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hl0 : ∀ w < 2*n, level w = 0)
    (hlev : ∀ j < C.size, level (2*n+j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) :
    3 ≤ ∑ i : Fin n, (((M false i) ∩ (M true i)).erase i).card ∧
    (∑ i : Fin n, (((M false i) ∩ (M true i)).erase i).card = 3 →
      2*n*h+n ≤ C.size+h+5) := by
  constructor
  · obtain ⟨t, ht, hnt, hpos, hNeq, hdeq⟩ :=
      L1825.sat n hn3 h hh hn M C hf ⟨hrb, hor, hword⟩ ⟨level, hl0, hlev⟩
    have htodd : t % 2 = 1 := by
      rw [show h = (h-1)+1 by omega, pow_succ] at ht; omega
    have key := tri n t hnt htodd (fun i z => z ∈ (M false i).erase i)
      (fun i hi => by simp at hi)
      (fun i => by rw [Finset.filter_univ_mem]; exact hNeq false i)
      (fun z => hdeq false z)
    refine le_trans key (Finset.sum_le_sum (fun i _ => Finset.card_le_card ?_))
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨_, h1, h2⟩ := hz
    rw [Finset.mem_erase] at h1
    rw [Finset.mem_erase, Finset.mem_inter]
    refine ⟨h1.1, h1.2, ?_⟩
    obtain ⟨j, hj1, hj2, hj3⟩ := hf z i h1.1
    by_cases e : j = z
    · rw [← e]; exact hj2
    · exfalso
      have hji : j = i := by
        by_contra e2
        exact e (hj3.mpr e2)
      apply h2
      rw [Finset.mem_erase]
      exact ⟨h1.1.symm, hji ▸ hj1⟩
  · intro hov
    obtain ⟨-, hP2, -⟩ :=
      L1825.top n hn3 h hh hn M C hf ⟨hrb, hor, hword⟩ ⟨level, hl0, hlev⟩
    have hgb : ∀ j, (Finset.univ.filter (fun i : Fin n =>
        ((M false i) ∩ (M true i)).card < 2^j)).card
        + (Finset.univ.filter (fun i : Fin n =>
        ¬ ((M false i) ∩ (M true i)).card < 2^j)).card = n := by
      intro j
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n => ((M false i) ∩ (M true i)).card < 2^j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hbad : ∑ j ∈ Finset.Icc 1 h, (Finset.univ.filter (fun i : Fin n =>
        ¬ ((M false i) ∩ (M true i)).card < 2^j)).card ≤ 3 := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, ← hov]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.card_filter]
      have hc : ((M false i) ∩ (M true i)).card
          ≤ (((M false i) ∩ (M true i)).erase i).card + 1 := by
        have := Finset.pred_card_le_card_erase (s := (M false i) ∩ (M true i)) (a := i)
        omega
      calc ((Finset.Icc 1 h).filter (fun j => ¬ ((M false i) ∩ (M true i)).card < 2^j)).card
          ≤ (Finset.Icc 1 (((M false i) ∩ (M true i)).erase i).card).card := by
            apply Finset.card_le_card
            intro j hj
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            rw [Finset.mem_Icc]
            have := Nat.lt_two_pow_self (n := j)
            omega
        _ = _ := by rw [Nat.card_Icc]; omega
    exact count_core n h C.size hh hn
      (fun g => (Finset.univ.filter (fun i : Fin n =>
        L1842.onW C n (2*n+g.val) (2*i.val+1) = true)).card)
      (fun g => (Finset.univ.filter (fun i : Fin n =>
        L1842.onW C n (2*n+g.val) (2*i.val+0) = true)).card)
      (fun j => (Finset.univ.filter (fun i : Fin n =>
        ((M false i) ∩ (M true i)).card < 2^j)).card)
      (fun j => (Finset.univ.filter (fun i : Fin n =>
        ¬ ((M false i) ∩ (M true i)).card < 2^j)).card)
      hgb hbad
      (fun j hj1 hjh => L1842.main n h hh hn M C hf hrb hor hword level hl0 hlev j hj1 hjh)
      (fun j hj1 hjh => hP2 j hj1 hjh)

end Low

end PEqualNP.Outside.L_lib_1843

theorem PEqualNP.Outside.L_lib_1843 : (∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 2 ≤ h → n+1 = 2^(h+1) →
  let overlap := fun (M : Bool → Fin n → Finset (Fin n)) =>
    Finset.univ.sum (fun i : Fin n => (((M false i) ∩ (M true i)).erase i).card)
  (∀ M C, fits M → makes M C → shallow C h →
    3 ≤ overlap M ∧ (overlap M = 3 → 2*n*h+n ≤ C.size+h+5)) ∧
  ∃ M C, fits M ∧ makes M C ∧ shallow C h ∧ overlap M = 3 ∧
    C.size ≤ 2*n*h+6*n) := by
  intro n hn3 fits makes shallow h hh hn overlap
  constructor
  · intro M C hf ⟨hrb, hor, hword⟩ ⟨level, hl0, hlev⟩
    exact PEqualNP.Outside.L_lib_1843.Low.lower n h hn3 hh hn M C hf hrb hor hword level hl0 hlev
  · obtain ⟨M, C, h1, h2, h3, h4, h5⟩ := PEqualNP.Outside.L_lib_1843.Up.upper n h hh hn
    exact ⟨M, C, h1, h2, h3, h4, h5⟩
