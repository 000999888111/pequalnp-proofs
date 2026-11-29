import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1842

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

end PEqualNP.Outside.L_lib_1842

theorem PEqualNP.Outside.L_lib_1842 : (∀ n : Nat, 3 ≤ n →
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
    ∀ j : Nat, 1 ≤ j → j ≤ h →
    n + (Finset.univ.filter (fun i : Fin n =>
      ((M false i) ∩ (M true i)).card < 2^j)).card ≤
    (Finset.univ.filter (fun g : Fin C.size => count g 1 = 1 ∧ count g 0 + 1 = 2^j)).card) := by
  intro n _ fits makes shallow h hh hnh M C hfits hmakes hshallow on count j hj1 hjh
  obtain ⟨hrb, hgates, hw⟩ := hmakes
  obtain ⟨level, hl0, hl⟩ := hshallow
  exact PEqualNP.Outside.L_lib_1842.main n h hh hnh M C hfits hrb hgates hw level hl0 hl j hj1 hjh
