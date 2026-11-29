import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1930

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

lemma on_fin (C : Circuit) (n w : ℕ) (l : Fin (2*n)) :
    (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false
      = onW C n w l.val := by
  unfold onW
  have e : (fun h : Fin (2*n) => decide (h = l))
      = (fun i : Fin (2*n) => decide (i.val = l.val)) := by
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

def enc (n : ℕ) (i j : Fin n) : ℕ := 2*j.val + (if j = i then 1 else 0)

lemma enc_inj (n : ℕ) (i : Fin n) : Function.Injective (enc n i) := by
  intro a b hab
  unfold enc at hab
  apply Fin.ext
  split_ifs at hab <;> omega

noncomputable def lamf (T : ℕ → Finset ℕ) (i x : ℕ) : ℕ := (T i).toList.getD x ((T i).toList.headD 0)

lemma lamf_mem (T : ℕ → Finset ℕ) (i x : ℕ) (hT : (T i).Nonempty) : lamf T i x ∈ T i := by
  unfold lamf
  rw [← Finset.mem_toList]
  have hL : (T i).toList ≠ [] := by
    intro h; rw [Finset.toList_eq_nil] at h; exact hT.ne_empty h
  generalize (T i).toList = L at hL
  by_cases hx : x < L.length
  · rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  · rw [List.getD_eq_default _ _ (by omega)]
    cases L with
    | nil => exact absurd rfl hL
    | cons a l => simp

lemma lamf_surj (T : ℕ → Finset ℕ) (i m y : ℕ) (hc : (T i).card ≤ m) (hy : y ∈ T i) :
    ∃ x < m, lamf T i x = y := by
  unfold lamf
  rw [← Finset.mem_toList] at hy
  obtain ⟨x, hx, hxy⟩ := List.mem_iff_getElem.mp hy
  refine ⟨x, ?_, ?_⟩
  · rw [Finset.length_toList] at hx; omega
  · rw [List.getD_eq_getElem _ _ hx]; exact hxy

noncomputable def wr (n h : ℕ) (T : ℕ → Finset ℕ) (i c : ℕ) : ℕ :=
  if 2^h ≤ c then lamf T i (c - 2^h) else 2*n + ((2^h - 1) * i + (2^h - 1 - c))

noncomputable def bgate (n h : ℕ) (T : ℕ → Finset ℕ) (G : ℕ) : Gate :=
  ⟨GateOp.or, [wr n h T (G / (2^h-1)) (2*(2^h - 1 - G % (2^h-1))),
    wr n h T (G / (2^h-1)) (2*(2^h - 1 - G % (2^h-1)) + 1)]⟩

noncomputable def bcirc (n h : ℕ) (T : ℕ → Finset ℕ) : Circuit :=
  ⟨List.ofFn (fun G : Fin ((2^h-1)*n) => bgate n h T G.val), 0⟩

lemma bcirc_len (n h : ℕ) (T : ℕ → Finset ℕ) : (bcirc n h T).gates.length = (2^h-1)*n := by
  simp [bcirc]

lemma bcirc_gateAt (n h : ℕ) (T : ℕ → Finset ℕ) (G : ℕ) (hG : G < (2^h-1)*n) :
    gateAt (bcirc n h T) G = bgate n h T G := by
  rw [gateAt_eq_getElem _ _ (by rw [bcirc_len]; exact hG)]
  simp [bcirc]

lemma idx1 (K n G : ℕ) (hG : G < K*n) : G / K < n ∧ G % K < K ∧ K * (G/K) + G % K = G := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h] at hG
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul hG, Nat.mod_lt _ hK, Nat.div_add_mod G K⟩

lemma idx2 (K n i q : ℕ) (hi : i < n) (hq : q < K) :
    K*i + q < K*n ∧ (K*i + q) / K = i ∧ (K*i+q) % K = q := by
  have hK : 0 < K := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left K (show i+1 ≤ n from hi)
    rw [Nat.mul_succ] at this
    omega
  · rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hq]; rfl
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

lemma log_child (v c : ℕ) (hv : 1 ≤ v) (hc : c = 2*v ∨ c = 2*v+1) :
    Nat.log 2 c = Nat.log 2 v + 1 := by
  have h2 : 2 ≤ c := by omega
  rw [Nat.log_of_one_lt_of_le (by norm_num) h2]
  have : c / 2 = v := by omega
  rw [this]

def lev (n h w : ℕ) : ℕ :=
  if w < 2*n then 0 else h - Nat.log 2 (2^h - 1 - (w - 2*n) % (2^h - 1))

lemma bsem (n h : ℕ) (T : ℕ → Finset ℕ)
    (hT : ∀ i < n, (T i).Nonempty ∧ (T i).card ≤ 2^h ∧ ∀ x ∈ T i, x < 2*n)
    (hrb : ReadsBack (2*n) (bcirc n h T)) (i : ℕ) (hi : i < n) :
    ∀ t u, t + u = h → ∀ c, 2^u ≤ c → c < 2^(u+1) →
      S (bcirc n h T) n (wr n h T i c)
        = (Finset.Ico (c*2^t) ((c+1)*2^t)).image (fun x => lamf T i (x - 2^h)) := by
  intro t
  induction t with
  | zero =>
    intro u hu c hc1 hc2
    have hu' : u = h := by omega
    subst hu'
    have hw : wr n u T i c = lamf T i (c - 2^u) := by unfold wr; rw [if_pos hc1]
    rw [hw, S_input _ _ _ ((hT i hi).2.2 _ (lamf_mem T i _ (hT i hi).1))]
    simp
  | succ t ih =>
    intro u hu c hc1 hc2
    have hpu : 2^(u+1) ≤ 2^h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 1 ≤ 2^u := Nat.one_le_two_pow
    have hK : 2^h = (2^h - 1) + 1 := by omega
    generalize hKd : 2^h - 1 = K at *
    have hcK : c ≤ K := by omega
    have hw : wr n h T i c = 2*n + (K * i + (K - c)) := by
      unfold wr; rw [if_neg (by omega), hKd]
    obtain ⟨g1, g2, g3⟩ := idx2 K n i (K - c) hi (by omega)
    have hgA := bcirc_gateAt n h T (K*i + (K - c)) (by rw [hKd]; exact g1)
    have hin : (gateAt (bcirc n h T) (K*i + (K - c))).inputs
        = [wr n h T i (2*c), wr n h T i (2*c+1)] := by
      rw [hgA]; unfold bgate; rw [hKd, g2, g3]
      have : K - (K - c) = c := by omega
      rw [this]
    have hop : (gateAt (bcirc n h T) (K*i + (K - c))).op = GateOp.or := by
      rw [hgA]; rfl
    rw [hw, S_gate _ n _ _ _ hrb (by rw [bcirc_len, hKd]; exact g1) hop hin]
    have p2 : 2^(u+1+1) = 2 * 2^(u+1) := by rw [pow_succ]; ring
    rw [ih (u+1) (by omega) (2*c) (by rw [pow_succ]; omega) (by omega),
      ih (u+1) (by omega) (2*c+1) (by rw [pow_succ]; omega) (by omega),
      ← Finset.image_union]
    have e1 : 2*c*2^t = c*2^(t+1) := by ring
    have e2 : (2*c+1+1)*2^t = (c+1)*2^(t+1) := by ring
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega)), e1, e2]

lemma build (n h : ℕ) (T : ℕ → Finset ℕ)
    (hT : ∀ i < n, (T i).Nonempty ∧ (T i).card ≤ 2^h ∧ ∀ x ∈ T i, x < 2*n) :
    ∃ C : Circuit, ReadsBack (2*n) C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ i < n, ∃ w < 2*n + C.size, S C n w = T i) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧ ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j) := by
  have h1 : 1 ≤ 2^h := Nat.one_le_two_pow
  have hsz : (bcirc n h T).size = (2^h-1)*n := bcirc_len n h T

  have hwr : ∀ G, G < (2^h-1)*n → ∀ c, 2*(2^h - 1 - G % (2^h-1)) ≤ c →
      c ≤ 2*(2^h - 1 - G % (2^h-1)) + 1 →
      wr n h T (G / (2^h-1)) c < 2*n + G ∧
        lev n h (wr n h T (G / (2^h-1)) c) < lev n h (2*n+G) ∧ lev n h (2*n+G) ≤ h := by
    intro G hG c hc1 hc2
    obtain ⟨g1, g2, g3⟩ := idx1 _ n G hG
    have hK : 2^h = (2^h - 1) + 1 := by omega
    generalize hKd : 2^h - 1 = K at *
    generalize hi : G / K = i at *
    generalize hq : G % K = q at *
    have hv1 : 1 ≤ K - q := by omega
    have hlv : Nat.log 2 (K - q) < h :=
      Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hlG : lev n h (2*n+G) = h - Nat.log 2 (K - q) := by
      unfold lev
      rw [if_neg (by omega), hKd]
      have : (2*n + G - 2*n) = G := by omega
      rw [this, hq]
    unfold wr
    split_ifs with hl
    · have hm := (hT i g1).2.2 _ (lamf_mem T i (c - 2^h) (hT i g1).1)
      refine ⟨by omega, ?_, by omega⟩
      rw [hlG]
      unfold lev
      rw [if_pos hm]
      omega
    · rw [hKd]
      refine ⟨by omega, ?_, by omega⟩
      rw [hlG]
      unfold lev
      rw [if_neg (by omega), hKd]
      have e1 : 2*n + (K*i + (K - c)) - 2*n = K*i + (K - c) := by omega
      have e2 : (K*i + (K - c)) % K = K - c := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have e3 : K - (K - c) = c := by omega
      rw [e1, e2, e3, log_child (K - q) c hv1 (by omega)]
      omega
  have hgin : ∀ G, G < (2^h-1)*n → ∀ w ∈ (gateAt (bcirc n h T) G).inputs,
      ∃ c, 2*(2^h - 1 - G % (2^h-1)) ≤ c ∧ c ≤ 2*(2^h - 1 - G % (2^h-1)) + 1 ∧
        w = wr n h T (G / (2^h-1)) c := by
    intro G hG w hw
    rw [bcirc_gateAt n h T G hG] at hw
    simp only [bgate, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, le_rfl, by omega, rfl⟩
    · exact ⟨_, by omega, le_rfl, rfl⟩
  have hrb : ReadsBack (2*n) (bcirc n h T) := by
    intro j hj w hw
    rw [bcirc_len] at hj
    obtain ⟨c, hc1, hc2, rfl⟩ := hgin j hj w hw
    exact (hwr j hj c hc1 hc2).1
  refine ⟨bcirc n h T, hrb, ?_, ?_, lev n h, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    simp [bcirc, bgate]
  · intro i hi
    refine ⟨wr n h T i 1, ?_, ?_⟩
    · rw [hsz]
      unfold wr
      split_ifs with hl
      · have hm := (hT i hi).2.2 _ (lamf_mem T i (1 - 2^h) (hT i hi).1)
        omega
      · obtain ⟨g1, _, _⟩ := idx2 (2^h-1) n i (2^h - 1 - 1) hi (by omega)
        omega
    · rw [bsem n h T hT hrb i hi h 0 (by omega) 1 (by simp) (by simp)]
      ext y
      simp only [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨x, _, rfl⟩
        exact lamf_mem T i _ (hT i hi).1
      · intro hy
        obtain ⟨x, hx, rfl⟩ := lamf_surj T i (2^h) y (hT i hi).2.1 hy
        refine ⟨x + 2^h, by omega, ?_⟩
        have : x + 2^h - 2^h = x := by omega
        rw [this]
  · intro w hw
    unfold lev; rw [if_pos hw]
  · intro j hj
    rw [hsz] at hj
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc1, hc2, _⟩ := hgin j hj _ (by
        rw [bcirc_gateAt n h T j hj]; exact List.mem_cons_self)
      exact (hwr j hj c hc1 hc2).2.2
    · intro w hw
      obtain ⟨c, hc1, hc2, rfl⟩ := hgin j hj w hw
      exact (hwr j hj c hc1 hc2).2.1

def V (n d : ℕ) (P A : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∈ A i ∧ P i ⊆ A i ∧ (A i).card ≤ d+1) ∧ ∀ i z, i ≠ z → i ∈ A z ∨ z ∈ A i

lemma fits_iff (n : ℕ) (A : Fin n → Finset (Fin n)) (hA : ∀ i, i ∈ A i) :
    (∀ i z, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z)) ↔
      ∀ i z, i ≠ z → i ∈ A z ∨ z ∈ A i := by
  constructor
  · intro h i z hiz
    obtain ⟨j, h1, h2, h3⟩ := h i z hiz
    by_cases hji : j = i
    · left; exact hji ▸ h2
    · right
      have hjz : j = z := by
        by_contra hjz; exact hji (h3.mpr hjz)
      exact hjz ▸ h1
  · intro h i z hiz
    rcases h i z hiz with h' | h'
    · exact ⟨i, hA i, h', by simp [hiz]⟩
    · exact ⟨z, h', hA z, by simp [Ne.symm hiz]⟩

lemma circ_exists (n d h : ℕ) (hdh : d+1 ≤ 2^h) (A : Fin n → Finset (Fin n))
    (hA : ∀ i, i ∈ A i ∧ (A i).card ≤ d+1) :
    ∃ C : Circuit, (ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ (_b : Bool) (i : Fin n), ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ A i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧ ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j) := by
  let T : ℕ → Finset ℕ := fun i =>
    if hi : i < n then (A ⟨i, hi⟩).image (enc n ⟨i, hi⟩) else ∅
  have hTe : ∀ i : Fin n, T i.val = (A i).image (enc n i) := by
    intro i; simp [T]
  have hT : ∀ i < n, (T i).Nonempty ∧ (T i).card ≤ 2^h ∧ ∀ x ∈ T i, x < 2*n := by
    intro i hi
    rw [hTe ⟨i, hi⟩]
    refine ⟨⟨_, Finset.mem_image_of_mem _ (hA ⟨i,hi⟩).1⟩, ?_, ?_⟩
    · exact (Finset.card_image_le).trans ((hA _).2.trans hdh)
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have := j.isLt
      unfold enc; split_ifs <;> omega
  obtain ⟨C, hrb, hg, hw, hlev⟩ := build n h T hT
  refine ⟨C, ⟨hrb, hg, ?_⟩, hlev⟩
  intro _ i
  obtain ⟨w, hwlt, hS⟩ := hw i.val i.isLt
  refine ⟨w, hwlt, fun l => ?_⟩
  rw [on_fin]
  have hmem : onW C n w l.val = true ↔ l.val ∈ S C n w := by
    simp [S, l.isLt]
  rw [Bool.eq_iff_iff, hmem, hS, hTe]
  simp only [Finset.mem_image, decide_eq_true_eq, enc]
  constructor
  · rintro ⟨j, hj, he⟩; exact ⟨j, hj, he.symm⟩
  · rintro ⟨j, hj, he⟩; exact ⟨j, hj, he.symm⟩

def fre {n : ℕ} (P A : Fin n → Finset (Fin n)) (x z : Fin n) : Prop :=
  z ∈ A x ∧ z ≠ x ∧ z ∉ P x ∧ x ∉ A z

lemma full (n d : ℕ) (hd : d < n) (P A : Fin n → Finset (Fin n)) (hV : V n d P A)
    (huniq : ∀ A', V n d P A' → A' = A) : ∀ i, (A i).card = d+1 := by
  intro i0
  by_contra hne
  have hlt : (A i0).card < d+1 := lt_of_le_of_ne (hV.1 i0).2.2 hne
  have hex : ∃ z, z ∉ A i0 := by
    by_contra hall
    push Not at hall
    have : A i0 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  obtain ⟨z, hz⟩ := hex
  have hV' : V n d P (Function.update A i0 (insert z (A i0))) := by
    refine ⟨fun i => ?_, fun i y hiy => ?_⟩
    · by_cases hi : i = i0
      · subst hi
        rw [Function.update_self]
        refine ⟨Finset.mem_insert_of_mem (hV.1 i).1,
          (hV.1 i).2.1.trans (Finset.subset_insert _ _), ?_⟩
        rw [Finset.card_insert_of_notMem hz]; omega
      · rw [Function.update_of_ne hi]; exact hV.1 i
    · have key : ∀ a b : Fin n, b ∈ A a →
          b ∈ Function.update A i0 (insert z (A i0)) a := by
        intro a b hb
        by_cases ha : a = i0
        · subst ha; rw [Function.update_self]; exact Finset.mem_insert_of_mem hb
        · rw [Function.update_of_ne ha]; exact hb
      rcases hV.2 i y hiy with h | h
      · exact Or.inl (key _ _ h)
      · exact Or.inr (key _ _ h)
  have h2 := congrFun (huniq _ hV') i0
  rw [Function.update_self] at h2
  exact hz (h2 ▸ Finset.mem_insert_self z (A i0))

lemma dbl_pinned (n d : ℕ) (P A : Fin n → Finset (Fin n)) (hV : V n d P A)
    (huniq : ∀ A', V n d P A' → A' = A) :
    ∀ i z, i ≠ z → z ∈ A i → i ∈ A z → z ∈ P i := by
  intro i0 z hiz hz hi
  by_contra hzP
  have hV' : V n d P (Function.update A i0 ((A i0).erase z)) := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · by_cases hi' : i = i0
      · subst hi'
        rw [Function.update_self]
        refine ⟨Finset.mem_erase.mpr ⟨hiz, (hV.1 i).1⟩, ?_,
          (Finset.card_erase_le).trans (hV.1 i).2.2⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxz => hzP (hxz ▸ hx), (hV.1 i).2.1 hx⟩
      · rw [Function.update_of_ne hi']; exact hV.1 i
    · have key : ∀ a b : Fin n, a ≠ b → b ∈ A a →
          b ∈ Function.update A i0 ((A i0).erase z) a ∨
            a ∈ Function.update A i0 ((A i0).erase z) b := by
        intro a b hab hb
        by_cases ha : a = i0
        · subst ha
          by_cases hbz : b = z
          · subst hbz
            right
            rw [Function.update_of_ne (Ne.symm hab)]
            exact hi
          · left; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hbz, hb⟩
        · left; rw [Function.update_of_ne ha]; exact hb
      rcases hV.2 a b hab with h | h
      · exact key b a (Ne.symm hab) h
      · exact (key a b hab h).symm
  have h2 := congrFun (huniq _ hV') i0
  rw [Function.update_self] at h2
  have h3 : z ∈ (A i0).erase z := by rw [h2]; exact hz
  exact (Finset.notMem_erase z _) h3

lemma sink (n d : ℕ) (P A : Fin n → Finset (Fin n)) (hV : V n d P A)
    (huniq : ∀ A', V n d P A' → A' = A) :
    ∀ S : Finset (Fin n), S.Nonempty → ∃ s ∈ S, ∀ z ∈ S, ¬ fre P A s z := by
  classical
  intro S hS
  by_contra hno
  push Not at hno
  choose! f hf using hno
  let cand := S.powerset.filter (fun T => T.Nonempty ∧ T.image f ⊆ T)
  have hcand : cand.Nonempty := by
    refine ⟨S, ?_⟩
    simp only [cand, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨subset_rfl, hS, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hf x hx).1
  obtain ⟨T, hTc, hTmin⟩ := Finset.exists_min_image cand Finset.card hcand
  simp only [cand, Finset.mem_filter, Finset.mem_powerset] at hTc
  obtain ⟨hTS, hTne, hTim⟩ := hTc
  have hT1 : T.image f ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hTim.trans hTS, hTne.image f, Finset.image_subset_image hTim⟩
  have hcard : (T.image f).card = T.card :=
    le_antisymm Finset.card_image_le (hTmin _ hT1)
  have hinj : Set.InjOn f T := Finset.card_image_iff.mp hcard
  have himg : T.image f = T := Finset.eq_of_subset_of_card_le hTim (by omega)
  have hTf : ∀ v ∈ T, f v ∈ T := fun v hv => hTim (Finset.mem_image_of_mem f hv)
  have hfr : ∀ v ∈ T, fre P A v (f v) := fun v hv => (hf v (hTS hv)).2
  have hpre : ∀ v ∈ T, ∃ u, u ∈ T ∧ f u = v := by
    intro v hv
    have hv' := hv
    rw [← himg] at hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨u, hu, rfl⟩
  choose! g hg using hpre
  let A' : Fin n → Finset (Fin n) := fun v =>
    if v ∈ T then insert (g v) ((A v).erase (f v)) else A v
  have hA'in : ∀ v ∈ T, A' v = insert (g v) ((A v).erase (f v)) := by
    intro v hv; simp [A', hv]
  have hA'out : ∀ v, v ∉ T → A' v = A v := by
    intro v hv; simp [A', hv]
  have hV' : V n d P A' := by
    refine ⟨fun v => ?_, fun a b hab => ?_⟩
    · by_cases hv : v ∈ T
      · obtain ⟨h1, h2, h3, h4⟩ := hfr v hv
        rw [hA'in v hv]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h2, (hV.1 v).1⟩), ?_, ?_⟩
        · intro x hx
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun e => h3 (e ▸ hx), (hV.1 v).2.1 hx⟩)
        · have c1 := Finset.card_insert_le (g v) ((A v).erase (f v))
          have c2 := Finset.card_erase_of_mem h1
          have c3 := (hV.1 v).2.2
          have c4 : 0 < (A v).card := Finset.card_pos.mpr ⟨_, h1⟩
          omega
      · rw [hA'out v hv]; exact hV.1 v
    · have key : ∀ a b : Fin n, a ≠ b → b ∈ A a → b ∈ A' a ∨ a ∈ A' b := by
        intro a b _ hb
        by_cases ha : a ∈ T
        · by_cases hfb : f a = b
          · right
            have hbT : b ∈ T := hfb ▸ hTf a ha
            have hgb : g b = a := hinj (hg b hbT).1 ha (by rw [(hg b hbT).2, hfb])
            rw [hA'in b hbT, hgb]
            exact Finset.mem_insert_self _ _
          · left
            rw [hA'in a ha]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hfb e.symm, hb⟩)
        · left; rw [hA'out a ha]; exact hb
      rcases hV.2 a b hab with h | h
      · exact key b a (Ne.symm hab) h
      · exact (key a b hab h).symm
  obtain ⟨v, hv⟩ := hTne
  obtain ⟨h1, h2, h3, h4⟩ := hfr v hv
  have hEq := congrFun (huniq _ hV') v
  rw [hA'in v hv] at hEq
  have hmem : f v ∈ insert (g v) ((A v).erase (f v)) := by rw [hEq]; exact h1
  rcases Finset.mem_insert.mp hmem with h | h
  · have hfv := (hfr (f v) (hTf v hv)).1
    have e : f (f v) = v := by rw [h]; exact (hg v hv).2
    rw [e] at hfv
    exact h4 hfv
  · exact (Finset.notMem_erase _ _) h

lemma rank_exists {n : ℕ} (fr : Fin n → Fin n → Prop)
    (hs : ∀ S : Finset (Fin n), S.Nonempty → ∃ s ∈ S, ∀ z ∈ S, ¬ fr s z) :
    ∀ k, ∀ S : Finset (Fin n), S.card = k → ∃ r : Fin n → ℕ, (∀ x ∈ S, r x < k) ∧
      (∀ x ∈ S, ∀ y ∈ S, r x = r y → x = y) ∧ (∀ x ∈ S, ∀ z ∈ S, fr x z → r x < r z) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst this
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hsS, hsink⟩ := hs S hne
    obtain ⟨r', h1, h2, h3⟩ := ih (S.erase s) (by rw [Finset.card_erase_of_mem hsS]; omega)
    refine ⟨Function.update r' s k, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxs : x = s
      · rw [hxs, Function.update_self]; omega
      · rw [Function.update_of_ne hxs]
        have := h1 x (Finset.mem_erase.mpr ⟨hxs, hx⟩)
        omega
    · intro x hx y hy hxy
      by_cases hxs : x = s
      · by_cases hys : y = s
        · rw [hxs, hys]
        · exfalso
          rw [hxs, Function.update_self, Function.update_of_ne hys] at hxy
          have := h1 y (Finset.mem_erase.mpr ⟨hys, hy⟩)
          omega
      · by_cases hys : y = s
        · exfalso
          rw [hys, Function.update_self, Function.update_of_ne hxs] at hxy
          have := h1 x (Finset.mem_erase.mpr ⟨hxs, hx⟩)
          omega
        · rw [Function.update_of_ne hxs, Function.update_of_ne hys] at hxy
          exact h2 x (Finset.mem_erase.mpr ⟨hxs, hx⟩) y (Finset.mem_erase.mpr ⟨hys, hy⟩) hxy
    · intro x hx z hz hfr
      by_cases hxs : x = s
      · exact absurd (hxs ▸ hfr) (hsink z hz)
      · by_cases hzs : z = s
        · rw [hzs, Function.update_self, Function.update_of_ne hxs]
          exact h1 x (Finset.mem_erase.mpr ⟨hxs, hx⟩)
        · rw [Function.update_of_ne hxs, Function.update_of_ne hzs]
          exact h3 x (Finset.mem_erase.mpr ⟨hxs, hx⟩) z (Finset.mem_erase.mpr ⟨hzs, hz⟩) hfr

lemma tri (d : ℕ) : ∀ n, d < n → ∑ j ∈ Finset.range n, (d - j) = (d+1).choose 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hn
    by_cases hm : d < m
    · rw [Finset.sum_range_succ, ih hm]; omega
    · have hmd : m = d := by omega
      subst hmd
      have h1 := Finset.sum_range_reflect (fun j => j) (m+1)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, Finset.sum_range_id, Nat.choose_two_right]

lemma sum_id (n : ℕ) : ∑ j ∈ Finset.range n, j = n.choose 2 := by
  rw [Finset.sum_range_id, Nat.choose_two_right]

lemma count (n d : ℕ) (hd : d < n) (hn2 : n ≤ 2*d+1) (P A : Fin n → Finset (Fin n))
    (hfull : ∀ i, (A i).card = d+1) (hself : ∀ i, i ∈ A i)
    (hdbl : ∀ i z, i ≠ z → z ∈ A i → i ∈ A z → z ∈ P i)
    (r : Fin n → ℕ) (hr1 : ∀ x, r x < n) (hr2 : ∀ x y, r x = r y → x = y)
    (hr3 : ∀ x z, fre P A x z → r x < r z) :
    n*d - n.choose 2 + (d+1).choose 2 ≤ Finset.univ.sum (fun i => ((P i).erase i).card) := by
  classical
  let σ : Fin n → Fin n := fun x => ⟨r x, hr1 x⟩
  have hσi : Function.Injective σ := by
    intro x y hxy
    exact hr2 x y (congrArg Fin.val hxy)
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.mp hσi
  have hreidx : ∀ g : ℕ → ℕ, ∑ x : Fin n, g (r x) = ∑ j ∈ Finset.range n, g j := by
    intro g
    rw [← Fin.sum_univ_eq_sum_range g n]
    exact hσ.sum_comp (fun y : Fin n => g y.val)
  have hera : ∀ x, ((A x).erase x).card = d := by
    intro x
    rw [Finset.card_erase_of_mem (hself x), hfull x]; rfl

  have ha : ∀ x, d ≤ ((P x).erase x).card +
      (((A x).erase x).filter (fun z => r x < r z ∧ x ∉ A z)).card := by
    intro x
    rw [← hera x]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro z hz
    obtain ⟨hzx, hzA⟩ := Finset.mem_erase.mp hz
    by_cases hzP : z ∈ P x
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hzP⟩)
    · by_cases hxA : x ∈ A z
      · exact absurd (hdbl x z (Ne.symm hzx) hzA hxA) hzP
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, hr3 x z ⟨hzA, hzx, hzP, hxA⟩, hxA⟩)

  have hgt : ∀ x, (Finset.univ.filter (fun z => r x < r z)).card ≤ n - 1 - r x := by
    intro x
    rw [← Fin.card_Ioi (σ x)]
    refine Finset.card_le_card_of_injOn σ ?_ (hσi.injOn)
    intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [Finset.coe_Ioi, Set.mem_Ioi]
    exact hz
  have hlt : ∀ x, (Finset.univ.filter (fun z => r z < r x)).card ≤ r x := by
    intro x
    have h0 := Fin.card_Iio (σ x)
    have h1 : (Finset.univ.filter (fun z => r z < r x)).card ≤ (Finset.Iio (σ x)).card := by
      refine Finset.card_le_card_of_injOn σ ?_ (hσi.injOn)
      intro z hz
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
      simp only [Finset.coe_Iio, Set.mem_Iio]
      exact hz
    rw [h0] at h1
    exact h1
  have hc : ∀ x, d - (n - 1 - r x) ≤ (((A x).erase x).filter (fun z => r z < r x)).card := by
    intro x
    have h1 : ((A x).erase x).card ≤ (((A x).erase x).filter (fun z => r z < r x)).card +
        (Finset.univ.filter (fun z => r x < r z)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro z hz
      obtain ⟨hzx, _⟩ := Finset.mem_erase.mp hz
      have hne : r z ≠ r x := fun e => hzx (hr2 z x e)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h2 := hgt x
    rw [hera x] at h1
    omega

  have hb : ∀ x, (((A x).erase x).filter (fun z => r z < r x)).card +
      (Finset.univ.filter (fun z => r z < r x ∧ x ∈ A z ∧ z ∉ A x)).card ≤ r x := by
    intro x
    refine le_trans ?_ (hlt x)
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card ?_
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
    · rw [Finset.disjoint_left]
      intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2

  have hs : ∑ x : Fin n, (((A x).erase x).filter (fun z => r x < r z ∧ x ∉ A z)).card
      = ∑ x : Fin n, (Finset.univ.filter (fun z => r z < r x ∧ x ∈ A z ∧ z ∉ A x)).card := by
    have e1 : ∀ x : Fin n, (((A x).erase x).filter (fun z => r x < r z ∧ x ∉ A z)).card
        = ∑ z : Fin n, if (r x < r z ∧ z ∈ A x ∧ x ∉ A z) then 1 else 0 := by
      intro x
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨h3, h2, h4⟩
      · rintro ⟨h3, h2, h4⟩
        exact ⟨⟨fun e => by rw [e] at h3; exact lt_irrefl _ h3, h2⟩, h3, h4⟩
    have e2 : ∀ x : Fin n, (Finset.univ.filter (fun z => r z < r x ∧ x ∈ A z ∧ z ∉ A x)).card
        = ∑ z : Fin n, if (r z < r x ∧ x ∈ A z ∧ z ∉ A x) then 1 else 0 := by
      intro x
      rw [← Finset.card_filter]
    simp only [e1, e2]
    rw [Finset.sum_comm]

  have t1 : n * d ≤ ∑ x : Fin n, ((P x).erase x).card +
      ∑ x : Fin n, (((A x).erase x).filter (fun z => r x < r z ∧ x ∉ A z)).card := by
    rw [← Finset.sum_add_distrib]
    have : ∑ _x : Fin n, d = n * d := by simp
    rw [← this]
    exact Finset.sum_le_sum (fun x _ => ha x)
  have t2 : ∑ x : Fin n, (((A x).erase x).filter (fun z => r z < r x)).card +
      ∑ x : Fin n, (Finset.univ.filter (fun z => r z < r x ∧ x ∈ A z ∧ z ∉ A x)).card
      ≤ n.choose 2 := by
    rw [← Finset.sum_add_distrib, ← sum_id n, ← hreidx (fun j => j)]
    exact Finset.sum_le_sum (fun x _ => hb x)
  have t3 : (d+1).choose 2 ≤ ∑ x : Fin n, (((A x).erase x).filter (fun z => r z < r x)).card := by
    rw [← tri d n hd, ← Finset.sum_range_reflect (fun j => d - j) n,
      ← hreidx (fun j => d - (n - 1 - j))]
    exact Finset.sum_le_sum (fun x _ => hc x)
  rw [hs] at t1
  have t4 : n.choose 2 ≤ n * d := by
    rw [Nat.choose_two_right]
    apply Nat.div_le_of_le_mul
    have h1 : n * (n - 1) ≤ n * (2 * d) := Nat.mul_le_mul_left n (by omega)
    have h2 : n * (2 * d) = 2 * (n * d) := by ring
    omega
  omega

lemma lower (n d : ℕ) (hd : d < n) (hn2 : n ≤ 2*d+1) (P A : Fin n → Finset (Fin n)) (hV : V n d P A)
    (huniq : ∀ A', V n d P A' → A' = A) :
    n*d - n.choose 2 + (d+1).choose 2 ≤ Finset.univ.sum (fun i => ((P i).erase i).card) := by
  obtain ⟨r, h1, h2, h3⟩ := rank_exists (fre P A) (sink n d P A hV huniq) n Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin])
  exact count n d hd hn2 P A (full n d hd P A hV huniq) (fun i => (hV.1 i).1)
    (dbl_pinned n d P A hV huniq) r (fun x => h1 x (Finset.mem_univ _))
    (fun x y => h2 x (Finset.mem_univ _) y (Finset.mem_univ _))
    (fun x z => h3 x (Finset.mem_univ _) z (Finset.mem_univ _))

def cycA (n d : ℕ) (hn : 0 < n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range (d+1)).image (fun δ => (⟨(i.val + δ) % n, Nat.mod_lt _ hn⟩ : Fin n))

lemma mem_cyc (n d : ℕ) (hn : 0 < n) (i z : Fin n) :
    z ∈ cycA n d hn i ↔ ∃ δ, δ ≤ d ∧ (i.val + δ) % n = z.val := by
  unfold cycA
  simp only [Finset.mem_image, Finset.mem_range, Fin.ext_iff]
  constructor
  · rintro ⟨δ, h1, h2⟩; exact ⟨δ, by omega, h2⟩
  · rintro ⟨δ, h1, h2⟩; exact ⟨δ, by omega, h2⟩

lemma card_cyc (n d : ℕ) (hn : 0 < n) (hd : d < n) (i : Fin n) :
    (cycA n d hn i).card = d+1 := by
  unfold cycA
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h1 : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val hab
  have h2 : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' i.val h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)

lemma cyc_self (n d : ℕ) (hn : 0 < n) (i : Fin n) : i ∈ cycA n d hn i :=
  (mem_cyc n d hn i i).mpr ⟨0, by omega, by simp [Nat.mod_eq_of_lt i.isLt]⟩

lemma cyc_fwd (n d : ℕ) (hn : 0 < n) (i z : Fin n) (h1 : i.val < z.val)
    (h2 : z.val - i.val ≤ d) : z ∈ cycA n d hn i := by
  refine (mem_cyc n d hn i z).mpr ⟨z.val - i.val, h2, ?_⟩
  have : i.val + (z.val - i.val) = z.val := by omega
  rw [this, Nat.mod_eq_of_lt z.isLt]

lemma cyc_wrap (n d : ℕ) (hn : 0 < n) (i z : Fin n) (h1 : z.val < i.val)
    (h2 : n - d ≤ i.val - z.val) : z ∈ cycA n d hn i := by
  have hi := i.isLt
  refine (mem_cyc n d hn i z).mpr ⟨n - (i.val - z.val), by omega, ?_⟩
  have : i.val + (n - (i.val - z.val)) = z.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]

lemma cyc_not (n d : ℕ) (hn : 0 < n) (i z : Fin n) (h1 : i.val < z.val)
    (h2 : z.val < i.val + (n - d)) : i ∉ cycA n d hn z := by
  intro hmem
  obtain ⟨δ, hδ, he⟩ := (mem_cyc n d hn z i).mp hmem
  have hz := z.isLt
  by_cases hlt : z.val + δ < n
  · rw [Nat.mod_eq_of_lt hlt] at he; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega

lemma upper (n d : ℕ) (hn : 0 < n) (hd : d < n) (hn2 : n ≤ 2*d+1) :
    ∃ P : Fin n → Finset (Fin n),
      Finset.univ.sum (fun i => ((P i).erase i).card) ≤ n*d - n.choose 2 + (d+1).choose 2 ∧
      V n d P (cycA n d hn) ∧ ∀ A', V n d P A' → A' = cycA n d hn := by
  classical
  let P : Fin n → Finset (Fin n) := fun i =>
    (cycA n d hn i).filter (fun z => z ≠ i ∧ ¬ (i < z ∧ z.val < i.val + (n - d)))
  have hV : V n d P (cycA n d hn) := by
    refine ⟨fun i => ⟨cyc_self n d hn i, Finset.filter_subset _ _, (card_cyc n d hn hd i).le⟩, ?_⟩
    intro i z hiz
    have hne : i.val ≠ z.val := fun e => hiz (Fin.ext e)
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases h2 : z.val - i.val ≤ d
      · exact Or.inr (cyc_fwd n d hn i z h h2)
      · exact Or.inl (cyc_wrap n d hn z i h (by omega))
    · by_cases h2 : i.val - z.val ≤ d
      · exact Or.inl (cyc_fwd n d hn z i h h2)
      · exact Or.inr (cyc_wrap n d hn i z h (by omega))
  refine ⟨P, ?_, hV, ?_⟩
  ·
    have hα : ∀ i : Fin n, ((P i).erase i).card +
        (Finset.univ.filter (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))).card ≤ d := by
      intro i
      have hera : ((cycA n d hn i).erase i).card = d := by
        rw [Finset.card_erase_of_mem (cyc_self n d hn i), card_cyc n d hn hd i]; rfl
      have hdisj : Disjoint ((P i).erase i)
          (Finset.univ.filter (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        have h3 := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.2
        exact h3 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      refine (Finset.card_le_card ?_).trans hera.le
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨hzi, hzP⟩ := Finset.mem_erase.mp h
        exact Finset.mem_erase.mpr ⟨hzi, (Finset.mem_filter.mp hzP).1⟩
      · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp h
        have h1' : i.val < z.val := h1
        exact Finset.mem_erase.mpr ⟨fun e => by rw [e] at h1; exact lt_irrefl _ h1,
          cyc_fwd n d hn i z h1' (by omega)⟩
    have hβ : ∀ i : Fin n, n - 1 - i.val ≤
        (Finset.univ.filter (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))).card
          + (d - i.val) := by
      intro i
      have hc : (Finset.univ.filter (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))).card
          = (Finset.Ioo i.val (min (i.val + (n - d)) n)).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        congr 1
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ioo, lt_min_iff]
        constructor
        · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, z.isLt⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨x, h3⟩, ⟨h1, h2⟩, rfl⟩
      rw [hc, Nat.card_Ioo, Nat.min_def]
      have := i.isLt
      split_ifs <;> omega
    have s1 : ∑ i : Fin n, ((P i).erase i).card +
        ∑ i : Fin n, (Finset.univ.filter
          (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))).card ≤ n * d := by
      rw [← Finset.sum_add_distrib]
      have : ∑ _x : Fin n, d = n * d := by simp
      rw [← this]
      exact Finset.sum_le_sum (fun i _ => hα i)
    have s2 : n.choose 2 ≤ ∑ i : Fin n, (Finset.univ.filter
          (fun z : Fin n => i < z ∧ z.val < i.val + (n - d))).card + (d+1).choose 2 := by
      rw [← tri d n hd, ← Fin.sum_univ_eq_sum_range (fun j => d - j) n, ← Finset.sum_add_distrib,
        ← sum_id n, ← Finset.sum_range_reflect (fun j => j) n,
        ← Fin.sum_univ_eq_sum_range (fun j => n - 1 - j) n]
      exact Finset.sum_le_sum (fun i _ => hβ i)
    omega
  · intro A' hA'
    have key : ∀ m, ∀ i : Fin n, n - i.val ≤ m → A' i = cycA n d hn i := by
      intro m
      induction m with
      | zero => intro i hi; have := i.isLt; omega
      | succ m ih =>
        intro i hi
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          by_cases hzi : z = i
          · rw [hzi]; exact (hA'.1 i).1
          · by_cases hfz : i < z ∧ z.val < i.val + (n - d)
            · have h1 : i.val < z.val := hfz.1
              have hnot := cyc_not n d hn i z h1 hfz.2
              rw [← ih z (by omega)] at hnot
              rcases hA'.2 i z (fun e => hzi e.symm) with h | h
              · exact absurd h hnot
              · exact h
            · exact (hA'.1 i).2.1 (Finset.mem_filter.mpr ⟨hz, hzi, hfz⟩)
        · rw [card_cyc n d hn hd i]; exact (hA'.1 i).2.2
    funext i
    exact key n i (by omega)

end PEqualNP.Outside.L_lib_1930

open PEqualNP.Outside.L_lib_1930 in
theorem PEqualNP.Outside.L_lib_1930 : (∀ n : Nat, 1 ≤ n →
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
    let valid := fun (P A : Fin n → Finset (Fin n)) =>
      (∀ i, i ∈ A i ∧ P i ⊆ A i ∧ (A i).card ≤ d+1) ∧ fits (fun _ => A) ∧
        ∃ C, makes (fun _ => A) C ∧ shallow C h
    let cost := fun (P : Fin n → Finset (Fin n)) => Finset.univ.sum (fun i => ((P i).erase i).card)
    let k := n*d - n.choose 2 + (d+1).choose 2
    (∀ P, (∃! A, valid P A) → k ≤ cost P) ∧
      ∃ P, cost P = k ∧ ∃! A, valid P A) := by
  intro n hn fits makes shallow d h hd hn2 hdh valid cost k
  have hv : ∀ P A, valid P A ↔ V n d P A := by
    intro P A
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, (fits_iff n A (fun i => (h1 i).1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (fits_iff n A (fun i => (h1 i).1)).mpr h2,
        circ_exists n d h hdh A (fun i => ⟨(h1 i).1, (h1 i).2.2⟩)⟩
  have hu : ∀ P, (∃! A, valid P A) ↔ (∃! A, V n d P A) := fun P => existsUnique_congr (hv P)
  have hlow : ∀ P, (∃! A, V n d P A) → k ≤ cost P := by
    rintro P ⟨A, hA, hAu⟩
    exact lower n d hd hn2 P A hA hAu
  refine ⟨fun P hP => hlow P ((hu P).mp hP), ?_⟩
  obtain ⟨P, hc, hV, hun⟩ := upper n d (by omega) hd hn2
  have hex : ∃! A, V n d P A := ⟨_, hV, hun⟩
  exact ⟨P, le_antisymm hc (hlow P hex), (hu P).mpr hex⟩
