import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1481
namespace Aux

open PEqualNP.CircuitLowerBounds

def dflt : Gate := ⟨GateOp.or, []⟩

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

theorem foldl_length (gs : List Gate) : ∀ w : List Bool, (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp only [List.foldl_cons, ih, stepW, List.length_append, List.length_cons,
      List.length_nil]; omega

theorem getD_append_left' (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem foldl_prefix (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i h
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stepW]; omega)]
    exact getD_append_left' _ _ _ h

theorem foldl_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    (gs ++ [g]).foldl stepW w = stepW (gs.foldl stepW w) g := by
  simp [List.foldl_append]

theorem stepW_last (w : List Bool) (g : Gate) :
    (stepW w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepW, List.getD]

theorem stepW_prefix (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (stepW w g).getD i false = w.getD i false := getD_append_left' _ _ _ h

def ren (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

def RB (n : ℕ) (gs : List Gate) : Prop := ∀ t < gs.length, ∀ i ∈ (gs.getD t dflt).inputs, i < n + t

theorem RB_append {n : ℕ} {gs hs : List Gate} (h1 : RB n gs) (h2 : RB (n + gs.length) hs) :
    RB n (gs ++ hs) := by
  intro t ht i hi
  by_cases h : t < gs.length
  · rw [List.getD_append _ _ _ _ h] at hi
    exact h1 t h i hi
  · push Not at h
    have ht' : t - gs.length < hs.length := by simp at ht; omega
    rw [List.getD_append_right _ _ _ _ h] at hi
    have := h2 (t - gs.length) ht' i hi
    omega

theorem RB_nil (n : ℕ) : RB n [] := by intro t ht; simp at ht

theorem RB_singleton {n : ℕ} {g : Gate} (h : ∀ i ∈ g.inputs, i < n) : RB n [g] := by
  intro t ht i hi
  have : t = 0 := by simp at ht; omega
  subst this
  simpa using h i (by simpa using hi)

theorem copy_vals (n : ℕ) (y : List Bool) (hy : y.length = n) (ρ : ℕ → ℕ) :
    ∀ (gs : List Gate) (pre : List Bool), RB n gs →
    (∀ w < n, ρ w < pre.length) →
    (∀ w < n, pre.getD (ρ w) false = y.getD w false) →
    (∀ u, ρ (n + u) = pre.length + u) →
    ∀ u < gs.length, ((gs.map (ren ρ)).foldl stepW pre).getD (pre.length + u) false =
      (gs.foldl stepW y).getD (n + u) false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro pre _ _ _ _ u hu; simp at hu
  | append_singleton hs g ih =>
    intro pre hrb hlt hin hgate u hu
    have hrb' : RB n hs := by
      intro t ht i hi
      have := hrb t (by simp; omega) i (by rw [List.getD_append _ _ _ _ ht]; exact hi)
      exact this
    rw [List.map_append, List.map_singleton, foldl_snoc, foldl_snoc]
    have lenW := foldl_length (hs.map (ren ρ)) pre
    have lenV := foldl_length hs y
    simp only [List.length_map] at lenW
    simp only [List.length_append, List.length_singleton] at hu
    by_cases hlt' : u < hs.length
    · rw [stepW_prefix _ _ _ (by rw [lenW]; omega), stepW_prefix _ _ _ (by rw [lenV, hy]; omega)]
      exact ih pre hrb' hlt hin hgate u hlt'
    · have hu' : u = hs.length := by omega
      subst hu'
      have e1 : pre.length + hs.length = ((hs.map (ren ρ)).foldl stepW pre).length := by rw [lenW]
      have e2 : n + hs.length = (hs.foldl stepW y).length := by rw [lenV, hy]
      rw [e1, stepW_last, e2, stepW_last]
      simp only [ren, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp]
      have hrd := hrb hs.length (by simp) i (by rw [List.getD_append_right _ _ _ _ le_rfl]; simpa using hi)
      by_cases hin' : i < n
      · rw [foldl_prefix _ _ _ (hlt i hin'), hin i hin', foldl_prefix _ _ _ (by rw [hy]; exact hin')]
      · push Not at hin'
        obtain ⟨u', rfl⟩ : ∃ u', i = n + u' := ⟨i - n, by omega⟩
        rw [hgate u']
        exact ih pre hrb' hlt hin hgate u' (by omega)

end Aux
end PEqualNP.Outside.L_lib_1481

namespace PEqualNP.Outside.L_lib_1481
namespace Aux

open PEqualNP.CircuitLowerBounds

instance instDecEqGateOp1481 : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq

def off (k s j : ℕ) : ℕ := 2*k+2 + s + j*(s+2)
def zW (k s j : ℕ) : ℕ := off k s j + s
def xW (k s j : ℕ) : ℕ := off k s j + s + 1

def rho (k s j w : ℕ) : ℕ :=
  if w < k then (if w < j then xW k s w else if w = j then 2*k else w)
  else if w < 2*k then (if w - k < j then zW k s (w-k) else w)
  else if w < 2*k+2 then w else off k s j + (w - (2*k+2))

def block (k : ℕ) (E : Circuit) (j : ℕ) : List Gate :=
  E.gates.map (ren (rho k E.size j)) ++
    [⟨GateOp.and, [rho k E.size j E.output, k + j]⟩, ⟨GateOp.not, [zW k E.size j]⟩]

def blocks (k : ℕ) (E : Circuit) (j : ℕ) : List Gate := (List.range j).flatMap (block k E)

def Dc (k : ℕ) (E : Circuit) : Circuit := ⟨E.gates ++ blocks k E k, E.output⟩

theorem blocks_succ (k : ℕ) (E : Circuit) (j : ℕ) :
    blocks k E (j+1) = blocks k E j ++ block k E j := by
  simp [blocks, List.range_succ, List.flatMap_append]

theorem block_length (k : ℕ) (E : Circuit) (j : ℕ) : (block k E j).length = E.size + 2 := by
  simp [block, Circuit.size]

theorem blocks_length (k : ℕ) (E : Circuit) (j : ℕ) : (blocks k E j).length = j * (E.size + 2) := by
  induction j with
  | zero => simp [blocks]
  | succ j ih => rw [blocks_succ, List.length_append, ih, block_length, Nat.succ_mul]

theorem Dc_size (k : ℕ) (E : Circuit) : (Dc k E).size = E.size + k * (E.size + 2) := by
  simp only [Dc, Circuit.size, List.length_append, blocks_length]

theorem off_succ (k s j : ℕ) : off k s (j+1) = off k s j + (s + 2) := by
  simp only [off, Nat.succ_mul]; ring

theorem off_mono {k s i j : ℕ} (h : i < j) : off k s i + s + 2 ≤ off k s j := by
  simp only [off]
  have : (i+1)*(s+2) ≤ j*(s+2) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

theorem rho_lt_off {k s j w : ℕ} (hw : w < 2*k+2) : rho k s j w < off k s j := by
  have h0 : 2*k+2 ≤ off k s j := by simp only [off]; omega
  have hx : ∀ i, i < j → xW k s i < off k s j := fun i hi => by
    have := off_mono (k := k) (s := s) hi; simp only [xW]; omega
  have hz : ∀ i, i < j → zW k s i < off k s j := fun i hi => by
    have := off_mono (k := k) (s := s) hi; simp only [zW]; omega
  unfold rho
  split_ifs <;> first | omega | exact hx _ ‹_› | exact hz _ ‹_›

theorem rho_gate (k s j u : ℕ) : rho k s j (2*k+2+u) = off k s j + u := by
  unfold rho
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

theorem notCount_eq (C : Circuit) : PEqualNP.NotBracket.notCount C =
    (C.gates.filter fun g : Gate => decide (g.op = GateOp.not)).length := rfl

theorem filter_not_ren (ρ : ℕ → ℕ) (gs : List Gate) :
    ((gs.map (ren ρ)).filter fun g : Gate => decide (g.op = GateOp.not)).length =
      (gs.filter fun g : Gate => decide (g.op = GateOp.not)).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : g.op = GateOp.not
    · simp [ren, h, ih]
    · simp [ren, h, ih]

theorem notCount_Dc (k : ℕ) (E : Circuit) (h : PEqualNP.NotBracket.notCount E = 0) :
    PEqualNP.NotBracket.notCount (Dc k E) = k := by
  rw [notCount_eq] at h ⊢
  simp only [Dc, List.filter_append, List.length_append, h, Nat.zero_add]
  have : ∀ j, ((blocks k E j).filter fun g : Gate => decide (g.op = GateOp.not)).length = j := by
    intro j
    induction j with
    | zero => simp [blocks]
    | succ j ih =>
      rw [blocks_succ, List.filter_append, List.length_append, ih]
      simp only [block, List.filter_append, List.length_append, filter_not_ren, h]
      simp
  exact this k

theorem fanInTwo_Dc (k : ℕ) (E : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo E) :
    PEqualNP.MetaComplexity.FanInTwo (Dc k E) := by
  intro g hg
  simp only [Dc, List.mem_append] at hg
  rcases hg with hg | hg
  · exact h g hg
  · simp only [blocks, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨j, _, hg⟩ := hg
    simp only [block, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨g', hg', rfl⟩ | rfl | rfl
    · obtain ⟨h1, h2⟩ := h g' hg'
      exact ⟨h1, by simpa [ren] using h2⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩

theorem RB_of_readsBack (n : ℕ) (C : Circuit) (h : PEqualNP.MetaComplexity.NestedCover.ReadsBack n C) :
    RB n C.gates := h

theorem RB_block (k : ℕ) (E : Circuit) (hE : RB (2*k+2) E.gates) (hout : E.output < 2*k+2+E.size)
    (j : ℕ) (hj : j < k) : RB (off k E.size j) (block k E j) := by
  unfold block
  refine RB_append ?_ ?_
  · intro t ht i hi
    simp only [List.length_map] at ht
    rw [List.getD_eq_getElem _ _ (by simpa using ht)] at hi
    simp only [List.getElem_map, ren, List.mem_map] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    have hw' := hE t ht w (by rw [List.getD_eq_getElem _ _ ht]; exact hw)
    by_cases hlt : w < 2*k+2
    · have := rho_lt_off (k := k) (s := E.size) (j := j) hlt; omega
    · obtain ⟨u, rfl⟩ : ∃ u, w = 2*k+2+u := ⟨w - (2*k+2), by omega⟩
      rw [rho_gate]; omega
  · intro t ht i hi
    simp only [List.length_cons, List.length_nil] at ht
    simp only [List.length_map]
    have hs : E.gates.length = E.size := rfl
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · by_cases hlt : E.output < 2*k+2
        · have := rho_lt_off (k := k) (s := E.size) (j := j) hlt; omega
        · obtain ⟨u, hu⟩ : ∃ u, E.output = 2*k+2+u := ⟨E.output - (2*k+2), by omega⟩
          rw [hu, rho_gate]; omega
      · simp only [off]; omega
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp only [zW]; omega

theorem RB_blocks (k : ℕ) (E : Circuit) (hE : RB (2*k+2) E.gates) (hout : E.output < 2*k+2+E.size) :
    ∀ j ≤ k, RB (2*k+2+E.size) (blocks k E j) := by
  intro j
  induction j with
  | zero => intro _; simp [blocks]; exact RB_nil _
  | succ j ih =>
    intro hj
    rw [blocks_succ]
    refine RB_append (ih (by omega)) ?_
    have := RB_block k E hE hout j (by omega)
    rw [blocks_length]
    have e : 2*k+2+E.size + j*(E.size+2) = off k E.size j := by simp only [off]
    rw [e]; exact this

theorem readsBack_Dc (k : ℕ) (E : Circuit) (hE : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E)
    (hout : E.output < 2*k+2+E.size) : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) (Dc k E) := by
  show RB (2*k+2) (E.gates ++ blocks k E k)
  exact RB_append hE (RB_blocks k E hE hout k le_rfl)

end Aux
end PEqualNP.Outside.L_lib_1481

namespace PEqualNP.Outside.L_lib_1481
namespace Aux

open PEqualNP.CircuitLowerBounds

def word (k : ℕ) (I O : Finset (Fin k)) : List Bool :=
  List.ofFn (fun j : Fin k => decide (j ∈ I)) ++ List.ofFn (fun j : Fin k => decide (j ∈ O)) ++ [false, true]

theorem word_length (k : ℕ) (I O : Finset (Fin k)) : (word k I O).length = 2*k+2 := by
  simp [word]; omega

theorem word_ones (k : ℕ) (I O : Finset (Fin k)) (w : ℕ) (h : w < k) :
    (word k I O).getD w false = decide ((⟨w, h⟩ : Fin k) ∈ I) := by
  unfold word
  rw [List.append_assoc, getD_append_left' _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD, h]

theorem word_zeros (k : ℕ) (I O : Finset (Fin k)) (i : ℕ) (h : i < k) :
    (word k I O).getD (k + i) false = decide ((⟨i, h⟩ : Fin k) ∈ O) := by
  unfold word
  rw [getD_append_left' _ _ _ (by simp; omega)]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, h]

theorem word_false (k : ℕ) (I O : Finset (Fin k)) : (word k I O).getD (2*k) false = false := by
  unfold word
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  have : 2*k - (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++ List.ofFn (fun j : Fin k => decide (j ∈ O))).length = 0 := by
    simp; omega
  rw [this]; rfl

theorem word_true (k : ℕ) (I O : Finset (Fin k)) : (word k I O).getD (2*k+1) false = true := by
  unfold word
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  have : 2*k+1 - (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++ List.ofFn (fun j : Fin k => decide (j ∈ O))).length = 1 := by
    simp; omega
  rw [this]; rfl

def Iset {k : ℕ} (b : List Bool) (j : ℕ) (I : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (i.val < j ∧ b.getD i.val false = false) ∨ (j < i.val ∧ i ∈ I))

def Oset {k : ℕ} (b : List Bool) (j : ℕ) (O : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (i.val < j ∧ b.getD i.val false = true) ∨ (j ≤ i.val ∧ i ∈ O))

def Ev (E : Circuit) (x : List Bool) : Bool := (E.wires x).getD E.output false

def Opb {k : ℕ} (O : Finset (Fin k)) (j : ℕ) : Bool := decide (∃ i ∈ O, i.val = j)

def zbit {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) (b : List Bool) (j : ℕ) : Bool :=
  Ev E (word k (Iset b j I) (Oset b j O)) && Opb O j

def bits {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) : ℕ → List Bool
  | 0 => []
  | j+1 => bits E I O j ++ [zbit E I O (bits E I O j) j]

theorem bits_length {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) (j : ℕ) : (bits E I O j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [bits, ih]

theorem bits_succ_lt {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) (j i : ℕ) (h : i < j) :
    (bits E I O (j+1)).getD i false = (bits E I O j).getD i false := by
  simp only [bits]
  exact getD_append_left' _ _ _ (by rw [bits_length]; exact h)

theorem bits_last {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) (j : ℕ) :
    (bits E I O (j+1)).getD j false = zbit E I O (bits E I O j) j := by
  simp only [bits]
  have := bits_length E I O j
  simp [List.getD, List.getElem?_append_right (by omega : (bits E I O j).length ≤ j), this]

theorem bits_stable {k : ℕ} (E : Circuit) (I O : Finset (Fin k)) (i : ℕ) :
    ∀ m, i < m → (bits E I O m).getD i false = (bits E I O (i+1)).getD i false := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
    · rw [bits_succ_lt _ _ _ _ _ h, ih h]
    · subst h; rfl

theorem getD_foldl_eq_Ev (E : Circuit) (x : List Bool) : (E.gates.foldl stepW x).getD E.output false = Ev E x := rfl

theorem values (k : ℕ) (E : Circuit) (hE : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E)
    (hout : E.output < 2*k+2+E.size) (I O : Finset (Fin k)) :
    ∀ j ≤ k,
      ((E.gates ++ blocks k E j).foldl stepW (word k I O)).length = off k E.size j ∧
      (∀ w < 2*k+2+E.size, ((E.gates ++ blocks k E j).foldl stepW (word k I O)).getD w false =
        (E.gates.foldl stepW (word k I O)).getD w false) ∧
      (∀ i < j, ((E.gates ++ blocks k E j).foldl stepW (word k I O)).getD (zW k E.size i) false =
          (bits E I O j).getD i false ∧
        ((E.gates ++ blocks k E j).foldl stepW (word k I O)).getD (xW k E.size i) false =
          !(bits E I O j).getD i false) := by
  have hs : E.gates.length = E.size := rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp only [blocks, List.range_zero, List.flatMap_nil, List.append_nil]
    refine ⟨?_, by simp, fun i hi => absurd hi (by omega)⟩
    rw [foldl_length, word_length, hs]; simp [off]
  | succ j ih =>
    intro hj
    obtain ⟨hlen, hpre, hzx⟩ := ih (by omega)
    rw [blocks_succ, ← List.append_assoc, List.foldl_append]
    set Wj := (E.gates ++ blocks k E j).foldl stepW (word k I O) with hWj
    set y := word k (Iset (bits E I O j) j I) (Oset (bits E I O j) j O) with hy

    have hin : ∀ w < 2*k+2, Wj.getD (rho k E.size j w) false = y.getD w false := by
      intro w hw
      have base : ∀ v < 2*k+2, Wj.getD v false = (word k I O).getD v false := by
        intro v hv
        rw [hpre v (by omega), foldl_prefix _ _ _ (by rw [word_length]; exact hv)]
      unfold rho
      by_cases h1 : w < k
      · rw [if_pos h1]
        rw [hy, word_ones _ _ _ _ h1]
        by_cases h2 : w < j
        · rw [if_pos h2, (hzx w h2).2]
          simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hb : (bits E I O j).getD w false <;> simp [h2, hb] <;> (intro h; omega)
        · rw [if_neg h2]
          by_cases h3 : w = j
          · rw [if_pos h3, base _ (by omega), word_false]
            symm
            rw [decide_eq_false_iff_not]
            simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · rw [if_neg h3, base _ (by omega), word_ones _ _ _ _ h1]
            simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
            have : j < w := by omega
            simp [this, h2]
      · rw [if_neg h1]
        by_cases h4 : w < 2*k
        · rw [if_pos h4]
          obtain ⟨i, rfl⟩ : ∃ i, w = k + i := ⟨w - k, by omega⟩
          have hik : i < k := by omega
          rw [hy, word_zeros _ _ _ _ hik]
          have e : k + i - k = i := by omega
          rw [e]
          by_cases h5 : i < j
          · rw [if_pos h5, (hzx i h5).1]
            simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hb : (bits E I O j).getD i false <;> simp [h5, hb]
          · rw [if_neg h5, base _ (by omega), word_zeros _ _ _ _ hik]
            simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and]
            have : j ≤ i := by omega
            simp [this, h5]
        · rw [if_neg h4, if_pos hw, base _ hw]
          rcases (by omega : w = 2*k ∨ w = 2*k+1) with rfl | rfl
          · rw [word_false, hy, word_false]
          · rw [word_true, hy, word_true]
    have hlt : ∀ w < 2*k+2, rho k E.size j w < Wj.length := fun w hw => by
      rw [hlen]; exact rho_lt_off hw
    have hgate : ∀ u, rho k E.size j (2*k+2+u) = Wj.length + u := fun u => by rw [hlen, rho_gate]
    have cv := copy_vals (2*k+2) y (by rw [hy, word_length]) (rho k E.size j) E.gates Wj
      (RB_of_readsBack _ _ hE) hlt hin hgate

    unfold block
    rw [List.foldl_append]
    set Cj := (E.gates.map (ren (rho k E.size j))).foldl stepW Wj with hCj
    have lenC : Cj.length = off k E.size j + E.size := by
      rw [hCj, foldl_length, hlen]; simp [hs]
    have outv : Cj.getD (rho k E.size j E.output) false = Ev E y := by
      by_cases ho : E.output < 2*k+2
      · rw [hCj, foldl_prefix _ _ _ (hlt _ ho), hin _ ho]
        unfold Ev
        rw [wires_eq, foldl_prefix _ _ _ (by rw [hy, word_length]; exact ho)]
      · obtain ⟨u, hu⟩ : ∃ u, E.output = 2*k+2+u := ⟨E.output - (2*k+2), by omega⟩
        rw [hu, hgate, hCj, cv u (by omega)]
        unfold Ev; rw [hu]; rfl
    have zv : Cj.getD (k + j) false = Opb O j := by
      rw [hCj, foldl_prefix _ _ _ (by rw [hlen]; simp only [off]; omega), hpre _ (by omega),
        foldl_prefix _ _ _ (by rw [word_length]; omega), word_zeros _ _ _ _ (by omega)]
      simp only [Opb]
      apply decide_eq_decide.2
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨i, hi, hij⟩
        have : i = ⟨j, by omega⟩ := Fin.ext hij
        rw [this] at hi; exact hi
    simp only [List.foldl_cons, List.foldl_nil]
    set A := stepW Cj ⟨GateOp.and, [rho k E.size j E.output, k + j]⟩ with hA
    have lenA : A.length = Cj.length + 1 := by simp [hA, stepW]
    have Av : A.getD Cj.length false = zbit E I O (bits E I O j) j := by
      rw [hA, stepW_last]
      simp only [List.map_cons, List.map_nil, outv, zv, zbit, ← hy]
      simp [GateOp.eval]
    have hoff : 2*k+2+E.size ≤ off k E.size j := by simp only [off]; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [stepW, List.length_append, List.length_singleton, lenA, lenC, off_succ]; omega
    · intro w hw
      rw [stepW_prefix _ _ _ (by omega), hA, stepW_prefix _ _ _ (by omega), hCj,
        foldl_prefix _ _ _ (by rw [hlen]; simp only [off]; omega), hpre w hw]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · have hz : zW k E.size i < Wj.length := by
          rw [hlen]; have := off_mono (k := k) (s := E.size) hi'; simp only [zW]; omega
        have hx : xW k E.size i < Wj.length := by
          rw [hlen]; have := off_mono (k := k) (s := E.size) hi'; simp only [xW]; omega
        rw [bits_succ_lt _ _ _ _ _ hi']
        refine ⟨?_, ?_⟩
        · rw [stepW_prefix _ _ _ (by omega), hA, stepW_prefix _ _ _ (by omega), hCj,
            foldl_prefix _ _ _ hz, (hzx i hi').1]
        · rw [stepW_prefix _ _ _ (by omega), hA, stepW_prefix _ _ _ (by omega), hCj,
            foldl_prefix _ _ _ hx, (hzx i hi').2]
      · rw [bits_last]
        have ez : zW k E.size i = Cj.length := by rw [lenC]; rfl
        have ex : xW k E.size i = A.length := by rw [lenA, lenC]; rfl
        refine ⟨?_, ?_⟩
        · rw [ez, stepW_prefix _ _ _ (by omega), Av]
        · rw [ex, stepW_last]
          simp only [List.map_cons, List.map_nil, ez, Av]
          simp [GateOp.eval]

end Aux
end PEqualNP.Outside.L_lib_1481

namespace PEqualNP.Outside.L_lib_1481
namespace Aux

open PEqualNP.CircuitLowerBounds

def Fits {k : ℕ} (X I O : Finset (Fin k)) : Prop := X ⊆ I ∧ Finset.univ \ X ⊆ O

section comb

variable {k : ℕ} (E : Circuit) (W : Finset (Finset (Fin k))) (I O : Finset (Fin k))

def zz (i : ℕ) : Bool := (bits E I O (i+1)).getD i false

theorem bits_getD (j i : ℕ) (h : i < j) : (bits E I O j).getD i false = zz E I O i :=
  bits_stable E I O i j h

theorem zz_eq (j : ℕ) : zz E I O j = zbit E I O (bits E I O j) j := bits_last E I O j

theorem mem_Iset (j : ℕ) (i : Fin k) :
    i ∈ Iset (bits E I O j) j I ↔ (i.val < j ∧ zz E I O i = false) ∨ (j < i.val ∧ i ∈ I) := by
  simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1, by rw [← bits_getD E I O j _ h1]; exact h2⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1, by rw [bits_getD E I O j _ h1]; exact h2⟩
    · exact Or.inr h

theorem mem_Oset (j : ℕ) (i : Fin k) :
    i ∈ Oset (bits E I O j) j O ↔ (i.val < j ∧ zz E I O i = true) ∨ (j ≤ i.val ∧ i ∈ O) := by
  simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1, by rw [← bits_getD E I O j _ h1]; exact h2⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1, by rw [bits_getD E I O j _ h1]; exact h2⟩
    · exact Or.inr h

def Agree (Y : Finset (Fin k)) (j : ℕ) : Prop := ∀ i : Fin k, i.val < j → (i ∈ Y ↔ zz E I O i = false)

theorem union_univ (hU : I ∪ O = Finset.univ) (j : ℕ) (hj : j < k) (hjO : (⟨j, hj⟩ : Fin k) ∈ O) :
    Iset (bits E I O j) j I ∪ Oset (bits E I O j) j O = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [Finset.mem_union, mem_Iset, mem_Oset]
  rcases lt_trichotomy i.val j with h | h | h
  · cases zz E I O i <;> simp [h]
  · right; right; refine ⟨le_of_eq h.symm, ?_⟩
    have : i = ⟨j, hj⟩ := Fin.ext h
    rw [this]; exact hjO
  · have hi : i ∈ I ∪ O := by rw [hU]; exact Finset.mem_univ _
    rcases Finset.mem_union.1 hi with hi | hi
    · left; right; exact ⟨h, hi⟩
    · right; right; exact ⟨le_of_lt h, hi⟩

theorem fits_step (Y : Finset (Fin k)) (hY : Fits Y I O) (j : ℕ) (hj : j < k) (hag : Agree E I O Y j)
    (hjY : (⟨j, hj⟩ : Fin k) ∉ Y) : Fits Y (Iset (bits E I O j) j I) (Oset (bits E I O j) j O) := by
  constructor
  · intro i hi
    rw [mem_Iset]
    rcases lt_trichotomy i.val j with h | h | h
    · left; exact ⟨h, (hag i h).1 hi⟩
    · exact absurd (show (⟨j, hj⟩ : Fin k) ∈ Y by rw [show (⟨j, hj⟩ : Fin k) = i from Fin.ext h.symm]; exact hi) hjY
    · right; exact ⟨h, hY.1 hi⟩
  · intro i hi
    have hiY : i ∉ Y := (Finset.mem_sdiff.1 hi).2
    rw [mem_Oset]
    rcases lt_trichotomy i.val j with h | h | h
    · left; refine ⟨h, ?_⟩
      have := (hag i h).not.1 hiY
      cases hz : zz E I O i <;> simp_all
    · right; exact ⟨le_of_eq h.symm, hY.2 hi⟩
    · right; exact ⟨le_of_lt h, hY.2 hi⟩

variable (hspec : ∀ I O : Finset (Fin k), I ∪ O = Finset.univ →
    (Ev E (word k I O) = true ↔ ∃ X ∈ W, Fits X I O))
include hspec

theorem zz_true_of (hU : I ∪ O = Finset.univ) (Y : Finset (Fin k)) (hYW : Y ∈ W) (hY : Fits Y I O)
    (j : ℕ) (hj : j < k) (hag : Agree E I O Y j) (hjY : (⟨j, hj⟩ : Fin k) ∉ Y) : zz E I O j = true := by
  have hjO : (⟨j, hj⟩ : Fin k) ∈ O := hY.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjY⟩)
  rw [zz_eq, zbit, Bool.and_eq_true]
  refine ⟨(hspec _ _ (union_univ E I O hU j hj hjO)).2 ⟨Y, hYW, fits_step E I O Y hY j hj hag hjY⟩, ?_⟩
  simp only [Opb, decide_eq_true_eq]
  exact ⟨_, hjO, rfl⟩

theorem inv (hU : I ∪ O = Finset.univ) (hfeas : ∃ Y ∈ W, Fits Y I O) :
    ∀ j ≤ k, ∃ Y ∈ W, Fits Y I O ∧ Agree E I O Y j := by
  intro j
  induction j with
  | zero => intro _; obtain ⟨Y, hYW, hY⟩ := hfeas; exact ⟨Y, hYW, hY, fun i hi => absurd hi (by omega)⟩
  | succ j ih =>
    intro hj
    obtain ⟨Y0, hY0W, hY0, hag0⟩ := ih (by omega)
    have hjk : j < k := by omega
    cases hzb : zz E I O j
    ·
      refine ⟨Y0, hY0W, hY0, ?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
      · exact hag0 i hi'
      · have hiv : i = ⟨j, hjk⟩ := Fin.ext hi'
        subst hiv
        simp only [hzb, iff_true]
        by_contra hn
        have := zz_true_of E W I O hspec hU Y0 hY0W hY0 j hjk hag0 hn
        rw [hzb] at this; exact Bool.false_ne_true this
    ·
      have hz := hzb
      rw [zz_eq, zbit, Bool.and_eq_true] at hz
      obtain ⟨hev, hop⟩ := hz
      simp only [Opb, decide_eq_true_eq] at hop
      obtain ⟨jj, hjjO, hjj⟩ := hop
      have hjjeq : jj = ⟨j, hjk⟩ := Fin.ext hjj
      subst hjjeq
      obtain ⟨Y, hYW, hY1, hY2⟩ := (hspec _ _ (union_univ E I O hU j hjk hjjO)).1 hev
      refine ⟨Y, hYW, ⟨?_, ?_⟩, ?_⟩
      · intro i hi
        rcases (mem_Iset E I O j i).1 (hY1 hi) with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact hY0.1 ((hag0 i h1).2 h2)
        · exact h2
      · intro i hi
        rcases (mem_Oset E I O j i).1 (hY2 hi) with ⟨h1, h2⟩ | ⟨_, h2⟩
        · apply hY0.2
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
          have := (hag0 i h1).1 h
          rw [h2] at this; exact absurd this (by decide)
        · exact h2
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · constructor
          · intro h
            rcases (mem_Iset E I O j i).1 (hY1 h) with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · omega
          · intro h
            by_contra hn
            rcases (mem_Oset E I O j i).1 (hY2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hn⟩)) with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [h2] at h; exact absurd h (by decide)
            · omega
        · have hiv : i = ⟨j, hjk⟩ := Fin.ext hi'
          subst hiv
          simp only [hzb, Bool.true_eq_false, iff_false]
          intro h
          rcases (mem_Iset E I O j _).1 (hY1 h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1

def Xc : Finset (Fin k) := Finset.univ.filter (fun i => zz E I O i.val = false)

theorem chosen (hU : I ∪ O = Finset.univ) (hfeas : ∃ Y ∈ W, Fits Y I O) :
    Xc E I O ∈ W ∧ Fits (Xc E I O) I O ∧
      ∀ Y ∈ W, Fits Y I O → Y ≠ Xc E I O →
        ∃ j : Fin k, j ∉ Xc E I O ∧ j ∈ Y ∧ ∀ i : Fin k, i < j → (i ∈ Xc E I O ↔ i ∈ Y) := by
  obtain ⟨Y, hYW, hY, hag⟩ := inv E W I O hspec hU hfeas k le_rfl
  have hYX : Y = Xc E I O := by
    ext i
    simp only [Xc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hag i i.isLt
  subst hYX
  refine ⟨hYW, hY, ?_⟩
  intro Y hYW' hY' hne
  set X := Xc E I O
  have memX : ∀ i, i ∈ X ↔ zz E I O i.val = false := by
    intro i; simp [X, Xc]
  have hD : ((Y \ X) ∪ (X \ Y)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hn
    exact hne (Finset.Subset.antisymm hn.1 hn.2)
  set j := ((Y \ X) ∪ (X \ Y)).min' hD
  have hjD := Finset.min'_mem _ hD
  have below : ∀ i : Fin k, i < j → (i ∈ X ↔ i ∈ Y) := by
    intro i hi
    have : i ∉ (Y \ X) ∪ (X \ Y) := fun h => absurd (Finset.min'_le _ i h) (not_le.2 hi)
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at this
    exact ⟨fun h => by by_contra hn; exact hn (this.2 h), fun h => this.1 h⟩
  refine ⟨j, ?_, ?_, below⟩
  · intro hjX
    rcases Finset.mem_union.1 hjD with h | h
    · exact (Finset.mem_sdiff.1 h).2 hjX
    · have hjY := (Finset.mem_sdiff.1 h).2
      have hagY : Agree E I O Y j.val := by
        intro i hi
        have := below i hi
        rw [← this, memX]
      have := zz_true_of E W I O hspec hU Y hYW' hY' j.val j.isLt hagY hjY
      rw [(memX j).1 hjX] at this; exact Bool.false_ne_true this
  · rcases Finset.mem_union.1 hjD with h | h
    · exact (Finset.mem_sdiff.1 h).1
    · exfalso
      have hjY := (Finset.mem_sdiff.1 h).2
      have hjX := (Finset.mem_sdiff.1 h).1
      have hagY : Agree E I O Y j.val := by
        intro i hi
        have := below i hi
        rw [← this, memX]
      have := zz_true_of E W I O hspec hU Y hYW' hY' j.val j.isLt hagY hjY
      rw [(memX j).1 hjX] at this; exact Bool.false_ne_true this

end comb

end Aux
end PEqualNP.Outside.L_lib_1481

namespace PEqualNP.Outside.L_lib_1481
namespace Aux

open PEqualNP.CircuitLowerBounds

theorem main (k : ℕ) (W : Finset (Finset (Fin k))) (E : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo E)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) E)
    (hout : E.output < 2*k+2+E.size) (hnot : PEqualNP.NotBracket.notCount E = 0)
    (hspec : ∀ I O : Finset (Fin k), I ∪ O = Finset.univ →
      ((E.wires (word k I O)).getD E.output false = true ↔ ∃ X ∈ W, Fits X I O)) :
    ∃ (D : Circuit) (tap : Fin k → ℕ),
      (PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k+2) D ∧
        D.output < 2*k+2+D.size) ∧
      D.size ≤ (k+1)*E.size+2*k ∧ PEqualNP.NotBracket.notCount D ≤ k ∧
      (∀ j, tap j < 2*k+2+D.size) ∧
      ∀ I O : Finset (Fin k), I ∪ O = Finset.univ →
        ((D.wires (word k I O)).getD D.output false = true ↔ ∃ Y ∈ W, Fits Y I O) ∧
        ((D.wires (word k I O)).getD D.output false = true →
          Finset.univ.filter (fun j : Fin k => (D.wires (word k I O)).getD (tap j) false = true) ∈ W ∧
          Fits (Finset.univ.filter (fun j : Fin k => (D.wires (word k I O)).getD (tap j) false = true)) I O ∧
          ∀ Y ∈ W, Fits Y I O →
            Y ≠ Finset.univ.filter (fun j : Fin k => (D.wires (word k I O)).getD (tap j) false = true) →
            ∃ j : Fin k, j ∉ Finset.univ.filter (fun j : Fin k => (D.wires (word k I O)).getD (tap j) false = true) ∧
              j ∈ Y ∧ ∀ i : Fin k, i < j →
                (i ∈ Finset.univ.filter (fun j : Fin k => (D.wires (word k I O)).getD (tap j) false = true) ↔ i ∈ Y)) := by
  have hspec' : ∀ I O : Finset (Fin k), I ∪ O = Finset.univ →
      (Ev E (word k I O) = true ↔ ∃ X ∈ W, Fits X I O) := hspec
  have hsz := Dc_size k E
  refine ⟨Dc k E, fun j => xW k E.size j.val, ⟨fanInTwo_Dc k E hfan, readsBack_Dc k E hrb hout, ?_⟩,
    ?_, by rw [notCount_Dc k E hnot], ?_, ?_⟩
  · show E.output < 2*k+2+(Dc k E).size
    omega
  · rw [hsz]; nlinarith
  · intro j
    have := off_mono (k := k) (s := E.size) j.isLt
    simp only [xW]
    have e : off k E.size k = 2*k+2+E.size + k*(E.size+2) := rfl
    omega
  · intro I O hU
    obtain ⟨_, hpre, hzx⟩ := values k E hrb hout I O k le_rfl
    have hw : (Dc k E).wires (word k I O) = (E.gates ++ blocks k E k).foldl stepW (word k I O) := rfl
    have hout' : ((Dc k E).wires (word k I O)).getD (Dc k E).output false = Ev E (word k I O) := by
      rw [hw]; exact hpre _ hout
    have hX : Finset.univ.filter (fun j : Fin k => ((Dc k E).wires (word k I O)).getD (xW k E.size j.val) false = true) =
        Xc E I O := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Xc, hw, (hzx j.val j.isLt).2,
        bits_getD E I O k j.val j.isLt]
      simp
    rw [hout', hX]
    refine ⟨hspec' I O hU, fun h => chosen E W I O hspec' hU ((hspec' I O hU).1 h)⟩

end Aux
end PEqualNP.Outside.L_lib_1481

theorem PEqualNP.Outside.L_lib_1481 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
let fits := fun {k : Nat} (X I O : Finset (Fin k)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
∀ (k : Nat) (W : Finset (Finset (Fin k))) (E : PEqualNP.CircuitLowerBounds.Circuit),
  pos (2*k) E →
  (∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
    ((E.wires (word I O)).getD E.output false=true ↔ ∃ X ∈ W, fits X I O)) →
  ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat), valid (2*k) D ∧
    D.size ≤ (k+1)*E.size+2*k ∧ PEqualNP.NotBracket.notCount D ≤ k ∧
    (∀ j, tap j<2*k+2+D.size) ∧
    ∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
      let ws := D.wires (word I O)
      let X := Finset.univ.filter (fun j : Fin k => ws.getD (tap j) false=true)
      (ws.getD D.output false=true ↔ ∃ Y ∈ W, fits Y I O) ∧
      (ws.getD D.output false=true → X ∈ W ∧ fits X I O ∧
        ∀ Y ∈ W, fits Y I O → Y ≠ X →
          ∃ j : Fin k, j ∉ X ∧ j ∈ Y ∧ ∀ i : Fin k, i<j → (i ∈ X ↔ i ∈ Y)) := by
  intro valid pos word fits k W E hpos hspec
  have hword : ∀ (I O : Finset (Fin k)), word I O = PEqualNP.Outside.L_lib_1481.Aux.word k I O := by
    intro I O
    simp only [word, PEqualNP.Outside.L_lib_1481.Aux.word]
    congr 2 <;> congr 1 <;> funext j <;> exact decide_eq_decide.2 Iff.rfl
  have hfits : ∀ (X I O : Finset (Fin k)), fits X I O ↔ PEqualNP.Outside.L_lib_1481.Aux.Fits X I O := by
    intro X I O
    simp only [fits, PEqualNP.Outside.L_lib_1481.Aux.Fits]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => h2 (by simpa using hx)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => h2 (by simpa using hx)⟩
  obtain ⟨⟨hfan, hrb, hout⟩, hnot⟩ := hpos
  have hspec' : ∀ I O : Finset (Fin k), I ∪ O = Finset.univ →
      ((E.wires (PEqualNP.Outside.L_lib_1481.Aux.word k I O)).getD E.output false = true ↔
        ∃ X ∈ W, PEqualNP.Outside.L_lib_1481.Aux.Fits X I O) := by
    intro I O hU
    rw [← hword]
    refine (hspec I O (by ext x; have := Finset.ext_iff.1 hU x; simpa using this)).trans ?_
    simp only [hfits]
  obtain ⟨D, tap, hv, hs, hn, ht, hsem⟩ := PEqualNP.Outside.L_lib_1481.Aux.main k W E hfan hrb hout hnot hspec'
  refine ⟨D, tap, hv, hs, hn, ht, ?_⟩
  intro I O hU
  obtain ⟨h1, h2⟩ := hsem I O (by ext x; have := Finset.ext_iff.1 hU x; simpa using this)
  simp only [hword, hfits]
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h2 h
  have hX : ∀ j : Fin k, (j ∈ Finset.univ.filter (fun j : Fin k =>
      (D.wires (PEqualNP.Outside.L_lib_1481.Aux.word k I O)).getD (tap j) false = true)) ↔
      (D.wires (PEqualNP.Outside.L_lib_1481.Aux.word k I O)).getD (tap j) false = true := by
    intro j; simp
  convert (⟨a1, a2, a3⟩ : _ ∧ _ ∧ _) using 2
