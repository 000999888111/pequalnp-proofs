import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_596_aux

open PEqualNP.CircuitLowerBounds

def Wr (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma Wr_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    Wr (g :: gs) x = Wr gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

lemma Wr_append (gs hs : List Gate) (x : List Bool) : Wr (gs ++ hs) x = Wr hs (Wr gs x) := by
  unfold Wr; rw [List.foldl_append]

lemma Wr_ext (gs : List Gate) : ∀ x : List Bool, ∃ t, Wr gs x = x ++ t := by
  induction gs with
  | nil => intro x; exact ⟨[], by simp [Wr]⟩
  | cons g gs ih =>
    intro x
    obtain ⟨t, ht⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, by rw [Wr_cons, ht]; simp⟩

lemma Wr_length (gs : List Gate) : ∀ x : List Bool, (Wr gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [Wr]
  | cons g gs ih => intro x; rw [Wr_cons, ih]; simp; omega

lemma Wr_prefix (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (Wr gs x).getD i false = x.getD i false := by
  obtain ⟨t, ht⟩ := Wr_ext gs x
  rw [ht, List.getD_append _ _ _ _ hi]

lemma Wr_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ gs[j].inputs, i < x.length + j) :
    (Wr gs x).getD (x.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun i => (Wr gs x).getD i false) := by
  have hsplit : gs = gs.take j ++ (gs[j] :: gs.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen : (Wr (gs.take j) x).length = x.length + j := by
    rw [Wr_length, List.length_take]; omega
  have key : ∀ i, i < x.length + j + 1 →
      (Wr gs x).getD i false =
        (Wr (gs.take j) x ++ [gs[j].op.eval (gs[j].inputs.map fun i => (Wr (gs.take j) x).getD i false)]).getD i false := by
    intro i hi
    conv_lhs => rw [hsplit, Wr_append, Wr_cons]
    apply Wr_prefix
    simp [hlen]; omega
  rw [key _ (by omega)]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hlen, Nat.sub_self, List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [key i (by have := hrb i hi; omega)]
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hrb i hi)]

def sg (b : Bool) : ℤ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]

def chi (N : ℕ) (v : ℕ → Bool) (S : Finset ℕ) : ℤ :=
  ∏ w ∈ Finset.range N, if w ∈ S then sg (v w) else 1

lemma chi_symmDiff (N : ℕ) (v : ℕ → Bool) (S T : Finset ℕ) :
    chi N v (symmDiff S T) = chi N v S * chi N v T := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  simp only [Finset.mem_symmDiff]
  by_cases hS : w ∈ S <;> by_cases hT : w ∈ T <;> simp [hS, hT, sg_sq]

lemma chi_empty (N : ℕ) (v : ℕ → Bool) : chi N v ∅ = 1 := by simp [chi]

lemma chi_single (N : ℕ) (v : ℕ → Bool) (a : ℕ) (ha : a < N) : chi N v {a} = sg (v a) := by
  unfold chi
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr ha) h

lemma chi_erase (N : ℕ) (v : ℕ → Bool) (S : Finset ℕ) (w : ℕ) (hw : w < N) (h : w ∈ S) :
    chi N v S = sg (v w) * chi N v (S.erase w) := by
  have : S = symmDiff {w} (S.erase w) := by
    ext y; by_cases hy : y = w
    · subst hy; simp [Finset.mem_symmDiff, h]
    · simp [Finset.mem_symmDiff, hy]
  conv_lhs => rw [this]
  rw [chi_symmDiff, chi_single N v w hw]

def nl (u00 u01 u10 u11 : Bool) : Bool := xor (xor u00 u01) (xor u10 u11)

def kf (u00 u01 u10 u11 : Bool) : ℤ := if nl u00 u01 u10 u11 then 2 else 1

def ef (u00 u01 u10 u11 : Bool) (α β : Bool) : ℤ :=
  (sg u00 + (if β then -1 else 1) * sg u01 + (if α then -1 else 1) * sg u10 +
    (if α then -1 else 1) * (if β then -1 else 1) * sg u11) / (if nl u00 u01 u10 u11 then 2 else 4)

lemma fourier : ∀ u00 u01 u10 u11 p q : Bool,
    kf u00 u01 u10 u11 * sg (cond p (cond q u11 u10) (cond q u01 u00)) =
      ef u00 u01 u10 u11 false false + ef u00 u01 u10 u11 false true * sg q +
      ef u00 u01 u10 u11 true false * sg p + ef u00 u01 u10 u11 true true * (sg p * sg q) := by
  decide

lemma fourier_l1 : ∀ u00 u01 u10 u11 : Bool,
    |ef u00 u01 u10 u11 false false| + |ef u00 u01 u10 u11 false true| +
      |ef u00 u01 u10 u11 true false| + |ef u00 u01 u10 u11 true true| ≤
      kf u00 u01 u10 u11 * kf u00 u01 u10 u11 := by
  decide

lemma fourier_noq : ∀ u0 u1 : Bool,
    ef u0 u0 u1 u1 false true = 0 ∧ ef u0 u0 u1 u1 true true = 0 ∧ nl u0 u0 u1 u1 = false := by
  decide

lemma fourier_const : ∀ u : Bool, ef u u u u true false = 0 := by decide

def val (N : ℕ) (v : ℕ → Bool) (L : List (ℤ × Finset ℕ)) : ℤ := (L.map (fun t => t.1 * chi N v t.2)).sum

def l1 (L : List (ℤ × Finset ℕ)) : ℤ := (L.map (fun t => |t.1|)).sum

def ga (g : Gate) : ℕ := g.inputs.getD 0 0
def gb (g : Gate) : ℕ := g.inputs.getD 1 0

def gu (g : Gate) (p q : Bool) : Bool :=
  match g.inputs with
  | [] => g.op.eval []
  | [_] => g.op.eval [p]
  | _ => g.op.eval [p, q]

def u00 (g : Gate) := gu g false false
def u01 (g : Gate) := gu g false true
def u10 (g : Gate) := gu g true false
def u11 (g : Gate) := gu g true true

def costF (g : Gate) : Bool := (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true]))

lemma gate_val (g : Gate) (hg : g.inputs.length ≤ 2) (V : ℕ → Bool) :
    g.op.eval (g.inputs.map V) =
      cond (V (ga g)) (cond (V (gb g)) (u11 g) (u10 g)) (cond (V (gb g)) (u01 g) (u00 g)) := by
  unfold ga gb u00 u01 u10 u11 gu
  rcases g with ⟨op, l⟩
  match l, hg with
  | [], _ =>
    dsimp only [List.getD_nil, List.map_nil]
    cases V 0 <;> rfl
  | [a], _ =>
    show op.eval [V a] = cond (V a) (cond (V 0) (op.eval [true]) (op.eval [true]))
      (cond (V 0) (op.eval [false]) (op.eval [false]))
    cases V a <;> cases V 0 <;> rfl
  | [a, b], _ =>
    show op.eval [V a, V b] = cond (V a) (cond (V b) (op.eval [true, true]) (op.eval [true, false]))
      (cond (V b) (op.eval [false, true]) (op.eval [false, false]))
    cases V a <;> cases V b <;> rfl

lemma costF_eq (g : Gate) (hg : g.inputs.length ≤ 2) :
    costF g = nl (u00 g) (u01 g) (u10 g) (u11 g) := by
  unfold costF u00 u01 u10 u11 gu
  rcases g with ⟨op, l⟩
  match l, hg with
  | [], _ => simp [nl]
  | [a], _ => simp [nl]
  | [a, b], _ => simp [nl]

def kg (g : Gate) : ℤ := kf (u00 g) (u01 g) (u10 g) (u11 g)
def eg (g : Gate) (α β : Bool) : ℤ := ef (u00 g) (u01 g) (u10 g) (u11 g) α β

def four (g : Gate) (w : ℕ) (t : (ℤ × Finset ℕ)) : List (ℤ × Finset ℕ) :=
  [(t.1 * eg g false false, t.2.erase w),
   (t.1 * eg g false true, symmDiff (t.2.erase w) {gb g}),
   (t.1 * eg g true false, symmDiff (t.2.erase w) {ga g}),
   (t.1 * eg g true true, symmDiff (t.2.erase w) (symmDiff {ga g} {gb g}))]

def stepL (g : Gate) (w : ℕ) : List (ℤ × Finset ℕ) → List (ℤ × Finset ℕ)
  | [] => []
  | t :: L => (if w ∈ t.2 then four g w t else [(kg g * t.1, t.2)]) ++ stepL g w L

lemma val_cons (N : ℕ) (v : ℕ → Bool) (t : (ℤ × Finset ℕ)) (L : List (ℤ × Finset ℕ)) :
    val N v (t :: L) = t.1 * chi N v t.2 + val N v L := by simp [val]

@[simp] lemma val_nil (N : ℕ) (v : ℕ → Bool) : val N v [] = 0 := by simp [val]

@[simp] lemma l1_nil : l1 [] = 0 := by simp [l1]

lemma val_append (N : ℕ) (v : ℕ → Bool) (L K : List (ℤ × Finset ℕ)) :
    val N v (L ++ K) = val N v L + val N v K := by simp [val]

lemma l1_cons (t : (ℤ × Finset ℕ)) (L : List (ℤ × Finset ℕ)) : l1 (t :: L) = |t.1| + l1 L := by simp [l1]

lemma l1_append (L K : List (ℤ × Finset ℕ)) : l1 (L ++ K) = l1 L + l1 K := by simp [l1]

lemma stepL_val (g : Gate) (w N : ℕ) (v : ℕ → Bool) (hw : w < N) (ha : ga g < N) (hb : gb g < N)
    (hv : v w = cond (v (ga g)) (cond (v (gb g)) (u11 g) (u10 g)) (cond (v (gb g)) (u01 g) (u00 g))) :
    ∀ L, val N v (stepL g w L) = kg g * val N v L := by
  intro L
  induction L with
  | nil => simp [stepL, val]
  | cons t L ih =>
    rw [stepL, val_append, ih, val_cons]
    by_cases h : w ∈ t.2
    · rw [if_pos h]
      have hf := fourier (u00 g) (u01 g) (u10 g) (u11 g) (v (ga g)) (v (gb g))
      rw [← hv] at hf
      simp only [four, val_cons, val_nil, chi_symmDiff,
        chi_single N v _ ha, chi_single N v _ hb]
      rw [chi_erase N v t.2 w hw h]
      unfold kg eg
      linear_combination (-(t.1 * chi N v (t.2.erase w))) * hf
    · rw [if_neg h]
      simp only [val_cons, val_nil]
      ring

lemma stepL_l1 (g : Gate) (w : ℕ) : ∀ L, l1 (stepL g w L) ≤ kg g * kg g * l1 L := by
  have hk : 1 ≤ kg g ∧ kg g ≤ 2 := by
    unfold kg kf; split <;> norm_num
  have he : |eg g false false| + |eg g false true| + |eg g true false| + |eg g true true| ≤
      kg g * kg g := fourier_l1 (u00 g) (u01 g) (u10 g) (u11 g)
  intro L
  induction L with
  | nil => simp [stepL, l1]
  | cons t L ih =>
    rw [stepL, l1_append, l1_cons]
    have hc := abs_nonneg t.1
    by_cases h : w ∈ t.2
    · rw [if_pos h]
      simp only [four, l1_cons, l1_nil, abs_mul]
      have := mul_le_mul_of_nonneg_left he hc
      linarith
    · rw [if_neg h]
      simp only [l1_cons, l1_nil, abs_mul, abs_of_pos (by omega : (0:ℤ) < kg g)]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ kg g) (by linarith : (0:ℤ) ≤ kg g - 1)) hc]

lemma stepL_sub (g : Gate) (w : ℕ)
    (hA : eg g true false ≠ 0 ∨ eg g true true ≠ 0 → ga g < w)
    (hB : eg g false true ≠ 0 ∨ eg g true true ≠ 0 → gb g < w) :
    ∀ L : List (ℤ × Finset ℕ), (∀ t ∈ L, t.1 ≠ 0 → t.2 ⊆ Finset.range (w + 1)) →
      ∀ t ∈ stepL g w L, t.1 ≠ 0 → t.2 ⊆ Finset.range w := by
  have hsd : ∀ A B : Finset ℕ, A ⊆ Finset.range w → B ⊆ Finset.range w →
      symmDiff A B ⊆ Finset.range w := by
    intro A B hA hB y hy
    rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨hy, _⟩ | ⟨hy, _⟩
    · exact hA hy
    · exact hB hy
  have hs1 : ∀ a, a < w → ({a} : Finset ℕ) ⊆ Finset.range w := by
    intro a ha; simpa using ha
  intro L
  induction L with
  | nil => simp [stepL]
  | cons t L ih =>
    intro hL s hs hs0
    rw [stepL, List.mem_append] at hs
    have ht := hL t List.mem_cons_self
    rcases hs with hs | hs
    · by_cases h : w ∈ t.2
      · rw [if_pos h] at hs
        have hE : t.1 ≠ 0 → t.2.erase w ⊆ Finset.range w := by
          intro h0 y hy
          have := ht h0 (Finset.mem_of_mem_erase hy)
          have hne := Finset.ne_of_mem_erase hy
          simp at this ⊢; omega
        simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact hE (left_ne_zero_of_mul hs0)
        · exact hsd _ _ (hE (left_ne_zero_of_mul hs0)) (hs1 _ (hB (Or.inl (right_ne_zero_of_mul hs0))))
        · exact hsd _ _ (hE (left_ne_zero_of_mul hs0)) (hs1 _ (hA (Or.inl (right_ne_zero_of_mul hs0))))
        · exact hsd _ _ (hE (left_ne_zero_of_mul hs0))
            (hsd _ _ (hs1 _ (hA (Or.inr (right_ne_zero_of_mul hs0))))
              (hs1 _ (hB (Or.inr (right_ne_zero_of_mul hs0)))))
      · rw [if_neg h] at hs
        simp only [List.mem_singleton] at hs
        subst hs
        intro y hy
        have := ht (right_ne_zero_of_mul hs0) hy
        have hne : y ≠ w := fun e => h (e ▸ hy)
        simp at this ⊢; omega
    · exact ih (fun t ht' => hL t (List.mem_cons_of_mem _ ht')) s hs hs0

def cost (gs : List Gate) : ℕ := gs.countP costF

lemma kg_pow (g : Gate) (hg : g.inputs.length ≤ 2) : kg g = 2 ^ (if costF g then 1 else 0) := by
  unfold kg kf; rw [costF_eq g hg]; split <;> simp

lemma cost_drop (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    cost (gs.drop j) = cost (gs.drop (j + 1)) + (if costF gs[j] then 1 else 0) := by
  unfold cost; rw [List.drop_eq_getElem_cons hj, List.countP_cons]

lemma ga_mem (g : Gate) : ga g ∈ g.inputs ∨ ga g = 0 := by
  unfold ga; rcases g with ⟨op, l⟩
  match l with
  | [] => right; rfl
  | a :: _ => left; simp

lemma gb_mem (g : Gate) : gb g ∈ g.inputs ∨ gb g = 0 := by
  unfold gb; rcases g with ⟨op, l⟩
  match l with
  | [] => right; rfl
  | [_] => right; rfl
  | _ :: b :: _ => left; simp

lemma gate_support (g : Gate) (hg : g.inputs.length ≤ 2) (B : ℕ) (hin : ∀ i ∈ g.inputs, i < B) :
    (eg g true false ≠ 0 ∨ eg g true true ≠ 0 → ga g < B) ∧
      (eg g false true ≠ 0 ∨ eg g true true ≠ 0 → gb g < B) := by
  rcases g with ⟨op, l⟩
  match l, hg with
  | [], _ =>
    have h1 := fourier_noq (op.eval []) (op.eval [])
    have h2 := fourier_const (op.eval [])
    have e1 : eg ⟨op, []⟩ true false = ef (op.eval []) (op.eval []) (op.eval []) (op.eval []) true false := rfl
    have e2 : eg ⟨op, []⟩ true true = ef (op.eval []) (op.eval []) (op.eval []) (op.eval []) true true := rfl
    have e3 : eg ⟨op, []⟩ false true = ef (op.eval []) (op.eval []) (op.eval []) (op.eval []) false true := rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [e1, e2] at h; exact absurd h (by simp [h1.2.1, h2])
    · rw [e3, e2] at h; exact absurd h (by simp [h1.1, h1.2.1])
  | [a], _ =>
    have h1 := fourier_noq (op.eval [false]) (op.eval [true])
    have e2 : eg ⟨op, [a]⟩ true true = ef (op.eval [false]) (op.eval [false]) (op.eval [true]) (op.eval [true]) true true := rfl
    have e3 : eg ⟨op, [a]⟩ false true = ef (op.eval [false]) (op.eval [false]) (op.eval [true]) (op.eval [true]) false true := rfl
    refine ⟨fun _ => hin a (by simp), fun h => ?_⟩
    rw [e3, e2] at h; exact absurd h (by simp [h1.1, h1.2.1])
  | [a, b], _ =>
    exact ⟨fun _ => hin a (by simp), fun _ => hin b (by simp)⟩

theorem expand (d : ℕ) (C : Circuit)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack d C)
    (hout : C.output < d + C.gates.length) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ L : List (ℤ × Finset ℕ), (∀ t ∈ L, t.1 ≠ 0 → t.2 ⊆ Finset.range d) ∧ l1 L ≤ 4 ^ cost C.gates ∧
      ∀ x : List Bool, x.length = d →
        val (d + C.gates.length) (fun w => (C.wires x).getD w false) L =
          2 ^ cost C.gates * sg (C.eval x) := by
  have main : ∀ m, m ≤ C.gates.length → ∃ L : List (ℤ × Finset ℕ),
      (∀ t ∈ L, t.1 ≠ 0 → t.2 ⊆ Finset.range (d + (C.gates.length - m))) ∧
      l1 L ≤ 4 ^ cost (C.gates.drop (C.gates.length - m)) ∧
      ∀ x : List Bool, x.length = d →
        val (d + C.gates.length) (fun w => (C.wires x).getD w false) L =
          2 ^ cost (C.gates.drop (C.gates.length - m)) * sg (C.eval x) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[(1, {C.output})], ?_, ?_, ?_⟩
      · intro t ht _
        simp only [List.mem_singleton] at ht
        subst ht
        simpa using hout
      · simp [l1, cost]
      · intro x _
        simp [val, cost, chi_single _ _ _ hout, Circuit.eval]
    | succ m ih =>
      intro hm
      obtain ⟨L, hsub, hl1, hval⟩ := ih (by omega)
      have hjl : C.gates.length - (m + 1) < C.gates.length := by omega
      have hj1 : C.gates.length - m = C.gates.length - (m + 1) + 1 := by omega
      rw [hj1] at hsub hl1 hval
      generalize hj : C.gates.length - (m + 1) = j at hjl hsub hl1 hval ⊢
      have hg2 : C.gates[j].inputs.length ≤ 2 := hfan _ (List.getElem_mem _)
      have hrbj : ∀ i ∈ C.gates[j].inputs, i < d + j := by
        intro i hi
        have := hrb j hjl i
        simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem _ _ hjl] at this
        exact this hi
      obtain ⟨hA, hB⟩ := gate_support _ hg2 (d + j) hrbj
      have hN : d + j < d + C.gates.length := by omega
      have ha : ga C.gates[j] < d + C.gates.length := by
        rcases ga_mem C.gates[j] with h | h
        · have := hrbj _ h; omega
        · omega
      have hb : gb C.gates[j] < d + C.gates.length := by
        rcases gb_mem C.gates[j] with h | h
        · have := hrbj _ h; omega
        · omega
      refine ⟨stepL C.gates[j] (d + j) L, stepL_sub _ _ hA hB L ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using hsub
      · rw [cost_drop _ _ hjl]
        have hs := stepL_l1 C.gates[j] (d + j) L
        rw [kg_pow _ hg2] at hs
        have h4 : (0 : ℤ) ≤ 2 ^ (if costF C.gates[j] then 1 else 0) := by positivity
        calc l1 (stepL C.gates[j] (d + j) L)
            ≤ 2 ^ (if costF C.gates[j] then 1 else 0) * 2 ^ (if costF C.gates[j] then 1 else 0) * l1 L := hs
          _ ≤ 2 ^ (if costF C.gates[j] then 1 else 0) * 2 ^ (if costF C.gates[j] then 1 else 0) *
                4 ^ cost (C.gates.drop (j + 1)) := by gcongr
          _ = 4 ^ (cost (C.gates.drop (j + 1)) + if costF C.gates[j] then 1 else 0) := by
                split <;> ring
      · intro x hx
        have hv : (C.wires x).getD (d + j) false =
            cond ((C.wires x).getD (ga C.gates[j]) false)
              (cond ((C.wires x).getD (gb C.gates[j]) false) (u11 C.gates[j]) (u10 C.gates[j]))
              (cond ((C.wires x).getD (gb C.gates[j]) false) (u01 C.gates[j]) (u00 C.gates[j])) := by
          have hgv := gate_val _ hg2 (fun w => (C.wires x).getD w false)
          try simp only at hgv
          rw [← hgv]
          have := Wr_gate C.gates x j hjl (by rw [hx]; exact hrbj)
          rw [hx] at this
          exact this
        rw [stepL_val C.gates[j] (d + j) _ _ hN ha hb hv L, hval x hx, cost_drop _ _ hjl,
          kg_pow _ hg2]
        ring
  obtain ⟨L, h1, h2, h3⟩ := main C.gates.length le_rfl
  simp only [Nat.sub_self, add_zero, List.drop_zero] at h1 h2 h3
  exact ⟨L, h1, h2, h3⟩

theorem hadamardIneq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    B.det ^ 2 ≤ ∏ i, ∑ j, (B i j) ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n)))| ≤
      ∏ i, ‖(WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n))‖ := by
    rw [← ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation).volumeForm_robust'
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    exact Orientation.abs_volumeForm_apply_le _ _
  have h2 : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n))) = B.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have h3 : ∀ i, ‖(WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j, (B i j) ^ 2 := by
    intro i
    rw [EuclideanSpace.real_norm_sq_eq]
  calc B.det ^ 2 = |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n)))| ^ 2 := by
        rw [h2, sq_abs]
    _ ≤ (∏ i, ‖(WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n))‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ∏ i, ∑ j, (B i j) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => h3 i

def chiP {n : ℕ} (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∏ i, if (i, π i) ∈ M then -1 else 1

lemma chiP_symmDiff {n : ℕ} (M M' : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    chiP (symmDiff M M') π = chiP M π * chiP M' π := by
  unfold chiP
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.mem_symmDiff]
  by_cases h1 : (i, π i) ∈ M <;> by_cases h2 : (i, π i) ∈ M' <;> simp [h1, h2]

lemma sg_par {n : ℕ} (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    sg (decide ((Finset.univ.filter (fun i : Fin n => (i, π i) ∈ M)).card % 2 = 1)) = chiP M π := by
  unfold chiP
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin n => (i, π i) ∈ M)).card with h | h <;>
    simp [sg, h]

lemma abs_chiP {n : ℕ} (M : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : |chiP M π| = 1 := by
  unfold chiP; rw [Finset.abs_prod]; apply Finset.prod_eq_one; intro i _; split <;> simp

def Kx {n d : ℕ} (K : Fin d → Finset (Fin n × Fin n)) (k : ℕ) : Finset (Fin n × Fin n) :=
  if h : k < d then K ⟨k, h⟩ else ∅

def ox {d : ℕ} (offset : Fin d → Bool) (k : ℕ) : Bool := if h : k < d then offset ⟨k, h⟩ else false

def maskR {n d : ℕ} (K : Fin d → Finset (Fin n × Fin n)) (T : Finset ℕ) : ℕ → Finset (Fin n × Fin n)
  | 0 => ∅
  | k + 1 => if k ∈ T then symmDiff (maskR K T k) (Kx K k) else maskR K T k

def osign {d : ℕ} (offset : Fin d → Bool) (T : Finset ℕ) : ℤ :=
  ∏ k ∈ Finset.range d, if k ∈ T then sg (ox offset k) else 1

lemma maskR_chi {n d : ℕ} (K : Fin d → Finset (Fin n × Fin n)) (T : Finset ℕ) (π : Equiv.Perm (Fin n)) :
    ∀ k, chiP (maskR K T k) π = ∏ w ∈ Finset.range k, if w ∈ T then chiP (Kx K w) π else 1 := by
  intro k
  induction k with
  | zero => simp [maskR, chiP]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, maskR]
    split
    · rw [chiP_symmDiff]
    · simp

lemma abs_osign {d : ℕ} (offset : Fin d → Bool) (T : Finset ℕ) : |osign offset T| = 1 := by
  unfold osign; rw [Finset.abs_prod]; apply Finset.prod_eq_one; intro k _
  split
  · unfold sg; split <;> simp
  · simp

def xs {n d : ℕ} (K : Fin d → Finset (Fin n × Fin n)) (offset : Fin d → Bool) (π : Equiv.Perm (Fin n)) :
    List Bool :=
  List.ofFn (fun j : Fin d => xor (offset j)
    (decide ((Finset.univ.filter (fun i : Fin n => (i, π i) ∈ K j)).card % 2 = 1)))

lemma xs_length {n d : ℕ} (K : Fin d → Finset (Fin n × Fin n)) (offset : Fin d → Bool)
    (π : Equiv.Perm (Fin n)) : (xs K offset π).length = d := by simp [xs]

lemma chi_conv {n d : ℕ} (C : Circuit) (K : Fin d → Finset (Fin n × Fin n)) (offset : Fin d → Bool)
    (π : Equiv.Perm (Fin n)) (N : ℕ) (hdN : d ≤ N) (T : Finset ℕ) (hT : T ⊆ Finset.range d) :
    chi N (fun w => (C.wires (xs K offset π)).getD w false) T =
      osign offset T * chiP (maskR K T d) π := by
  unfold chi
  rw [← Finset.prod_subset (show Finset.range d ⊆ Finset.range N from fun w hw => by simp at hw ⊢; omega)]
  · rw [maskR_chi, osign, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w hw
    have hwd : w < d := Finset.mem_range.mp hw
    by_cases hwT : w ∈ T
    · simp only [if_pos hwT]
      have hlen := xs_length K offset π
      have : (C.wires (xs K offset π)).getD w false = (xs K offset π).getD w false :=
        Wr_prefix C.gates _ w (by omega)
      rw [this, List.getD_eq_getElem _ _ (by omega)]
      simp only [xs, List.getElem_ofFn, sg_xor, sg_par, ox, Kx, dif_pos hwd]
    · simp [hwT]
  · intro w _ hw
    have : w ∉ T := fun h => hw (hT h)
    simp [this]

lemma list_sum_comm {α β : Type*} (s : Finset α) (g : α → β → ℤ) :
    ∀ L : List β, ∑ M ∈ s, (L.map (g M)).sum = (L.map (fun t => ∑ M ∈ s, g M t)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma list_abs_sum {β : Type*} (f : β → ℤ) :
    ∀ L : List β, |(L.map f).sum| ≤ (L.map (fun t => |f t|)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

lemma list_sum_mul {β : Type*} (f : β → ℤ) (c : ℤ) :
    ∀ L : List β, (L.map f).sum * c = (L.map (fun t => f t * c)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

theorem represent (n d : ℕ) (C : Circuit)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack d C)
    (hout : C.output < d + C.gates.length) (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (K : Fin d → Finset (Fin n × Fin n)) (offset : Fin d → Bool) :
    ∃ a : Finset (Fin n × Fin n) → ℤ, (∑ M, |a M|) ≤ 4 ^ cost C.gates ∧
      ∀ π : Equiv.Perm (Fin n), ∑ M, a M * chiP M π =
        2 ^ cost C.gates * sg (C.eval (xs K offset π)) := by
  obtain ⟨L, hsub, hl1, hval⟩ := expand d C hrb hout hfan
  refine ⟨fun M => (L.map (fun t => if maskR K t.2 d = M then t.1 * osign offset t.2 else 0)).sum,
    ?_, ?_⟩
  · calc ∑ M, |(L.map (fun t => if maskR K t.2 d = M then t.1 * osign offset t.2 else 0)).sum|
        ≤ ∑ M, (L.map (fun t => |if maskR K t.2 d = M then t.1 * osign offset t.2 else 0|)).sum :=
          Finset.sum_le_sum (fun M _ => list_abs_sum _ L)
      _ = (L.map (fun t => ∑ M, |if maskR K t.2 d = M then t.1 * osign offset t.2 else 0|)).sum :=
          list_sum_comm _ _ L
      _ = l1 L := by
          unfold l1
          congr 1
          apply List.map_congr_left
          intro t _
          simp only [apply_ite (fun z : ℤ => |z|), abs_zero, Finset.sum_ite_eq, Finset.mem_univ,
            if_true, abs_mul, abs_osign, mul_one]
      _ ≤ 4 ^ cost C.gates := hl1
  · intro π
    have h1 := hval (xs K offset π) (xs_length K offset π)
    rw [← h1]
    unfold val
    simp_rw [list_sum_mul]
    rw [list_sum_comm]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h0 : t.1 = 0
    · simp [h0]
    · rw [chi_conv C K offset π _ (by omega) t.2 (hsub t ht h0)]
      ring

lemma detExpand {n : ℕ} (M : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℚ) :
    Matrix.det (fun i j => if (i, j) ∈ M then -w (i, j) else w (i, j) : Matrix (Fin n) (Fin n) ℚ) =
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℚ) * ((chiP M π : ℤ) : ℚ) * ∏ i, w (i, π i) := by
  change Matrix.det (Matrix.of fun i j => if (i, j) ∈ M then -w (i, j) else w (i, j)) = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _
  rw [mul_assoc]
  congr 1
  unfold chiP
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  split <;> ring

lemma sign_sg {n : ℕ} (π : Equiv.Perm (Fin n)) (b : Bool) :
    (Equiv.Perm.sign π : ℤ) * sg b = if b = decide ((Equiv.Perm.sign π : ℤ) = -1) then 1 else -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> cases b <;> simp [sg]

lemma hadamard01 {n : ℕ} (M H : Finset (Fin n × Fin n)) :
    (((Matrix.det (fun i j => if (i, j) ∈ M then -(if (i, j) ∈ H then (1 : ℚ) else 0)
        else (if (i, j) ∈ H then (1 : ℚ) else 0) : Matrix (Fin n) (Fin n) ℚ)) : ℚ) : ℝ) ^ 2 ≤
      ∏ i : Fin n, (((Finset.univ.filter (fun j : Fin n => (i, j) ∈ H)).card : ℕ) : ℝ) := by
  set A : Matrix (Fin n) (Fin n) ℚ := fun i j => if (i, j) ∈ M then -(if (i, j) ∈ H then (1 : ℚ) else 0)
        else (if (i, j) ∈ H then (1 : ℚ) else 0)
  have hmap := RingHom.map_det (Rat.castHom ℝ) A
  simp only [Rat.coe_castHom] at hmap
  rw [hmap]
  refine (hadamardIneq _).trans (le_of_eq ?_)
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have hA : ((Rat.castHom ℝ).mapMatrix A) i j = (((if (i, j) ∈ M then -(if (i, j) ∈ H then (1 : ℚ) else 0)
        else (if (i, j) ∈ H then (1 : ℚ) else 0)) : ℚ) : ℝ) := rfl
  rw [hA]
  by_cases h1 : (i, j) ∈ M <;> by_cases h2 : (i, j) ∈ H <;> simp [h1, h2]

lemma cast_prod_nat {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (((∏ i, (f i : ℤ)) : ℤ) : ℝ) = ∏ i, (f i : ℝ) := by push_cast; rfl

lemma final_bound {ι : Type*} [Fintype ι] (s : ℕ) (a : ι → ℤ) (dets : ι → ℚ) (X Dn : ℤ)
    (hD0 : 0 ≤ Dn) (ha : ∑ i, |a i| ≤ 4 ^ s)
    (hX : ∑ i, (a i : ℚ) * dets i = 2 ^ s * (X : ℚ))
    (hdet : ∀ i, ((dets i : ℚ) : ℝ) ^ 2 ≤ (Dn : ℝ)) : X ^ 2 ≤ 4 ^ s * Dn := by
  have hD : (0 : ℝ) ≤ (Dn : ℝ) := by exact_mod_cast hD0
  have hdet' : ∀ i, |((dets i : ℚ) : ℝ)| ≤ Real.sqrt Dn := fun i => Real.abs_le_sqrt (hdet i)
  have hXR : (2 : ℝ) ^ s * (X : ℝ) = ∑ i, (a i : ℝ) * ((dets i : ℚ) : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hX
    push_cast at h
    linarith
  have haR : (∑ i, |(a i : ℝ)|) ≤ 4 ^ s := by
    have h : ((∑ i, |a i| : ℤ) : ℝ) ≤ ((4 ^ s : ℤ) : ℝ) := by exact_mod_cast ha
    push_cast at h
    exact h
  have habs : |(2 : ℝ) ^ s * X| ≤ 4 ^ s * Real.sqrt Dn := by
    rw [hXR]
    calc |∑ i, (a i : ℝ) * ((dets i : ℚ) : ℝ)|
        ≤ ∑ i, |(a i : ℝ) * ((dets i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |(a i : ℝ)| * Real.sqrt Dn := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdet' i) (abs_nonneg _)
      _ = (∑ i, |(a i : ℝ)|) * Real.sqrt Dn := by rw [Finset.sum_mul]
      _ ≤ 4 ^ s * Real.sqrt Dn := mul_le_mul_of_nonneg_right haR (Real.sqrt_nonneg _)
  have hsq : ((2 : ℝ) ^ s * X) ^ 2 ≤ (4 ^ s * Real.sqrt Dn) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hD] at hsq
  have h4 : ((2 : ℝ) ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at hsq
  have hpos : (0 : ℝ) < 4 ^ s := by positivity
  have hfin : (X : ℝ) ^ 2 ≤ 4 ^ s * Dn :=
    le_of_mul_le_mul_left (by nlinarith : (4 : ℝ) ^ s * (X : ℝ) ^ 2 ≤ 4 ^ s * (4 ^ s * Dn)) hpos
  exact_mod_cast hfin

theorem main_std : (let Circ := PEqualNP.CircuitLowerBounds.Circuit
let legal := fun (n : ℕ) (C : Circ) =>
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n + C.size ∧
    ∀ g ∈ C.gates, g.inputs.length ≤ 2
let cost := fun (C : Circ) => C.gates.countP (fun g =>
  (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true])))
∀ (n d : ℕ) (C : Circ), legal d C →
  let I := Fin n
  let E := I × I
  let s := cost C
  ∀ (K : Fin d → Finset E) (offset : Fin d → Bool),
    let T := (Finset.univ : Finset (Equiv.Perm I))
    let neg := fun (π : Equiv.Perm I) =>
      C.eval (List.ofFn (fun j => xor (offset j)
        (decide (((Finset.univ.filter (fun i : I => (i,π i) ∈ K j)).card % 2) = 1))))
    let det := fun (M : Finset E) (w : E → ℚ) =>
      Matrix.det (fun i j => if (i,j) ∈ M then -w (i,j) else w (i,j) : Matrix I I ℚ)
    ∃ a : Finset E → ℤ, (∑ M, (a M).natAbs) ≤ 4^s ∧
      (∀ w : E → ℚ,
        (∑ M, (a M : ℚ) * det M w) = (2 : ℚ)^s *
          ∑ π ∈ T, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) *
            ∏ i, w (i,π i)) ∧
      ∀ H : Finset E,
        let S := T.filter (fun π => ∀ i, (i,π i) ∈ H)
        let G := S.filter (fun π => neg π = decide ((Equiv.Perm.sign π : ℤ) = -1))
        (2*(G.card : ℤ) - (S.card : ℤ))^2 ≤ (4 : ℤ)^s *
          ∏ i : I, (((Finset.univ.filter (fun j : I => (i,j) ∈ H)).card : ℕ) : ℤ)) := by
  intro Circ legal costL n d C hC I E s K offset T neg det
  obtain ⟨hrb, hout, hfan⟩ := hC
  obtain ⟨a, ha1, hrep⟩ := represent n d C hrb hout hfan K offset
  have hs : s = cost C.gates := rfl
  have hid : ∀ w : E → ℚ, (∑ M, (a M : ℚ) * det M w) = (2 : ℚ) ^ s *
      ∑ π ∈ T, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) * ∏ i, w (i, π i) := by
    intro w
    have hdet : ∀ M, det M w = ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℚ) *
        ((chiP M π : ℤ) : ℚ) * ∏ i, w (i, π i) := fun M => detExpand M w
    have hT : T = Finset.univ := rfl
    have hneg : ∀ π, neg π = C.eval (xs K offset π) := fun π => rfl
    simp only [hdet, Finset.mul_sum, hT, hneg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    have h := hrep π
    have hq : (∑ M, (a M : ℚ) * ((chiP M π : ℤ) : ℚ)) =
        (2 : ℚ) ^ cost C.gates * ((sg (C.eval (xs K offset π)) : ℤ) : ℚ) := by
      exact_mod_cast h
    have hsg : ((sg (C.eval (xs K offset π)) : ℤ) : ℚ) = if C.eval (xs K offset π) then -1 else 1 := by
      unfold sg; split <;> simp
    have e : ∀ M, (a M : ℚ) * (((Equiv.Perm.sign π : ℤ) : ℚ) * ((chiP M π : ℤ) : ℚ) * ∏ i, w (i, π i)) =
        (((Equiv.Perm.sign π : ℤ) : ℚ) * ∏ i, w (i, π i)) * ((a M : ℚ) * ((chiP M π : ℤ) : ℚ)) := by
      intro M; ring
    simp_rw [e]
    rw [← Finset.mul_sum, hq, hsg, hs]
    ring
  refine ⟨a, ?_, hid, ?_⟩
  · have hc : ((∑ M, (a M).natAbs : ℕ) : ℤ) = ∑ M, |a M| := by
      push_cast [Int.natCast_natAbs]; rfl
    have h4 : ((∑ M, (a M).natAbs : ℕ) : ℤ) ≤ ((4 ^ s : ℕ) : ℤ) := by
      rw [hc]; push_cast; exact ha1
    exact_mod_cast h4
  · intro H S G
    set wH : E → ℚ := fun e => if e ∈ H then 1 else 0 with hwH
    have hS : S = T.filter (fun π => ∀ i, (i, π i) ∈ H) := rfl
    have hG : G = S.filter (fun π => neg π = decide ((Equiv.Perm.sign π : ℤ) = -1)) := rfl
    have hsum : (∑ π ∈ T, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) * ∏ i, wH (i, π i))
        = ((2 * (G.card : ℤ) - (S.card : ℤ) : ℤ) : ℚ) := by
      have hprod : ∀ π : Equiv.Perm I, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) *
          ∏ i, wH (i, π i) = if (∀ i, (i, π i) ∈ H) then
            ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) else 0 := by
        intro π
        have hb : ∏ i, wH (i, π i) = if (∀ i, (i, π i) ∈ H) then 1 else 0 := by
          simp only [hwH]
          rw [Finset.prod_boole]
          simp
        rw [hb]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun π _ => hprod π), ← Finset.sum_filter, ← hS]
      have hterm : ∀ π : Equiv.Perm I, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) =
          ((if neg π = decide ((Equiv.Perm.sign π : ℤ) = -1) then 1 else -1 : ℤ) : ℚ) := by
        intro π
        rw [← sign_sg π (neg π)]
        unfold sg
        cases neg π <;> simp
      rw [Finset.sum_congr rfl (fun π _ => hterm π), ← Int.cast_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, ← hG]
      have hc := Finset.card_filter_add_card_filter_not
        (s := S) (fun π => neg π = decide ((Equiv.Perm.sign π : ℤ) = -1))
      rw [← hG] at hc
      simp only [nsmul_eq_mul, mul_one, mul_neg]
      omega
    have hX := hid wH
    rw [hsum] at hX
    refine final_bound s a (fun M => det M wH) _ _ (Finset.prod_nonneg (fun i _ => by positivity))
      (by rw [hs]; exact ha1) hX ?_
    intro M
    rw [cast_prod_nat]
    exact hadamard01 M H

end PEqualNP.Outside.L_pcx_596_aux

theorem PEqualNP.Outside.L_pcx_596 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let Circ := PEqualNP.CircuitLowerBounds.Circuit
let legal := fun (n : ℕ) (C : Circ) =>
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n + C.size ∧
    ∀ g ∈ C.gates, g.inputs.length ≤ 2
let cost := fun (C : Circ) => C.gates.countP (fun g =>
  (g.inputs.length == 2) && xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true])))
∀ (n d : ℕ) (C : Circ), legal d C →
  let I := Fin n
  let E := I × I
  let s := cost C
  ∀ (K : Fin d → Finset E) (offset : Fin d → Bool),
    let T := (Finset.univ : Finset (Equiv.Perm I))
    let neg := fun (π : Equiv.Perm I) =>
      C.eval (List.ofFn (fun j => xor (offset j)
        (decide (((Finset.univ.filter (fun i : I => (i,π i) ∈ K j)).card % 2) = 1))))
    let det := fun (M : Finset E) (w : E → ℚ) =>
      Matrix.det (fun i j => if (i,j) ∈ M then -w (i,j) else w (i,j) : Matrix I I ℚ)
    ∃ a : Finset E → ℤ, (∑ M, (a M).natAbs) ≤ 4^s ∧
      (∀ w : E → ℚ,
        (∑ M, (a M : ℚ) * det M w) = (2 : ℚ)^s *
          ∑ π ∈ T, ((Equiv.Perm.sign π : ℤ) : ℚ) * (if neg π then -1 else 1) *
            ∏ i, w (i,π i)) ∧
      ∀ H : Finset E,
        let S := T.filter (fun π => ∀ i, (i,π i) ∈ H)
        let G := S.filter (fun π => neg π = decide ((Equiv.Perm.sign π : ℤ) = -1))
        (2*(G.card : ℤ) - (S.card : ℤ))^2 ≤ (4 : ℤ)^s *
          ∏ i : I, (((Finset.univ.filter (fun j : I => (i,j) ∈ H)).card : ℕ) : ℤ)) := by
  dsimp only
  intro n d C hC K offset
  have hm := PEqualNP.Outside.L_pcx_596_aux.main_std
  dsimp only at hm
  obtain ⟨a, h1, h2, h3⟩ := hm n d C hC K offset
  refine ⟨a, by convert h1, fun w => ?_, fun H => by convert h3 H⟩
  convert h2 w
  congr 1
  funext i j
  split <;> simp_all
