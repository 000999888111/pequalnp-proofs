import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60375

open PEqualNP.CircuitLowerBounds

def tA : Nat := 9
def tB : Nat := 45
def tC : Nat := 49

def ofb (a b c d e f : Bool) : Nat :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat

theorem ofb_lt : ∀ a b c d e f : Bool, ofb a b c d e f < 64 := by decide
theorem ofb_and : ∀ a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool,
    ofb (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) (a4 && b4) (a5 && b5) =
      ofb a0 a1 a2 a3 a4 a5 &&& ofb b0 b1 b2 b3 b4 b5 := by decide +kernel
theorem ofb_or : ∀ a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool,
    ofb (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) (a4 || b4) (a5 || b5) =
      ofb a0 a1 a2 a3 a4 a5 ||| ofb b0 b1 b2 b3 b4 b5 := by decide +kernel
theorem ofb_not : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    ofb (!a0) (!a1) (!a2) (!a3) (!a4) (!a5) = 63 ^^^ ofb a0 a1 a2 a3 a4 a5 := by decide

def orAll (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => orAll f i ||| f i

theorem orAll_bit (f : Nat → Nat) (b : Nat) : ∀ N i, i < N → (f i).testBit b = true →
    (orAll f N).testBit b = true := by
  intro N
  induction N with
  | zero => intro i h; omega
  | succ N ih =>
    intro i hi hb
    simp only [orAll, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Or.inl (ih i h hb)
    · subst h; exact Or.inr hb

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => allBelow f i && f i

theorem allBelow_spec (f : Nat → Bool) : ∀ N i, i < N → allBelow f N = true → f i = true := by
  intro N
  induction N with
  | zero => intro i h; omega
  | succ N ih =>
    intro i hi h
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact ih i h' h.1
    · subst h'; exact h.2

def succM (S : Nat) : Nat :=
  orAll (fun x => if S.testBit x then
    orAll (fun y => if S.testBit y then (1 <<< (x &&& y)) ||| (1 <<< (x ||| y)) else 0) 64 else 0) 64

def notM (S : Nat) : Nat :=
  orAll (fun x => if S.testBit x then 1 <<< (63 ^^^ x) else 0) 64

theorem bit_shift (v : Nat) : (1 <<< v).testBit v = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]

theorem succM_and (S x y : Nat) (hx : x < 64) (hy : y < 64) (hxs : S.testBit x = true)
    (hys : S.testBit y = true) : (succM S).testBit (x &&& y) = true := by
  apply orAll_bit _ _ 64 x hx
  simp only [hxs, ↓reduceIte]
  apply orAll_bit _ _ 64 y hy
  simp only [hys, ↓reduceIte]; rw [Nat.testBit_or, bit_shift]; rfl

theorem succM_or (S x y : Nat) (hx : x < 64) (hy : y < 64) (hxs : S.testBit x = true)
    (hys : S.testBit y = true) : (succM S).testBit (x ||| y) = true := by
  apply orAll_bit _ _ 64 x hx
  simp only [hxs, ↓reduceIte]
  apply orAll_bit _ _ 64 y hy
  simp only [hys, ↓reduceIte]; rw [Nat.testBit_or, bit_shift, Bool.or_true]

theorem notM_bit (S x : Nat) (hx : x < 64) (hxs : S.testBit x = true) :
    (notM S).testBit (63 ^^^ x) = true := by
  apply orAll_bit _ _ 64 x hx
  simp only [hxs, ↓reduceIte]; rw [bit_shift]

def miss (S : Nat) : Nat :=
  (if S.testBit tA then 0 else 1) + (if S.testBit tB then 0 else 1) + (if S.testBit tC then 0 else 1)

theorem ind (S v T : Nat) : (if S.testBit T = true then 0 else 1) ≤
    (if (S ||| 1 <<< v).testBit T = true then 0 else 1) + (if v = T then 1 else 0) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : v = T <;> by_cases hs : S.testBit T = true <;> simp [h, hs]

theorem miss_add (S v : Nat) : miss S ≤ miss (S ||| 1 <<< v) + 1 := by
  have h1 := ind S v tA
  have h2 := ind S v tB
  have h3 := ind S v tC
  have h4 : (if v = tA then 1 else 0) + (if v = tB then 1 else 0) + (if v = tC then 1 else 0) ≤ 1 := by
    unfold tA tB tC; split <;> split <;> split <;> omega
  unfold miss; omega

def safe : Nat → Nat → Nat → Bool
  | 0, _, S => miss S != 0
  | k+1, n, S => miss S != 0 && (decide (k + 1 < miss S) || allBelow (fun v => S.testBit v ||
      ((!(succM S).testBit v || safe k n (S ||| 1 <<< v)) &&
        (n == 0 || !(notM S).testBit v || safe k (n - 1) (S ||| 1 <<< v)))) 64)

theorem safe_miss : ∀ k n S, safe k n S = true → miss S ≠ 0 := by
  intro k n S h
  cases k with
  | zero => simpa [safe] using h
  | succ k => simp only [safe, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1

theorem safe_of_lt : ∀ k n S, k < miss S → safe k n S = true := by
  intro k n S h
  cases k with
  | zero => simp [safe]; omega
  | succ k => simp [safe]; omega

theorem safe_split (k n S : Nat) (h : safe (k+1) n S = true) :
    k + 1 < miss S ∨ allBelow (fun v => S.testBit v ||
      ((!(succM S).testBit v || safe k n (S ||| 1 <<< v)) &&
        (n == 0 || !(notM S).testBit v || safe k (n - 1) (S ||| 1 <<< v)))) 64 = true := by
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem allBelow_mono (f g : Nat → Bool) (h : ∀ i, f i = true → g i = true) :
    ∀ N, allBelow f N = true → allBelow g N = true := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro h'
    simp only [allBelow, Bool.and_eq_true] at h' ⊢
    exact ⟨ih h'.1, h _ h'.2⟩

theorem imp_helper : ∀ (s a b d c1 c2 e1 e2 : Bool), (c1 = true → e1 = true) → (c2 = true → e2 = true) →
    (s || ((!a || c1) && (b || !d || c2))) = true → (s || ((!a || e1) && (b || !d || e2))) = true := by
  decide

def Good (L : List (Nat × Nat × Nat)) : Prop := ∀ x ∈ L, safe x.1 x.2.1 x.2.2 = true

theorem good_nil : Good [] := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons (x : Nat × Nat × Nat) (L : List (Nat × Nat × Nat)) (h : safe x.1 x.2.1 x.2.2 = true)
    (hL : Good L) : Good (x :: L) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hL y hy

def safeC (L : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, S => miss S != 0
  | k+1, n, S => miss S != 0 && (decide (k + 1 < miss S) ||
      L.any (fun x => x.1 == k + 1 && x.2.1 == n && x.2.2 == S) || allBelow (fun v => S.testBit v ||
      ((!(succM S).testBit v || safeC L k n (S ||| 1 <<< v)) &&
        (n == 0 || !(notM S).testBit v || safeC L k (n - 1) (S ||| 1 <<< v)))) 64)

theorem safeC_sound (L : List (Nat × Nat × Nat)) (hL : Good L) :
    ∀ k n S, safeC L k n S = true → safe k n S = true := by
  intro k
  induction k with
  | zero => intro n S h; simpa [safeC, safe] using h
  | succ k ih =>
    intro n S h
    simp only [safeC, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hm, (h | h) | h⟩ := h
    · simp only [safe, Bool.and_eq_true, Bool.or_eq_true]; exact ⟨hm, Or.inl h⟩
    · rw [List.any_eq_true] at h
      obtain ⟨x, hx, he⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have := hL x hx
      rw [h1, h2, h3] at this
      exact this
    · simp only [safe, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨hm, Or.inr ?_⟩
      exact allBelow_mono _ _ (fun v hv => imp_helper _ _ _ _ _ _ _ _ (ih _ _) (ih _ _) hv) 64 h

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def ev (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

def V (w0 w1 w2 w3 w4 w5 : List Bool) (i : Nat) : Nat :=
  ofb (w0.getD i false) (w1.getD i false) (w2.getD i false) (w3.getD i false) (w4.getD i false)
    (w5.getD i false)

def okG (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

def nc (gs : List Gate) : Nat := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

theorem nc_le (g : Gate) (gs : List Gate) : nc gs ≤ nc (g :: gs) := by
  unfold nc PEqualNP.NotBracket.notCount; rw [List.filter_cons]; split <;> simp

theorem nc_not (g : Gate) (gs : List Gate) (h : g.op = GateOp.not) : nc (g :: gs) = nc gs + 1 := by
  unfold nc PEqualNP.NotBracket.notCount; rw [List.filter_cons]; split
  · simp
  · rename_i h'; simp [h] at h'

theorem getD_snoc (w : List Bool) (e : Bool) (i : Nat) :
    (w ++ [e]).getD i false = if i = w.length then e else w.getD i false := by
  rcases Nat.lt_trichotomy i w.length with h | h | h
  · simp only [show ¬ (i = w.length) by omega, ↓reduceIte]; rw [List.getD_append _ _ _ _ h]
  · subst h; simp
  · simp only [show ¬ (i = w.length) by omega, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by omega)]

theorem V_snoc (g : Gate) (w0 w1 w2 w3 w4 w5 : List Bool) (h1 : w1.length = w0.length)
    (h2 : w2.length = w0.length) (h3 : w3.length = w0.length) (h4 : w4.length = w0.length)
    (h5 : w5.length = w0.length) (i : Nat) :
    V (stepW w0 g) (stepW w1 g) (stepW w2 g) (stepW w3 g) (stepW w4 g) (stepW w5 g) i =
      if i = w0.length then ofb (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5)
      else V w0 w1 w2 w3 w4 w5 i := by
  unfold V stepW
  rw [getD_snoc, getD_snoc, getD_snoc, getD_snoc, getD_snoc, getD_snoc, h1, h2, h3, h4, h5]
  split <;> rfl

theorem ev_and1 (i : Nat) (w : List Bool) : ev ⟨GateOp.and, [i]⟩ w = w.getD i false := by
  simp [ev, GateOp.eval]
theorem ev_or1 (i : Nat) (w : List Bool) : ev ⟨GateOp.or, [i]⟩ w = w.getD i false := by
  simp [ev, GateOp.eval]
theorem ev_not1 (i : Nat) (r : List Nat) (w : List Bool) :
    ev ⟨GateOp.not, i :: r⟩ w = !w.getD i false := by
  simp [ev, GateOp.eval]
theorem ev_and2 (i j : Nat) (w : List Bool) :
    ev ⟨GateOp.and, [i, j]⟩ w = (w.getD i false && w.getD j false) := by
  simp [ev, GateOp.eval]
theorem ev_or2 (i j : Nat) (w : List Bool) :
    ev ⟨GateOp.or, [i, j]⟩ w = (w.getD i false || w.getD j false) := by
  simp [ev, GateOp.eval]

theorem cls (g : Gate) (hg : okG g) (w0 w1 w2 w3 w4 w5 : List Bool) (S : Nat)
    (hS : ∀ i, S.testBit (V w0 w1 w2 w3 w4 w5 i) = true) (h0 : S.testBit 0 = true)
    (h63 : S.testBit 63 = true) :
    S.testBit (ofb (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5)) = true ∨
    (succM S).testBit (ofb (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5)) = true ∨
    (g.op = GateOp.not ∧
      (notM S).testBit (ofb (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5)) = true) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen
  match ins, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · left; exact h63
    · left; exact h0
    · left; exact h63
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · left; simp only [ev_and1]; exact hS i
    · left; simp only [ev_or1]; exact hS i
    · right; right; refine ⟨rfl, ?_⟩
      simp only [ev_not1, ofb_not]; exact notM_bit S _ (ofb_lt _ _ _ _ _ _) (hS i)
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · right; left; simp only [ev_and2, ofb_and]
      exact succM_and S _ _ (ofb_lt _ _ _ _ _ _) (ofb_lt _ _ _ _ _ _) (hS i) (hS j)
    · right; left; simp only [ev_or2, ofb_or]
      exact succM_or S _ _ (ofb_lt _ _ _ _ _ _) (ofb_lt _ _ _ _ _ _) (hS i) (hS j)
    · right; right; refine ⟨rfl, ?_⟩
      simp only [ev_not1, ofb_not]; exact notM_bit S _ (ofb_lt _ _ _ _ _ _) (hS i)
  | _ :: _ :: _ :: _, h => simp at h

theorem bitS (S v x : Nat) (h : S.testBit x = true) : (S ||| 1 <<< v).testBit x = true := by
  rw [Nat.testBit_or, h, Bool.true_or]

theorem core : ∀ (gs : List Gate) (w0 w1 w2 w3 w4 w5 : List Bool) (S k n : Nat),
    w1.length = w0.length → w2.length = w0.length → w3.length = w0.length → w4.length = w0.length →
    w5.length = w0.length →
    (∀ i, S.testBit (V w0 w1 w2 w3 w4 w5 i) = true) → S.testBit 0 = true → S.testBit 63 = true →
    safe k n S = true → gs.length ≤ k → nc gs ≤ n → (∀ g ∈ gs, okG g) →
    ∃ S', miss S' ≠ 0 ∧ ∀ i, S'.testBit (V (gs.foldl stepW w0) (gs.foldl stepW w1)
      (gs.foldl stepW w2) (gs.foldl stepW w3) (gs.foldl stepW w4) (gs.foldl stepW w5) i) = true := by
  intro gs
  induction gs with
  | nil =>
    intro w0 w1 w2 w3 w4 w5 S k n _ _ _ _ _ hS _ _ hs _ _ _
    exact ⟨S, safe_miss k n S hs, hS⟩
  | cons g rest ih =>
    intro w0 w1 w2 w3 w4 w5 S k n l1 l2 l3 l4 l5 hS h0 h63 hs hk hn hok
    have hg := hok g (List.mem_cons_self ..)
    have hok' : ∀ g ∈ rest, okG g := fun g' hm => hok g' (List.mem_cons_of_mem _ hm)
    have hnl := nc_le g rest
    simp only [List.length_cons] at hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have L1 : (stepW w1 g).length = (stepW w0 g).length := by simp [stepW, l1]
    have L2 : (stepW w2 g).length = (stepW w0 g).length := by simp [stepW, l2]
    have L3 : (stepW w3 g).length = (stepW w0 g).length := by simp [stepW, l3]
    have L4 : (stepW w4 g).length = (stepW w0 g).length := by simp [stepW, l4]
    have L5 : (stepW w5 g).length = (stepW w0 g).length := by simp [stepW, l5]
    have hc := cls g hg w0 w1 w2 w3 w4 w5 S hS h0 h63
    have hlt := ofb_lt (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5)
    have hV := V_snoc g w0 w1 w2 w3 w4 w5 l1 l2 l3 l4 l5
    generalize ofb (ev g w0) (ev g w1) (ev g w2) (ev g w3) (ev g w4) (ev g w5) = v at hc hlt hV
    simp only [List.foldl_cons]
    have hS1 : ∀ T : Nat, (∀ i, T.testBit (V w0 w1 w2 w3 w4 w5 i) = true) → T.testBit v = true →
        ∀ i, T.testBit (V (stepW w0 g) (stepW w1 g) (stepW w2 g) (stepW w3 g) (stepW w4 g) (stepW w5 g) i) = true := by
      intro T hT hv i
      rw [hV i]
      split
      · exact hv
      · exact hT i
    by_cases hv : S.testBit v = true
    · exact ih _ _ _ _ _ _ S (k' + 1) n L1 L2 L3 L4 L5 (hS1 S hS hv) h0 h63 hs (by omega) (by omega) hok'
    · have hvb : (S ||| 1 <<< v).testBit v = true := by rw [Nat.testBit_or, bit_shift, Bool.or_true]
      have hS' := hS1 (S ||| 1 <<< v) (fun i => bitS _ _ _ (hS i)) hvb
      have h0' := bitS S v 0 h0
      have h63' := bitS S v 63 h63
      rcases safe_split k' n S hs with hm | ha
      · have hm2 := miss_add S v
        exact ih _ _ _ _ _ _ _ k' n L1 L2 L3 L4 L5 hS' h0' h63' (safe_of_lt _ _ _ (by omega))
          (by omega) (by omega) hok'
      · have hb := allBelow_spec _ 64 v hlt ha
        simp only [Bool.eq_false_iff.mpr hv, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hb
        rcases hc with hc | hc | ⟨hgn, hc⟩
        · exact absurd hc hv
        · have hsf : safe k' n (S ||| 1 <<< v) = true := by
            rcases hb.1 with h | h
            · rw [hc] at h; exact absurd h (by decide)
            · exact h
          exact ih _ _ _ _ _ _ _ k' n L1 L2 L3 L4 L5 hS' h0' h63' hsf (by omega) (by omega) hok'
        · have hn := nc_not g rest hgn
          have hsf : safe k' (n - 1) (S ||| 1 <<< v) = true := by
            rcases hb.2 with (h | h) | h
            · omega
            · rw [hc] at h; exact absurd h (by decide)
            · exact h
          exact ih _ _ _ _ _ _ _ k' (n - 1) L1 L2 L3 L4 L5 hS' h0' h63' hsf (by omega) (by omega) hok'

def xs (t : Nat) : List Bool := List.ofFn (fun i : Fin 5 => decide (i.val < t)) ++ [false,true]

def S0 : Nat := 15060318633198616577

theorem xs_len (t : Nat) : (xs t).length = 7 := by simp [xs]

theorem init_ok : ∀ i, S0.testBit (V (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) i) = true := by
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals try decide
  have hd : ∀ t, (xs t).getD (i + 7) false = false := fun t =>
    List.getD_eq_default _ _ (by rw [xs_len]; omega)
  unfold V
  rw [hd, hd, hd, hd, hd, hd]
  decide

def L0 : List (Nat × Nat × Nat) := []

theorem g0 : Good L0 := good_nil

theorem s0 : safeC L0 4 0 15060318633198616591 = true := by decide +kernel

def L1 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616591) :: L0

theorem g1 : Good L1 := good_cons _ _ (safeC_sound L0 g0 4 0 15060318633198616591 s0) g0

theorem s1 : safeC L1 4 0 15060318641788551179 = true := by decide +kernel

def L2 : List (Nat × Nat × Nat) := (4, 0, 15060318641788551179) :: L1

theorem g2 : Good L2 := good_cons _ _ (safeC_sound L1 g1 4 0 15060318641788551179 s1) g1

theorem s2 : safeC L2 4 0 15060318667558354955 = true := by decide +kernel

def L3 : List (Nat × Nat × Nat) := (4, 0, 15060318667558354955) :: L2

theorem g3 : Good L3 := good_cons _ _ (safeC_sound L2 g2 4 0 15060318667558354955 s2) g2

theorem s3 : safeC L3 4 0 15060881583152037899 = true := by decide +kernel

def L4 : List (Nat × Nat × Nat) := (4, 0, 15060881583152037899) :: L3

theorem g4 : Good L4 := good_cons _ _ (safeC_sound L3 g3 4 0 15060881583152037899 s3) g3

theorem s4 : safeC L4 4 0 15062570433012301835 = true := by decide +kernel

def L5 : List (Nat × Nat × Nat) := (4, 0, 15062570433012301835) :: L4

theorem g5 : Good L5 := good_cons _ _ (safeC_sound L4 g4 4 0 15062570433012301835 s4) g4

theorem s5 : safeC L5 4 0 15204433821274472459 = true := by decide +kernel

def L6 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472459) :: L5

theorem g6 : Good L6 := good_cons _ _ (safeC_sound L5 g5 4 0 15204433821274472459 s5) g5

theorem s6 : safeC L6 4 0 15636779385502040075 = true := by decide +kernel

def L7 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040075) :: L6

theorem g7 : Good L7 := good_cons _ _ (safeC_sound L6 g6 4 0 15636779385502040075 s6) g6

theorem s7 : safeC L7 4 0 17366161642412310539 = true := by decide +kernel

def L8 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310539) :: L7

theorem g8 : Good L8 := good_cons _ _ (safeC_sound L7 g7 4 0 17366161642412310539 s7) g7

theorem s8 : safeC L8 5 0 15060318633198616587 = true := by decide +kernel

def L9 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616587) :: L8

theorem g9 : Good L9 := good_cons _ _ (safeC_sound L8 g8 5 0 15060318633198616587 s8) g8

theorem s9 : safeC L9 4 0 15060318633198616723 = true := by decide +kernel

def L10 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616723) :: L9

theorem g10 : Good L10 := good_cons _ _ (safeC_sound L9 g9 4 0 15060318633198616723 s9) g9

theorem s10 : safeC L10 4 0 15060318633198616771 = true := by decide +kernel

def L11 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616771) :: L10

theorem g11 : Good L11 := good_cons _ _ (safeC_sound L10 g10 4 0 15060318633198616771 s10) g10

theorem s11 : safeC L11 4 0 15060318641788551299 = true := by decide +kernel

def L12 : List (Nat × Nat × Nat) := (4, 0, 15060318641788551299) :: L11

theorem g12 : Good L12 := good_cons _ _ (safeC_sound L11 g11 4 0 15060318641788551299 s11) g11

theorem s12 : safeC L12 4 0 15060319182954430595 = true := by decide +kernel

def L13 : List (Nat × Nat × Nat) := (4, 0, 15060319182954430595) :: L12

theorem g13 : Good L13 := good_cons _ _ (safeC_sound L12 g12 4 0 15060319182954430595 s12) g12

theorem s13 : safeC L13 3 0 15060881583152038035 = true := by decide +kernel

def L14 : List (Nat × Nat × Nat) := (3, 0, 15060881583152038035) :: L13

theorem g14 : Good L14 := good_cons _ _ (safeC_sound L13 g13 3 0 15060881583152038035 s13) g13

theorem s14 : safeC L14 3 0 15060881583152038083 = true := by decide +kernel

def L15 : List (Nat × Nat × Nat) := (3, 0, 15060881583152038083) :: L14

theorem g15 : Good L15 := good_cons _ _ (safeC_sound L14 g14 3 0 15060881583152038083 s14) g14

theorem s15 : safeC L15 3 0 15060881591741972611 = true := by decide +kernel

def L16 : List (Nat × Nat × Nat) := (3, 0, 15060881591741972611) :: L15

theorem g16 : Good L16 := good_cons _ _ (safeC_sound L15 g15 3 0 15060881591741972611 s15) g15

theorem s16 : safeC L16 3 0 15060882132907851907 = true := by decide +kernel

def L17 : List (Nat × Nat × Nat) := (3, 0, 15060882132907851907) :: L16

theorem g17 : Good L17 := good_cons _ _ (safeC_sound L16 g16 3 0 15060882132907851907 s16) g16

theorem s17 : safeC L17 3 0 15096910380171001987 = true := by decide +kernel

def L18 : List (Nat × Nat × Nat) := (3, 0, 15096910380171001987) :: L17

theorem g18 : Good L18 := good_cons _ _ (safeC_sound L17 g17 3 0 15096910380171001987 s17) g17

theorem s18 : safeC L18 3 0 15204996771227893891 = true := by decide +kernel

def L19 : List (Nat × Nat × Nat) := (3, 0, 15204996771227893891) :: L18

theorem g19 : Good L19 := good_cons _ _ (safeC_sound L18 g18 3 0 15204996771227893891 s18) g18

theorem s19 : safeC L19 3 0 17366724592365731971 = true := by decide +kernel

def L20 : List (Nat × Nat × Nat) := (3, 0, 17366724592365731971) :: L19

theorem g20 : Good L20 := good_cons _ _ (safeC_sound L19 g19 3 0 17366724592365731971 s19) g19

theorem s20 : safeC L20 4 0 15060881583152038019 = true := by decide +kernel

def L21 : List (Nat × Nat × Nat) := (4, 0, 15060881583152038019) :: L20

theorem g21 : Good L21 := good_cons _ _ (safeC_sound L20 g20 4 0 15060881583152038019 s20) g20

theorem s21 : safeC L21 4 0 15096347430217580675 = true := by decide +kernel

def L22 : List (Nat × Nat × Nat) := (4, 0, 15096347430217580675) :: L21

theorem g22 : Good L22 := good_cons _ _ (safeC_sound L21 g21 4 0 15096347430217580675 s21) g21

theorem s22 : safeC L22 4 0 15204433821274472579 = true := by decide +kernel

def L23 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472579) :: L22

theorem g23 : Good L23 := good_cons _ _ (safeC_sound L22 g22 4 0 15204433821274472579 s22) g22

theorem s23 : safeC L23 4 0 17366161642412310659 = true := by decide +kernel

def L24 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310659) :: L23

theorem g24 : Good L24 := good_cons _ _ (safeC_sound L23 g23 4 0 17366161642412310659 s23) g23

theorem s24 : safeC L24 5 0 15060318633198616707 = true := by decide +kernel

def L25 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616707) :: L24

theorem g25 : Good L25 := good_cons _ _ (safeC_sound L24 g24 5 0 15060318633198616707 s24) g24

theorem s25 : safeC L25 3 0 15060318633198650115 = true := by decide +kernel

def L26 : List (Nat × Nat × Nat) := (3, 0, 15060318633198650115) :: L25

theorem g26 : Good L26 := good_cons _ _ (safeC_sound L25 g25 3 0 15060318633198650115 s25) g25

theorem s26 : safeC L26 3 0 15060318633198653699 = true := by decide +kernel

def L27 : List (Nat × Nat × Nat) := (3, 0, 15060318633198653699) :: L26

theorem g27 : Good L27 := good_cons _ _ (safeC_sound L26 g26 3 0 15060318633198653699 s26) g26

theorem s27 : safeC L27 3 0 15060318633198665987 = true := by decide +kernel

def L28 : List (Nat × Nat × Nat) := (3, 0, 15060318633198665987) :: L27

theorem g28 : Good L28 := good_cons _ _ (safeC_sound L27 g27 3 0 15060318633198665987 s27) g27

theorem s28 : safeC L28 3 0 15060318641788584195 = true := by decide +kernel

def L29 : List (Nat × Nat × Nat) := (3, 0, 15060318641788584195) :: L28

theorem g29 : Good L29 := good_cons _ _ (safeC_sound L28 g28 3 0 15060318641788584195 s28) g28

theorem s29 : safeC L29 3 0 15060319732710277379 = true := by decide +kernel

def L30 : List (Nat × Nat × Nat) := (3, 0, 15060319732710277379) :: L29

theorem g30 : Good L30 := good_cons _ _ (safeC_sound L29 g29 3 0 15060319732710277379 s29) g29

theorem s30 : safeC L30 3 0 15060459370687004931 = true := by decide +kernel

def L31 : List (Nat × Nat × Nat) := (3, 0, 15060459370687004931) :: L30

theorem g31 : Good L31 := good_cons _ _ (safeC_sound L30 g30 3 0 15060459370687004931 s30) g30

theorem s31 : safeC L31 3 0 15060881583152070915 = true := by decide +kernel

def L32 : List (Nat × Nat × Nat) := (3, 0, 15060881583152070915) :: L31

theorem g32 : Good L32 := good_cons _ _ (safeC_sound L31 g31 3 0 15060881583152070915 s31) g31

theorem s32 : safeC L32 3 0 15204433821274505475 = true := by decide +kernel

def L33 : List (Nat × Nat × Nat) := (3, 0, 15204433821274505475) :: L32

theorem g33 : Good L33 := good_cons _ _ (safeC_sound L32 g32 3 0 15204433821274505475 s32) g32

theorem s33 : safeC L33 3 0 17366161642412343555 = true := by decide +kernel

def L34 : List (Nat × Nat × Nat) := (3, 0, 17366161642412343555) :: L33

theorem g34 : Good L34 := good_cons _ _ (safeC_sound L33 g33 3 0 17366161642412343555 s33) g33

theorem s34 : safeC L34 4 0 15060318633198649603 = true := by decide +kernel

def L35 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649603) :: L34

theorem g35 : Good L35 := good_cons _ _ (safeC_sound L34 g34 4 0 15060318633198649603 s34) g34

theorem s35 : safeC L35 4 0 15060318633198653443 = true := by decide +kernel

def L36 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653443) :: L35

theorem g36 : Good L36 := good_cons _ _ (safeC_sound L35 g35 4 0 15060318633198653443 s35) g35

theorem s36 : safeC L36 4 0 15060318633198665731 = true := by decide +kernel

def L37 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665731) :: L36

theorem g37 : Good L37 := good_cons _ _ (safeC_sound L36 g36 4 0 15060318633198665731 s36) g36

theorem s37 : safeC L37 4 0 15060318641788583939 = true := by decide +kernel

def L38 : List (Nat × Nat × Nat) := (4, 0, 15060318641788583939) :: L37

theorem g38 : Good L38 := good_cons _ _ (safeC_sound L37 g37 4 0 15060318641788583939 s37) g37

theorem s38 : safeC L38 4 0 15060459370687004675 = true := by decide +kernel

def L39 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004675) :: L38

theorem g39 : Good L39 := good_cons _ _ (safeC_sound L38 g38 4 0 15060459370687004675 s38) g38

theorem s39 : safeC L39 3 0 15060881583152074755 = true := by decide +kernel

def L40 : List (Nat × Nat × Nat) := (3, 0, 15060881583152074755) :: L39

theorem g40 : Good L40 := good_cons _ _ (safeC_sound L39 g39 3 0 15060881583152074755 s39) g39

theorem s40 : safeC L40 3 0 15060881583152087043 = true := by decide +kernel

def L41 : List (Nat × Nat × Nat) := (3, 0, 15060881583152087043) :: L40

theorem g41 : Good L41 := good_cons _ _ (safeC_sound L40 g40 3 0 15060881583152087043 s40) g40

theorem s41 : safeC L41 3 0 15060881591742005251 = true := by decide +kernel

def L42 : List (Nat × Nat × Nat) := (3, 0, 15060881591742005251) :: L41

theorem g42 : Good L42 := good_cons _ _ (safeC_sound L41 g41 3 0 15060881591742005251 s41) g41

theorem s42 : safeC L42 3 0 15061022320640425987 = true := by decide +kernel

def L43 : List (Nat × Nat × Nat) := (3, 0, 15061022320640425987) :: L42

theorem g43 : Good L43 := good_cons _ _ (safeC_sound L42 g42 3 0 15061022320640425987 s42) g42

theorem s43 : safeC L43 3 0 15204996771227926531 = true := by decide +kernel

def L44 : List (Nat × Nat × Nat) := (3, 0, 15204996771227926531) :: L43

theorem g44 : Good L44 := good_cons _ _ (safeC_sound L43 g43 3 0 15204996771227926531 s43) g43

theorem s44 : safeC L44 3 0 17366724592365764611 = true := by decide +kernel

def L45 : List (Nat × Nat × Nat) := (3, 0, 17366724592365764611) :: L44

theorem g45 : Good L45 := good_cons _ _ (safeC_sound L44 g44 3 0 17366724592365764611 s44) g44

theorem s45 : safeC L45 4 0 15060881583152070659 = true := by decide +kernel

def L46 : List (Nat × Nat × Nat) := (4, 0, 15060881583152070659) :: L45

theorem g46 : Good L46 := good_cons _ _ (safeC_sound L45 g45 4 0 15060881583152070659 s45) g45

theorem s46 : safeC L46 4 0 15204433821274505219 = true := by decide +kernel

def L47 : List (Nat × Nat × Nat) := (4, 0, 15204433821274505219) :: L46

theorem g47 : Good L47 := good_cons _ _ (safeC_sound L46 g46 4 0 15204433821274505219 s46) g46

theorem s47 : safeC L47 4 0 17366161642412343299 = true := by decide +kernel

def L48 : List (Nat × Nat × Nat) := (4, 0, 17366161642412343299) :: L47

theorem g48 : Good L48 := good_cons _ _ (safeC_sound L47 g47 4 0 17366161642412343299 s47) g47

theorem s48 : safeC L48 5 0 15060318633198649347 = true := by decide +kernel

def L49 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649347) :: L48

theorem g49 : Good L49 := good_cons _ _ (safeC_sound L48 g48 5 0 15060318633198649347 s48) g48

theorem s49 : safeC L49 4 0 15060318635346165763 = true := by decide +kernel

def L50 : List (Nat × Nat × Nat) := (4, 0, 15060318635346165763) :: L49

theorem g50 : Good L50 := good_cons _ _ (safeC_sound L49 g49 4 0 15060318635346165763 s49) g49

theorem s50 : safeC L50 4 0 15060318635362877443 = true := by decide +kernel

def L51 : List (Nat × Nat × Nat) := (4, 0, 15060318635362877443) :: L50

theorem g51 : Good L51 := good_cons _ _ (safeC_sound L50 g50 4 0 15060318635362877443 s50) g50

theorem s51 : safeC L51 4 0 15060318635614535683 = true := by decide +kernel

def L52 : List (Nat × Nat × Nat) := (4, 0, 15060318635614535683) :: L51

theorem g52 : Good L52 := good_cons _ _ (safeC_sound L51 g51 4 0 15060318635614535683 s51) g51

theorem s52 : safeC L52 4 0 15060318636419842051 = true := by decide +kernel

def L53 : List (Nat × Nat × Nat) := (4, 0, 15060318636419842051) :: L52

theorem g53 : Good L53 := good_cons _ _ (safeC_sound L52 g52 4 0 15060318636419842051 s52) g52

theorem s53 : safeC L53 4 0 15060318643936034819 = true := by decide +kernel

def L54 : List (Nat × Nat × Nat) := (4, 0, 15060318643936034819) :: L53

theorem g54 : Good L54 := good_cons _ _ (safeC_sound L53 g53 4 0 15060318643936034819 s53) g53

theorem s54 : safeC L54 3 0 15060881585299587075 = true := by decide +kernel

def L55 : List (Nat × Nat × Nat) := (3, 0, 15060881585299587075) :: L54

theorem g55 : Good L55 := good_cons _ _ (safeC_sound L54 g54 3 0 15060881585299587075 s54) g54

theorem s55 : safeC L55 3 0 15060881585299652611 = true := by decide +kernel

def L56 : List (Nat × Nat × Nat) := (3, 0, 15060881585299652611) :: L55

theorem g56 : Good L56 := good_cons _ _ (safeC_sound L55 g55 3 0 15060881585299652611 s55) g55

theorem s56 : safeC L56 3 0 15060881585316298755 = true := by decide +kernel

def L57 : List (Nat × Nat × Nat) := (3, 0, 15060881585316298755) :: L56

theorem g57 : Good L57 := good_cons _ _ (safeC_sound L56 g56 3 0 15060881585316298755 s56) g56

theorem s57 : safeC L57 3 0 15060881585567956995 = true := by decide +kernel

def L58 : List (Nat × Nat × Nat) := (3, 0, 15060881585567956995) :: L57

theorem g58 : Good L58 := good_cons _ _ (safeC_sound L57 g57 3 0 15060881585567956995 s57) g57

theorem s58 : safeC L58 3 0 15060881586373263363 = true := by decide +kernel

def L59 : List (Nat × Nat × Nat) := (3, 0, 15060881586373263363) :: L58

theorem g59 : Good L59 := good_cons _ _ (safeC_sound L58 g58 3 0 15060881586373263363 s58) g58

theorem s59 : safeC L59 3 0 15060881593889456131 = true := by decide +kernel

def L60 : List (Nat × Nat × Nat) := (3, 0, 15060881593889456131) :: L59

theorem g60 : Good L60 := good_cons _ _ (safeC_sound L59 g59 3 0 15060881593889456131 s59) g59

theorem s60 : safeC L60 3 0 15204996773375377411 = true := by decide +kernel

def L61 : List (Nat × Nat × Nat) := (3, 0, 15204996773375377411) :: L60

theorem g61 : Good L61 := good_cons _ _ (safeC_sound L60 g60 3 0 15204996773375377411 s60) g60

theorem s61 : safeC L61 3 0 17366724594513215491 = true := by decide +kernel

def L62 : List (Nat × Nat × Nat) := (3, 0, 17366724594513215491) :: L61

theorem g62 : Good L62 := good_cons _ _ (safeC_sound L61 g61 3 0 17366724594513215491 s61) g61

theorem s62 : safeC L62 4 0 15060881585299521539 = true := by decide +kernel

def L63 : List (Nat × Nat × Nat) := (4, 0, 15060881585299521539) :: L62

theorem g63 : Good L63 := good_cons _ _ (safeC_sound L62 g62 4 0 15060881585299521539 s62) g62

theorem s63 : safeC L63 4 0 15204433823421956099 = true := by decide +kernel

def L64 : List (Nat × Nat × Nat) := (4, 0, 15204433823421956099) :: L63

theorem g64 : Good L64 := good_cons _ _ (safeC_sound L63 g63 4 0 15204433823421956099 s63) g63

theorem s64 : safeC L64 4 0 17366161644559794179 = true := by decide +kernel

def L65 : List (Nat × Nat × Nat) := (4, 0, 17366161644559794179) :: L64

theorem g65 : Good L65 := good_cons _ _ (safeC_sound L64 g64 4 0 17366161644559794179 s64) g64

theorem s65 : safeC L65 5 0 15060318635346100227 = true := by decide +kernel

def L66 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100227) :: L65

theorem g66 : Good L66 := good_cons _ _ (safeC_sound L65 g65 5 0 15060318635346100227 s65) g65

theorem s66 : safeC L66 4 0 15060318642862292995 = true := by decide +kernel

def L67 : List (Nat × Nat × Nat) := (4, 0, 15060318642862292995) :: L66

theorem g67 : Good L67 := good_cons _ _ (safeC_sound L66 g66 4 0 15060318642862292995 s66) g66

theorem s67 : safeC L67 4 1 15060881591741972483 = true := by decide +kernel

def L68 : List (Nat × Nat × Nat) := (4, 1, 15060881591741972483) :: L67

theorem g68 : Good L68 := good_cons _ _ (safeC_sound L67 g67 4 1 15060881591741972483 s67) g67

theorem s68 : safeC L68 4 1 15204433829864407043 = true := by decide +kernel

def L69 : List (Nat × Nat × Nat) := (4, 1, 15204433829864407043) :: L68

theorem g69 : Good L69 := good_cons _ _ (safeC_sound L68 g68 4 1 15204433829864407043 s68) g68

theorem s69 : safeC L69 4 1 17366161651002245123 = true := by decide +kernel

def L70 : List (Nat × Nat × Nat) := (4, 1, 17366161651002245123) :: L69

theorem g70 : Good L70 := good_cons _ _ (safeC_sound L69 g69 4 1 17366161651002245123 s69) g69

theorem s70 : safeC L70 5 1 15060318641788551171 = true := by decide +kernel

def L71 : List (Nat × Nat × Nat) := (5, 1, 15060318641788551171) :: L70

theorem g71 : Good L71 := good_cons _ _ (safeC_sound L70 g70 5 1 15060318641788551171 s70) g70

theorem s71 : safeC L71 3 0 15060881583152054531 = true := by decide +kernel

def L72 : List (Nat × Nat × Nat) := (3, 0, 15060881583152054531) :: L71

theorem g72 : Good L72 := good_cons _ _ (safeC_sound L71 g71 3 0 15060881583152054531 s71) g71

theorem s72 : safeC L72 3 0 15060881583152058371 = true := by decide +kernel

def L73 : List (Nat × Nat × Nat) := (3, 0, 15060881583152058371) :: L72

theorem g73 : Good L73 := good_cons _ _ (safeC_sound L72 g72 3 0 15060881583152058371 s72) g72

theorem s73 : safeC L73 3 0 15060881591741988867 = true := by decide +kernel

def L74 : List (Nat × Nat × Nat) := (3, 0, 15060881591741988867) :: L73

theorem g74 : Good L74 := good_cons _ _ (safeC_sound L73 g73 3 0 15060881591741988867 s73) g73

theorem s74 : safeC L74 3 0 15060951951896231939 = true := by decide +kernel

def L75 : List (Nat × Nat × Nat) := (3, 0, 15060951951896231939) :: L74

theorem g75 : Good L75 := good_cons _ _ (safeC_sound L74 g74 3 0 15060951951896231939 s74) g74

theorem s75 : safeC L75 3 0 15204996771227910147 = true := by decide +kernel

def L76 : List (Nat × Nat × Nat) := (3, 0, 15204996771227910147) :: L75

theorem g76 : Good L76 := good_cons _ _ (safeC_sound L75 g75 3 0 15204996771227910147 s75) g75

theorem s76 : safeC L76 3 0 17366724592365748227 = true := by decide +kernel

def L77 : List (Nat × Nat × Nat) := (3, 0, 17366724592365748227) :: L76

theorem g77 : Good L77 := good_cons _ _ (safeC_sound L76 g76 3 0 17366724592365748227 s76) g76

theorem s77 : safeC L77 4 0 15060881583152054275 = true := by decide +kernel

def L78 : List (Nat × Nat × Nat) := (4, 0, 15060881583152054275) :: L77

theorem g78 : Good L78 := good_cons _ _ (safeC_sound L77 g77 4 0 15060881583152054275 s77) g77

theorem s78 : safeC L78 4 1 15204996771227893763 = true := by decide +kernel

def L79 : List (Nat × Nat × Nat) := (4, 1, 15204996771227893763) :: L78

theorem g79 : Good L79 := good_cons _ _ (safeC_sound L78 g78 4 1 15204996771227893763 s78) g78

theorem s79 : safeC L79 4 1 17366724592365731843 = true := by decide +kernel

def L80 : List (Nat × Nat × Nat) := (4, 1, 17366724592365731843) :: L79

theorem g80 : Good L80 := good_cons _ _ (safeC_sound L79 g79 4 1 17366724592365731843 s79) g79

theorem s80 : safeC L80 5 1 15060881583152037891 = true := by decide +kernel

def L81 : List (Nat × Nat × Nat) := (5, 1, 15060881583152037891) :: L80

theorem g81 : Good L81 := good_cons _ _ (safeC_sound L80 g80 5 1 15060881583152037891 s80) g80

theorem s81 : safeC L81 5 1 15204433821274472451 = true := by decide +kernel

def L82 : List (Nat × Nat × Nat) := (5, 1, 15204433821274472451) :: L81

theorem g82 : Good L82 := good_cons _ _ (safeC_sound L81 g81 5 1 15204433821274472451 s81) g81

theorem s82 : safeC L82 5 1 17366161642412310531 = true := by decide +kernel

def L83 : List (Nat × Nat × Nat) := (5, 1, 17366161642412310531) :: L82

theorem g83 : Good L83 := good_cons _ _ (safeC_sound L82 g82 5 1 17366161642412310531 s82) g82

theorem s83 : safeC L83 6 1 15060318633198616579 = true := by decide +kernel

def L84 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616579) :: L83

theorem g84 : Good L84 := good_cons _ _ (safeC_sound L83 g83 6 1 15060318633198616579 s83) g83

theorem s84 : safeC L84 4 0 15060318633198616717 = true := by decide +kernel

def L85 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616717) :: L84

theorem g85 : Good L85 := good_cons _ _ (safeC_sound L84 g84 4 0 15060318633198616717 s84) g84

theorem s85 : safeC L85 4 0 15060318633198649357 = true := by decide +kernel

def L86 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649357) :: L85

theorem g86 : Good L86 := good_cons _ _ (safeC_sound L85 g85 4 0 15060318633198649357 s85) g85

theorem s86 : safeC L86 4 0 15060318635346100237 = true := by decide +kernel

def L87 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100237) :: L86

theorem g87 : Good L87 := good_cons _ _ (safeC_sound L86 g86 4 0 15060318635346100237 s86) g86

theorem s87 : safeC L87 4 1 15060318650378485773 = true := by decide +kernel

def L88 : List (Nat × Nat × Nat) := (4, 1, 15060318650378485773) :: L87

theorem g88 : Good L88 := good_cons _ _ (safeC_sound L87 g87 4 1 15060318650378485773 s87) g87

theorem s88 : safeC L88 4 1 15060318667558354957 = true := by decide +kernel

def L89 : List (Nat × Nat × Nat) := (4, 1, 15060318667558354957) :: L88

theorem g89 : Good L89 := good_cons _ _ (safeC_sound L88 g88 4 1 15060318667558354957 s88) g88

theorem s89 : safeC L89 4 1 15061444533105459213 = true := by decide +kernel

def L90 : List (Nat × Nat × Nat) := (4, 1, 15061444533105459213) :: L89

theorem g90 : Good L90 := good_cons _ _ (safeC_sound L89 g89 4 1 15061444533105459213 s89) g89

theorem s90 : safeC L90 4 1 15062570433012301837 = true := by decide +kernel

def L91 : List (Nat × Nat × Nat) := (4, 1, 15062570433012301837) :: L90

theorem g91 : Good L91 := good_cons _ _ (safeC_sound L90 g90 4 1 15062570433012301837 s90) g90

theorem s91 : safeC L91 4 1 15348549009350328333 = true := by decide +kernel

def L92 : List (Nat × Nat × Nat) := (4, 1, 15348549009350328333) :: L91

theorem g92 : Good L92 := good_cons _ _ (safeC_sound L91 g91 4 1 15348549009350328333 s91) g91

theorem s92 : safeC L92 4 1 15636779385502040077 = true := by decide +kernel

def L93 : List (Nat × Nat × Nat) := (4, 1, 15636779385502040077) :: L92

theorem g93 : Good L93 := good_cons _ _ (safeC_sound L92 g92 4 1 15636779385502040077 s92) g92

theorem s93 : safeC L93 4 0 17366161642412310541 = true := by decide +kernel

def L94 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310541) :: L93

theorem g94 : Good L94 := good_cons _ _ (safeC_sound L93 g93 4 0 17366161642412310541 s93) g93

theorem s94 : safeC L94 5 1 15060318633198616589 = true := by decide +kernel

def L95 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616589) :: L94

theorem g95 : Good L95 := good_cons _ _ (safeC_sound L94 g94 5 1 15060318633198616589 s94) g94

theorem s95 : safeC L95 4 0 15060318633198616729 = true := by decide +kernel

def L96 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616729) :: L95

theorem g96 : Good L96 := good_cons _ _ (safeC_sound L95 g95 4 0 15060318633198616729 s95) g95

theorem s96 : safeC L96 4 0 15060318633198616777 = true := by decide +kernel

def L97 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616777) :: L96

theorem g97 : Good L97 := good_cons _ _ (safeC_sound L96 g96 4 0 15060318633198616777 s96) g96

theorem s97 : safeC L97 4 0 15060318667558355081 = true := by decide +kernel

def L98 : List (Nat × Nat × Nat) := (4, 0, 15060318667558355081) :: L97

theorem g98 : Good L98 := good_cons _ _ (safeC_sound L97 g97 4 0 15060318667558355081 s97) g97

theorem s98 : safeC L98 4 0 15060319182954430601 = true := by decide +kernel

def L99 : List (Nat × Nat × Nat) := (4, 0, 15060319182954430601) :: L98

theorem g99 : Good L99 := good_cons _ _ (safeC_sound L98 g98 4 0 15060319182954430601 s98) g98

theorem s99 : safeC L99 4 0 15062570433012301961 = true := by decide +kernel

def L100 : List (Nat × Nat × Nat) := (4, 0, 15062570433012301961) :: L99

theorem g100 : Good L100 := good_cons _ _ (safeC_sound L99 g99 4 0 15062570433012301961 s99) g99

theorem s100 : safeC L100 4 0 15096347430217580681 = true := by decide +kernel

def L101 : List (Nat × Nat × Nat) := (4, 0, 15096347430217580681) :: L100

theorem g101 : Good L101 := good_cons _ _ (safeC_sound L100 g100 4 0 15096347430217580681 s100) g100

theorem s101 : safeC L101 4 0 15636779385502040201 = true := by decide +kernel

def L102 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040201) :: L101

theorem g102 : Good L102 := good_cons _ _ (safeC_sound L101 g101 4 0 15636779385502040201 s101) g101

theorem s102 : safeC L102 5 0 15060318633198616713 = true := by decide +kernel

def L103 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616713) :: L102

theorem g103 : Good L103 := good_cons _ _ (safeC_sound L102 g102 5 0 15060318633198616713 s102) g102

theorem s103 : safeC L103 4 0 15060318633198649609 = true := by decide +kernel

def L104 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649609) :: L103

theorem g104 : Good L104 := good_cons _ _ (safeC_sound L103 g103 4 0 15060318633198649609 s103) g103

theorem s104 : safeC L104 4 0 15060318633198653449 = true := by decide +kernel

def L105 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653449) :: L104

theorem g105 : Good L105 := good_cons _ _ (safeC_sound L104 g104 4 0 15060318633198653449 s104) g104

theorem s105 : safeC L105 4 0 15060318633198665737 = true := by decide +kernel

def L106 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665737) :: L105

theorem g106 : Good L106 := good_cons _ _ (safeC_sound L105 g105 4 0 15060318633198665737 s105) g105

theorem s106 : safeC L106 4 0 15060318667558387721 = true := by decide +kernel

def L107 : List (Nat × Nat × Nat) := (4, 0, 15060318667558387721) :: L106

theorem g107 : Good L107 := good_cons _ _ (safeC_sound L106 g106 4 0 15060318667558387721 s106) g106

theorem s107 : safeC L107 4 0 15060459370687004681 = true := by decide +kernel

def L108 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004681) :: L107

theorem g108 : Good L108 := good_cons _ _ (safeC_sound L107 g107 4 0 15060459370687004681 s107) g107

theorem s108 : safeC L108 4 0 15062570433012334601 = true := by decide +kernel

def L109 : List (Nat × Nat × Nat) := (4, 0, 15062570433012334601) :: L108

theorem g109 : Good L109 := good_cons _ _ (safeC_sound L108 g108 4 0 15062570433012334601 s108) g108

theorem s109 : safeC L109 4 0 15636779385502072841 = true := by decide +kernel

def L110 : List (Nat × Nat × Nat) := (4, 0, 15636779385502072841) :: L109

theorem g110 : Good L110 := good_cons _ _ (safeC_sound L109 g109 4 0 15636779385502072841 s109) g109

theorem s110 : safeC L110 5 0 15060318633198649353 = true := by decide +kernel

def L111 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649353) :: L110

theorem g111 : Good L111 := good_cons _ _ (safeC_sound L110 g110 5 0 15060318633198649353 s110) g110

theorem s111 : safeC L111 4 0 15060318635346165769 = true := by decide +kernel

def L112 : List (Nat × Nat × Nat) := (4, 0, 15060318635346165769) :: L111

theorem g112 : Good L112 := good_cons _ _ (safeC_sound L111 g111 4 0 15060318635346165769 s111) g111

theorem s112 : safeC L112 4 0 15060318635362877449 = true := by decide +kernel

def L113 : List (Nat × Nat × Nat) := (4, 0, 15060318635362877449) :: L112

theorem g113 : Good L113 := good_cons _ _ (safeC_sound L112 g112 4 0 15060318635362877449 s112) g112

theorem s113 : safeC L113 4 0 15060318635614535689 = true := by decide +kernel

def L114 : List (Nat × Nat × Nat) := (4, 0, 15060318635614535689) :: L113

theorem g114 : Good L114 := good_cons _ _ (safeC_sound L113 g113 4 0 15060318635614535689 s113) g113

theorem s114 : safeC L114 4 0 15060318636419842057 = true := by decide +kernel

def L115 : List (Nat × Nat × Nat) := (4, 0, 15060318636419842057) :: L114

theorem g115 : Good L115 := good_cons _ _ (safeC_sound L114 g114 4 0 15060318636419842057 s114) g114

theorem s115 : safeC L115 4 0 15060318669705838601 = true := by decide +kernel

def L116 : List (Nat × Nat × Nat) := (4, 0, 15060318669705838601) :: L115

theorem g116 : Good L116 := good_cons _ _ (safeC_sound L115 g115 4 0 15060318669705838601 s115) g115

theorem s116 : safeC L116 4 0 15062570435159785481 = true := by decide +kernel

def L117 : List (Nat × Nat × Nat) := (4, 0, 15062570435159785481) :: L116

theorem g117 : Good L117 := good_cons _ _ (safeC_sound L116 g116 4 0 15062570435159785481 s116) g116

theorem s117 : safeC L117 4 0 15636779387649523721 = true := by decide +kernel

def L118 : List (Nat × Nat × Nat) := (4, 0, 15636779387649523721) :: L117

theorem g118 : Good L118 := good_cons _ _ (safeC_sound L117 g117 4 0 15636779387649523721 s117) g117

theorem s118 : safeC L118 5 0 15060318635346100233 = true := by decide +kernel

def L119 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100233) :: L118

theorem g119 : Good L119 := good_cons _ _ (safeC_sound L118 g118 5 0 15060318635346100233 s118) g118

theorem s119 : safeC L119 5 1 15060318667558354953 = true := by decide +kernel

def L120 : List (Nat × Nat × Nat) := (5, 1, 15060318667558354953) :: L119

theorem g120 : Good L120 := good_cons _ _ (safeC_sound L119 g119 5 1 15060318667558354953 s119) g119

theorem s120 : safeC L120 5 1 15062570433012301833 = true := by decide +kernel

def L121 : List (Nat × Nat × Nat) := (5, 1, 15062570433012301833) :: L120

theorem g121 : Good L121 := good_cons _ _ (safeC_sound L120 g120 5 1 15062570433012301833 s120) g120

theorem s121 : safeC L121 5 1 15636779385502040073 = true := by decide +kernel

def L122 : List (Nat × Nat × Nat) := (5, 1, 15636779385502040073) :: L121

theorem g122 : Good L122 := good_cons _ _ (safeC_sound L121 g121 5 1 15636779385502040073 s121) g121

theorem s122 : safeC L122 6 1 15060318633198616585 = true := by decide +kernel

def L123 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616585) :: L122

theorem g123 : Good L123 := good_cons _ _ (safeC_sound L122 g122 6 1 15060318633198616585 s122) g122

theorem s123 : safeC L123 4 1 15060318633198616785 = true := by decide +kernel

def L124 : List (Nat × Nat × Nat) := (4, 1, 15060318633198616785) :: L123

theorem g124 : Good L124 := good_cons _ _ (safeC_sound L123 g123 4 1 15060318633198616785 s123) g123

theorem s124 : safeC L124 4 0 15060318633198649489 = true := by decide +kernel

def L125 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649489) :: L124

theorem g125 : Good L125 := good_cons _ _ (safeC_sound L124 g124 4 0 15060318633198649489 s124) g124

theorem s125 : safeC L125 4 0 15060318635346100369 = true := by decide +kernel

def L126 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100369) :: L125

theorem g126 : Good L126 := good_cons _ _ (safeC_sound L125 g125 4 0 15060318635346100369 s125) g125

theorem s126 : safeC L126 4 1 15060318701918093457 = true := by decide +kernel

def L127 : List (Nat × Nat × Nat) := (4, 1, 15060318701918093457) :: L126

theorem g127 : Good L127 := good_cons _ _ (safeC_sound L126 g126 4 1 15060318701918093457 s126) g126

theorem s127 : safeC L127 4 1 15060319182954430609 = true := by decide +kernel

def L128 : List (Nat × Nat × Nat) := (4, 1, 15060319182954430609) :: L127

theorem g128 : Good L128 := good_cons _ _ (safeC_sound L127 g127 4 1 15060319182954430609 s127) g127

theorem s128 : safeC L128 4 1 15064822232825987217 = true := by decide +kernel

def L129 : List (Nat × Nat × Nat) := (4, 1, 15064822232825987217) :: L128

theorem g129 : Good L129 := good_cons _ _ (safeC_sound L128 g128 4 1 15064822232825987217 s128) g128

theorem s129 : safeC L129 4 1 15096347430217580689 = true := by decide +kernel

def L130 : List (Nat × Nat × Nat) := (4, 1, 15096347430217580689) :: L129

theorem g130 : Good L130 := good_cons _ _ (safeC_sound L129 g129 4 1 15096347430217580689 s129) g129

theorem s130 : safeC L130 4 0 15636779385502040209 = true := by decide +kernel

def L131 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040209) :: L130

theorem g131 : Good L131 := good_cons _ _ (safeC_sound L130 g130 4 0 15636779385502040209 s130) g130

theorem s131 : safeC L131 5 1 15060318633198616721 = true := by decide +kernel

def L132 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616721) :: L131

theorem g132 : Good L132 := good_cons _ _ (safeC_sound L131 g131 5 1 15060318633198616721 s131) g131

theorem s132 : safeC L132 4 0 15060318633198649537 = true := by decide +kernel

def L133 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649537) :: L132

theorem g133 : Good L133 := good_cons _ _ (safeC_sound L132 g132 4 0 15060318633198649537 s132) g132

theorem s133 : safeC L133 4 0 15060318635346100417 = true := by decide +kernel

def L134 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100417) :: L133

theorem g134 : Good L134 := good_cons _ _ (safeC_sound L133 g133 4 0 15060318635346100417 s133) g133

theorem s134 : safeC L134 4 1 15060318908076523713 = true := by decide +kernel

def L135 : List (Nat × Nat × Nat) := (4, 1, 15060318908076523713) :: L134

theorem g135 : Good L135 := good_cons _ _ (safeC_sound L134 g134 4 1 15060318908076523713 s134) g134

theorem s135 : safeC L135 4 1 15060319182954430657 = true := by decide +kernel

def L136 : List (Nat × Nat × Nat) := (4, 1, 15060319182954430657) :: L135

theorem g136 : Good L136 := good_cons _ _ (safeC_sound L135 g135 4 1 15060319182954430657 s135) g135

theorem s136 : safeC L136 4 1 15078333031708098753 = true := by decide +kernel

def L137 : List (Nat × Nat × Nat) := (4, 1, 15078333031708098753) :: L136

theorem g137 : Good L137 := good_cons _ _ (safeC_sound L136 g136 4 1 15078333031708098753 s136) g136

theorem s137 : safeC L137 4 1 15096347430217580737 = true := by decide +kernel

def L138 : List (Nat × Nat × Nat) := (4, 1, 15096347430217580737) :: L137

theorem g138 : Good L138 := good_cons _ _ (safeC_sound L137 g137 4 1 15096347430217580737 s137) g137

theorem s138 : safeC L138 4 0 15204433821274472641 = true := by decide +kernel

def L139 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472641) :: L138

theorem g139 : Good L139 := good_cons _ _ (safeC_sound L138 g138 4 0 15204433821274472641 s138) g138

theorem s139 : safeC L139 5 1 15060318633198616769 = true := by decide +kernel

def L140 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616769) :: L139

theorem g140 : Good L140 := good_cons _ _ (safeC_sound L139 g139 5 1 15060318633198616769 s139) g139

theorem s140 : safeC L140 5 0 15060318633198649473 = true := by decide +kernel

def L141 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649473) :: L140

theorem g141 : Good L141 := good_cons _ _ (safeC_sound L140 g140 5 0 15060318633198649473 s140) g140

theorem s141 : safeC L141 5 0 15060318635346100353 = true := by decide +kernel

def L142 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100353) :: L141

theorem g142 : Good L142 := good_cons _ _ (safeC_sound L141 g141 5 0 15060318635346100353 s141) g141

theorem s142 : safeC L142 4 0 15060319182954463361 = true := by decide +kernel

def L143 : List (Nat × Nat × Nat) := (4, 0, 15060319182954463361) :: L142

theorem g143 : Good L143 := good_cons _ _ (safeC_sound L142 g142 4 0 15060319182954463361 s142) g142

theorem s143 : safeC L143 4 0 15060319182971207809 = true := by decide +kernel

def L144 : List (Nat × Nat × Nat) := (4, 0, 15060319182971207809) :: L143

theorem g144 : Good L144 := good_cons _ _ (safeC_sound L143 g143 4 0 15060319182971207809 s143) g143

theorem s144 : safeC L144 4 0 15060319185101914241 = true := by decide +kernel

def L145 : List (Nat × Nat × Nat) := (4, 0, 15060319185101914241) :: L144

theorem g145 : Good L145 := good_cons _ _ (safeC_sound L144 g144 4 0 15060319185101914241 s144) g144

theorem s145 : safeC L145 4 1 15060319251673907329 = true := by decide +kernel

def L146 : List (Nat × Nat × Nat) := (4, 1, 15060319251673907329) :: L145

theorem g146 : Good L146 := good_cons _ _ (safeC_sound L145 g145 4 1 15060319251673907329 s145) g145

theorem s146 : safeC L146 4 1 15060319457832337537 = true := by decide +kernel

def L147 : List (Nat × Nat × Nat) := (4, 1, 15060319457832337537) :: L146

theorem g147 : Good L147 := good_cons _ _ (safeC_sound L146 g146 4 1 15060319457832337537 s146) g146

theorem s147 : safeC L147 4 1 15096347979973394561 = true := by decide +kernel

def L148 : List (Nat × Nat × Nat) := (4, 1, 15096347979973394561) :: L147

theorem g148 : Good L148 := good_cons _ _ (safeC_sound L147 g147 4 1 15096347979973394561 s147) g147

theorem s148 : safeC L148 5 1 15060319182954430593 = true := by decide +kernel

def L149 : List (Nat × Nat × Nat) := (5, 1, 15060319182954430593) :: L148

theorem g149 : Good L149 := good_cons _ _ (safeC_sound L148 g148 5 1 15060319182954430593 s148) g148

theorem s149 : safeC L149 4 0 15096347430217580929 = true := by decide +kernel

def L150 : List (Nat × Nat × Nat) := (4, 0, 15096347430217580929) :: L149

theorem g150 : Good L150 := good_cons _ _ (safeC_sound L149 g149 4 0 15096347430217580929 s149) g149

theorem s150 : safeC L150 4 0 15096347430217613441 = true := by decide +kernel

def L151 : List (Nat × Nat × Nat) := (4, 0, 15096347430217613441) :: L150

theorem g151 : Good L151 := good_cons _ _ (safeC_sound L150 g150 4 0 15096347430217613441 s150) g150

theorem s151 : safeC L151 4 0 15096347432365064321 = true := by decide +kernel

def L152 : List (Nat × Nat × Nat) := (4, 0, 15096347432365064321) :: L151

theorem g152 : Good L152 := good_cons _ _ (safeC_sound L151 g151 4 0 15096347432365064321 s151) g151

theorem s152 : safeC L152 4 1 15100851029844951169 = true := by decide +kernel

def L153 : List (Nat × Nat × Nat) := (4, 1, 15100851029844951169) :: L152

theorem g153 : Good L153 := good_cons _ _ (safeC_sound L152 g152 4 1 15100851029844951169 s152) g152

theorem s153 : safeC L153 4 1 15114361828727062657 = true := by decide +kernel

def L154 : List (Nat × Nat × Nat) := (4, 1, 15114361828727062657) :: L153

theorem g154 : Good L154 := good_cons _ _ (safeC_sound L153 g153 4 1 15114361828727062657 s153) g153

theorem s154 : safeC L154 5 1 15096347430217580673 = true := by decide +kernel

def L155 : List (Nat × Nat × Nat) := (5, 1, 15096347430217580673) :: L154

theorem g155 : Good L155 := good_cons _ _ (safeC_sound L154 g154 5 1 15096347430217580673 s154) g154

theorem s155 : safeC L155 6 1 15060318633198616705 = true := by decide +kernel

def L156 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616705) :: L155

theorem g156 : Good L156 := good_cons _ _ (safeC_sound L155 g155 6 1 15060318633198616705 s155) g155

theorem s156 : safeC L156 4 0 15060318633198649729 = true := by decide +kernel

def L157 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649729) :: L156

theorem g157 : Good L157 := good_cons _ _ (safeC_sound L156 g156 4 0 15060318633198649729 s156) g156

theorem s157 : safeC L157 4 1 15060318633198653697 = true := by decide +kernel

def L158 : List (Nat × Nat × Nat) := (4, 1, 15060318633198653697) :: L157

theorem g158 : Good L158 := good_cons _ _ (safeC_sound L157 g157 4 1 15060318633198653697 s157) g157

theorem s158 : safeC L158 4 1 15060318633198665985 = true := by decide +kernel

def L159 : List (Nat × Nat × Nat) := (4, 1, 15060318633198665985) :: L158

theorem g159 : Good L159 := good_cons _ _ (safeC_sound L158 g158 4 1 15060318633198665985 s158) g158

theorem s159 : safeC L159 4 0 15060318635346133249 = true := by decide +kernel

def L160 : List (Nat × Nat × Nat) := (4, 0, 15060318635346133249) :: L159

theorem g160 : Good L160 := good_cons _ _ (safeC_sound L159 g159 4 0 15060318635346133249 s159) g159

theorem s160 : safeC L160 4 1 15060319732710277377 = true := by decide +kernel

def L161 : List (Nat × Nat × Nat) := (4, 1, 15060319732710277377) :: L160

theorem g161 : Good L161 := good_cons _ _ (safeC_sound L160 g160 4 1 15060319732710277377 s160) g160

theorem s161 : safeC L161 4 1 15060459370687004929 = true := by decide +kernel

def L162 : List (Nat × Nat × Nat) := (4, 1, 15060459370687004929) :: L161

theorem g162 : Good L162 := good_cons _ _ (safeC_sound L161 g161 4 1 15060459370687004929 s161) g161

theorem s162 : safeC L162 4 0 15096347430217613569 = true := by decide +kernel

def L163 : List (Nat × Nat × Nat) := (4, 0, 15096347430217613569) :: L162

theorem g163 : Good L163 := good_cons _ _ (safeC_sound L162 g162 4 0 15096347430217613569 s162) g162

theorem s163 : safeC L163 5 1 15060318633198649601 = true := by decide +kernel

def L164 : List (Nat × Nat × Nat) := (5, 1, 15060318633198649601) :: L163

theorem g164 : Good L164 := good_cons _ _ (safeC_sound L163 g163 5 1 15060318633198649601 s163) g163

theorem s164 : safeC L164 4 0 15060318633198653569 = true := by decide +kernel

def L165 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653569) :: L164

theorem g165 : Good L165 := good_cons _ _ (safeC_sound L164 g164 4 0 15060318633198653569 s164) g164

theorem s165 : safeC L165 4 1 15060318633198669825 = true := by decide +kernel

def L166 : List (Nat × Nat × Nat) := (4, 1, 15060318633198669825) :: L165

theorem g166 : Good L166 := good_cons _ _ (safeC_sound L165 g165 4 1 15060318633198669825 s165) g165

theorem s166 : safeC L166 4 0 15060318635346137089 = true := by decide +kernel

def L167 : List (Nat × Nat × Nat) := (4, 0, 15060318635346137089) :: L166

theorem g167 : Good L167 := good_cons _ _ (safeC_sound L166 g166 4 0 15060318635346137089 s166) g166

theorem s167 : safeC L167 4 1 15060336225384697857 = true := by decide +kernel

def L168 : List (Nat × Nat × Nat) := (4, 1, 15060336225384697857) :: L167

theorem g168 : Good L168 := good_cons _ _ (safeC_sound L167 g167 4 1 15060336225384697857 s167) g167

theorem s168 : safeC L168 4 1 15060459370687008769 = true := by decide +kernel

def L169 : List (Nat × Nat × Nat) := (4, 1, 15060459370687008769) :: L168

theorem g169 : Good L169 := good_cons _ _ (safeC_sound L168 g168 4 1 15060459370687008769 s168) g168

theorem s169 : safeC L169 4 0 15062570433012338689 = true := by decide +kernel

def L170 : List (Nat × Nat × Nat) := (4, 0, 15062570433012338689) :: L169

theorem g170 : Good L170 := good_cons _ _ (safeC_sound L169 g169 4 0 15062570433012338689 s169) g169

theorem s170 : safeC L170 5 1 15060318633198653441 = true := by decide +kernel

def L171 : List (Nat × Nat × Nat) := (5, 1, 15060318633198653441) :: L170

theorem g171 : Good L171 := good_cons _ _ (safeC_sound L170 g170 5 1 15060318633198653441 s170) g170

theorem s171 : safeC L171 4 0 15060318633198665857 = true := by decide +kernel

def L172 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665857) :: L171

theorem g172 : Good L172 := good_cons _ _ (safeC_sound L171 g171 4 0 15060318633198665857 s171) g171

theorem s172 : safeC L172 4 0 15060318635346149377 = true := by decide +kernel

def L173 : List (Nat × Nat × Nat) := (4, 0, 15060318635346149377) :: L172

theorem g173 : Good L173 := good_cons _ _ (safeC_sound L172 g172 4 0 15060318635346149377 s172) g172

theorem s173 : safeC L173 4 1 15060389001942843393 = true := by decide +kernel

def L174 : List (Nat × Nat × Nat) := (4, 1, 15060389001942843393) :: L173

theorem g174 : Good L174 := good_cons _ _ (safeC_sound L173 g173 4 1 15060389001942843393 s173) g173

theorem s174 : safeC L174 4 1 15060459370687021057 = true := by decide +kernel

def L175 : List (Nat × Nat × Nat) := (4, 1, 15060459370687021057) :: L174

theorem g175 : Good L175 := good_cons _ _ (safeC_sound L174 g174 4 1 15060459370687021057 s174) g174

theorem s175 : safeC L175 3 0 15060881583152087297 = true := by decide +kernel

def L176 : List (Nat × Nat × Nat) := (3, 0, 15060881583152087297) :: L175

theorem g176 : Good L176 := good_cons _ _ (safeC_sound L175 g175 3 0 15060881583152087297 s175) g175

theorem s176 : safeC L176 3 0 15060881583152091137 = true := by decide +kernel

def L177 : List (Nat × Nat × Nat) := (3, 0, 15060881583152091137) :: L176

theorem g177 : Good L177 := good_cons _ _ (safeC_sound L176 g176 3 0 15060881583152091137 s176) g176

theorem s177 : safeC L177 3 0 15060951951896264705 = true := by decide +kernel

def L178 : List (Nat × Nat × Nat) := (3, 0, 15060951951896264705) :: L177

theorem g178 : Good L178 := good_cons _ _ (safeC_sound L177 g177 3 0 15060951951896264705 s177) g177

theorem s178 : safeC L178 3 0 15061022320640442369 = true := by decide +kernel

def L179 : List (Nat × Nat × Nat) := (3, 0, 15061022320640442369) :: L178

theorem g179 : Good L179 := good_cons _ _ (safeC_sound L178 g178 3 0 15061022320640442369 s178) g178

theorem s179 : safeC L179 3 0 15204996771227942913 = true := by decide +kernel

def L180 : List (Nat × Nat × Nat) := (3, 0, 15204996771227942913) :: L179

theorem g180 : Good L180 := good_cons _ _ (safeC_sound L179 g179 3 0 15204996771227942913 s179) g179

theorem s180 : safeC L180 3 0 17366724592365780993 = true := by decide +kernel

def L181 : List (Nat × Nat × Nat) := (3, 0, 17366724592365780993) :: L180

theorem g181 : Good L181 := good_cons _ _ (safeC_sound L180 g180 3 0 17366724592365780993 s180) g180

theorem s181 : safeC L181 4 0 15060881583152087041 = true := by decide +kernel

def L182 : List (Nat × Nat × Nat) := (4, 0, 15060881583152087041) :: L181

theorem g182 : Good L182 := good_cons _ _ (safeC_sound L181 g181 4 0 15060881583152087041 s181) g181

theorem s182 : safeC L182 5 1 15060318633198665729 = true := by decide +kernel

def L183 : List (Nat × Nat × Nat) := (5, 1, 15060318633198665729) :: L182

theorem g183 : Good L183 := good_cons _ _ (safeC_sound L182 g182 5 1 15060318633198665729 s182) g182

theorem s183 : safeC L183 5 0 15060318635346132993 = true := by decide +kernel

def L184 : List (Nat × Nat × Nat) := (5, 0, 15060318635346132993) :: L183

theorem g184 : Good L184 := good_cons _ _ (safeC_sound L183 g183 5 0 15060318635346132993 s183) g183

theorem s184 : safeC L184 4 0 15060459370687004801 = true := by decide +kernel

def L185 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004801) :: L184

theorem g185 : Good L185 := good_cons _ _ (safeC_sound L184 g184 4 0 15060459370687004801 s184) g184

theorem s185 : safeC L185 4 0 15060459370687070209 = true := by decide +kernel

def L186 : List (Nat × Nat × Nat) := (4, 0, 15060459370687070209) :: L185

theorem g186 : Good L186 := good_cons _ _ (safeC_sound L185 g185 4 0 15060459370687070209 s185) g185

theorem s186 : safeC L186 4 0 15060459372834488321 = true := by decide +kernel

def L187 : List (Nat × Nat × Nat) := (4, 0, 15060459372834488321) :: L186

theorem g187 : Good L187 := good_cons _ _ (safeC_sound L186 g186 4 0 15060459372834488321 s186) g186

theorem s187 : safeC L187 4 1 15060460470198632449 = true := by decide +kernel

def L188 : List (Nat × Nat × Nat) := (4, 1, 15060460470198632449) :: L187

theorem g188 : Good L188 := good_cons _ _ (safeC_sound L187 g187 4 1 15060460470198632449 s187) g187

theorem s188 : safeC L188 4 1 15060476962873049089 = true := by decide +kernel

def L189 : List (Nat × Nat × Nat) := (4, 1, 15060476962873049089) :: L188

theorem g189 : Good L189 := good_cons _ _ (safeC_sound L188 g188 4 1 15060476962873049089 s188) g188

theorem s189 : safeC L189 4 1 15060529739431182337 = true := by decide +kernel

def L190 : List (Nat × Nat × Nat) := (4, 1, 15060529739431182337) :: L189

theorem g190 : Good L190 := good_cons _ _ (safeC_sound L189 g189 4 1 15060529739431182337 s189) g189

theorem s190 : safeC L190 5 1 15060459370687004673 = true := by decide +kernel

def L191 : List (Nat × Nat × Nat) := (5, 1, 15060459370687004673) :: L190

theorem g191 : Good L191 := good_cons _ _ (safeC_sound L190 g190 5 1 15060459370687004673 s190) g190

theorem s191 : safeC L191 6 1 15060318633198649345 = true := by decide +kernel

def L192 : List (Nat × Nat × Nat) := (6, 1, 15060318633198649345) :: L191

theorem g192 : Good L192 := good_cons _ _ (safeC_sound L191 g191 6 1 15060318633198649345 s191) g191

theorem s192 : safeC L192 5 1 15060318635346165761 = true := by decide +kernel

def L193 : List (Nat × Nat × Nat) := (5, 1, 15060318635346165761) :: L192

theorem g193 : Good L193 := good_cons _ _ (safeC_sound L192 g192 5 1 15060318635346165761 s192) g192

theorem s193 : safeC L193 5 1 15060318635362877441 = true := by decide +kernel

def L194 : List (Nat × Nat × Nat) := (5, 1, 15060318635362877441) :: L193

theorem g194 : Good L194 := good_cons _ _ (safeC_sound L193 g193 5 1 15060318635362877441 s193) g193

theorem s194 : safeC L194 5 1 15060318635614535681 = true := by decide +kernel

def L195 : List (Nat × Nat × Nat) := (5, 1, 15060318635614535681) :: L194

theorem g195 : Good L195 := good_cons _ _ (safeC_sound L194 g194 5 1 15060318635614535681 s194) g194

theorem s195 : safeC L195 4 0 15060318636419842177 = true := by decide +kernel

def L196 : List (Nat × Nat × Nat) := (4, 0, 15060318636419842177) :: L195

theorem g196 : Good L196 := good_cons _ _ (safeC_sound L195 g195 4 0 15060318636419842177 s195) g195

theorem s196 : safeC L196 4 0 15060318636419874817 = true := by decide +kernel

def L197 : List (Nat × Nat × Nat) := (4, 0, 15060318636419874817) :: L196

theorem g197 : Good L197 := good_cons _ _ (safeC_sound L196 g196 4 0 15060318636419874817 s196) g196

theorem s197 : safeC L197 4 1 15060318636419907585 = true := by decide +kernel

def L198 : List (Nat × Nat × Nat) := (4, 1, 15060318636419907585) :: L197

theorem g198 : Good L198 := good_cons _ _ (safeC_sound L197 g197 4 1 15060318636419907585 s197) g197

theorem s198 : safeC L198 4 1 15060318636436619265 = true := by decide +kernel

def L199 : List (Nat × Nat × Nat) := (4, 1, 15060318636436619265) :: L198

theorem g199 : Good L199 := good_cons _ _ (safeC_sound L198 g198 4 1 15060318636436619265 s198) g198

theorem s199 : safeC L199 4 1 15060318636688277505 = true := by decide +kernel

def L200 : List (Nat × Nat × Nat) := (4, 1, 15060318636688277505) :: L199

theorem g200 : Good L200 := good_cons _ _ (safeC_sound L199 g199 4 1 15060318636688277505 s199) g199

theorem s200 : safeC L200 4 0 15060318645009776641 = true := by decide +kernel

def L201 : List (Nat × Nat × Nat) := (4, 0, 15060318645009776641) :: L200

theorem g201 : Good L201 := good_cons _ _ (safeC_sound L200 g200 4 0 15060318645009776641 s200) g200

theorem s201 : safeC L201 5 1 15060318636419842049 = true := by decide +kernel

def L202 : List (Nat × Nat × Nat) := (5, 1, 15060318636419842049) :: L201

theorem g202 : Good L202 := good_cons _ _ (safeC_sound L201 g201 5 1 15060318636419842049 s201) g201

theorem s202 : safeC L202 6 1 15060318635346100225 = true := by decide +kernel

def L203 : List (Nat × Nat × Nat) := (6, 1, 15060318635346100225) :: L202

theorem g203 : Good L203 := good_cons _ _ (safeC_sound L202 g202 6 1 15060318635346100225 s202) g202

theorem s203 : safeC L203 7 2 15060318633198616577 = true := by decide +kernel

def L204 : List (Nat × Nat × Nat) := (7, 2, 15060318633198616577) :: L203

theorem g204 : Good L204 := good_cons _ _ (safeC_sound L203 g203 7 2 15060318633198616577 s203) g203

theorem search : safe 7 2 S0 = true := safeC_sound L204 g204 7 2 S0 (by decide +kernel)

theorem main : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (9 : Nat).testBit t.val ∧
    w.getD q.val false = (45 : Nat).testBit t.val ∧
    w.getD r.val false = (49 : Nat).testBit t.val) := by
  rintro ⟨D, p, q, r, hfan, _, hnot, hsize, hall⟩
  have hok : ∀ g ∈ D.gates, okG g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hfan g hg
    refine ⟨?_, h2⟩
    simpa using h1
  obtain ⟨S', hm, hb⟩ := core D.gates (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) S0 7 2 rfl rfl rfl rfl rfl
    init_ok (by decide) (by decide) search hsize hnot hok
  have hp : ∀ t, t < 6 → (D.wires (xs t)).getD p.val false = tA.testBit t := fun t ht => (hall ⟨t, ht⟩).1
  have hq : ∀ t, t < 6 → (D.wires (xs t)).getD q.val false = tB.testBit t := fun t ht => (hall ⟨t, ht⟩).2.1
  have hr : ∀ t, t < 6 → (D.wires (xs t)).getD r.val false = tC.testBit t := fun t ht => (hall ⟨t, ht⟩).2.2
  have ea : V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) p.val = tA := by
    unfold V
    rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide)]
    decide
  have eb : V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) q.val = tB := by
    unfold V
    rw [hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide), hq 4 (by decide), hq 5 (by decide)]
    decide
  have ec : V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) r.val = tC := by
    unfold V
    rw [hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide)]
    decide
  have ba := hb p.val
  have bb := hb q.val
  have bc := hb r.val
  change S'.testBit (V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) p.val) = true at ba
  change S'.testBit (V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) q.val) = true at bb
  change S'.testBit (V (D.wires (xs 0)) (D.wires (xs 1)) (D.wires (xs 2)) (D.wires (xs 3)) (D.wires (xs 4)) (D.wires (xs 5)) r.val) = true at bc
  rw [ea] at ba
  rw [eb] at bb
  rw [ec] at bc
  apply hm
  unfold miss
  rw [ba, bb, bc]
  rfl

end PEqualNP.Outside.L_meta_60375

theorem PEqualNP.Outside.L_meta_60375 : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (9 : Nat).testBit t.val ∧
    w.getD q.val false = (45 : Nat).testBit t.val ∧
    w.getD r.val false = (49 : Nat).testBit t.val) :=
  PEqualNP.Outside.L_meta_60375.main
