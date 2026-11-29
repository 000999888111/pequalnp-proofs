import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60381

open PEqualNP.CircuitLowerBounds

def tA : Nat := 10
def tB : Nat := 35
def tC : Nat := 44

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

theorem s2 : safeC L2 3 0 15060318667558354959 = true := by decide +kernel

def L3 : List (Nat × Nat × Nat) := (3, 0, 15060318667558354959) :: L2

theorem g3 : Good L3 := good_cons _ _ (safeC_sound L2 g2 3 0 15060318667558354959 s2) g2

theorem s3 : safeC L3 3 0 15060318676148289547 = true := by decide +kernel

def L4 : List (Nat × Nat × Nat) := (3, 0, 15060318676148289547) :: L3

theorem g4 : Good L4 := good_cons _ _ (safeC_sound L3 g3 3 0 15060318676148289547 s3) g3

theorem s4 : safeC L4 3 0 15060318684738224139 = true := by decide +kernel

def L5 : List (Nat × Nat × Nat) := (3, 0, 15060318684738224139) :: L4

theorem g5 : Good L5 := good_cons _ _ (safeC_sound L4 g4 3 0 15060318684738224139 s4) g4

theorem s5 : safeC L5 3 0 15060881617511776267 = true := by decide +kernel

def L6 : List (Nat × Nat × Nat) := (3, 0, 15060881617511776267) :: L5

theorem g6 : Good L6 := good_cons _ _ (safeC_sound L5 g5 3 0 15060881617511776267 s5) g5

theorem s6 : safeC L6 3 0 15062570467372040203 = true := by decide +kernel

def L7 : List (Nat × Nat × Nat) := (3, 0, 15062570467372040203) :: L6

theorem g7 : Good L7 := good_cons _ _ (safeC_sound L6 g6 3 0 15062570467372040203 s6) g6

theorem s7 : safeC L7 3 0 15204433855634210827 = true := by decide +kernel

def L8 : List (Nat × Nat × Nat) := (3, 0, 15204433855634210827) :: L7

theorem g8 : Good L8 := good_cons _ _ (safeC_sound L7 g7 3 0 15204433855634210827 s7) g7

theorem s8 : safeC L8 3 0 15636779419861778443 = true := by decide +kernel

def L9 : List (Nat × Nat × Nat) := (3, 0, 15636779419861778443) :: L8

theorem g9 : Good L9 := good_cons _ _ (safeC_sound L8 g8 3 0 15636779419861778443 s8) g8

theorem s9 : safeC L9 3 0 17366161676772048907 = true := by decide +kernel

def L10 : List (Nat × Nat × Nat) := (3, 0, 17366161676772048907) :: L9

theorem g10 : Good L10 := good_cons _ _ (safeC_sound L9 g9 3 0 17366161676772048907 s9) g9

theorem s10 : safeC L10 4 0 15060318667558354955 = true := by decide +kernel

def L11 : List (Nat × Nat × Nat) := (4, 0, 15060318667558354955) :: L10

theorem g11 : Good L11 := good_cons _ _ (safeC_sound L10 g10 4 0 15060318667558354955 s10) g10

theorem s11 : safeC L11 4 0 15060881583152037899 = true := by decide +kernel

def L12 : List (Nat × Nat × Nat) := (4, 0, 15060881583152037899) :: L11

theorem g12 : Good L12 := good_cons _ _ (safeC_sound L11 g11 4 0 15060881583152037899 s11) g11

theorem s12 : safeC L12 4 0 15062570433012301835 = true := by decide +kernel

def L13 : List (Nat × Nat × Nat) := (4, 0, 15062570433012301835) :: L12

theorem g13 : Good L13 := good_cons _ _ (safeC_sound L12 g12 4 0 15062570433012301835 s12) g12

theorem s13 : safeC L13 4 0 15204433821274472459 = true := by decide +kernel

def L14 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472459) :: L13

theorem g14 : Good L14 := good_cons _ _ (safeC_sound L13 g13 4 0 15204433821274472459 s13) g13

theorem s14 : safeC L14 4 0 15636779385502040075 = true := by decide +kernel

def L15 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040075) :: L14

theorem g15 : Good L15 := good_cons _ _ (safeC_sound L14 g14 4 0 15636779385502040075 s14) g14

theorem s15 : safeC L15 4 0 17366161642412310539 = true := by decide +kernel

def L16 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310539) :: L15

theorem g16 : Good L16 := good_cons _ _ (safeC_sound L15 g15 4 0 17366161642412310539 s15) g15

theorem s16 : safeC L16 5 0 15060318633198616587 = true := by decide +kernel

def L17 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616587) :: L16

theorem g17 : Good L17 := good_cons _ _ (safeC_sound L16 g16 5 0 15060318633198616587 s16) g16

theorem s17 : safeC L17 4 0 15060318633198616723 = true := by decide +kernel

def L18 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616723) :: L17

theorem g18 : Good L18 := good_cons _ _ (safeC_sound L17 g17 4 0 15060318633198616723 s17) g17

theorem s18 : safeC L18 4 0 15060318633198616771 = true := by decide +kernel

def L19 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616771) :: L18

theorem g19 : Good L19 := good_cons _ _ (safeC_sound L18 g18 4 0 15060318633198616771 s18) g18

theorem s19 : safeC L19 4 0 15060318641788551299 = true := by decide +kernel

def L20 : List (Nat × Nat × Nat) := (4, 0, 15060318641788551299) :: L19

theorem g20 : Good L20 := good_cons _ _ (safeC_sound L19 g19 4 0 15060318641788551299 s19) g19

theorem s20 : safeC L20 4 0 15060319182954430595 = true := by decide +kernel

def L21 : List (Nat × Nat × Nat) := (4, 0, 15060319182954430595) :: L20

theorem g21 : Good L21 := good_cons _ _ (safeC_sound L20 g20 4 0 15060319182954430595 s20) g20

theorem s21 : safeC L21 4 0 15060881583152038019 = true := by decide +kernel

def L22 : List (Nat × Nat × Nat) := (4, 0, 15060881583152038019) :: L21

theorem g22 : Good L22 := good_cons _ _ (safeC_sound L21 g21 4 0 15060881583152038019 s21) g21

theorem s22 : safeC L22 4 0 15096347430217580675 = true := by decide +kernel

def L23 : List (Nat × Nat × Nat) := (4, 0, 15096347430217580675) :: L22

theorem g23 : Good L23 := good_cons _ _ (safeC_sound L22 g22 4 0 15096347430217580675 s22) g22

theorem s23 : safeC L23 4 0 15204433821274472579 = true := by decide +kernel

def L24 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472579) :: L23

theorem g24 : Good L24 := good_cons _ _ (safeC_sound L23 g23 4 0 15204433821274472579 s23) g23

theorem s24 : safeC L24 4 0 17366161642412310659 = true := by decide +kernel

def L25 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310659) :: L24

theorem g25 : Good L25 := good_cons _ _ (safeC_sound L24 g24 4 0 17366161642412310659 s24) g24

theorem s25 : safeC L25 5 0 15060318633198616707 = true := by decide +kernel

def L26 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616707) :: L25

theorem g26 : Good L26 := good_cons _ _ (safeC_sound L25 g25 5 0 15060318633198616707 s25) g25

theorem s26 : safeC L26 4 0 15060318633198649603 = true := by decide +kernel

def L27 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649603) :: L26

theorem g27 : Good L27 := good_cons _ _ (safeC_sound L26 g26 4 0 15060318633198649603 s26) g26

theorem s27 : safeC L27 4 0 15060318633198653443 = true := by decide +kernel

def L28 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653443) :: L27

theorem g28 : Good L28 := good_cons _ _ (safeC_sound L27 g27 4 0 15060318633198653443 s27) g27

theorem s28 : safeC L28 4 0 15060318633198665731 = true := by decide +kernel

def L29 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665731) :: L28

theorem g29 : Good L29 := good_cons _ _ (safeC_sound L28 g28 4 0 15060318633198665731 s28) g28

theorem s29 : safeC L29 4 0 15060318641788583939 = true := by decide +kernel

def L30 : List (Nat × Nat × Nat) := (4, 0, 15060318641788583939) :: L29

theorem g30 : Good L30 := good_cons _ _ (safeC_sound L29 g29 4 0 15060318641788583939 s29) g29

theorem s30 : safeC L30 4 0 15060459370687004675 = true := by decide +kernel

def L31 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004675) :: L30

theorem g31 : Good L31 := good_cons _ _ (safeC_sound L30 g30 4 0 15060459370687004675 s30) g30

theorem s31 : safeC L31 4 0 15060881583152070659 = true := by decide +kernel

def L32 : List (Nat × Nat × Nat) := (4, 0, 15060881583152070659) :: L31

theorem g32 : Good L32 := good_cons _ _ (safeC_sound L31 g31 4 0 15060881583152070659 s31) g31

theorem s32 : safeC L32 4 0 15204433821274505219 = true := by decide +kernel

def L33 : List (Nat × Nat × Nat) := (4, 0, 15204433821274505219) :: L32

theorem g33 : Good L33 := good_cons _ _ (safeC_sound L32 g32 4 0 15204433821274505219 s32) g32

theorem s33 : safeC L33 4 0 17366161642412343299 = true := by decide +kernel

def L34 : List (Nat × Nat × Nat) := (4, 0, 17366161642412343299) :: L33

theorem g34 : Good L34 := good_cons _ _ (safeC_sound L33 g33 4 0 17366161642412343299 s33) g33

theorem s34 : safeC L34 5 0 15060318633198649347 = true := by decide +kernel

def L35 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649347) :: L34

theorem g35 : Good L35 := good_cons _ _ (safeC_sound L34 g34 5 0 15060318633198649347 s34) g34

theorem s35 : safeC L35 4 0 15060318635346165763 = true := by decide +kernel

def L36 : List (Nat × Nat × Nat) := (4, 0, 15060318635346165763) :: L35

theorem g36 : Good L36 := good_cons _ _ (safeC_sound L35 g35 4 0 15060318635346165763 s35) g35

theorem s36 : safeC L36 4 0 15060318635362877443 = true := by decide +kernel

def L37 : List (Nat × Nat × Nat) := (4, 0, 15060318635362877443) :: L36

theorem g37 : Good L37 := good_cons _ _ (safeC_sound L36 g36 4 0 15060318635362877443 s36) g36

theorem s37 : safeC L37 4 0 15060318635614535683 = true := by decide +kernel

def L38 : List (Nat × Nat × Nat) := (4, 0, 15060318635614535683) :: L37

theorem g38 : Good L38 := good_cons _ _ (safeC_sound L37 g37 4 0 15060318635614535683 s37) g37

theorem s38 : safeC L38 4 0 15060318636419842051 = true := by decide +kernel

def L39 : List (Nat × Nat × Nat) := (4, 0, 15060318636419842051) :: L38

theorem g39 : Good L39 := good_cons _ _ (safeC_sound L38 g38 4 0 15060318636419842051 s38) g38

theorem s39 : safeC L39 4 0 15060318643936034819 = true := by decide +kernel

def L40 : List (Nat × Nat × Nat) := (4, 0, 15060318643936034819) :: L39

theorem g40 : Good L40 := good_cons _ _ (safeC_sound L39 g39 4 0 15060318643936034819 s39) g39

theorem s40 : safeC L40 4 0 15060881585299521539 = true := by decide +kernel

def L41 : List (Nat × Nat × Nat) := (4, 0, 15060881585299521539) :: L40

theorem g41 : Good L41 := good_cons _ _ (safeC_sound L40 g40 4 0 15060881585299521539 s40) g40

theorem s41 : safeC L41 4 0 15204433823421956099 = true := by decide +kernel

def L42 : List (Nat × Nat × Nat) := (4, 0, 15204433823421956099) :: L41

theorem g42 : Good L42 := good_cons _ _ (safeC_sound L41 g41 4 0 15204433823421956099 s41) g41

theorem s42 : safeC L42 4 0 17366161644559794179 = true := by decide +kernel

def L43 : List (Nat × Nat × Nat) := (4, 0, 17366161644559794179) :: L42

theorem g43 : Good L43 := good_cons _ _ (safeC_sound L42 g42 4 0 17366161644559794179 s42) g42

theorem s43 : safeC L43 5 0 15060318635346100227 = true := by decide +kernel

def L44 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100227) :: L43

theorem g44 : Good L44 := good_cons _ _ (safeC_sound L43 g43 5 0 15060318635346100227 s43) g43

theorem s44 : safeC L44 5 1 15060318641788551171 = true := by decide +kernel

def L45 : List (Nat × Nat × Nat) := (5, 1, 15060318641788551171) :: L44

theorem g45 : Good L45 := good_cons _ _ (safeC_sound L44 g44 5 1 15060318641788551171 s44) g44

theorem s45 : safeC L45 5 1 15060881583152037891 = true := by decide +kernel

def L46 : List (Nat × Nat × Nat) := (5, 1, 15060881583152037891) :: L45

theorem g46 : Good L46 := good_cons _ _ (safeC_sound L45 g45 5 1 15060881583152037891 s45) g45

theorem s46 : safeC L46 5 1 15204433821274472451 = true := by decide +kernel

def L47 : List (Nat × Nat × Nat) := (5, 1, 15204433821274472451) :: L46

theorem g47 : Good L47 := good_cons _ _ (safeC_sound L46 g46 5 1 15204433821274472451 s46) g46

theorem s47 : safeC L47 5 1 17366161642412310531 = true := by decide +kernel

def L48 : List (Nat × Nat × Nat) := (5, 1, 17366161642412310531) :: L47

theorem g48 : Good L48 := good_cons _ _ (safeC_sound L47 g47 5 1 17366161642412310531 s47) g47

theorem s48 : safeC L48 6 1 15060318633198616579 = true := by decide +kernel

def L49 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616579) :: L48

theorem g49 : Good L49 := good_cons _ _ (safeC_sound L48 g48 6 1 15060318633198616579 s48) g48

theorem s49 : safeC L49 4 0 15060318633198616717 = true := by decide +kernel

def L50 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616717) :: L49

theorem g50 : Good L50 := good_cons _ _ (safeC_sound L49 g49 4 0 15060318633198616717 s49) g49

theorem s50 : safeC L50 4 0 15060318633198649357 = true := by decide +kernel

def L51 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649357) :: L50

theorem g51 : Good L51 := good_cons _ _ (safeC_sound L50 g50 4 0 15060318633198649357 s50) g50

theorem s51 : safeC L51 4 0 15060318635346100237 = true := by decide +kernel

def L52 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100237) :: L51

theorem g52 : Good L52 := good_cons _ _ (safeC_sound L51 g51 4 0 15060318635346100237 s51) g51

theorem s52 : safeC L52 4 1 15060318650378485773 = true := by decide +kernel

def L53 : List (Nat × Nat × Nat) := (4, 1, 15060318650378485773) :: L52

theorem g53 : Good L53 := good_cons _ _ (safeC_sound L52 g52 4 1 15060318650378485773 s52) g52

theorem s53 : safeC L53 3 0 15060318667558355085 = true := by decide +kernel

def L54 : List (Nat × Nat × Nat) := (3, 0, 15060318667558355085) :: L53

theorem g54 : Good L54 := good_cons _ _ (safeC_sound L53 g53 3 0 15060318667558355085 s53) g53

theorem s54 : safeC L54 3 0 15060318667558387725 = true := by decide +kernel

def L55 : List (Nat × Nat × Nat) := (3, 0, 15060318667558387725) :: L54

theorem g55 : Good L55 := good_cons _ _ (safeC_sound L54 g54 3 0 15060318667558387725 s54) g54

theorem s55 : safeC L55 3 0 15060318667826790413 = true := by decide +kernel

def L56 : List (Nat × Nat × Nat) := (3, 0, 15060318667826790413) :: L55

theorem g56 : Good L56 := good_cons _ _ (safeC_sound L55 g55 3 0 15060318667826790413 s55) g55

theorem s56 : safeC L56 3 0 15060318669705838605 = true := by decide +kernel

def L57 : List (Nat × Nat × Nat) := (3, 0, 15060318669705838605) :: L56

theorem g57 : Good L57 := good_cons _ _ (safeC_sound L56 g56 3 0 15060318669705838605 s56) g56

theorem s57 : safeC L57 3 1 15060318684738224141 = true := by decide +kernel

def L58 : List (Nat × Nat × Nat) := (3, 1, 15060318684738224141) :: L57

theorem g58 : Good L58 := good_cons _ _ (safeC_sound L57 g57 3 1 15060318684738224141 s57) g57

theorem s58 : safeC L58 3 1 15061444567465197581 = true := by decide +kernel

def L59 : List (Nat × Nat × Nat) := (3, 1, 15061444567465197581) :: L58

theorem g59 : Good L59 := good_cons _ _ (safeC_sound L58 g58 3 1 15061444567465197581 s58) g58

theorem s59 : safeC L59 3 1 15062570467372040205 = true := by decide +kernel

def L60 : List (Nat × Nat × Nat) := (3, 1, 15062570467372040205) :: L59

theorem g60 : Good L60 := good_cons _ _ (safeC_sound L59 g59 3 1 15062570467372040205 s59) g59

theorem s60 : safeC L60 3 1 15348549043710066701 = true := by decide +kernel

def L61 : List (Nat × Nat × Nat) := (3, 1, 15348549043710066701) :: L60

theorem g61 : Good L61 := good_cons _ _ (safeC_sound L60 g60 3 1 15348549043710066701 s60) g60

theorem s61 : safeC L61 3 1 15636779419861778445 = true := by decide +kernel

def L62 : List (Nat × Nat × Nat) := (3, 1, 15636779419861778445) :: L61

theorem g62 : Good L62 := good_cons _ _ (safeC_sound L61 g61 3 1 15636779419861778445 s61) g61

theorem s62 : safeC L62 3 0 17366161676772048909 = true := by decide +kernel

def L63 : List (Nat × Nat × Nat) := (3, 0, 17366161676772048909) :: L62

theorem g63 : Good L63 := good_cons _ _ (safeC_sound L62 g62 3 0 17366161676772048909 s62) g62

theorem s63 : safeC L63 4 1 15060318667558354957 = true := by decide +kernel

def L64 : List (Nat × Nat × Nat) := (4, 1, 15060318667558354957) :: L63

theorem g64 : Good L64 := good_cons _ _ (safeC_sound L63 g63 4 1 15060318667558354957 s63) g63

theorem s64 : safeC L64 4 1 15061444533105459213 = true := by decide +kernel

def L65 : List (Nat × Nat × Nat) := (4, 1, 15061444533105459213) :: L64

theorem g65 : Good L65 := good_cons _ _ (safeC_sound L64 g64 4 1 15061444533105459213 s64) g64

theorem s65 : safeC L65 4 1 15062570433012301837 = true := by decide +kernel

def L66 : List (Nat × Nat × Nat) := (4, 1, 15062570433012301837) :: L65

theorem g66 : Good L66 := good_cons _ _ (safeC_sound L65 g65 4 1 15062570433012301837 s65) g65

theorem s66 : safeC L66 4 1 15348549009350328333 = true := by decide +kernel

def L67 : List (Nat × Nat × Nat) := (4, 1, 15348549009350328333) :: L66

theorem g67 : Good L67 := good_cons _ _ (safeC_sound L66 g66 4 1 15348549009350328333 s66) g66

theorem s67 : safeC L67 4 1 15636779385502040077 = true := by decide +kernel

def L68 : List (Nat × Nat × Nat) := (4, 1, 15636779385502040077) :: L67

theorem g68 : Good L68 := good_cons _ _ (safeC_sound L67 g67 4 1 15636779385502040077 s67) g67

theorem s68 : safeC L68 4 0 17366161642412310541 = true := by decide +kernel

def L69 : List (Nat × Nat × Nat) := (4, 0, 17366161642412310541) :: L68

theorem g69 : Good L69 := good_cons _ _ (safeC_sound L68 g68 4 0 17366161642412310541 s68) g68

theorem s69 : safeC L69 5 1 15060318633198616589 = true := by decide +kernel

def L70 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616589) :: L69

theorem g70 : Good L70 := good_cons _ _ (safeC_sound L69 g69 5 1 15060318633198616589 s69) g69

theorem s70 : safeC L70 4 0 15060318633198616729 = true := by decide +kernel

def L71 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616729) :: L70

theorem g71 : Good L71 := good_cons _ _ (safeC_sound L70 g70 4 0 15060318633198616729 s70) g70

theorem s71 : safeC L71 4 0 15060318633198616777 = true := by decide +kernel

def L72 : List (Nat × Nat × Nat) := (4, 0, 15060318633198616777) :: L71

theorem g72 : Good L72 := good_cons _ _ (safeC_sound L71 g71 4 0 15060318633198616777 s71) g71

theorem s72 : safeC L72 3 0 15060318667558355097 = true := by decide +kernel

def L73 : List (Nat × Nat × Nat) := (3, 0, 15060318667558355097) :: L72

theorem g73 : Good L73 := good_cons _ _ (safeC_sound L72 g72 3 0 15060318667558355097 s72) g72

theorem s73 : safeC L73 3 0 15060318667558355145 = true := by decide +kernel

def L74 : List (Nat × Nat × Nat) := (3, 0, 15060318667558355145) :: L73

theorem g74 : Good L74 := good_cons _ _ (safeC_sound L73 g73 3 0 15060318667558355145 s73) g73

theorem s74 : safeC L74 3 0 15060318684738224265 = true := by decide +kernel

def L75 : List (Nat × Nat × Nat) := (3, 0, 15060318684738224265) :: L74

theorem g75 : Good L75 := good_cons _ _ (safeC_sound L74 g74 3 0 15060318684738224265 s74) g74

theorem s75 : safeC L75 3 0 15060319217314168969 = true := by decide +kernel

def L76 : List (Nat × Nat × Nat) := (3, 0, 15060319217314168969) :: L75

theorem g76 : Good L76 := good_cons _ _ (safeC_sound L75 g75 3 0 15060319217314168969 s75) g75

theorem s76 : safeC L76 3 0 15062570467372040329 = true := by decide +kernel

def L77 : List (Nat × Nat × Nat) := (3, 0, 15062570467372040329) :: L76

theorem g77 : Good L77 := good_cons _ _ (safeC_sound L76 g76 3 0 15062570467372040329 s76) g76

theorem s77 : safeC L77 3 0 15096347464577319049 = true := by decide +kernel

def L78 : List (Nat × Nat × Nat) := (3, 0, 15096347464577319049) :: L77

theorem g78 : Good L78 := good_cons _ _ (safeC_sound L77 g77 3 0 15096347464577319049 s77) g77

theorem s78 : safeC L78 3 0 15636779419861778569 = true := by decide +kernel

def L79 : List (Nat × Nat × Nat) := (3, 0, 15636779419861778569) :: L78

theorem g79 : Good L79 := good_cons _ _ (safeC_sound L78 g78 3 0 15636779419861778569 s78) g78

theorem s79 : safeC L79 4 0 15060318667558355081 = true := by decide +kernel

def L80 : List (Nat × Nat × Nat) := (4, 0, 15060318667558355081) :: L79

theorem g80 : Good L80 := good_cons _ _ (safeC_sound L79 g79 4 0 15060318667558355081 s79) g79

theorem s80 : safeC L80 4 0 15060319182954430601 = true := by decide +kernel

def L81 : List (Nat × Nat × Nat) := (4, 0, 15060319182954430601) :: L80

theorem g81 : Good L81 := good_cons _ _ (safeC_sound L80 g80 4 0 15060319182954430601 s80) g80

theorem s81 : safeC L81 4 0 15062570433012301961 = true := by decide +kernel

def L82 : List (Nat × Nat × Nat) := (4, 0, 15062570433012301961) :: L81

theorem g82 : Good L82 := good_cons _ _ (safeC_sound L81 g81 4 0 15062570433012301961 s81) g81

theorem s82 : safeC L82 4 0 15096347430217580681 = true := by decide +kernel

def L83 : List (Nat × Nat × Nat) := (4, 0, 15096347430217580681) :: L82

theorem g83 : Good L83 := good_cons _ _ (safeC_sound L82 g82 4 0 15096347430217580681 s82) g82

theorem s83 : safeC L83 4 0 15636779385502040201 = true := by decide +kernel

def L84 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040201) :: L83

theorem g84 : Good L84 := good_cons _ _ (safeC_sound L83 g83 4 0 15636779385502040201 s83) g83

theorem s84 : safeC L84 5 0 15060318633198616713 = true := by decide +kernel

def L85 : List (Nat × Nat × Nat) := (5, 0, 15060318633198616713) :: L84

theorem g85 : Good L85 := good_cons _ _ (safeC_sound L84 g84 5 0 15060318633198616713 s84) g84

theorem s85 : safeC L85 4 0 15060318633198649609 = true := by decide +kernel

def L86 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649609) :: L85

theorem g86 : Good L86 := good_cons _ _ (safeC_sound L85 g85 4 0 15060318633198649609 s85) g85

theorem s86 : safeC L86 3 0 15060318633198653453 = true := by decide +kernel

def L87 : List (Nat × Nat × Nat) := (3, 0, 15060318633198653453) :: L86

theorem g87 : Good L87 := good_cons _ _ (safeC_sound L86 g86 3 0 15060318633198653453 s86) g86

theorem s87 : safeC L87 3 0 15060318633198653705 = true := by decide +kernel

def L88 : List (Nat × Nat × Nat) := (3, 0, 15060318633198653705) :: L87

theorem g88 : Good L88 := good_cons _ _ (safeC_sound L87 g87 3 0 15060318633198653705 s87) g87

theorem s88 : safeC L88 3 0 15060318633198669833 = true := by decide +kernel

def L89 : List (Nat × Nat × Nat) := (3, 0, 15060318633198669833) :: L88

theorem g89 : Good L89 := good_cons _ _ (safeC_sound L88 g88 3 0 15060318633198669833 s88) g88

theorem s89 : safeC L89 3 0 15060318667558391817 = true := by decide +kernel

def L90 : List (Nat × Nat × Nat) := (3, 0, 15060318667558391817) :: L89

theorem g90 : Good L90 := good_cons _ _ (safeC_sound L89 g89 3 0 15060318667558391817 s89) g89

theorem s90 : safeC L90 3 0 15060336225384697865 = true := by decide +kernel

def L91 : List (Nat × Nat × Nat) := (3, 0, 15060336225384697865) :: L90

theorem g91 : Good L91 := good_cons _ _ (safeC_sound L90 g90 3 0 15060336225384697865 s90) g90

theorem s91 : safeC L91 3 0 15060459370687008777 = true := by decide +kernel

def L92 : List (Nat × Nat × Nat) := (3, 0, 15060459370687008777) :: L91

theorem g92 : Good L92 := good_cons _ _ (safeC_sound L91 g91 3 0 15060459370687008777 s91) g91

theorem s92 : safeC L92 3 0 15062570433012338697 = true := by decide +kernel

def L93 : List (Nat × Nat × Nat) := (3, 0, 15062570433012338697) :: L92

theorem g93 : Good L93 := good_cons _ _ (safeC_sound L92 g92 3 0 15062570433012338697 s92) g92

theorem s93 : safeC L93 3 0 15636779385502076937 = true := by decide +kernel

def L94 : List (Nat × Nat × Nat) := (3, 0, 15636779385502076937) :: L93

theorem g94 : Good L94 := good_cons _ _ (safeC_sound L93 g93 3 0 15636779385502076937 s93) g93

theorem s94 : safeC L94 4 0 15060318633198653449 = true := by decide +kernel

def L95 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653449) :: L94

theorem g95 : Good L95 := good_cons _ _ (safeC_sound L94 g94 4 0 15060318633198653449 s94) g94

theorem s95 : safeC L95 4 0 15060318633198665737 = true := by decide +kernel

def L96 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665737) :: L95

theorem g96 : Good L96 := good_cons _ _ (safeC_sound L95 g95 4 0 15060318633198665737 s95) g95

theorem s96 : safeC L96 3 0 15060318667558387977 = true := by decide +kernel

def L97 : List (Nat × Nat × Nat) := (3, 0, 15060318667558387977) :: L96

theorem g97 : Good L97 := good_cons _ _ (safeC_sound L96 g96 3 0 15060318667558387977 s96) g96

theorem s97 : safeC L97 3 0 15060318667558404105 = true := by decide +kernel

def L98 : List (Nat × Nat × Nat) := (3, 0, 15060318667558404105) :: L97

theorem g98 : Good L98 := good_cons _ _ (safeC_sound L97 g97 3 0 15060318667558404105 s97) g97

theorem s98 : safeC L98 3 0 15060318684738256905 = true := by decide +kernel

def L99 : List (Nat × Nat × Nat) := (3, 0, 15060318684738256905) :: L98

theorem g99 : Good L99 := good_cons _ _ (safeC_sound L98 g98 3 0 15060318684738256905 s98) g98

theorem s99 : safeC L99 3 0 15060459405046743049 = true := by decide +kernel

def L100 : List (Nat × Nat × Nat) := (3, 0, 15060459405046743049) :: L99

theorem g100 : Good L100 := good_cons _ _ (safeC_sound L99 g99 3 0 15060459405046743049 s99) g99

theorem s100 : safeC L100 3 0 15062570467372072969 = true := by decide +kernel

def L101 : List (Nat × Nat × Nat) := (3, 0, 15062570467372072969) :: L100

theorem g101 : Good L101 := good_cons _ _ (safeC_sound L100 g100 3 0 15062570467372072969 s100) g100

theorem s101 : safeC L101 3 0 15636779419861811209 = true := by decide +kernel

def L102 : List (Nat × Nat × Nat) := (3, 0, 15636779419861811209) :: L101

theorem g102 : Good L102 := good_cons _ _ (safeC_sound L101 g101 3 0 15636779419861811209 s101) g101

theorem s102 : safeC L102 4 0 15060318667558387721 = true := by decide +kernel

def L103 : List (Nat × Nat × Nat) := (4, 0, 15060318667558387721) :: L102

theorem g103 : Good L103 := good_cons _ _ (safeC_sound L102 g102 4 0 15060318667558387721 s102) g102

theorem s103 : safeC L103 3 0 15060459370687004685 = true := by decide +kernel

def L104 : List (Nat × Nat × Nat) := (3, 0, 15060459370687004685) :: L103

theorem g104 : Good L104 := good_cons _ _ (safeC_sound L103 g103 3 0 15060459370687004685 s103) g103

theorem s104 : safeC L104 3 0 15060459370687004937 = true := by decide +kernel

def L105 : List (Nat × Nat × Nat) := (3, 0, 15060459370687004937) :: L104

theorem g105 : Good L105 := good_cons _ _ (safeC_sound L104 g104 3 0 15060459370687004937 s104) g104

theorem s105 : safeC L105 3 0 15060459370687021065 = true := by decide +kernel

def L106 : List (Nat × Nat × Nat) := (3, 0, 15060459370687021065) :: L105

theorem g106 : Good L106 := good_cons _ _ (safeC_sound L105 g105 3 0 15060459370687021065 s105) g105

theorem s106 : safeC L106 3 0 15060460470198632457 = true := by decide +kernel

def L107 : List (Nat × Nat × Nat) := (3, 0, 15060460470198632457) :: L106

theorem g107 : Good L107 := good_cons _ _ (safeC_sound L106 g106 3 0 15060460470198632457 s106) g106

theorem s107 : safeC L107 3 0 15060476962873049097 = true := by decide +kernel

def L108 : List (Nat × Nat × Nat) := (3, 0, 15060476962873049097) :: L107

theorem g108 : Good L108 := good_cons _ _ (safeC_sound L107 g107 3 0 15060476962873049097 s107) g107

theorem s108 : safeC L108 3 0 15060529739431182345 = true := by decide +kernel

def L109 : List (Nat × Nat × Nat) := (3, 0, 15060529739431182345) :: L108

theorem g109 : Good L109 := good_cons _ _ (safeC_sound L108 g108 3 0 15060529739431182345 s108) g108

theorem s109 : safeC L109 3 0 15062711170500689929 = true := by decide +kernel

def L110 : List (Nat × Nat × Nat) := (3, 0, 15062711170500689929) :: L109

theorem g110 : Good L110 := good_cons _ _ (safeC_sound L109 g109 3 0 15062711170500689929 s109) g109

theorem s110 : safeC L110 3 0 15636920122990428169 = true := by decide +kernel

def L111 : List (Nat × Nat × Nat) := (3, 0, 15636920122990428169) :: L110

theorem g111 : Good L111 := good_cons _ _ (safeC_sound L110 g110 3 0 15636920122990428169 s110) g110

theorem s111 : safeC L111 4 0 15060459370687004681 = true := by decide +kernel

def L112 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004681) :: L111

theorem g112 : Good L112 := good_cons _ _ (safeC_sound L111 g111 4 0 15060459370687004681 s111) g111

theorem s112 : safeC L112 4 0 15062570433012334601 = true := by decide +kernel

def L113 : List (Nat × Nat × Nat) := (4, 0, 15062570433012334601) :: L112

theorem g113 : Good L113 := good_cons _ _ (safeC_sound L112 g112 4 0 15062570433012334601 s112) g112

theorem s113 : safeC L113 4 0 15636779385502072841 = true := by decide +kernel

def L114 : List (Nat × Nat × Nat) := (4, 0, 15636779385502072841) :: L113

theorem g114 : Good L114 := good_cons _ _ (safeC_sound L113 g113 4 0 15636779385502072841 s113) g113

theorem s114 : safeC L114 5 0 15060318633198649353 = true := by decide +kernel

def L115 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649353) :: L114

theorem g115 : Good L115 := good_cons _ _ (safeC_sound L114 g114 5 0 15060318633198649353 s114) g114

theorem s115 : safeC L115 4 0 15060318635346165769 = true := by decide +kernel

def L116 : List (Nat × Nat × Nat) := (4, 0, 15060318635346165769) :: L115

theorem g116 : Good L116 := good_cons _ _ (safeC_sound L115 g115 4 0 15060318635346165769 s115) g115

theorem s116 : safeC L116 4 0 15060318635362877449 = true := by decide +kernel

def L117 : List (Nat × Nat × Nat) := (4, 0, 15060318635362877449) :: L116

theorem g117 : Good L117 := good_cons _ _ (safeC_sound L116 g116 4 0 15060318635362877449 s116) g116

theorem s117 : safeC L117 4 0 15060318635614535689 = true := by decide +kernel

def L118 : List (Nat × Nat × Nat) := (4, 0, 15060318635614535689) :: L117

theorem g118 : Good L118 := good_cons _ _ (safeC_sound L117 g117 4 0 15060318635614535689 s117) g117

theorem s118 : safeC L118 4 0 15060318636419842057 = true := by decide +kernel

def L119 : List (Nat × Nat × Nat) := (4, 0, 15060318636419842057) :: L118

theorem g119 : Good L119 := good_cons _ _ (safeC_sound L118 g118 4 0 15060318636419842057 s118) g118

theorem s119 : safeC L119 3 0 15060318669705904137 = true := by decide +kernel

def L120 : List (Nat × Nat × Nat) := (3, 0, 15060318669705904137) :: L119

theorem g120 : Good L120 := good_cons _ _ (safeC_sound L119 g119 3 0 15060318669705904137 s119) g119

theorem s120 : safeC L120 3 0 15060318669722615817 = true := by decide +kernel

def L121 : List (Nat × Nat × Nat) := (3, 0, 15060318669722615817) :: L120

theorem g121 : Good L121 := good_cons _ _ (safeC_sound L120 g120 3 0 15060318669722615817 s120) g120

theorem s121 : safeC L121 3 0 15060318669974274057 = true := by decide +kernel

def L122 : List (Nat × Nat × Nat) := (3, 0, 15060318669974274057) :: L121

theorem g122 : Good L122 := good_cons _ _ (safeC_sound L121 g121 3 0 15060318669974274057 s121) g121

theorem s122 : safeC L122 3 0 15060318670779580425 = true := by decide +kernel

def L123 : List (Nat × Nat × Nat) := (3, 0, 15060318670779580425) :: L122

theorem g123 : Good L123 := good_cons _ _ (safeC_sound L122 g122 3 0 15060318670779580425 s122) g122

theorem s123 : safeC L123 3 0 15060318686885707785 = true := by decide +kernel

def L124 : List (Nat × Nat × Nat) := (3, 0, 15060318686885707785) :: L123

theorem g124 : Good L124 := good_cons _ _ (safeC_sound L123 g123 3 0 15060318686885707785 s123) g123

theorem s124 : safeC L124 3 0 15062570469519523849 = true := by decide +kernel

def L125 : List (Nat × Nat × Nat) := (3, 0, 15062570469519523849) :: L124

theorem g125 : Good L125 := good_cons _ _ (safeC_sound L124 g124 3 0 15062570469519523849 s124) g124

theorem s125 : safeC L125 3 0 15636779422009262089 = true := by decide +kernel

def L126 : List (Nat × Nat × Nat) := (3, 0, 15636779422009262089) :: L125

theorem g126 : Good L126 := good_cons _ _ (safeC_sound L125 g125 3 0 15636779422009262089 s125) g125

theorem s126 : safeC L126 4 0 15060318669705838601 = true := by decide +kernel

def L127 : List (Nat × Nat × Nat) := (4, 0, 15060318669705838601) :: L126

theorem g127 : Good L127 := good_cons _ _ (safeC_sound L126 g126 4 0 15060318669705838601 s126) g126

theorem s127 : safeC L127 4 0 15062570435159785481 = true := by decide +kernel

def L128 : List (Nat × Nat × Nat) := (4, 0, 15062570435159785481) :: L127

theorem g128 : Good L128 := good_cons _ _ (safeC_sound L127 g127 4 0 15062570435159785481 s127) g127

theorem s128 : safeC L128 4 0 15636779387649523721 = true := by decide +kernel

def L129 : List (Nat × Nat × Nat) := (4, 0, 15636779387649523721) :: L128

theorem g129 : Good L129 := good_cons _ _ (safeC_sound L128 g128 4 0 15636779387649523721 s128) g128

theorem s129 : safeC L129 5 0 15060318635346100233 = true := by decide +kernel

def L130 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100233) :: L129

theorem g130 : Good L130 := good_cons _ _ (safeC_sound L129 g129 5 0 15060318635346100233 s129) g129

theorem s130 : safeC L130 4 0 15060318667826790409 = true := by decide +kernel

def L131 : List (Nat × Nat × Nat) := (4, 0, 15060318667826790409) :: L130

theorem g131 : Good L131 := good_cons _ _ (safeC_sound L130 g130 4 0 15060318667826790409 s130) g130

theorem s131 : safeC L131 3 0 15060318685006659593 = true := by decide +kernel

def L132 : List (Nat × Nat × Nat) := (3, 0, 15060318685006659593) :: L131

theorem g132 : Good L132 := good_cons _ _ (safeC_sound L131 g131 3 0 15060318685006659593 s131) g131

theorem s132 : safeC L132 3 0 15060318685275095049 = true := by decide +kernel

def L133 : List (Nat × Nat × Nat) := (3, 0, 15060318685275095049) :: L132

theorem g133 : Good L133 := good_cons _ _ (safeC_sound L132 g132 3 0 15060318685275095049 s132) g132

theorem s133 : safeC L133 3 1 15061444584645066761 = true := by decide +kernel

def L134 : List (Nat × Nat × Nat) := (3, 1, 15061444584645066761) :: L133

theorem g134 : Good L134 := good_cons _ _ (safeC_sound L133 g133 3 1 15061444584645066761 s133) g133

theorem s134 : safeC L134 3 1 15062570484551909385 = true := by decide +kernel

def L135 : List (Nat × Nat × Nat) := (3, 1, 15062570484551909385) :: L134

theorem g135 : Good L135 := good_cons _ _ (safeC_sound L134 g134 3 1 15062570484551909385 s134) g134

theorem s135 : safeC L135 3 1 15348549060889935881 = true := by decide +kernel

def L136 : List (Nat × Nat × Nat) := (3, 1, 15348549060889935881) :: L135

theorem g136 : Good L136 := good_cons _ _ (safeC_sound L135 g135 3 1 15348549060889935881 s135) g135

theorem s136 : safeC L136 3 1 15636779437041647625 = true := by decide +kernel

def L137 : List (Nat × Nat × Nat) := (3, 1, 15636779437041647625) :: L136

theorem g137 : Good L137 := good_cons _ _ (safeC_sound L136 g136 3 1 15636779437041647625 s136) g136

theorem s137 : safeC L137 4 1 15060318684738224137 = true := by decide +kernel

def L138 : List (Nat × Nat × Nat) := (4, 1, 15060318684738224137) :: L137

theorem g138 : Good L138 := good_cons _ _ (safeC_sound L137 g137 4 1 15060318684738224137 s137) g137

theorem s138 : safeC L138 4 1 15062570467372040201 = true := by decide +kernel

def L139 : List (Nat × Nat × Nat) := (4, 1, 15062570467372040201) :: L138

theorem g139 : Good L139 := good_cons _ _ (safeC_sound L138 g138 4 1 15062570467372040201 s138) g138

theorem s139 : safeC L139 4 1 15636779419861778441 = true := by decide +kernel

def L140 : List (Nat × Nat × Nat) := (4, 1, 15636779419861778441) :: L139

theorem g140 : Good L140 := good_cons _ _ (safeC_sound L139 g139 4 1 15636779419861778441 s139) g139

theorem s140 : safeC L140 5 1 15060318667558354953 = true := by decide +kernel

def L141 : List (Nat × Nat × Nat) := (5, 1, 15060318667558354953) :: L140

theorem g141 : Good L141 := good_cons _ _ (safeC_sound L140 g140 5 1 15060318667558354953 s140) g140

theorem s141 : safeC L141 3 0 15062570433012305933 = true := by decide +kernel

def L142 : List (Nat × Nat × Nat) := (3, 0, 15062570433012305933) :: L141

theorem g142 : Good L142 := good_cons _ _ (safeC_sound L141 g141 3 0 15062570433012305933 s141) g141

theorem s142 : safeC L142 3 0 15062570433012306185 = true := by decide +kernel

def L143 : List (Nat × Nat × Nat) := (3, 0, 15062570433012306185) :: L142

theorem g143 : Good L143 := good_cons _ _ (safeC_sound L142 g142 3 0 15062570433012306185 s142) g142

theorem s143 : safeC L143 3 0 15062570467372044297 = true := by decide +kernel

def L144 : List (Nat × Nat × Nat) := (3, 0, 15062570467372044297) :: L143

theorem g144 : Good L144 := good_cons _ _ (safeC_sound L143 g143 3 0 15062570467372044297 s143) g143

theorem s144 : safeC L144 3 0 15062588025198350345 = true := by decide +kernel

def L145 : List (Nat × Nat × Nat) := (3, 0, 15062588025198350345) :: L144

theorem g145 : Good L145 := good_cons _ _ (safeC_sound L144 g144 3 0 15062588025198350345 s144) g144

theorem s145 : safeC L145 3 0 15063696332919148553 = true := by decide +kernel

def L146 : List (Nat × Nat × Nat) := (3, 0, 15063696332919148553) :: L145

theorem g146 : Good L146 := good_cons _ _ (safeC_sound L145 g145 3 0 15063696332919148553 s145) g145

theorem s146 : safeC L146 3 0 15639031185315729417 = true := by decide +kernel

def L147 : List (Nat × Nat × Nat) := (3, 0, 15639031185315729417) :: L146

theorem g147 : Good L147 := good_cons _ _ (safeC_sound L146 g146 3 0 15639031185315729417 s146) g146

theorem s147 : safeC L147 4 0 15062570433012305929 = true := by decide +kernel

def L148 : List (Nat × Nat × Nat) := (4, 0, 15062570433012305929) :: L147

theorem g148 : Good L148 := good_cons _ _ (safeC_sound L147 g147 4 0 15062570433012305929 s147) g147

theorem s148 : safeC L148 4 1 15063696332919144457 = true := by decide +kernel

def L149 : List (Nat × Nat × Nat) := (4, 1, 15063696332919144457) :: L148

theorem g149 : Good L149 := good_cons _ _ (safeC_sound L148 g148 4 1 15063696332919144457 s148) g148

theorem s149 : safeC L149 4 1 15639031185315725321 = true := by decide +kernel

def L150 : List (Nat × Nat × Nat) := (4, 1, 15639031185315725321) :: L149

theorem g150 : Good L150 := good_cons _ _ (safeC_sound L149 g149 4 1 15639031185315725321 s149) g149

theorem s150 : safeC L150 5 1 15062570433012301833 = true := by decide +kernel

def L151 : List (Nat × Nat × Nat) := (5, 1, 15062570433012301833) :: L150

theorem g151 : Good L151 := good_cons _ _ (safeC_sound L150 g150 5 1 15062570433012301833 s150) g150

theorem s151 : safeC L151 5 1 15636779385502040073 = true := by decide +kernel

def L152 : List (Nat × Nat × Nat) := (5, 1, 15636779385502040073) :: L151

theorem g152 : Good L152 := good_cons _ _ (safeC_sound L151 g151 5 1 15636779385502040073 s151) g151

theorem s152 : safeC L152 6 1 15060318633198616585 = true := by decide +kernel

def L153 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616585) :: L152

theorem g153 : Good L153 := good_cons _ _ (safeC_sound L152 g152 6 1 15060318633198616585 s152) g152

theorem s153 : safeC L153 4 1 15060318633198616785 = true := by decide +kernel

def L154 : List (Nat × Nat × Nat) := (4, 1, 15060318633198616785) :: L153

theorem g154 : Good L154 := good_cons _ _ (safeC_sound L153 g153 4 1 15060318633198616785 s153) g153

theorem s154 : safeC L154 4 0 15060318633198649489 = true := by decide +kernel

def L155 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649489) :: L154

theorem g155 : Good L155 := good_cons _ _ (safeC_sound L154 g154 4 0 15060318633198649489 s154) g154

theorem s155 : safeC L155 4 0 15060318635346100369 = true := by decide +kernel

def L156 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100369) :: L155

theorem g156 : Good L156 := good_cons _ _ (safeC_sound L155 g155 4 0 15060318635346100369 s155) g155

theorem s156 : safeC L156 4 1 15060318701918093457 = true := by decide +kernel

def L157 : List (Nat × Nat × Nat) := (4, 1, 15060318701918093457) :: L156

theorem g157 : Good L157 := good_cons _ _ (safeC_sound L156 g156 4 1 15060318701918093457 s156) g156

theorem s157 : safeC L157 4 1 15060319182954430609 = true := by decide +kernel

def L158 : List (Nat × Nat × Nat) := (4, 1, 15060319182954430609) :: L157

theorem g158 : Good L158 := good_cons _ _ (safeC_sound L157 g157 4 1 15060319182954430609 s157) g157

theorem s158 : safeC L158 4 1 15064822232825987217 = true := by decide +kernel

def L159 : List (Nat × Nat × Nat) := (4, 1, 15064822232825987217) :: L158

theorem g159 : Good L159 := good_cons _ _ (safeC_sound L158 g158 4 1 15064822232825987217 s158) g158

theorem s159 : safeC L159 4 1 15096347430217580689 = true := by decide +kernel

def L160 : List (Nat × Nat × Nat) := (4, 1, 15096347430217580689) :: L159

theorem g160 : Good L160 := good_cons _ _ (safeC_sound L159 g159 4 1 15096347430217580689 s159) g159

theorem s160 : safeC L160 4 0 15636779385502040209 = true := by decide +kernel

def L161 : List (Nat × Nat × Nat) := (4, 0, 15636779385502040209) :: L160

theorem g161 : Good L161 := good_cons _ _ (safeC_sound L160 g160 4 0 15636779385502040209 s160) g160

theorem s161 : safeC L161 5 1 15060318633198616721 = true := by decide +kernel

def L162 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616721) :: L161

theorem g162 : Good L162 := good_cons _ _ (safeC_sound L161 g161 5 1 15060318633198616721 s161) g161

theorem s162 : safeC L162 4 0 15060318633198649537 = true := by decide +kernel

def L163 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649537) :: L162

theorem g163 : Good L163 := good_cons _ _ (safeC_sound L162 g162 4 0 15060318633198649537 s162) g162

theorem s163 : safeC L163 4 0 15060318635346100417 = true := by decide +kernel

def L164 : List (Nat × Nat × Nat) := (4, 0, 15060318635346100417) :: L163

theorem g164 : Good L164 := good_cons _ _ (safeC_sound L163 g163 4 0 15060318635346100417 s163) g163

theorem s164 : safeC L164 4 1 15060318908076523713 = true := by decide +kernel

def L165 : List (Nat × Nat × Nat) := (4, 1, 15060318908076523713) :: L164

theorem g165 : Good L165 := good_cons _ _ (safeC_sound L164 g164 4 1 15060318908076523713 s164) g164

theorem s165 : safeC L165 4 1 15060319182954430657 = true := by decide +kernel

def L166 : List (Nat × Nat × Nat) := (4, 1, 15060319182954430657) :: L165

theorem g166 : Good L166 := good_cons _ _ (safeC_sound L165 g165 4 1 15060319182954430657 s165) g165

theorem s166 : safeC L166 4 1 15078333031708098753 = true := by decide +kernel

def L167 : List (Nat × Nat × Nat) := (4, 1, 15078333031708098753) :: L166

theorem g167 : Good L167 := good_cons _ _ (safeC_sound L166 g166 4 1 15078333031708098753 s166) g166

theorem s167 : safeC L167 4 1 15096347430217580737 = true := by decide +kernel

def L168 : List (Nat × Nat × Nat) := (4, 1, 15096347430217580737) :: L167

theorem g168 : Good L168 := good_cons _ _ (safeC_sound L167 g167 4 1 15096347430217580737 s167) g167

theorem s168 : safeC L168 4 0 15204433821274472641 = true := by decide +kernel

def L169 : List (Nat × Nat × Nat) := (4, 0, 15204433821274472641) :: L168

theorem g169 : Good L169 := good_cons _ _ (safeC_sound L168 g168 4 0 15204433821274472641 s168) g168

theorem s169 : safeC L169 5 1 15060318633198616769 = true := by decide +kernel

def L170 : List (Nat × Nat × Nat) := (5, 1, 15060318633198616769) :: L169

theorem g170 : Good L170 := good_cons _ _ (safeC_sound L169 g169 5 1 15060318633198616769 s169) g169

theorem s170 : safeC L170 4 0 15060318633198649729 = true := by decide +kernel

def L171 : List (Nat × Nat × Nat) := (4, 0, 15060318633198649729) :: L170

theorem g171 : Good L171 := good_cons _ _ (safeC_sound L170 g170 4 0 15060318633198649729 s170) g170

theorem s171 : safeC L171 4 0 15060318633198653569 = true := by decide +kernel

def L172 : List (Nat × Nat × Nat) := (4, 0, 15060318633198653569) :: L171

theorem g172 : Good L172 := good_cons _ _ (safeC_sound L171 g171 4 0 15060318633198653569 s171) g171

theorem s172 : safeC L172 4 0 15060318633198665857 = true := by decide +kernel

def L173 : List (Nat × Nat × Nat) := (4, 0, 15060318633198665857) :: L172

theorem g173 : Good L173 := good_cons _ _ (safeC_sound L172 g172 4 0 15060318633198665857 s172) g172

theorem s173 : safeC L173 4 0 15060319182954463361 = true := by decide +kernel

def L174 : List (Nat × Nat × Nat) := (4, 0, 15060319182954463361) :: L173

theorem g174 : Good L174 := good_cons _ _ (safeC_sound L173 g173 4 0 15060319182954463361 s173) g173

theorem s174 : safeC L174 4 0 15060459370687004801 = true := by decide +kernel

def L175 : List (Nat × Nat × Nat) := (4, 0, 15060459370687004801) :: L174

theorem g175 : Good L175 := good_cons _ _ (safeC_sound L174 g174 4 0 15060459370687004801 s174) g174

theorem s175 : safeC L175 4 0 15096347430217613441 = true := by decide +kernel

def L176 : List (Nat × Nat × Nat) := (4, 0, 15096347430217613441) :: L175

theorem g176 : Good L176 := good_cons _ _ (safeC_sound L175 g175 4 0 15096347430217613441 s175) g175

theorem s176 : safeC L176 5 0 15060318633198649473 = true := by decide +kernel

def L177 : List (Nat × Nat × Nat) := (5, 0, 15060318633198649473) :: L176

theorem g177 : Good L177 := good_cons _ _ (safeC_sound L176 g176 5 0 15060318633198649473 s176) g176

theorem s177 : safeC L177 5 0 15060318635346100353 = true := by decide +kernel

def L178 : List (Nat × Nat × Nat) := (5, 0, 15060318635346100353) :: L177

theorem g178 : Good L178 := good_cons _ _ (safeC_sound L177 g177 5 0 15060318635346100353 s177) g177

theorem s178 : safeC L178 5 1 15060319182954430593 = true := by decide +kernel

def L179 : List (Nat × Nat × Nat) := (5, 1, 15060319182954430593) :: L178

theorem g179 : Good L179 := good_cons _ _ (safeC_sound L178 g178 5 1 15060319182954430593 s178) g178

theorem s179 : safeC L179 5 1 15096347430217580673 = true := by decide +kernel

def L180 : List (Nat × Nat × Nat) := (5, 1, 15096347430217580673) :: L179

theorem g180 : Good L180 := good_cons _ _ (safeC_sound L179 g179 5 1 15096347430217580673 s179) g179

theorem s180 : safeC L180 6 1 15060318633198616705 = true := by decide +kernel

def L181 : List (Nat × Nat × Nat) := (6, 1, 15060318633198616705) :: L180

theorem g181 : Good L181 := good_cons _ _ (safeC_sound L180 g180 6 1 15060318633198616705 s180) g180

theorem s181 : safeC L181 4 1 15060318633198653697 = true := by decide +kernel

def L182 : List (Nat × Nat × Nat) := (4, 1, 15060318633198653697) :: L181

theorem g182 : Good L182 := good_cons _ _ (safeC_sound L181 g181 4 1 15060318633198653697 s181) g181

theorem s182 : safeC L182 4 1 15060318633198665985 = true := by decide +kernel

def L183 : List (Nat × Nat × Nat) := (4, 1, 15060318633198665985) :: L182

theorem g183 : Good L183 := good_cons _ _ (safeC_sound L182 g182 4 1 15060318633198665985 s182) g182

theorem s183 : safeC L183 4 0 15060318635346133249 = true := by decide +kernel

def L184 : List (Nat × Nat × Nat) := (4, 0, 15060318635346133249) :: L183

theorem g184 : Good L184 := good_cons _ _ (safeC_sound L183 g183 4 0 15060318635346133249 s183) g183

theorem s184 : safeC L184 4 1 15060319732710277377 = true := by decide +kernel

def L185 : List (Nat × Nat × Nat) := (4, 1, 15060319732710277377) :: L184

theorem g185 : Good L185 := good_cons _ _ (safeC_sound L184 g184 4 1 15060319732710277377 s184) g184

theorem s185 : safeC L185 4 1 15060459370687004929 = true := by decide +kernel

def L186 : List (Nat × Nat × Nat) := (4, 1, 15060459370687004929) :: L185

theorem g186 : Good L186 := good_cons _ _ (safeC_sound L185 g185 4 1 15060459370687004929 s185) g185

theorem s186 : safeC L186 4 0 15096347430217613569 = true := by decide +kernel

def L187 : List (Nat × Nat × Nat) := (4, 0, 15096347430217613569) :: L186

theorem g187 : Good L187 := good_cons _ _ (safeC_sound L186 g186 4 0 15096347430217613569 s186) g186

theorem s187 : safeC L187 5 1 15060318633198649601 = true := by decide +kernel

def L188 : List (Nat × Nat × Nat) := (5, 1, 15060318633198649601) :: L187

theorem g188 : Good L188 := good_cons _ _ (safeC_sound L187 g187 5 1 15060318633198649601 s187) g187

theorem s188 : safeC L188 4 1 15060318633198669825 = true := by decide +kernel

def L189 : List (Nat × Nat × Nat) := (4, 1, 15060318633198669825) :: L188

theorem g189 : Good L189 := good_cons _ _ (safeC_sound L188 g188 4 1 15060318633198669825 s188) g188

theorem s189 : safeC L189 4 0 15060318635346137089 = true := by decide +kernel

def L190 : List (Nat × Nat × Nat) := (4, 0, 15060318635346137089) :: L189

theorem g190 : Good L190 := good_cons _ _ (safeC_sound L189 g189 4 0 15060318635346137089 s189) g189

theorem s190 : safeC L190 3 0 15060336225384697859 = true := by decide +kernel

def L191 : List (Nat × Nat × Nat) := (3, 0, 15060336225384697859) :: L190

theorem g191 : Good L191 := good_cons _ _ (safeC_sound L190 g190 3 0 15060336225384697859 s190) g190

theorem s191 : safeC L191 3 0 15060336225384697985 = true := by decide +kernel

def L192 : List (Nat × Nat × Nat) := (3, 0, 15060336225384697985) :: L191

theorem g192 : Good L192 := good_cons _ _ (safeC_sound L191 g191 3 0 15060336225384697985 s191) g191

theorem s192 : safeC L192 3 1 15060336225384698113 = true := by decide +kernel

def L193 : List (Nat × Nat × Nat) := (3, 1, 15060336225384698113) :: L192

theorem g193 : Good L193 := good_cons _ _ (safeC_sound L192 g192 3 1 15060336225384698113 s192) g192

theorem s193 : safeC L193 3 1 15060336225384714241 = true := by decide +kernel

def L194 : List (Nat × Nat × Nat) := (3, 1, 15060336225384714241) :: L193

theorem g194 : Good L194 := good_cons _ _ (safeC_sound L193 g193 3 1 15060336225384714241 s193) g193

theorem s194 : safeC L194 3 0 15060336225385222145 = true := by decide +kernel

def L195 : List (Nat × Nat × Nat) := (3, 0, 15060336225385222145) :: L194

theorem g195 : Good L195 := good_cons _ _ (safeC_sound L194 g194 3 0 15060336225385222145 s194) g194

theorem s195 : safeC L195 3 0 15060336227532181505 = true := by decide +kernel

def L196 : List (Nat × Nat × Nat) := (3, 0, 15060336227532181505) :: L195

theorem g196 : Good L196 := good_cons _ _ (safeC_sound L195 g195 3 0 15060336227532181505 s195) g195

theorem s196 : safeC L196 3 1 15060337324896325633 = true := by decide +kernel

def L197 : List (Nat × Nat × Nat) := (3, 1, 15060337324896325633) :: L196

theorem g197 : Good L197 := good_cons _ _ (safeC_sound L196 g196 3 1 15060337324896325633 s196) g196

theorem s197 : safeC L197 3 1 15060476962873053185 = true := by decide +kernel

def L198 : List (Nat × Nat × Nat) := (3, 1, 15060476962873053185) :: L197

theorem g198 : Good L198 := good_cons _ _ (safeC_sound L197 g197 3 1 15060476962873053185 s197) g197

theorem s198 : safeC L198 3 0 15062588025198383105 = true := by decide +kernel

def L199 : List (Nat × Nat × Nat) := (3, 0, 15062588025198383105) :: L198

theorem g199 : Good L199 := good_cons _ _ (safeC_sound L198 g198 3 0 15062588025198383105 s198) g198

theorem s199 : safeC L199 4 1 15060336225384697857 = true := by decide +kernel

def L200 : List (Nat × Nat × Nat) := (4, 1, 15060336225384697857) :: L199

theorem g200 : Good L200 := good_cons _ _ (safeC_sound L199 g199 4 1 15060336225384697857 s199) g199

theorem s200 : safeC L200 4 1 15060459370687008769 = true := by decide +kernel

def L201 : List (Nat × Nat × Nat) := (4, 1, 15060459370687008769) :: L200

theorem g201 : Good L201 := good_cons _ _ (safeC_sound L200 g200 4 1 15060459370687008769 s200) g200

theorem s201 : safeC L201 4 0 15062570433012338689 = true := by decide +kernel

def L202 : List (Nat × Nat × Nat) := (4, 0, 15062570433012338689) :: L201

theorem g202 : Good L202 := good_cons _ _ (safeC_sound L201 g201 4 0 15062570433012338689 s201) g201

theorem s202 : safeC L202 5 1 15060318633198653441 = true := by decide +kernel

def L203 : List (Nat × Nat × Nat) := (5, 1, 15060318633198653441) :: L202

theorem g203 : Good L203 := good_cons _ _ (safeC_sound L202 g202 5 1 15060318633198653441 s202) g202

theorem s203 : safeC L203 4 0 15060318635346149377 = true := by decide +kernel

def L204 : List (Nat × Nat × Nat) := (4, 0, 15060318635346149377) :: L203

theorem g204 : Good L204 := good_cons _ _ (safeC_sound L203 g203 4 0 15060318635346149377 s203) g203

theorem s204 : safeC L204 4 1 15060389001942843393 = true := by decide +kernel

def L205 : List (Nat × Nat × Nat) := (4, 1, 15060389001942843393) :: L204

theorem g205 : Good L205 := good_cons _ _ (safeC_sound L204 g204 4 1 15060389001942843393 s204) g204

theorem s205 : safeC L205 4 1 15060459370687021057 = true := by decide +kernel

def L206 : List (Nat × Nat × Nat) := (4, 1, 15060459370687021057) :: L205

theorem g206 : Good L206 := good_cons _ _ (safeC_sound L205 g205 4 1 15060459370687021057 s205) g205

theorem s206 : safeC L206 4 0 15060881583152087041 = true := by decide +kernel

def L207 : List (Nat × Nat × Nat) := (4, 0, 15060881583152087041) :: L206

theorem g207 : Good L207 := good_cons _ _ (safeC_sound L206 g206 4 0 15060881583152087041 s206) g206

theorem s207 : safeC L207 5 1 15060318633198665729 = true := by decide +kernel

def L208 : List (Nat × Nat × Nat) := (5, 1, 15060318633198665729) :: L207

theorem g208 : Good L208 := good_cons _ _ (safeC_sound L207 g207 5 1 15060318633198665729 s207) g207

theorem s208 : safeC L208 4 0 15060318635346198529 = true := by decide +kernel

def L209 : List (Nat × Nat × Nat) := (4, 0, 15060318635346198529) :: L208

theorem g209 : Good L209 := good_cons _ _ (safeC_sound L208 g208 4 0 15060318635346198529 s208) g208

theorem s209 : safeC L209 4 0 15060318635362910209 = true := by decide +kernel

def L210 : List (Nat × Nat × Nat) := (4, 0, 15060318635362910209) :: L209

theorem g210 : Good L210 := good_cons _ _ (safeC_sound L209 g209 4 0 15060318635362910209 s209) g209

theorem s210 : safeC L210 4 0 15060318635614568449 = true := by decide +kernel

def L211 : List (Nat × Nat × Nat) := (4, 0, 15060318635614568449) :: L210

theorem g211 : Good L211 := good_cons _ _ (safeC_sound L210 g210 4 0 15060318635614568449 s210) g210

theorem s211 : safeC L211 4 0 15060318636419874817 = true := by decide +kernel

def L212 : List (Nat × Nat × Nat) := (4, 0, 15060318636419874817) :: L211

theorem g212 : Good L212 := good_cons _ _ (safeC_sound L211 g211 4 0 15060318636419874817 s211) g211

theorem s212 : safeC L212 4 0 15060459372834488321 = true := by decide +kernel

def L213 : List (Nat × Nat × Nat) := (4, 0, 15060459372834488321) :: L212

theorem g213 : Good L213 := good_cons _ _ (safeC_sound L212 g212 4 0 15060459372834488321 s212) g212

theorem s213 : safeC L213 5 0 15060318635346132993 = true := by decide +kernel

def L214 : List (Nat × Nat × Nat) := (5, 0, 15060318635346132993) :: L213

theorem g214 : Good L214 := good_cons _ _ (safeC_sound L213 g213 5 0 15060318635346132993 s213) g213

theorem s214 : safeC L214 4 0 15060459370687070209 = true := by decide +kernel

def L215 : List (Nat × Nat × Nat) := (4, 0, 15060459370687070209) :: L214

theorem g215 : Good L215 := good_cons _ _ (safeC_sound L214 g214 4 0 15060459370687070209 s214) g214

theorem s215 : safeC L215 4 1 15060460470198632449 = true := by decide +kernel

def L216 : List (Nat × Nat × Nat) := (4, 1, 15060460470198632449) :: L215

theorem g216 : Good L216 := good_cons _ _ (safeC_sound L215 g215 4 1 15060460470198632449 s215) g215

theorem s216 : safeC L216 3 0 15060476962873049091 = true := by decide +kernel

def L217 : List (Nat × Nat × Nat) := (3, 0, 15060476962873049091) :: L216

theorem g217 : Good L217 := good_cons _ _ (safeC_sound L216 g216 3 0 15060476962873049091 s216) g216

theorem s217 : safeC L217 3 0 15060476962873049217 = true := by decide +kernel

def L218 : List (Nat × Nat × Nat) := (3, 0, 15060476962873049217) :: L217

theorem g218 : Good L218 := good_cons _ _ (safeC_sound L217 g217 3 0 15060476962873049217 s217) g217

theorem s218 : safeC L218 3 1 15060476962873049345 = true := by decide +kernel

def L219 : List (Nat × Nat × Nat) := (3, 1, 15060476962873049345) :: L218

theorem g219 : Good L219 := good_cons _ _ (safeC_sound L218 g218 3 1 15060476962873049345 s218) g218

theorem s219 : safeC L219 3 1 15060476962873065473 = true := by decide +kernel

def L220 : List (Nat × Nat × Nat) := (3, 1, 15060476962873065473) :: L219

theorem g220 : Good L220 := good_cons _ _ (safeC_sound L219 g219 3 1 15060476962873065473 s219) g219

theorem s220 : safeC L220 3 0 15060476962873114625 = true := by decide +kernel

def L221 : List (Nat × Nat × Nat) := (3, 0, 15060476962873114625) :: L220

theorem g221 : Good L221 := good_cons _ _ (safeC_sound L220 g220 3 0 15060476962873114625 s220) g220

theorem s221 : safeC L221 3 0 15060476962873573377 = true := by decide +kernel

def L222 : List (Nat × Nat × Nat) := (3, 0, 15060476962873573377) :: L221

theorem g222 : Good L222 := good_cons _ _ (safeC_sound L221 g221 3 0 15060476962873573377 s221) g221

theorem s222 : safeC L222 3 0 15060476965020532737 = true := by decide +kernel

def L223 : List (Nat × Nat × Nat) := (3, 0, 15060476965020532737) :: L222

theorem g223 : Good L223 := good_cons _ _ (safeC_sound L222 g222 3 0 15060476965020532737 s222) g222

theorem s223 : safeC L223 3 1 15060478062384676865 = true := by decide +kernel

def L224 : List (Nat × Nat × Nat) := (3, 1, 15060478062384676865) :: L223

theorem g224 : Good L224 := good_cons _ _ (safeC_sound L223 g223 3 1 15060478062384676865 s223) g223

theorem s224 : safeC L224 3 1 15060547331617226753 = true := by decide +kernel

def L225 : List (Nat × Nat × Nat) := (3, 1, 15060547331617226753) :: L224

theorem g225 : Good L225 := good_cons _ _ (safeC_sound L224 g224 3 1 15060547331617226753 s224) g224

theorem s225 : safeC L225 4 1 15060476962873049089 = true := by decide +kernel

def L226 : List (Nat × Nat × Nat) := (4, 1, 15060476962873049089) :: L225

theorem g226 : Good L226 := good_cons _ _ (safeC_sound L225 g225 4 1 15060476962873049089 s225) g225

theorem s226 : safeC L226 4 1 15060529739431182337 = true := by decide +kernel

def L227 : List (Nat × Nat × Nat) := (4, 1, 15060529739431182337) :: L226

theorem g227 : Good L227 := good_cons _ _ (safeC_sound L226 g226 4 1 15060529739431182337 s226) g226

theorem s227 : safeC L227 5 1 15060459370687004673 = true := by decide +kernel

def L228 : List (Nat × Nat × Nat) := (5, 1, 15060459370687004673) :: L227

theorem g228 : Good L228 := good_cons _ _ (safeC_sound L227 g227 5 1 15060459370687004673 s227) g227

theorem s228 : safeC L228 6 1 15060318633198649345 = true := by decide +kernel

def L229 : List (Nat × Nat × Nat) := (6, 1, 15060318633198649345) :: L228

theorem g229 : Good L229 := good_cons _ _ (safeC_sound L228 g228 6 1 15060318633198649345 s228) g228

theorem s229 : safeC L229 4 0 15060318635346165889 = true := by decide +kernel

def L230 : List (Nat × Nat × Nat) := (4, 0, 15060318635346165889) :: L229

theorem g230 : Good L230 := good_cons _ _ (safeC_sound L229 g229 4 0 15060318635346165889 s229) g229

theorem s230 : safeC L230 4 1 15060318635362942977 = true := by decide +kernel

def L231 : List (Nat × Nat × Nat) := (4, 1, 15060318635362942977) :: L230

theorem g231 : Good L231 := good_cons _ _ (safeC_sound L230 g230 4 1 15060318635362942977 s230) g230

theorem s231 : safeC L231 4 1 15060318635614601217 = true := by decide +kernel

def L232 : List (Nat × Nat × Nat) := (4, 1, 15060318635614601217) :: L231

theorem g232 : Good L232 := good_cons _ _ (safeC_sound L231 g231 4 1 15060318635614601217 s231) g231

theorem s232 : safeC L232 4 1 15060318636419907585 = true := by decide +kernel

def L233 : List (Nat × Nat × Nat) := (4, 1, 15060318636419907585) :: L232

theorem g233 : Good L233 := good_cons _ _ (safeC_sound L232 g232 4 1 15060318636419907585 s232) g232

theorem s233 : safeC L233 4 0 15060459372834521089 = true := by decide +kernel

def L234 : List (Nat × Nat × Nat) := (4, 0, 15060459372834521089) :: L233

theorem g234 : Good L234 := good_cons _ _ (safeC_sound L233 g233 4 0 15060459372834521089 s233) g233

theorem s234 : safeC L234 5 1 15060318635346165761 = true := by decide +kernel

def L235 : List (Nat × Nat × Nat) := (5, 1, 15060318635346165761) :: L234

theorem g235 : Good L235 := good_cons _ _ (safeC_sound L234 g234 5 1 15060318635346165761 s234) g234

theorem s235 : safeC L235 5 1 15060318635362877441 = true := by decide +kernel

def L236 : List (Nat × Nat × Nat) := (5, 1, 15060318635362877441) :: L235

theorem g236 : Good L236 := good_cons _ _ (safeC_sound L235 g235 5 1 15060318635362877441 s235) g235

theorem s236 : safeC L236 4 0 15060318635614535809 = true := by decide +kernel

def L237 : List (Nat × Nat × Nat) := (4, 0, 15060318635614535809) :: L236

theorem g237 : Good L237 := good_cons _ _ (safeC_sound L236 g236 4 0 15060318635614535809 s236) g236

theorem s237 : safeC L237 4 1 15060318635631312897 = true := by decide +kernel

def L238 : List (Nat × Nat × Nat) := (4, 1, 15060318635631312897) :: L237

theorem g238 : Good L238 := good_cons _ _ (safeC_sound L237 g237 4 1 15060318635631312897 s237) g237

theorem s238 : safeC L238 4 1 15060318636688277505 = true := by decide +kernel

def L239 : List (Nat × Nat × Nat) := (4, 1, 15060318636688277505) :: L238

theorem g239 : Good L239 := good_cons _ _ (safeC_sound L238 g238 4 1 15060318636688277505 s238) g238

theorem s239 : safeC L239 4 0 15060318669974274049 = true := by decide +kernel

def L240 : List (Nat × Nat × Nat) := (4, 0, 15060318669974274049) :: L239

theorem g240 : Good L240 := good_cons _ _ (safeC_sound L239 g239 4 0 15060318669974274049 s239) g239

theorem s240 : safeC L240 5 1 15060318635614535681 = true := by decide +kernel

def L241 : List (Nat × Nat × Nat) := (5, 1, 15060318635614535681) :: L240

theorem g241 : Good L241 := good_cons _ _ (safeC_sound L240 g240 5 1 15060318635614535681 s240) g240

theorem s241 : safeC L241 5 1 15060318636419842049 = true := by decide +kernel

def L242 : List (Nat × Nat × Nat) := (5, 1, 15060318636419842049) :: L241

theorem g242 : Good L242 := good_cons _ _ (safeC_sound L241 g241 5 1 15060318636419842049 s241) g241

theorem s242 : safeC L242 6 1 15060318635346100225 = true := by decide +kernel

def L243 : List (Nat × Nat × Nat) := (6, 1, 15060318635346100225) :: L242

theorem g243 : Good L243 := good_cons _ _ (safeC_sound L242 g242 6 1 15060318635346100225 s242) g242

theorem s243 : safeC L243 7 2 15060318633198616577 = true := by decide +kernel

def L244 : List (Nat × Nat × Nat) := (7, 2, 15060318633198616577) :: L243

theorem g244 : Good L244 := good_cons _ _ (safeC_sound L243 g243 7 2 15060318633198616577 s243) g243

theorem search : safe 7 2 S0 = true := safeC_sound L244 g244 7 2 S0 (by decide +kernel)

theorem main : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (10 : Nat).testBit t.val ∧
    w.getD q.val false = (35 : Nat).testBit t.val ∧
    w.getD r.val false = (44 : Nat).testBit t.val) := by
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

end PEqualNP.Outside.L_meta_60381

theorem PEqualNP.Outside.L_meta_60381 : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (10 : Nat).testBit t.val ∧
    w.getD q.val false = (35 : Nat).testBit t.val ∧
    w.getD r.val false = (44 : Nat).testBit t.val) :=
  PEqualNP.Outside.L_meta_60381.main
