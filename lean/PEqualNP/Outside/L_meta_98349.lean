import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_98349_aux

def M : ℕ := 4294967295

def evalT : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (· &&& ·) M
  | .or, l => (l.foldr (· ||| ·) 0) &&& M
  | _, _ => 0

def tstep (t : List ℕ) (g : Gate) : List ℕ :=
  t ++ [evalT g.op (g.inputs.map fun i => t.getD i 0)]

def T0 : List ℕ := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]
def Ft : ℕ := 4293721856
def Gt : ℕ := 4291624704

def cands (t : List ℕ) : List ℕ :=
  [M, 0] ++ (0 :: t).map (· &&& M) ++
    (0 :: t).flatMap (fun a => (0 :: t).flatMap fun b => [a &&& (b &&& M), (a ||| (b ||| 0)) &&& M])

def Ok : List ℕ → ℕ → Prop
  | t, 0 => Ft ∈ t ∧ Gt ∈ t
  | t, k+1 => (Ft ∈ t ∧ Gt ∈ t) ∨ ∃ v ∈ cands t, Ok (t ++ [v]) k

def miss (t : List ℕ) : ℕ := (if Ft ∈ t then 0 else 1) + (if Gt ∈ t then 0 else 1)

theorem FG_ne : Ft ≠ Gt := by decide

theorem miss_step (t : List ℕ) (v : ℕ) : miss t ≤ miss (t ++ [v]) + 1 := by
  have hne := FG_ne
  unfold miss
  simp only [List.mem_append, List.mem_singleton]
  by_cases h1 : Ft ∈ t <;> by_cases h2 : Gt ∈ t <;> by_cases h3 : Ft = v <;>
    by_cases h4 : Gt = v <;> simp_all

theorem miss_ne (t : List ℕ) (v : ℕ) (h1 : v ≠ Ft) (h2 : v ≠ Gt) :
    miss (t ++ [v]) = miss t := by
  unfold miss
  simp only [List.mem_append, List.mem_singleton]
  have a1 : ¬ Ft = v := fun h => h1 h.symm
  have a2 : ¬ Gt = v := fun h => h2 h.symm
  simp [a1, a2]

theorem miss_le : ∀ k t, Ok t k → miss t ≤ k := by
  intro k
  induction k with
  | zero => intro t h; simp [Ok] at h; simp [miss, h.1, h.2]
  | succ k ih =>
    intro t h
    rcases h with h | ⟨v, _, hv⟩
    · simp [miss, h.1, h.2]
    · have := ih _ hv
      have := miss_step t v
      omega

def okb : List ℕ → ℕ → Bool
  | t, 0 => decide (Ft ∈ t) && decide (Gt ∈ t)
  | t, k+1 => (decide (Ft ∈ t) && decide (Gt ∈ t)) ||
      (if k + 1 ≤ miss t then
        ([Ft, Gt].filter fun v => decide (v ∈ cands t)).any fun v => okb (t ++ [v]) k
       else (cands t).any fun v => okb (t ++ [v]) k)

theorem okb_of_Ok : ∀ k t, Ok t k → okb t k = true := by
  intro k
  induction k with
  | zero => intro t h; simp [Ok] at h; simp [okb, h.1, h.2]
  | succ k ih =>
    intro t h
    rcases h with h | ⟨v, hv, hok⟩
    · simp [okb, h.1, h.2]
    · simp only [okb, Bool.or_eq_true]
      right
      split_ifs with hm
      · have hvFG : v = Ft ∨ v = Gt := by
          by_contra hc
          push_neg at hc
          have := miss_le _ _ hok
          rw [miss_ne t v hc.1 hc.2] at this
          omega
        rw [List.any_eq_true]
        refine ⟨v, ?_, ih _ hok⟩
        rw [List.mem_filter]
        refine ⟨?_, by simpa using hv⟩
        rcases hvFG with rfl | rfl <;> simp
      · rw [List.any_eq_true]
        exact ⟨v, hv, ih _ hok⟩

def D : List ℕ := [4294967295, 0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760,
  2290649224, 4008636142, 2694881440, 4210752250, 2852170240, 4289396650, 2863267840, 4294945450,
  3233857728, 4244438268, 3422604288, 4291624908, 3435921408, 4294954188, 4026593280, 4293984240,
  4042260480, 4294963440, 4278190080, 4294967040]

theorem cands_sub : ∀ v ∈ cands T0, v ∈ D := by decide +kernel

theorem s0 : okb (T0 ++ [4294967295]) 3 = false := by decide +kernel
theorem s1 : okb (T0 ++ [0]) 3 = false := by decide +kernel
theorem s2 : okb (T0 ++ [2863311530]) 3 = false := by decide +kernel
theorem s3 : okb (T0 ++ [3435973836]) 3 = false := by decide +kernel
theorem s4 : okb (T0 ++ [4042322160]) 3 = false := by decide +kernel
theorem s5 : okb (T0 ++ [4278255360]) 3 = false := by decide +kernel
theorem s6 : okb (T0 ++ [4294901760]) 3 = false := by decide +kernel
theorem s7 : okb (T0 ++ [2290649224]) 3 = false := by decide +kernel
theorem s8 : okb (T0 ++ [4008636142]) 3 = false := by decide +kernel
theorem s9 : okb (T0 ++ [2694881440]) 3 = false := by decide +kernel
theorem s10 : okb (T0 ++ [4210752250]) 3 = false := by decide +kernel
theorem s11 : okb (T0 ++ [2852170240]) 3 = false := by decide +kernel
theorem s12 : okb (T0 ++ [4289396650]) 3 = false := by decide +kernel
theorem s13 : okb (T0 ++ [2863267840]) 3 = false := by decide +kernel
theorem s14 : okb (T0 ++ [4294945450]) 3 = false := by decide +kernel
theorem s15 : okb (T0 ++ [3233857728]) 3 = false := by decide +kernel
theorem s16 : okb (T0 ++ [4244438268]) 3 = false := by decide +kernel
theorem s17 : okb (T0 ++ [3422604288]) 3 = false := by decide +kernel
theorem s18 : okb (T0 ++ [4291624908]) 3 = false := by decide +kernel
theorem s19 : okb (T0 ++ [3435921408]) 3 = false := by decide +kernel
theorem s20 : okb (T0 ++ [4294954188]) 3 = false := by decide +kernel
theorem s21 : okb (T0 ++ [4026593280]) 3 = false := by decide +kernel
theorem s22 : okb (T0 ++ [4293984240]) 3 = false := by decide +kernel
theorem s23 : okb (T0 ++ [4042260480]) 3 = false := by decide +kernel
theorem s24 : okb (T0 ++ [4294963440]) 3 = false := by decide +kernel
theorem s25 : okb (T0 ++ [4278190080]) 3 = false := by decide +kernel
theorem s26 : okb (T0 ++ [4294967040]) 3 = false := by decide +kernel

theorem allD : ∀ v ∈ D, okb (T0 ++ [v]) 3 = false := by
  intro v hv
  simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
    s19, s20, s21, s22, s23, s24, s25, s26]

theorem T0_not : ¬ (Ft ∈ T0 ∧ Gt ∈ T0) := by decide

theorem miss_T0 : miss T0 = 2 := by decide

theorem okb_false : okb T0 4 = false := by
  have hT := T0_not
  rw [show (4:ℕ) = 3 + 1 from rfl, okb, miss_T0]
  simp only [show ¬ (3 + 1 ≤ 2) from by omega, if_false]
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa using hT, ?_⟩
  rw [List.any_eq_false]
  intro v hv
  rw [allD v (cands_sub v hv)]
  simp

theorem getD_mem (t : List ℕ) (i : ℕ) : t.getD i 0 ∈ 0 :: t := by
  rw [List.getD_eq_getElem?_getD]
  cases h : t[i]? with
  | none => simp
  | some a => exact List.mem_cons_of_mem _ (List.mem_of_getElem? h)

theorem cands_mem (t : List ℕ) (g : Gate) (h : g.op = .and ∨ g.op = .or)
    (hl : g.inputs.length ≤ 2) :
    evalT g.op (g.inputs.map fun i => t.getD i 0) ∈ cands t := by
  rcases g with ⟨op, ins⟩
  simp only at h hl ⊢
  match ins, hl with
  | [], _ =>
    rcases h with rfl | rfl
    · simp [evalT, cands]
    · simp [evalT, cands]
  | [i], _ =>
    have hm : t.getD i 0 &&& M ∈ cands t := by
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.2 ⟨_, getD_mem t i, rfl⟩
    rcases h with rfl | rfl
    · exact hm
    · show (t.getD i 0 ||| 0) &&& M ∈ cands t
      rw [Nat.or_zero]; exact hm
  | [i, j], _ =>
    rcases h with rfl | rfl
    · show t.getD i 0 &&& (t.getD j 0 &&& M) ∈ cands t
      apply List.mem_append_right
      exact List.mem_flatMap.2 ⟨_, getD_mem t i, List.mem_flatMap.2 ⟨_, getD_mem t j, by simp⟩⟩
    · show (t.getD i 0 ||| (t.getD j 0 ||| 0)) &&& M ∈ cands t
      apply List.mem_append_right
      exact List.mem_flatMap.2 ⟨_, getD_mem t i, List.mem_flatMap.2 ⟨_, getD_mem t j, by simp⟩⟩
  | _ :: _ :: _ :: _, hl => simp at hl

def tables (gs : List Gate) (t : List ℕ) : List ℕ := gs.foldl tstep t

theorem Ok_of_gates : ∀ (gs : List Gate) (t : List ℕ) (k : ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) → gs.length ≤ k →
    Ft ∈ tables gs t → Gt ∈ tables gs t → Ok t k := by
  intro gs
  induction gs with
  | nil =>
    intro t k _ _ h1 h2
    cases k with
    | zero => exact ⟨h1, h2⟩
    | succ k => exact Or.inl ⟨h1, h2⟩
  | cons g gs ih =>
    intro t k hg hk h1 h2
    cases k with
    | zero => simp at hk
    | succ k =>
      right
      have hg0 := hg g (by simp)
      refine ⟨_, cands_mem t g hg0.1 hg0.2, ?_⟩
      exact ih (tstep t g) k (fun g' hg' => hg g' (by simp [hg'])) (by simpa using hk) h1 h2

/-! ## Bits -/

theorem tb_M (r : ℕ) (hr : r < 32) : M.testBit r = true := by
  show (2 ^ 32 - 1).testBit r = true
  rw [Nat.testBit_two_pow_sub_one]
  simpa using hr

theorem evalT_bit (r : ℕ) (hr : r < 32) (op : GateOp) (hop : op = .and ∨ op = .or)
    (l : List ℕ) : (evalT op l).testBit r = op.eval (l.map (·.testBit r)) := by
  rcases hop with rfl | rfl
  · induction l with
    | nil => simp [evalT, GateOp.eval, tb_M r hr]
    | cons a l ih =>
      simp only [evalT, GateOp.eval, List.foldr_cons, Nat.testBit_land, List.map_cons,
        List.all_cons] at ih ⊢
      rw [ih]; simp
  · have : ∀ l : List ℕ, (l.foldr (· ||| ·) 0).testBit r = l.any (·.testBit r) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [Nat.testBit_lor, ih]
    simp [evalT, GateOp.eval, Nat.testBit_land, tb_M r hr, this, List.any_map]

def Rel (r : ℕ) (w : List Bool) (t : List ℕ) : Prop :=
  w.length = t.length ∧ ∀ i, w.getD i false = (t.getD i 0).testBit r

theorem getD_snoc {α : Type} (l : List α) (a d : α) (i : ℕ) :
    (l ++ [a]).getD i d = if i < l.length then l.getD i d else if i = l.length then a else d := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2
    rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, i - l.length = m + 1 := ⟨i - l.length - 1, by omega⟩
    rw [hm]; simp

theorem rel_step (r : ℕ) (hr : r < 32) (w : List Bool) (t : List ℕ) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (h : Rel r w t) :
    Rel r (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (tstep t g) := by
  refine ⟨by simp [tstep, h.1], ?_⟩
  intro i
  unfold tstep
  rw [getD_snoc, getD_snoc, h.1]
  split_ifs
  · exact h.2 i
  · rw [evalT_bit r hr _ hg, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact h.2 j
  · simp

theorem rel_fold (r : ℕ) (hr : r < 32) : ∀ (gs : List Gate) (w : List Bool) (t : List ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) → Rel r w t →
    Rel r (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w)
      (tables gs t) := by
  intro gs
  induction gs with
  | nil => intro w t _ h; exact h
  | cons g gs ih =>
    intro w t hg h
    exact ih _ _ (fun g' hg' => hg g' (by simp [hg'])) (rel_step r hr w t g (hg g (by simp)) h)

theorem bound_fold : ∀ (gs : List Gate) (t : List ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) → (∀ v ∈ t, v ≤ M) → ∀ v ∈ tables gs t, v ≤ M := by
  intro gs
  induction gs with
  | nil => intro t _ h; exact h
  | cons g gs ih =>
    intro t hg h
    apply ih _ (fun g' hg' => hg g' (by simp [hg']))
    intro v hv
    simp only [tstep, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact h v hv
    · rcases hg g (by simp) with h' | h'
      · rw [h']
        generalize (g.inputs.map fun i => t.getD i 0) = l
        induction l with
        | nil => simp [evalT]
        | cons a l ih2 =>
          exact le_trans Nat.and_le_right ih2
      · rw [h']; exact Nat.and_le_right

def enc (x : Fin 5 → Bool) : ℕ :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat

theorem enc_lt (x : Fin 5 → Bool) : enc x < 32 := by
  unfold enc
  have := Bool.toNat_le (x 0); have := Bool.toNat_le (x 1); have := Bool.toNat_le (x 2)
  have := Bool.toNat_le (x 3); have := Bool.toNat_le (x 4)
  omega

theorem enc_surj : ∀ r : Fin 32, enc (fun i => r.val.testBit i) = r.val := by decide

theorem ofFn5 (x : Fin 5 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4] := by
  simp [List.ofFn_succ]

def enc' (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat

theorem base_bits' : ∀ b0 b1 b2 b3 b4 : Bool, ∀ i : Fin 5,
    [b0, b1, b2, b3, b4].getD i false = (T0.getD i 0).testBit (enc' b0 b1 b2 b3 b4) := by
  decide

theorem base_bits (x : Fin 5 → Bool) (i : Fin 5) :
    (List.ofFn x).getD i false = (T0.getD i 0).testBit (enc x) := by
  rw [ofFn5]; exact base_bits' _ _ _ _ _ i

theorem rel_base (x : Fin 5 → Bool) : Rel (enc x) (List.ofFn x) T0 := by
  refine ⟨by simp [T0], ?_⟩
  intro i
  by_cases hi : i < 5
  · exact base_bits x ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp [T0]; omega)]
    simp

theorem eq_of_bits (v w : ℕ) (hv : v ≤ M) (hw : w ≤ M)
    (h : ∀ x : Fin 5 → Bool, v.testBit (enc x) = w.testBit (enc x)) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 32
  · have := h (fun i => r.testBit i)
    rwa [enc_surj ⟨r, hr⟩] at this
  · have h32 : (2:ℕ) ^ 32 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM : M < 2 ^ 32 := by decide
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem mem_of_getD (t : List ℕ) (i v : ℕ) (h : t.getD i 0 = v) (hv : v ≠ 0) : v ∈ t := by
  rw [List.getD_eq_getElem?_getD] at h
  cases h' : t[i]? with
  | none => rw [h'] at h; simp at h; exact absurd h.symm hv
  | some a => rw [h'] at h; simp at h; subst h; exact List.mem_of_getElem? h'

theorem getD_le (t : List ℕ) (h : ∀ v ∈ t, v ≤ M) (i : ℕ) : t.getD i 0 ≤ M := by
  rcases List.mem_cons.1 (getD_mem t i) with h' | h'
  · rw [h']; exact Nat.zero_le _
  · exact h _ h'

def Fl (l : List Bool) : Bool := (List.range 2).foldl (fun acc j => l.getD (2 * j + 1) false ||
      (l.getD (2 * j + 2) false && acc)) (l.getD 0 false)

theorem F_bits' : ∀ b0 b1 b2 b3 b4 : Bool,
    Fl [b0, b1, b2, b3, b4] = Ft.testBit (enc' b0 b1 b2 b3 b4) := by decide

theorem G_bits' : ∀ b0 b1 b2 b3 b4 : Bool,
    Fl ([b0, b1, b2, b3, b4].set 0 false) = Gt.testBit (enc' b0 b1 b2 b3 b4) := by decide

theorem F_bits (x : Fin 5 → Bool) : Fl (List.ofFn x) = Ft.testBit (enc x) := by
  rw [ofFn5]; exact F_bits' _ _ _ _ _

theorem G_bits (x : Fin 5 → Bool) : Fl ((List.ofFn x).set 0 false) = Gt.testBit (enc x) := by
  rw [ofFn5]; exact G_bits' _ _ _ _ _

end PEqualNP.Outside.L_meta_98349_aux

open PEqualNP.Outside.L_meta_98349_aux in
theorem PEqualNP.Outside.L_meta_98349 : let F : List Bool → Bool := fun l => (List.range 2).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) → o < 5 + C.size → (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) → 5 ≤ C.size := by
  intro F C o hM hE _ hG
  by_contra hlt
  have hsz : C.gates.length ≤ 4 := by
    have : C.size < 5 := by omega
    exact Nat.lt_succ_iff.1 this
  have hop : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hM g hg
    simpa using this
  have hop1 : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := fun g hg => (hop g hg).1
  have hrel : ∀ x : Fin 5 → Bool, Rel (enc x) (C.wires (List.ofFn x)) (tables C.gates T0) :=
    fun x => rel_fold (enc x) (enc_lt x) C.gates _ _ hop1 (rel_base x)
  have hb : ∀ v ∈ tables C.gates T0, v ≤ M :=
    bound_fold C.gates T0 hop1 (by simp [T0, M])
  have hF : (tables C.gates T0).getD C.output 0 = Ft := by
    apply eq_of_bits _ _ (getD_le _ hb _) (by decide)
    intro x
    rw [← (hrel x).2 C.output, ← F_bits x]
    exact hE x
  have hGt : (tables C.gates T0).getD o 0 = Gt := by
    apply eq_of_bits _ _ (getD_le _ hb _) (by decide)
    intro x
    rw [← (hrel x).2 o, ← G_bits x]
    exact hG x
  have h1 := mem_of_getD _ _ _ hF (by decide)
  have h2 := mem_of_getD _ _ _ hGt (by decide)
  have hok := Ok_of_gates C.gates T0 4 hop hsz h1 h2
  have := okb_of_Ok _ _ hok
  rw [okb_false] at this
  exact Bool.false_ne_true this
