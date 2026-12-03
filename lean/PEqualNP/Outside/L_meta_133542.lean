import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133542

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W := BitVec 16

def T0 : W := BitVec.ofNat 16 35222
def TU2 : W := BitVec.ofNat 16 35222
def initW : List W := [BitVec.ofNat 16 43690, BitVec.ofNat 16 52428, BitVec.ofNat 16 61680, BitVec.ofNat 16 65280]
def nonConst (w : W) : Prop := w ≠ 0 ∧ w ≠ BitVec.allOnes 16
def keep {α : Type} (b : Bool) (x : α) (xs : List α) : List α := if b then x :: xs else xs
def norm0 (w : W) : W := if w.getLsbD 0 then ~~~w else w
def u2op (d : Nat) (a b : W) : W :=
  if d = 0 then a &&& b else if d = 1 then a &&& ~~~b else if d = 2 then ~~~a &&& b else a ||| b

def bget (w i : Nat) : Nat := (w >>> i) &&& 1

theorem bv_zero_lsb (i : Nat) : (0 : W).getLsbD i = false := Nat.zero_testBit i

theorem bget_eq (w : W) (i : Fin 16) : bget w.toNat i.val = if w.getLsbD i.val then 1 else 0 := by
  unfold bget
  have h1 : (w.toNat >>> i.val) &&& 1 = if w.toNat.testBit i.val then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ i.val) with h | h <;> simp [h]
  rw [h1]
  rfl

theorem toNat_not16 (w : W) : (~~~w).toNat = w.toNat ^^^ 65535 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 16
  · have h1 : (~~~w).toNat.testBit i = (~~~w).getLsbD i := rfl
    have h2 : w.toNat.testBit i = w.getLsbD i := rfl
    have h3 : (65535 : Nat).testBit i = true := by
      have : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
      exact this ⟨i, hi⟩
    rw [h1, h2, h3, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, Bool.xor_true]
  · have h1 : (~~~w).toNat < 2 ^ 16 := (~~~w).isLt
    have h2 : w.toNat < 2 ^ 16 := w.isLt
    have h3 : (65535 : Nat) < 2 ^ 16 := by decide
    have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h3 hp)]
    rfl

theorem nonConst_iff_toNat (w : W) : nonConst w ↔ w.toNat ≠ 0 ∧ w.toNat ≠ 65535 := by
  unfold nonConst
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun e => h1 (BitVec.eq_of_toNat_eq e), fun e => h2 (BitVec.eq_of_toNat_eq e)⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun e => h1 (congrArg BitVec.toNat e), fun e => h2 (congrArg BitVec.toNat e)⟩

theorem norm0_not (w : W) : norm0 (~~~w) = norm0 w := by
  unfold norm0
  have hn : (~~~w).getLsbD 0 = !(w.getLsbD 0) := by
    simp only [BitVec.getLsbD_not, show (0 : Nat) < 16 by decide, decide_true, Bool.true_and]
  rw [hn]
  cases h : w.getLsbD 0
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, BitVec.not_not]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem norm0_getLsbD_zero (w : W) : (norm0 w).getLsbD 0 = false := by
  unfold norm0
  cases h : w.getLsbD 0
  · simp only [Bool.false_eq_true, ↓reduceIte, h]
  · simp only [↓reduceIte, BitVec.getLsbD_not, show (0 : Nat) < 16 by decide, decide_true, Bool.true_and, h, Bool.not_true]

theorem norm0_of_zero_false {w : W} (h : w.getLsbD 0 = false) : norm0 w = w := by
  unfold norm0; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem norm0_nonConst {w : W} (h : nonConst w) : nonConst (norm0 w) := by
  unfold norm0
  cases w.getLsbD 0
  · exact h
  · refine ⟨fun e => h.2 ?_, fun e => h.1 ?_⟩
    · have := congrArg (~~~ ·) e; simpa [BitVec.not_not] using this
    · have := congrArg (~~~ ·) e; simpa [BitVec.not_not] using this

theorem keep_mem {α : Type} {b : Bool} {x y : α} {xs : List α} (h : y ∈ keep b x xs) :
    y = x ∨ y ∈ xs := by
  cases b
  · exact Or.inr h
  · exact List.mem_cons.mp h

theorem mem_keep_of_mem {α : Type} {b : Bool} {x y : α} {xs : List α} (h : y ∈ xs) :
    y ∈ keep b x xs := by
  cases b
  · exact h
  · exact .tail _ h

theorem keep_length {α : Type} (b : Bool) (x : α) (xs : List α) :
    (keep b x xs).length = xs.length + (if b then 1 else 0) := by
  cases b <;> rfl

theorem perm_erase_pair {α : Type} [BEq α] [LawfulBEq α] {U : List α} {a b : α}
    (hnd : U.Nodup) (hne : a ≠ b) :
    let r := (U.erase a).erase b
    (keep (U.contains a) a (keep (U.contains b) b r)).Perm U ∧ a ∉ r ∧ b ∉ r ∧ r.Nodup := by
  intro r
  have pe : ∀ (V : List α) (x : α), (keep (V.contains x) x (V.erase x)).Perm V := fun V x => by
    cases h : V.contains x
    · rw [show keep false x (V.erase x) = V.erase x from rfl,
          List.erase_of_not_mem (by simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h; exact h)]
    · exact (List.perm_cons_erase (by simp only [List.contains_eq_mem, decide_eq_true_eq] at h; exact h)).symm
  have hb : U.contains b = (U.erase a).contains b := by
    simp only [List.contains_eq_mem, List.mem_erase_of_ne hne.symm]
  have p1 : (keep (U.contains b) b r).Perm (U.erase a) := hb ▸ pe (U.erase a) b
  have p2 : (keep (U.contains a) a (keep (U.contains b) b r)).Perm U := by
    have hpe := pe U a
    cases ha : U.contains a
    · rw [ha] at hpe; exact p1.trans hpe
    · rw [ha] at hpe; exact (List.Perm.cons a p1).trans hpe
  exact ⟨p2, fun h => hnd.not_mem_erase (List.mem_of_mem_erase h),
    (hnd.erase a).not_mem_erase, (hnd.erase a).erase b⟩

theorem nodup_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {s r : List α}, s.Nodup → (∀ x ∈ s, x ∈ r) → s.length ≤ r.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, r, hd, hsub => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    have h1 := (List.perm_cons_erase (hsub x (.head _))).length_eq
    have h2 := nodup_length_le hxs fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => hx (e ▸ hy))).mpr (hsub y (.tail _ hy))
    simp only [List.length_cons] at h1 ⊢
    omega

theorem nodup_perm_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {s r : List α}, s.Nodup → s.length = r.length → (∀ x ∈ s, x ∈ r) → s.Perm r
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _ => by cases h
  | x :: xs, r, hd, hl, hsub => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    have p := (List.perm_cons_erase (hsub x (.head _))).symm
    have hlen := p.length_eq
    have hrec := nodup_perm_of_subset hxs (by simp only [List.length_cons] at hl hlen; omega)
      fun y hy => (List.mem_erase_of_ne (fun e : y = x => hx (e ▸ hy))).mpr (hsub y (.tail _ hy))
    exact (List.Perm.cons x hrec).trans p

def inVec (i : Fin 16) : Fin 4 → Bool := fun b => i.val.testBit b.val

theorem tableIndex_inVec (i : Fin 16) : tableIndex (inVec i) = i.val := by
  revert i; decide

def evalGate16 (ws : List W) (g : Gate) : W :=
  let xs := g.inputs.map (fun idx => ws.getD idx 0)
  match g.op with
  | .and => xs.foldr (· &&& ·) (BitVec.allOnes 16)
  | .or  => xs.foldr (· ||| ·) 0
  | .not => ~~~(xs.headD 0)
  | _    => 0

def wires16 : List Gate → List W → List W
  | [], ws => ws
  | g :: gs, ws => wires16 gs (ws ++ [evalGate16 ws g])

theorem getD_map_bit (ws : List W) (idx : Nat) (i : Fin 16) :
    (ws.map (fun v => v.getLsbD i.val)).getD idx false = (ws.getD idx 0).getLsbD i.val := by
  induction ws generalizing idx with
  | nil => simp only [List.map_nil, List.getD_nil, bv_zero_lsb]
  | cons w ws ih =>
    cases idx with
    | zero => rfl
    | succ k => exact ih k

theorem evalGate16_bit (ws : List W) (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (i : Fin 16) :
    (evalGate16 ws g).getLsbD i.val =
      g.op.eval (g.inputs.map (fun idx => (ws.map (fun v => v.getLsbD i.val)).getD idx false)) := by
  have hmap : g.inputs.map (fun idx => (ws.map (fun v => v.getLsbD i.val)).getD idx false) =
      (g.inputs.map (fun idx => ws.getD idx 0)).map (fun v => v.getLsbD i.val) := by
    rw [List.map_map]; apply List.map_congr_left; intro idx _; exact getD_map_bit ws idx i
  rw [hmap]
  unfold evalGate16
  rcases hg with hop | hop | hop
  · rw [hop]; dsimp only; generalize g.inputs.map (fun idx => ws.getD idx 0) = xs
    induction xs with
    | nil => simp only [List.foldr_nil, BitVec.getLsbD_allOnes, i.isLt, decide_true, List.map_nil, GateOp.eval, List.all_nil]
    | cons x xs ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, GateOp.eval, List.all_cons, id_eq, ih]
  · rw [hop]; dsimp only; generalize g.inputs.map (fun idx => ws.getD idx 0) = xs
    induction xs with
    | nil => simp only [List.foldr_nil, bv_zero_lsb, List.map_nil, GateOp.eval, List.any_nil]
    | cons x xs ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, GateOp.eval, List.any_cons, id_eq, ih]
  · have hop' : g.op = GateOp.not := hop
    rw [hop']; dsimp only; generalize g.inputs.map (fun idx => ws.getD idx 0) = xs
    cases xs with
    | nil => simp only [List.headD_nil, BitVec.getLsbD_not, bv_zero_lsb, i.isLt, decide_true, Bool.true_and, Bool.not_false, List.map_nil, GateOp.eval]
    | cons x xs => simp only [List.headD_cons, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, List.map_cons, GateOp.eval]

theorem wires16_bit (gs : List Gate) (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (ws : List W) (i : Fin 16) :
    (wires16 gs ws).map (fun v => v.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun idx => w.getD idx false)])
        (ws.map (fun v => v.getLsbD i.val)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [wires16, List.foldl_cons]
    rw [ih (fun x hx => hgs x (.tail _ hx)) (ws ++ [evalGate16 ws g])]
    rw [List.map_append, List.map_cons, List.map_nil, evalGate16_bit ws g (hgs g (.head _)) i]

theorem initW_bit (i : Fin 16) :
    initW.map (fun v => v.getLsbD i.val) = List.ofFn (inVec i) := by
  revert i; decide

theorem wires16_of_hasCircuitSize {C : Circuit} (hF : FanInTwo C)
    (hEv : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = (35222 : Nat).testBit (tableIndex x)) :
    (wires16 C.gates initW).getD C.output 0 = T0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 16 := ⟨j, hj⟩
  have h1 : ((wires16 C.gates initW).getD C.output 0).getLsbD i.val =
      ((wires16 C.gates initW).map (fun v => v.getLsbD i.val)).getD C.output false :=
    (getD_map_bit (wires16 C.gates initW) C.output i).symm
  rw [h1, wires16_bit C.gates (fun g hg => (hF g hg).1) initW i, initW_bit i]
  change C.eval (List.ofFn (inVec i)) = T0.getLsbD i.val
  rw [hEv (inVec i), tableIndex_inVec i]
  rfl

inductive ReachU2 (T : W) : Nat → List W → Prop where
  | base {S : List W} : S.Perm [T] → nonConst T → ReachU2 T 0 S
  | step {k : Nat} {S r : List W} {a b : W} {d : Nat} {ka kb : Bool} :
      d < 4 → (a :: b :: r).Perm S → nonConst a → nonConst b → a ≠ b →
      nonConst (norm0 (u2op d a b)) → norm0 (u2op d a b) ∉ S →
      a ∉ r → b ∉ r → r.Nodup →
      ReachU2 T k (norm0 (u2op d a b) :: keep ka a (keep kb b r)) →
      ReachU2 T (k + 1) S

inductive ReachB2 (T : W) : Nat → Nat → List W → Prop where
  | base {S : List W} : S.Perm [T] → ReachB2 T 0 0 S
  | notStep {a n : Nat} {S r : List W} {x : W} {kx : Bool} :
      (x :: r).Perm S → nonConst x → (~~~x) ∉ S → x ∉ r → r.Nodup →
      ReachB2 T a n (~~~x :: keep kx x r) → ReachB2 T a (n + 1) S
  | binStep {a n : Nat} {S r : List W} {x y : W} {isOr kx ky : Bool} :
      (x :: y :: r).Perm S → nonConst x → nonConst y → x ≠ y →
      nonConst (if isOr then x ||| y else x &&& y) →
      (if isOr then x ||| y else x &&& y) ∉ S → x ∉ r → y ∉ r → r.Nodup →
      ReachB2 T a n ((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y r)) →
      ReachB2 T (a + 1) n S

theorem reachU2_perm {T k S S'} (p : S.Perm S') (h : ReachU2 T k S) : ReachU2 T k S' := by
  cases h with
  | base hp ht => exact .base (p.symm.trans hp) ht
  | step hd hp ha hb hne hz hzm har hbr hnd htl =>
    exact .step hd (hp.trans p) ha hb hne hz (fun m => hzm (p.mem_iff.mpr m)) har hbr hnd htl

theorem reachB2_perm {T a n S S'} (p : S.Perm S') (h : ReachB2 T a n S) : ReachB2 T a n S' := by
  cases h with
  | base hp => exact .base (p.symm.trans hp)
  | notStep hp hx hzm hxr hnd htl =>
    exact .notStep (hp.trans p) hx (fun m => hzm (p.mem_iff.mpr m)) hxr hnd htl
  | binStep hp hx hy hne hz hzm hxr hyr hnd htl =>
    exact .binStep (hp.trans p) hx hy hne hz (fun m => hzm (p.mem_iff.mpr m)) hxr hyr hnd htl

theorem reachU2_nodup {T k S} (h : ReachU2 T k S) : S.Nodup := by
  cases h with
  | base hp _ => exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
  | step _ hp _ _ hne _ _ har hbr hnd _ =>
    exact hp.nodup_iff.mp (List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim hne har, List.nodup_cons.mpr ⟨hbr, hnd⟩⟩)

theorem reachB2_nodup {T a n S} (h : ReachB2 T a n S) : S.Nodup := by
  cases h with
  | base hp => exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
  | notStep hp _ _ hxr hnd _ => exact hp.nodup_iff.mp (List.nodup_cons.mpr ⟨hxr, hnd⟩)
  | binStep hp _ _ hne _ _ hxr hyr hnd _ =>
    exact hp.nodup_iff.mp (List.nodup_cons.mpr ⟨fun m => (List.mem_cons.mp m).elim hne hxr, List.nodup_cons.mpr ⟨hyr, hnd⟩⟩)

theorem reachU2_len {T k S} (h : ReachU2 T k S) : S.length ≤ k + 1 := by
  induction h with
  | base hp _ => rw [hp.length_eq]; exact Nat.le_refl 1
  | @step k S r a b d ka kb _ hp _ _ _ _ _ _ _ _ _ ih =>
    have h2 := hp.length_eq
    simp only [List.length_cons, keep_length] at ih h2
    cases ka <;> cases kb <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih <;> omega

theorem reachB2_len {T a n S} (h : ReachB2 T a n S) : S.length ≤ a + 1 := by
  induction h with
  | base hp => rw [hp.length_eq]; exact Nat.le_refl 1
  | @notStep a n S r x kx hp _ _ _ _ _ ih =>
    have h2 := hp.length_eq
    simp only [List.length_cons, keep_length] at ih h2
    cases kx <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih <;> omega
  | @binStep a n S r x y isOr kx ky hp _ _ _ _ _ _ _ _ _ ih =>
    have h2 := hp.length_eq
    simp only [List.length_cons, keep_length] at ih h2
    cases kx <;> cases ky <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih <;> omega

theorem reachB2_nonConst {T a n S} (hT : nonConst T) (h : ReachB2 T a n S) : ∀ w ∈ S, nonConst w := by
  induction h with
  | base hp => intro w hw; rw [List.mem_singleton.mp (hp.mem_iff.mp hw)]; exact hT
  | @notStep _ _ _ _ _ _ hp hx _ _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp (hp.mem_iff.mpr hw) with rfl | hr
    · exact hx
    · exact ih w (.tail _ (mem_keep_of_mem hr))
  | @binStep _ _ _ _ _ _ _ _ _ hp hx hy _ _ _ _ _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp (hp.mem_iff.mpr hw) with rfl | hr
    · exact hx
    · rcases List.mem_cons.mp hr with rfl | hr2
      · exact hy
      · exact ih w (.tail _ (mem_keep_of_mem (mem_keep_of_mem hr2)))

theorem reachB2_distinguish {T a n S} (h : ReachB2 T a n S) {p q : Fin 16}
    (hd : T.getLsbD p.val ≠ T.getLsbD q.val) : ∃ w ∈ S, w.getLsbD p.val ≠ w.getLsbD q.val := by
  induction h with
  | base hp => exact ⟨T, hp.mem_iff.mpr (.head _), hd⟩
  | @notStep _ _ _ _ x _ hp _ _ _ _ _ ih =>
    obtain ⟨w, hw, hwd⟩ := ih
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact ⟨x, hp.mem_iff.mp (.head _), fun e => hwd (by simp only [BitVec.getLsbD_not, p.isLt, q.isLt, decide_true, Bool.true_and, e])⟩
    · refine ⟨w, hp.mem_iff.mp ?_, hwd⟩
      rcases keep_mem hrest with rfl | hr
      · exact .head _
      · exact .tail _ hr
  | @binStep _ _ _ _ x y isOr _ _ hp _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨w, hw, hwd⟩ := ih
    rcases List.mem_cons.mp hw with rfl | hrest
    · by_cases ex : x.getLsbD p.val = x.getLsbD q.val
      · refine ⟨y, hp.mem_iff.mp (.tail _ (.head _)), fun ey => hwd ?_⟩
        cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, ex, ey]
      · exact ⟨x, hp.mem_iff.mp (.head _), ex⟩
    · refine ⟨w, hp.mem_iff.mp ?_, hwd⟩
      rcases keep_mem hrest with rfl | h1
      · exact .head _
      · rcases keep_mem h1 with rfl | h2
        · exact .tail _ (.head _)
        · exact .tail _ (.tail _ h2)

theorem reachU2_distinguish {T k S} (h : ReachU2 T k S) {p q : Fin 16}
    (hd : T.getLsbD p.val ≠ T.getLsbD q.val) : ∃ w ∈ S, w.getLsbD p.val ≠ w.getLsbD q.val := by
  induction h with
  | base hp _ => exact ⟨T, hp.mem_iff.mpr (.head _), hd⟩
  | @step _ _ _ a b d _ _ hd4 hp _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨w, hw, hwd⟩ := ih
    rcases List.mem_cons.mp hw with rfl | hrest
    · by_cases ea : a.getLsbD p.val = a.getLsbD q.val
      · refine ⟨b, hp.mem_iff.mp (.tail _ (.head _)), fun eb => hwd ?_⟩
        have hu : (u2op d a b).getLsbD p.val = (u2op d a b).getLsbD q.val := by
          have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;>
            simp only [u2op, Nat.reduceEqDiff, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, p.isLt, q.isLt, decide_true, Bool.true_and, ea, eb]
        unfold norm0
        cases (u2op d a b).getLsbD 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, p.isLt, q.isLt, decide_true, Bool.true_and, hu]
      · exact ⟨a, hp.mem_iff.mp (.head _), ea⟩
    · refine ⟨w, hp.mem_iff.mp ?_, hwd⟩
      rcases keep_mem hrest with rfl | h1
      · exact .head _
      · rcases keep_mem h1 with rfl | h2
        · exact .tail _ (.head _)
        · exact .tail _ (.tail _ h2)

theorem mem_of_getD_ne_zero {ws : List W} {idx : Nat} (h : ws.getD idx 0 ≠ 0) :
    ws.getD idx 0 ∈ ws := by
  induction ws generalizing idx with
  | nil => simp [List.getD] at h
  | cons w ws ih =>
    cases idx with
    | zero => exact .head _
    | succ k => exact .tail _ (ih h)

theorem extract_B2_step {T : W} (hT : nonConst T) {ws : List W} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    {a n : Nat} {S : List W} (hR : ReachB2 T a n S) (hsub : ∀ w ∈ S, w ∈ ws ++ [evalGate16 ws g]) :
    ∃ a' n' S', a' + n' ≤ a + n + 1 ∧ ReachB2 T a' n' S' ∧ ∀ w ∈ S', w ∈ ws := by
  let v := evalGate16 ws g
  by_cases hv : v ∈ ws
  · refine ⟨a, n, S, by omega, hR, fun w hw => ?_⟩
    rcases List.mem_append.mp (hsub w hw) with hm | hs
    · exact hm
    · rw [List.mem_singleton.mp hs]; exact hv
  · by_cases hvS : v ∈ S
    · have hvnc : nonConst v := reachB2_nonConst hT hR v hvS
      have hndS : S.Nodup := reachB2_nodup hR
      let r := S.erase v
      have hpr : (v :: r).Perm S := (List.perm_cons_erase hvS).symm
      have hvr : v ∉ r := hndS.not_mem_erase
      have hndr : r.Nodup := hndS.erase v
      have hrsub : ∀ w ∈ r, w ∈ ws := fun w hw => by
        rcases List.mem_append.mp (hsub w (List.mem_of_mem_erase hw)) with hm | hs
        · exact hm
        · have he : w = v := List.mem_singleton.mp hs
          exact False.elim (hvr (he ▸ hw))
      rcases hg.1 with hop | hop | hop
      · have hlen := hg.2
        cases hgi : g.inputs with
        | nil =>
          exfalso; apply hvnc.2; unfold v evalGate16; rw [hop, hgi]; rfl
        | cons i1 tl =>
          cases tl with
          | nil =>
            have heq : v = ws.getD i1 0 := by
              unfold v evalGate16; rw [hop, hgi]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes]
            exfalso; exact hv (heq ▸ mem_of_getD_ne_zero (by rw [← heq]; exact hvnc.1))
          | cons i2 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hgi] at hlen
            | nil =>
              let x := ws.getD i1 0
              let y := ws.getD i2 0
              have heq : v = x &&& y := by
                unfold v evalGate16; rw [hop, hgi]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.and_allOnes, x, y]
              have hxnc : nonConst x := by
                refine ⟨fun e => hvnc.1 (by rw [heq, e]; exact BitVec.zero_and), fun e => hv ?_⟩
                have hvy : v = y := by rw [heq, e]; exact BitVec.allOnes_and
                have hy0 : y ≠ 0 := hvy ▸ hvnc.1
                exact hvy ▸ mem_of_getD_ne_zero hy0
              have hync : nonConst y := by
                refine ⟨fun e => hvnc.1 (by rw [heq, e]; exact BitVec.and_zero), fun e => hv ?_⟩
                have hvx : v = x := by rw [heq, e]; exact BitVec.and_allOnes
                have hx0 : x ≠ 0 := hvx ▸ hvnc.1
                exact hvx ▸ mem_of_getD_ne_zero hx0
              have hne : x ≠ y := fun e => hv (by
                have hvx : v = x := by rw [heq, ← e]; exact BitVec.and_self
                have hx0 : x ≠ 0 := hvx ▸ hvnc.1
                exact hvx ▸ mem_of_getD_ne_zero hx0)
              have hxws : x ∈ ws := mem_of_getD_ne_zero hxnc.1
              have hyws : y ∈ ws := mem_of_getD_ne_zero hync.1
              obtain ⟨hp2, hxr2, hyr2, hnd2⟩ := perm_erase_pair hndr hne
              let r2 := (r.erase x).erase y
              let S' := x :: y :: r2
              have hvS' : v ∉ S' := fun m => by
                rcases List.mem_cons.mp m with hvx | m1
                · exact hv (hvx ▸ hxws)
                · rcases List.mem_cons.mp m1 with hvy | m2
                  · exact hv (hvy ▸ hyws)
                  · exact hv (hrsub v (List.mem_of_mem_erase (List.mem_of_mem_erase m2)))
              have hR' : ReachB2 T (a + 1) n S' := by
                refine ReachB2.binStep (isOr := false) (kx := r.contains x) (ky := r.contains y)
                  (.refl S') hxnc hync hne (heq ▸ hvnc) (heq ▸ hvS') hxr2 hyr2 hnd2 ?_
                change ReachB2 T a n ((x &&& y) :: keep (r.contains x) x (keep (r.contains y) y r2))
                rw [← heq]
                exact reachB2_perm (hpr.symm.trans (List.Perm.cons v hp2.symm)) hR
              refine ⟨a + 1, n, S', by omega, hR', fun w hw => ?_⟩
              rcases List.mem_cons.mp hw with rfl | m1
              · exact hxws
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact hyws
                · exact hrsub w (List.mem_of_mem_erase (List.mem_of_mem_erase m2))
      · have hlen := hg.2
        cases hgi : g.inputs with
        | nil =>
          exfalso; apply hvnc.1; unfold v evalGate16; rw [hop, hgi]; rfl
        | cons i1 tl =>
          cases tl with
          | nil =>
            have heq : v = ws.getD i1 0 := by
              unfold v evalGate16; rw [hop, hgi]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
              exact BitVec.or_zero
            exfalso; exact hv (heq ▸ mem_of_getD_ne_zero (by rw [← heq]; exact hvnc.1))
          | cons i2 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hgi] at hlen
            | nil =>
              let x := ws.getD i1 0
              let y := ws.getD i2 0
              have heq : v = x ||| y := by
                unfold v evalGate16; rw [hop, hgi]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, x, y]
                exact congrArg (x ||| ·) BitVec.or_zero
              have hxnc : nonConst x := by
                refine ⟨fun e => hv ?_, fun e => hvnc.2 (by rw [heq, e]; exact BitVec.allOnes_or)⟩
                have hvy : v = y := by rw [heq, e]; exact BitVec.zero_or
                have hy0 : y ≠ 0 := hvy ▸ hvnc.1
                exact hvy ▸ mem_of_getD_ne_zero hy0
              have hync : nonConst y := by
                refine ⟨fun e => hv ?_, fun e => hvnc.2 (by rw [heq, e]; exact BitVec.or_allOnes)⟩
                have hvx : v = x := by rw [heq, e]; exact BitVec.or_zero
                have hx0 : x ≠ 0 := hvx ▸ hvnc.1
                exact hvx ▸ mem_of_getD_ne_zero hx0
              have hne : x ≠ y := fun e => hv (by
                have hvx : v = x := by rw [heq, ← e]; exact BitVec.or_self
                have hx0 : x ≠ 0 := hvx ▸ hvnc.1
                exact hvx ▸ mem_of_getD_ne_zero hx0)
              have hxws : x ∈ ws := mem_of_getD_ne_zero hxnc.1
              have hyws : y ∈ ws := mem_of_getD_ne_zero hync.1
              obtain ⟨hp2, hxr2, hyr2, hnd2⟩ := perm_erase_pair hndr hne
              let r2 := (r.erase x).erase y
              let S' := x :: y :: r2
              have hvS' : v ∉ S' := fun m => by
                rcases List.mem_cons.mp m with hvx | m1
                · exact hv (hvx ▸ hxws)
                · rcases List.mem_cons.mp m1 with hvy | m2
                  · exact hv (hvy ▸ hyws)
                  · exact hv (hrsub v (List.mem_of_mem_erase (List.mem_of_mem_erase m2)))
              have hR' : ReachB2 T (a + 1) n S' := by
                refine ReachB2.binStep (isOr := true) (kx := r.contains x) (ky := r.contains y)
                  (.refl S') hxnc hync hne (heq ▸ hvnc) (heq ▸ hvS') hxr2 hyr2 hnd2 ?_
                change ReachB2 T a n ((x ||| y) :: keep (r.contains x) x (keep (r.contains y) y r2))
                rw [← heq]
                exact reachB2_perm (hpr.symm.trans (List.Perm.cons v hp2.symm)) hR
              refine ⟨a + 1, n, S', by omega, hR', fun w hw => ?_⟩
              rcases List.mem_cons.mp hw with rfl | m1
              · exact hxws
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact hyws
                · exact hrsub w (List.mem_of_mem_erase (List.mem_of_mem_erase m2))
      · have hop' : g.op = GateOp.not := hop
        cases hgi : g.inputs with
        | nil =>
          exfalso; apply hvnc.2; unfold v evalGate16; rw [hop', hgi]; simp only [List.map_nil, List.headD_nil]; decide
        | cons i1 tl =>
          let x := ws.getD i1 0
          have heq : v = ~~~x := by unfold v evalGate16; rw [hop', hgi]; rfl
          have hxnc : nonConst x := by
            refine ⟨fun e => hvnc.2 (by rw [heq, e]; decide), fun e => hvnc.1 (by rw [heq, e]; decide)⟩
          have hxws : x ∈ ws := mem_of_getD_ne_zero hxnc.1
          let r2 := r.erase x
          have hxr2 : x ∉ r2 := hndr.not_mem_erase
          have hnd2 : r2.Nodup := hndr.erase x
          have hp2 : (keep (r.contains x) x r2).Perm r := by
            cases hc : r.contains x
            · rw [show keep false x r2 = r.erase x from rfl,
                  List.erase_of_not_mem (by simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hc; exact hc)]
            · exact (List.perm_cons_erase (by simp only [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hc)).symm
          let S' := x :: r2
          have hvS' : v ∉ S' := fun m => by
            rcases List.mem_cons.mp m with hvx | m1
            · exact hv (hvx ▸ hxws)
            · exact hv (hrsub v (List.mem_of_mem_erase m1))
          have hR' : ReachB2 T a (n + 1) S' := by
            refine ReachB2.notStep (kx := r.contains x) (.refl S') hxnc (heq ▸ hvS') hxr2 hnd2 ?_
            rw [← heq]
            exact reachB2_perm (hpr.symm.trans (List.Perm.cons v hp2.symm)) hR
          refine ⟨a, n + 1, S', by omega, hR', fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | m1
          · exact hxws
          · exact hrsub w (List.mem_of_mem_erase m1)
    · refine ⟨a, n, S, by omega, hR, fun w hw => ?_⟩
      rcases List.mem_append.mp (hsub w hw) with hm | hs
      · exact hm
      · have he : w = v := List.mem_singleton.mp hs
        exact False.elim (hvS (he ▸ hw))

theorem extract_B2_list {T : W} (hT : nonConst T) :
    ∀ (gs : List Gate) (ws : List W),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      T ∈ wires16 gs ws →
      ∃ a n S, a + n ≤ gs.length ∧ ReachB2 T a n S ∧ ∀ w ∈ S, w ∈ ws
  | [], ws, _, hm => ⟨0, 0, [T], by omega, .base (.refl _), fun w hw => List.mem_singleton.mp hw ▸ hm⟩
  | g :: gs, ws, hgs, hm => by
    simp only [wires16] at hm
    obtain ⟨a, n, S, hlen, hR, hsub⟩ := extract_B2_list hT gs (ws ++ [evalGate16 ws g]) (fun x hx => hgs x (.tail _ hx)) hm
    obtain ⟨a', n', S', hlen', hR', hsub'⟩ := extract_B2_step hT (hgs g (.head _)) hR hsub
    exact ⟨a', n', S', by simp only [List.length_cons]; omega, hR', hsub'⟩

theorem T0_nonConst : nonConst T0 := by unfold nonConst; decide
theorem initW_nodup : initW.Nodup := by decide
theorem initW_essential : ∀ w ∈ initW, ∃ p q : Fin 16, T0.getLsbD p.val ≠ T0.getLsbD q.val ∧
    ∀ u ∈ initW, u ≠ w → u.getLsbD p.val = u.getLsbD q.val := by
  intro w hw
  simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, fun u hu hne => by simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, fun u hu hne => by simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by decide, fun u hu hne => by simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨8, by omega⟩, by decide, fun u hu hne => by simp only [initW, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩

theorem extract_B2 {C : Circuit} (hF : FanInTwo C)
    (hEv : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = (35222 : Nat).testBit (tableIndex x)) :
    ∃ a n, a + n ≤ C.gates.length ∧ ReachB2 T0 a n initW := by
  have hout := wires16_of_hasCircuitSize hF hEv
  have hmem : T0 ∈ wires16 C.gates initW := hout ▸ mem_of_getD_ne_zero (by rw [hout]; exact T0_nonConst.1)
  obtain ⟨a, n, S, hlen, hR, hsub⟩ := extract_B2_list T0_nonConst C.gates initW hF hmem
  have hsup : ∀ w ∈ initW, w ∈ S := fun w hw => by
    obtain ⟨p, q, hdpq, hiso⟩ := initW_essential w hw
    obtain ⟨u, huS, hdu⟩ := reachB2_distinguish hR hdpq
    by_cases e : u = w
    · exact e ▸ huS
    · exact False.elim (hdu (hiso u (hsub u huS) e))
  have hndS := reachB2_nodup hR
  have hperm := nodup_perm_of_subset initW_nodup (Nat.le_antisymm (nodup_length_le initW_nodup hsup) (nodup_length_le hndS hsub)) hsup
  exact ⟨a, n, hlen, reachB2_perm hperm.symm hR⟩

theorem norm0_bin_u2op (isOr : Bool) (x y : W) :
    ∃ d : Nat, d < 4 ∧ norm0 (if isOr then x ||| y else x &&& y) = norm0 (u2op d (norm0 x) (norm0 y)) := by
  have hdmA : ∀ u v : W, ~~~u ||| ~~~v = ~~~(u &&& v) := fun u v => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and, Bool.not_and]
  have hdmO : ∀ u v : W, ~~~u &&& ~~~v = ~~~(u ||| v) := fun u v => by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and, Bool.not_or]
  cases isOr
  · cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0
    · exact ⟨0, by omega, by simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte]⟩
    · exact ⟨1, by omega, by simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, BitVec.not_not]⟩
    · exact ⟨2, by omega, by simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff, BitVec.not_not]⟩
    · refine ⟨3, by omega, ?_⟩
      simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      rw [hdmA]; exact (norm0_not (x &&& y)).symm
  · cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0
    · exact ⟨3, by omega, by simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]⟩
    · refine ⟨2, by omega, ?_⟩
      simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      rw [hdmO]; exact (norm0_not (x ||| y)).symm
    · refine ⟨1, by omega, ?_⟩
      simp only [norm0, u2op, hx, hy, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      rw [hdmO]; exact (norm0_not (x ||| y)).symm
    · refine ⟨0, by omega, ?_⟩
      simp only [norm0, u2op, hx, hy, ↓reduceIte]
      rw [hdmO]; exact (norm0_not (x ||| y)).symm

theorem eq_or_not_of_norm0_eq {x y : W} (h : norm0 x = norm0 y) : x = y ∨ x = ~~~y := by
  unfold norm0 at h
  cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0 <;> simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by have := congrArg (~~~ ·) h; simpa [BitVec.not_not] using this)
  · exact Or.inl (by have := congrArg (~~~ ·) h; simpa [BitVec.not_not] using this)

theorem reachB2_to_u2 {T : W} (hT : nonConst T) {a n : Nat} {S : List W} (h : ReachB2 T a n S) :
    ∃ a' S', a' ≤ a ∧ ReachU2 (norm0 T) a' S' ∧ ∀ w ∈ S', w ∈ S.map norm0 := by
  induction h with
  | base hp =>
    refine ⟨0, [norm0 T], Nat.le_refl 0, .base (.refl _) (norm0_nonConst hT), fun w hw => ?_⟩
    rw [List.mem_singleton.mp hw]
    exact List.mem_map_of_mem (hp.mem_iff.mpr (.head _))
  | @notStep _ _ _ _ _ _ hp hx _ _ _ _ ih =>
    obtain ⟨a', S', ha', hU, hsub⟩ := ih
    refine ⟨a', S', ha', hU, fun w hw => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hsub w hw)
    rcases List.mem_cons.mp hu with rfl | hrest
    · rw [norm0_not]; exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
    · rcases keep_mem hrest with rfl | hr
      · exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
      · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ hr))
  | @binStep a0 n0 S0 r0 x y isOr kx ky hp hx hy hne hz _ _ _ _ _ ih =>
    let z := if isOr then x ||| y else x &&& y
    obtain ⟨a', S', ha', hU, hsub⟩ := ih
    by_cases hzM : norm0 z ∈ S0.map norm0
    · refine ⟨a', S', by omega, hU, fun w hw => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hsub w hw)
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact hzM
      · rcases keep_mem hrest with rfl | h1
        · exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
        · rcases keep_mem h1 with rfl | h2
          · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))
          · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.tail _ h2)))
    · by_cases hzS' : norm0 z ∈ S'
      · have hne0 : norm0 x ≠ norm0 y := fun heq => by
          rcases eq_or_not_of_norm0_eq heq with rfl | rfl
          · exact hne rfl
          · exfalso
            cases isOr
            · apply hz.1; change ~~~y &&& y = 0; apply BitVec.eq_of_getLsbD_eq; intro j hj
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, bv_zero_lsb, hj, decide_true, Bool.true_and, Bool.not_and_self]
            · apply hz.2; change ~~~y ||| y = BitVec.allOnes 16; apply BitVec.eq_of_getLsbD_eq; intro j hj
              simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hj, decide_true, Bool.true_and, Bool.not_or_self]
        obtain ⟨d, hd, hzd⟩ := norm0_bin_u2op isOr x y
        have hndS' := reachU2_nodup hU
        let r' := S'.erase (norm0 z)
        have hpr' : (norm0 z :: r').Perm S' := (List.perm_cons_erase hzS').symm
        have hndr' := hndS'.erase (norm0 z)
        obtain ⟨hp2, hxr2, hyr2, hnd2⟩ := perm_erase_pair hndr' hne0
        let r2 := (r'.erase (norm0 x)).erase (norm0 y)
        let S'' := norm0 x :: norm0 y :: r2
        have hsub_r' : ∀ w ∈ r', w ∈ S0.map norm0 := fun w hw => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hsub w (List.mem_of_mem_erase hw))
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact False.elim (hndS'.not_mem_erase hw)
          · rcases keep_mem hrest with rfl | h1
            · exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
            · rcases keep_mem h1 with rfl | h2
              · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))
              · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.tail _ h2)))
        have hsub'' : ∀ w ∈ S'', w ∈ S0.map norm0 := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | m1
          · exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))
            · exact hsub_r' w (List.mem_of_mem_erase (List.mem_of_mem_erase m2))
        have hzS'' : norm0 z ∉ S'' := fun m => hzM (hsub'' _ m)
        have hU' : ReachU2 (norm0 T) (a' + 1) S'' := by
          refine ReachU2.step (d := d) (ka := r'.contains (norm0 x)) (kb := r'.contains (norm0 y))
            hd (.refl S'') (norm0_nonConst hx) (norm0_nonConst hy) hne0
            (hzd ▸ norm0_nonConst hz) (hzd ▸ hzS'') hxr2 hyr2 hnd2 ?_
          rw [← hzd]
          exact reachU2_perm (hpr'.symm.trans (List.Perm.cons (norm0 z) hp2.symm)) hU
        exact ⟨a' + 1, S'', by omega, hU', hsub''⟩
      · refine ⟨a', S', by omega, hU, fun w hw => ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hsub w hw)
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact False.elim (hzS' hw)
        · rcases keep_mem hrest with rfl | h1
          · exact List.mem_map_of_mem (hp.mem_iff.mp (.head _))
          · rcases keep_mem h1 with rfl | h2
            · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))
            · exact List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.tail _ h2)))

theorem reachB2_to_u2_init {a n : Nat} (h : ReachB2 T0 a n initW) :
    ∃ a', a' ≤ a ∧ ReachU2 TU2 a' initW := by
  obtain ⟨a', S', ha', hU, hsub⟩ := reachB2_to_u2 T0_nonConst h
  have hnormT : norm0 T0 = TU2 := by decide
  have hnormI : initW.map norm0 = initW := by decide
  rw [hnormT] at hU
  rw [hnormI] at hsub
  have hess : ∀ w ∈ initW, ∃ p q : Fin 16, TU2.getLsbD p.val ≠ TU2.getLsbD q.val ∧
      ∀ u ∈ initW, u ≠ w → u.getLsbD p.val = u.getLsbD q.val := by
    intro w hw
    have hTU : TU2 = T0 := by decide
    rw [hTU]; exact initW_essential w hw
  have hsup : ∀ w ∈ initW, w ∈ S' := fun w hw => by
    obtain ⟨p, q, hdpq, hiso⟩ := hess w hw
    obtain ⟨u, huS, hdu⟩ := reachU2_distinguish hU hdpq
    by_cases e : u = w
    · exact e ▸ huS
    · exact False.elim (hdu (hiso u (hsub u huS) e))
  have hndS' := reachU2_nodup hU
  have hperm := nodup_perm_of_subset initW_nodup (Nat.le_antisymm (nodup_length_le initW_nodup hsup) (nodup_length_le hndS' hsub)) hsup
  exact ⟨a', ha', reachU2_perm hperm.symm hU⟩

def leS (S : List W) (x y : Fin 16) : Prop :=
  ∀ w ∈ S, w.getLsbD x.val = true → w.getLsbD y.val = true

theorem reachB2_mono0 {T a S} (h : ReachB2 T a 0 S) {x y : Fin 16} (hle : leS S x y)
    (hx : T.getLsbD x.val = true) : T.getLsbD y.val = true := by
  generalize hn : (0 : Nat) = n at h
  induction h with
  | base hp => exact hle T (hp.mem_iff.mpr (.head _)) hx
  | notStep => cases hn
  | @binStep _ _ _ _ u v isOr _ _ hp _ _ _ _ _ _ _ _ _ ih =>
    subst hn
    apply ih _ rfl
    intro w hw hwx
    rcases List.mem_cons.mp hw with rfl | hrest
    · have hu : u.getLsbD x.val = true → u.getLsbD y.val = true := hle u (hp.mem_iff.mp (.head _))
      have hv : v.getLsbD x.val = true → v.getLsbD y.val = true := hle v (hp.mem_iff.mp (.tail _ (.head _)))
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, Bool.and_eq_true] at hwx ⊢
        exact ⟨hu hwx.1, hv hwx.2⟩
      · simp only [↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at hwx ⊢
        exact hwx.elim (fun h1 => Or.inl (hu h1)) (fun h2 => Or.inr (hv h2))
    · apply hle w (hp.mem_iff.mp _) hwx
      rcases keep_mem hrest with rfl | h1
      · exact .head _
      · rcases keep_mem h1 with rfl | h2
        · exact .tail _ (.head _)
        · exact .tail _ (.tail _ h2)

theorem reachB2_mono1 {T a S} (h : ReachB2 T a 1 S) {x0 x1 x2 x3 : Fin 16}
    (h01 : leS S x0 x1) (h12 : leS S x1 x2) (h23 : leS S x2 x3)
    (hf0 : T.getLsbD x0.val = true) (hf1 : T.getLsbD x1.val = false)
    (hf2 : T.getLsbD x2.val = true) (hf3 : T.getLsbD x3.val = false) : False := by
  generalize hn : (1 : Nat) = n at h
  induction h with
  | base => cases hn
  | @notStep _ _ S0 r0 u kx hp _ _ _ _ htl _ =>
    cases hn
    have hu01 : u.getLsbD x0.val = true → u.getLsbD x1.val = true := h01 u (hp.mem_iff.mp (.head _))
    have hu12 : u.getLsbD x1.val = true → u.getLsbD x2.val = true := h12 u (hp.mem_iff.mp (.head _))
    have hu23 : u.getLsbD x2.val = true → u.getLsbD x3.val = true := h23 u (hp.mem_iff.mp (.head _))
    have stepLe : ∀ {p q : Fin 16}, leS S0 p q →
        ((~~~u).getLsbD p.val = true → (~~~u).getLsbD q.val = true) →
        leS (~~~u :: keep kx u r0) p q := fun hpq hnu w hw hwp => by
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact hnu hwp
      · apply hpq w (hp.mem_iff.mp _) hwp
        rcases keep_mem hrest with rfl | hr
        · exact .head _
        · exact .tail _ hr
    cases h_u0 : u.getLsbD x0.val <;> cases h_u1 : u.getLsbD x1.val
    · have := reachB2_mono0 htl (stepLe h01 (by simp only [BitVec.getLsbD_not, x0.isLt, x1.isLt, decide_true, Bool.true_and, h_u0, h_u1]; intro _; rfl)) hf0
      rw [hf1] at this; cases this
    · cases h_u2 : u.getLsbD x2.val
      · have := hu12 h_u1; rw [h_u2] at this; cases this
      · cases h_u3 : u.getLsbD x3.val
        · have := hu23 h_u2; rw [h_u3] at this; cases this
        · have := reachB2_mono0 htl (stepLe h23 (by simp only [BitVec.getLsbD_not, x2.isLt, x3.isLt, decide_true, Bool.true_and, h_u2, h_u3]; intro h; cases h)) hf2
          rw [hf3] at this; cases this
    · have := hu01 h_u0; rw [h_u1] at this; cases this
    · have := reachB2_mono0 htl (stepLe h01 (by simp only [BitVec.getLsbD_not, x0.isLt, x1.isLt, decide_true, Bool.true_and, h_u0, h_u1]; intro h; cases h)) hf0
      rw [hf1] at this; cases this
  | @binStep _ _ S0 r0 u v isOr kx ky hp _ _ _ _ _ _ _ _ _ ih =>
    subst hn
    have lift : ∀ {p q : Fin 16}, leS S0 p q → leS ((if isOr then u ||| v else u &&& v) :: keep kx u (keep ky v r0)) p q := fun hpq w hw hwp => by
      rcases List.mem_cons.mp hw with rfl | hrest
      · have hu := hpq u (hp.mem_iff.mp (.head _))
        have hv := hpq v (hp.mem_iff.mp (.tail _ (.head _)))
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, Bool.and_eq_true] at hwp ⊢
          exact ⟨hu hwp.1, hv hwp.2⟩
        · simp only [↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at hwp ⊢
          exact hwp.elim (fun h1 => Or.inl (hu h1)) (fun h2 => Or.inr (hv h2))
      · apply hpq w (hp.mem_iff.mp _) hwp
        rcases keep_mem hrest with rfl | h1
        · exact .head _
        · rcases keep_mem h1 with rfl | h2
          · exact .tail _ (.head _)
          · exact .tail _ (.tail _ h2)
    exact ih (lift h01) (lift h12) (lift h23) rfl

def CanU2 {M : Nat} (base : List (BitVec M)) : Nat → BitVec M → Prop
  | 0, f => f = 0 ∨ f = BitVec.allOnes M ∨ f ∈ base ∨ ~~~f ∈ base
  | k + 1, f => CanU2 base k f ∨
      ∃ a b : BitVec M, (a ∈ base ∨ ~~~a ∈ base) ∧ (b ∈ base ∨ ~~~b ∈ base) ∧
        (CanU2 ((a &&& b) :: base) k f ∨ CanU2 ((a ||| b) :: base) k f)

theorem canU2_mono_k {M : Nat} {base : List (BitVec M)} {k : Nat} {f : BitVec M} (h : CanU2 base k f) :
    CanU2 base (k + 1) f := Or.inl h

theorem canU2_add_k {M : Nat} {base : List (BitVec M)} {k1 k2 : Nat} {f : BitVec M}
    (hk : k1 ≤ k2) (h : CanU2 base k1 f) : CanU2 base k2 f := by
  induction hk with
  | refl => exact h
  | step _ ih => exact canU2_mono_k ih

theorem canU2_mono_base {M : Nat} {b1 b2 : List (BitVec M)} (hsub : ∀ x ∈ b1, x ∈ b2) :
    ∀ {k f}, CanU2 b1 k f → CanU2 b2 k f
  | 0, f, h => by
    rcases h with rfl | rfl | hm | hnm
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl (hsub _ hm)))
    · exact .inr (.inr (.inr (hsub _ hnm)))
  | k + 1, f, h => by
    rcases h with h0 | ⟨a, b, ha, hb, h1 | h2⟩
    · exact .inl (canU2_mono_base hsub h0)
    · exact .inr ⟨a, b, ha.imp (hsub _) (hsub _), hb.imp (hsub _) (hsub _),
        .inl (canU2_mono_base (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ .head _) (fun m => .tail _ (hsub x m))) h1)⟩
    · exact .inr ⟨a, b, ha.imp (hsub _) (hsub _), hb.imp (hsub _) (hsub _),
        .inr (canU2_mono_base (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ .head _) (fun m => .tail _ (hsub x m))) h2)⟩

theorem canU2_not_in_base {M : Nat} {base : List (BitVec M)} {w : BitVec M} :
    ∀ {k f}, CanU2 (~~~w :: base) k f → CanU2 (w :: base) k f := by
  intro k
  induction k generalizing base w with
  | zero =>
    intro f h
    rcases h with rfl | rfl | hm | hnm
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · rcases List.mem_cons.mp hm with rfl | hb
      · exact .inr (.inr (.inr (by rw [BitVec.not_not]; exact .head _)))
      · exact .inr (.inr (.inl (.tail _ hb)))
    · rcases List.mem_cons.mp hnm with hm | hb
      · have : f = w := by have := congrArg (~~~ ·) hm; simpa [BitVec.not_not] using this
        subst this; exact .inr (.inr (.inl (.head _)))
      · exact .inr (.inr (.inr (.tail _ hb)))
  | succ k ih =>
    intro f h
    have memSwap : ∀ x : BitVec M, (x ∈ ~~~w :: base ∨ ~~~x ∈ ~~~w :: base) → (x ∈ w :: base ∨ ~~~x ∈ w :: base) := fun x hx => by
      rcases hx with m | m
      · rcases List.mem_cons.mp m with rfl | hb
        · exact .inr (by rw [BitVec.not_not]; exact .head _)
        · exact .inl (.tail _ hb)
      · rcases List.mem_cons.mp m with hm | hb
        · have : x = w := by have := congrArg (~~~ ·) hm; simpa [BitVec.not_not] using this
          subst this; exact .inl (.head _)
        · exact .inr (.tail _ hb)
    rcases h with h0 | ⟨a, b, ha, hb, h1 | h2⟩
    · exact .inl (ih h0)
    · refine .inr ⟨a, b, memSwap a ha, memSwap b hb, .inl ?_⟩
      have hs1 : ∀ z ∈ (a &&& b) :: ~~~w :: base, z ∈ ~~~w :: (a &&& b) :: base := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | m1
        · exact .tail _ (.head _)
        · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
      have hs2 : ∀ z ∈ w :: (a &&& b) :: base, z ∈ (a &&& b) :: w :: base := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | m1
        · exact .tail _ (.head _)
        · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
      exact canU2_mono_base hs2 (ih (canU2_mono_base hs1 h1))
    · refine .inr ⟨a, b, memSwap a ha, memSwap b hb, .inr ?_⟩
      have hs1 : ∀ z ∈ (a ||| b) :: ~~~w :: base, z ∈ ~~~w :: (a ||| b) :: base := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | m1
        · exact .tail _ (.head _)
        · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
      have hs2 : ∀ z ∈ w :: (a ||| b) :: base, z ∈ (a ||| b) :: w :: base := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | m1
        · exact .tail _ (.head _)
        · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
      exact canU2_mono_base hs2 (ih (canU2_mono_base hs1 h2))

theorem canU2_const_in_base {M : Nat} :
    ∀ {k} {base : List (BitVec M)} {c : BitVec M}, (c = 0 ∨ c = BitVec.allOnes M) →
      ∀ {f}, CanU2 (c :: base) k f → CanU2 base k f := by
  intro k
  induction k with
  | zero =>
    intro base c hc f h
    rcases h with rfl | rfl | hm | hnm
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · rcases List.mem_cons.mp hm with rfl | hb
      · rcases hc with rfl | rfl; exact .inl rfl; exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hb))
    · rcases List.mem_cons.mp hnm with hm | hb
      · rcases hc with rfl | rfl
        · have : f = BitVec.allOnes M := by have := congrArg (~~~ ·) hm; simpa [BitVec.not_not] using this
          subst this; exact .inr (.inl rfl)
        · have : f = 0 := by have := congrArg (~~~ ·) hm; simpa [BitVec.not_not] using this
          subst this; exact .inl rfl
      · exact .inr (.inr (.inr hb))
  | succ k ih =>
    intro base c hc f h
    have isC : ∀ x : BitVec M, (x = c ∨ ~~~x = c) → x = 0 ∨ x = BitVec.allOnes M := fun x hx => by
      rcases hx with rfl | hnx
      · exact hc
      · rcases hc with rfl | rfl
        · right; have := congrArg (~~~ ·) hnx; simpa [BitVec.not_not] using this
        · left; have := congrArg (~~~ ·) hnx; simpa [BitVec.not_not] using this
    have dropPair : ∀ (x y : BitVec M) (isOr : Bool),
        (x = 0 ∨ x = BitVec.allOnes M) → (y ∈ base ∨ ~~~y ∈ base ∨ y = 0 ∨ y = BitVec.allOnes M) →
        CanU2 ((if isOr then x ||| y else x &&& y) :: c :: base) k f → CanU2 base (k + 1) f := fun x y isOr hx hy hrec => by
      have hrec2 : CanU2 ((if isOr then x ||| y else x &&& y) :: base) k f := by
        have hs : ∀ z ∈ (if isOr then x ||| y else x &&& y) :: c :: base, z ∈ c :: (if isOr then x ||| y else x &&& y) :: base := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | m1
          · exact .tail _ (.head _)
          · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
        exact ih hc (canU2_mono_base hs hrec)
      have hres : (if isOr then x ||| y else x &&& y) = 0 ∨ (if isOr then x ||| y else x &&& y) = BitVec.allOnes M ∨
          (if isOr then x ||| y else x &&& y) = y := by
        cases isOr <;> rcases hx with rfl | rfl <;> simp
      rcases hres with h0 | h1 | heq
      · rw [h0] at hrec2; exact canU2_mono_k (ih (.inl rfl) hrec2)
      · rw [h1] at hrec2; exact canU2_mono_k (ih (.inr rfl) hrec2)
      · rw [heq] at hrec2
        rcases hy with hyb | hnyb | rfl | rfl
        · exact canU2_mono_k (canU2_mono_base (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hyb) id) hrec2)
        · have hnot : CanU2 (~~~(~~~y) :: base) k f := by rw [BitVec.not_not]; exact hrec2
          exact canU2_mono_k (canU2_mono_base (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hnyb) id) (canU2_not_in_base hnot))
        · exact canU2_mono_k (ih (.inl rfl) hrec2)
        · exact canU2_mono_k (ih (.inr rfl) hrec2)
    rcases h with h0 | ⟨a, b, ha, hb, h1 | h2⟩
    · exact .inl (ih hc h0)
    · have ha' : (a = 0 ∨ a = BitVec.allOnes M) ∨ (a ∈ base ∨ ~~~a ∈ base) := by
        rcases ha with m | m <;> rcases List.mem_cons.mp m with hm | hmb
        · exact .inl (isC a (.inl hm))
        · exact .inr (.inl hmb)
        · exact .inl (isC a (.inr hm))
        · exact .inr (.inr hmb)
      have hb' : (b = 0 ∨ b = BitVec.allOnes M) ∨ (b ∈ base ∨ ~~~b ∈ base) := by
        rcases hb with m | m <;> rcases List.mem_cons.mp m with hm | hmb
        · exact .inl (isC b (.inl hm))
        · exact .inr (.inl hmb)
        · exact .inl (isC b (.inr hm))
        · exact .inr (.inr hmb)
      rcases ha' with hac | hab
      · exact dropPair a b false hac (hb'.elim (fun h => .inr (.inr h)) (fun h => h.imp id .inl)) h1
      · rcases hb' with hbc | hbb
        · rw [BitVec.and_comm] at h1
          exact dropPair b a false hbc (hab.imp id .inl) h1
        · refine .inr ⟨a, b, hab, hbb, .inl (ih hc (canU2_mono_base (fun z hz => ?_) h1))⟩
          rcases List.mem_cons.mp hz with rfl | m1
          · exact .tail _ (.head _)
          · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)
    · have ha' : (a = 0 ∨ a = BitVec.allOnes M) ∨ (a ∈ base ∨ ~~~a ∈ base) := by
        rcases ha with m | m <;> rcases List.mem_cons.mp m with hm | hmb
        · exact .inl (isC a (.inl hm))
        · exact .inr (.inl hmb)
        · exact .inl (isC a (.inr hm))
        · exact .inr (.inr hmb)
      have hb' : (b = 0 ∨ b = BitVec.allOnes M) ∨ (b ∈ base ∨ ~~~b ∈ base) := by
        rcases hb with m | m <;> rcases List.mem_cons.mp m with hm | hmb
        · exact .inl (isC b (.inl hm))
        · exact .inr (.inl hmb)
        · exact .inl (isC b (.inr hm))
        · exact .inr (.inr hmb)
      rcases ha' with hac | hab
      · exact dropPair a b true hac (hb'.elim (fun h => .inr (.inr h)) (fun h => h.imp id .inl)) h2
      · rcases hb' with hbc | hbb
        · rw [BitVec.or_comm] at h2
          exact dropPair b a true hbc (hab.imp id .inl) h2
        · refine .inr ⟨a, b, hab, hbb, .inr (ih hc (canU2_mono_base (fun z hz => ?_) h2))⟩
          rcases List.mem_cons.mp hz with rfl | m1
          · exact .tail _ (.head _)
          · rcases List.mem_cons.mp m1 with rfl | m2; exact .head _; exact .tail _ (.tail _ m2)

def countConst {M : Nat} (proj : W → BitVec M) : List W → Nat
  | [] => 0
  | w :: ws => countConst proj ws + if proj w = 0 ∨ proj w = BitVec.allOnes M then 1 else 0

theorem countConst_perm {M : Nat} (proj : W → BitVec M) {S1 S2 : List W} (p : S1.Perm S2) :
    countConst proj S1 = countConst proj S2 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [countConst, ih]
  | swap _ _ _ => simp only [countConst]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem countConst_keep_le {M : Nat} (proj : W → BitVec M) (b : Bool) (x : W) (xs : List W) :
    countConst proj xs ≤ countConst proj (keep b x xs) := by
  cases b
  · exact Nat.le_refl _
  · simp only [keep, ↓reduceIte, countConst]; omega

theorem proj_reachB2 {M : Nat} (proj : W → BitVec M)
    (hAnd : ∀ a b, proj (a &&& b) = proj a &&& proj b)
    (hOr  : ∀ a b, proj (a ||| b) = proj a ||| proj b)
    (hNot : ∀ a, proj (~~~a) = ~~~(proj a))
    {T : W} (hTnc : proj T ≠ 0 ∧ proj T ≠ BitVec.allOnes M)
    {a n : Nat} {S : List W} (h : ReachB2 T a n S) :
    ∃ k, k + countConst proj S ≤ a ∧ CanU2 (S.map proj) k (proj T) := by
  induction h with
  | @base S0 hp =>
    have hc : countConst proj S0 = 0 := by
      rw [countConst_perm proj hp]; simp only [countConst, hTnc.1, hTnc.2, or_self, ↓reduceIte]
    refine ⟨0, by omega, .inr (.inr (.inl (List.mem_map_of_mem (hp.mem_iff.mpr (.head _)))))⟩
  | @notStep a0 n0 S0 r0 x kx hp _ _ _ _ _ ih =>
    obtain ⟨k, hkc, hcan⟩ := ih
    have hsub : ∀ z ∈ (~~~x :: keep kx x r0).map proj, z ∈ (~~~(proj x)) :: S0.map proj := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rcases List.mem_cons.mp hw with rfl | hrest
      · rw [hNot]; exact .head _
      · rcases keep_mem hrest with rfl | hr
        · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.head _)))
        · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ hr)))
    have hcan2 : CanU2 (S0.map proj) k (proj T) := by
      have h1 := canU2_not_in_base (canU2_mono_base hsub hcan)
      exact canU2_mono_base (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.head _))) id) h1
    have hcc : countConst proj S0 ≤ countConst proj (~~~x :: keep kx x r0) := by
      rw [← countConst_perm proj hp]
      have h1 := countConst_keep_le proj kx x r0
      have hnx : (proj (~~~x) = 0 ∨ proj (~~~x) = BitVec.allOnes M) ↔ (proj x = 0 ∨ proj x = BitVec.allOnes M) := by
        rw [hNot]; constructor
        · intro h; rcases h with h0 | h1
          · right; have := congrArg (~~~ ·) h0; simpa [BitVec.not_not] using this
          · left; have := congrArg (~~~ ·) h1; simpa [BitVec.not_not] using this
        · intro h; rcases h with h0 | h1
          · right; simp [h0]
          · left; simp [h1]
      simp only [countConst]
      by_cases hx : proj x = 0 ∨ proj x = BitVec.allOnes M
      · simp only [hx, hnx.mpr hx, ↓reduceIte]; omega
      · simp only [hx, mt hnx.mp hx, ↓reduceIte]; omega
    exact ⟨k, by omega, hcan2⟩
  | @binStep a0 n0 S0 r0 x y isOr kx ky hp _ _ _ _ _ _ _ _ _ ih =>
    let z := if isOr then x ||| y else x &&& y
    obtain ⟨k, hkc, hcan⟩ := ih
    change k + countConst proj (z :: keep kx x (keep ky y r0)) ≤ a0 at hkc
    have hsub : ∀ w ∈ (z :: keep kx x (keep ky y r0)).map proj, w ∈ proj z :: S0.map proj := fun w hw => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact .head _
      · rcases keep_mem hrest with rfl | h1
        · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.head _)))
        · rcases keep_mem h1 with rfl | h2
          · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _))))
          · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.tail _ h2))))
    have hcan1 : CanU2 (proj z :: S0.map proj) k (proj T) := canU2_mono_base hsub hcan
    have hcc_r : countConst proj r0 ≤ countConst proj (keep kx x (keep ky y r0)) :=
      (countConst_keep_le proj ky y r0).trans (countConst_keep_le proj kx x _)
    have hS0 : countConst proj S0 = countConst proj (x :: y :: r0) := (countConst_perm proj hp).symm
    by_cases hxc : proj x = 0 ∨ proj x = BitVec.allOnes M
    · have hzc : proj z = 0 ∨ proj z = BitVec.allOnes M ∨ proj z = proj y := by
        cases isOr
        · change proj (x &&& y) = 0 ∨ proj (x &&& y) = BitVec.allOnes M ∨ proj (x &&& y) = proj y
          rw [hAnd]; rcases hxc with h0 | h1
          · left; rw [h0]; exact BitVec.zero_and
          · right; right; rw [h1]; exact BitVec.allOnes_and
        · change proj (x ||| y) = 0 ∨ proj (x ||| y) = BitVec.allOnes M ∨ proj (x ||| y) = proj y
          rw [hOr]; rcases hxc with h0 | h1
          · right; right; rw [h0]; exact BitVec.zero_or
          · right; left; rw [h1]; exact BitVec.allOnes_or
      have hcan2 : CanU2 (S0.map proj) k (proj T) := by
        rcases hzc with hz0 | hz1 | hzy
        · rw [hz0] at hcan1; exact canU2_const_in_base (.inl rfl) hcan1
        · rw [hz1] at hcan1; exact canU2_const_in_base (.inr rfl) hcan1
        · rw [hzy] at hcan1
          exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))) id) hcan1
      have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) + 1 := by
        rw [hS0]; simp only [countConst]
        by_cases hyc : proj y = 0 ∨ proj y = BitVec.allOnes M
        · have hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M := by
            rcases hzc with h0 | h1 | hzy; exact .inl h0; exact .inr h1; exact hzy ▸ hyc
          simp only [hxc, hyc, hzc2, ↓reduceIte]; omega
        · simp only [hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
      exact ⟨k, by omega, hcan2⟩
    · by_cases hyc : proj y = 0 ∨ proj y = BitVec.allOnes M
      · have hzc : proj z = 0 ∨ proj z = BitVec.allOnes M ∨ proj z = proj x := by
          cases isOr
          · change proj (x &&& y) = 0 ∨ proj (x &&& y) = BitVec.allOnes M ∨ proj (x &&& y) = proj x
            rw [hAnd]; rcases hyc with h0 | h1
            · left; rw [h0]; exact BitVec.and_zero
            · right; right; rw [h1]; exact BitVec.and_allOnes
          · change proj (x ||| y) = 0 ∨ proj (x ||| y) = BitVec.allOnes M ∨ proj (x ||| y) = proj x
            rw [hOr]; rcases hyc with h0 | h1
            · right; right; rw [h0]; exact BitVec.or_zero
            · right; left; rw [h1]; exact BitVec.or_allOnes
        have hcan2 : CanU2 (S0.map proj) k (proj T) := by
          rcases hzc with hz0 | hz1 | hzx
          · rw [hz0] at hcan1; exact canU2_const_in_base (.inl rfl) hcan1
          · rw [hz1] at hcan1; exact canU2_const_in_base (.inr rfl) hcan1
          · rw [hzx] at hcan1
            exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.head _))) id) hcan1
        have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) + 1 := by
          rw [hS0]; simp only [countConst, hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
        exact ⟨k, by omega, hcan2⟩
      · have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) := by
          rw [hS0]; simp only [countConst, hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
        have hcan2 : CanU2 (S0.map proj) (k + 1) (proj T) := by
          refine .inr ⟨proj x, proj y,
            .inl (List.mem_map_of_mem (hp.mem_iff.mp (.head _))),
            .inl (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))), ?_⟩
          cases isOr
          · left; have : proj z = proj x &&& proj y := hAnd x y; exact this ▸ hcan1
          · right; have : proj z = proj x ||| proj y := hOr x y; exact this ▸ hcan1
        exact ⟨k + 1, by omega, hcan2⟩

theorem proj_reachU2 {M : Nat} (proj : W → BitVec M)
    (hAnd : ∀ a b, proj (a &&& b) = proj a &&& proj b)
    (hOr  : ∀ a b, proj (a ||| b) = proj a ||| proj b)
    (hNot : ∀ a, proj (~~~a) = ~~~(proj a))
    {T : W} (hTnc : proj T ≠ 0 ∧ proj T ≠ BitVec.allOnes M)
    {k : Nat} {S : List W} (h : ReachU2 T k S) :
    ∃ k', k' + countConst proj S ≤ k ∧ CanU2 (S.map proj) k' (proj T) := by
  induction h with
  | @base S0 hp _ =>
    have hc : countConst proj S0 = 0 := by
      rw [countConst_perm proj hp]; simp only [countConst, hTnc.1, hTnc.2, or_self, ↓reduceIte]
    refine ⟨0, by omega, .inr (.inr (.inl (List.mem_map_of_mem (hp.mem_iff.mpr (.head _)))))⟩
  | @step k0 S0 r0 x y d kx ky hd4 hp _ _ _ _ _ _ _ _ _ ih =>
    let u := u2op d x y
    let z := norm0 u
    obtain ⟨k', hkc, hcan⟩ := ih
    change k' + countConst proj (z :: keep kx x (keep ky y r0)) ≤ k0 at hkc
    have hsub : ∀ w ∈ (z :: keep kx x (keep ky y r0)).map proj, w ∈ proj z :: S0.map proj := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact .head _
      · rcases keep_mem hrest with rfl | h1
        · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.head _)))
        · rcases keep_mem h1 with rfl | h2
          · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _))))
          · exact .tail _ (List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.tail _ h2))))
    have hcan_u : CanU2 (proj u :: S0.map proj) k' (proj T) := by
      have h1 := canU2_mono_base hsub hcan
      unfold z norm0 at h1
      cases hu0 : u.getLsbD 0
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
      · simp only [hu0, ↓reduceIte, hNot] at h1; exact canU2_not_in_base h1
    have hconst_zu : (proj z = 0 ∨ proj z = BitVec.allOnes M) ↔ (proj u = 0 ∨ proj u = BitVec.allOnes M) := by
      unfold z norm0; cases hu0 : u.getLsbD 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, hNot]; constructor
        · intro h; rcases h with h0 | h1
          · right; have := congrArg (~~~ ·) h0; simpa [BitVec.not_not] using this
          · left; have := congrArg (~~~ ·) h1; simpa [BitVec.not_not] using this
        · intro h; rcases h with h0 | h1
          · right; simp [h0]
          · left; simp [h1]
    have hcc_r : countConst proj r0 ≤ countConst proj (keep kx x (keep ky y r0)) :=
      (countConst_keep_le proj ky y r0).trans (countConst_keep_le proj kx x _)
    have hS0 : countConst proj S0 = countConst proj (x :: y :: r0) := (countConst_perm proj hp).symm
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    by_cases hxc : proj x = 0 ∨ proj x = BitVec.allOnes M
    · have huc : proj u = 0 ∨ proj u = BitVec.allOnes M ∨ proj u = proj y ∨ proj u = ~~~(proj y) := by
        rcases hxc with hx | hx <;> rcases hd_cases with rfl | rfl | rfl | rfl <;>
          simp [u, u2op, hAnd, hOr, hNot, hx]
      have hcan2 : CanU2 (S0.map proj) k' (proj T) := by
        rcases huc with h0 | h1 | hy1 | hy2
        · rw [h0] at hcan_u; exact canU2_const_in_base (.inl rfl) hcan_u
        · rw [h1] at hcan_u; exact canU2_const_in_base (.inr rfl) hcan_u
        · rw [hy1] at hcan_u
          exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))) id) hcan_u
        · rw [hy2] at hcan_u
          exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))) id) (canU2_not_in_base hcan_u)
      have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) + 1 := by
        rw [hS0]; simp only [countConst]
        by_cases hyc : proj y = 0 ∨ proj y = BitVec.allOnes M
        · have huc2 : proj u = 0 ∨ proj u = BitVec.allOnes M := by
            rcases huc with h0 | h1 | hy1 | hy2
            · exact .inl h0
            · exact .inr h1
            · exact hy1 ▸ hyc
            · rcases hyc with hy0 | hy1'; right; simp [hy2, hy0]; left; simp [hy2, hy1']
          have hzc2 := hconst_zu.mpr huc2
          simp only [hxc, hyc, hzc2, ↓reduceIte]; omega
        · simp only [hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
      exact ⟨k', by omega, hcan2⟩
    · by_cases hyc : proj y = 0 ∨ proj y = BitVec.allOnes M
      · have huc : proj u = 0 ∨ proj u = BitVec.allOnes M ∨ proj u = proj x ∨ proj u = ~~~(proj x) := by
          rcases hyc with hy | hy <;> rcases hd_cases with rfl | rfl | rfl | rfl <;>
            simp [u, u2op, hAnd, hOr, hNot, hy]
        have hcan2 : CanU2 (S0.map proj) k' (proj T) := by
          rcases huc with h0 | h1 | hx1 | hx2
          · rw [h0] at hcan_u; exact canU2_const_in_base (.inl rfl) hcan_u
          · rw [h1] at hcan_u; exact canU2_const_in_base (.inr rfl) hcan_u
          · rw [hx1] at hcan_u
            exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.head _))) id) hcan_u
          · rw [hx2] at hcan_u
            exact canU2_mono_base (fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ List.mem_map_of_mem (hp.mem_iff.mp (.head _))) id) (canU2_not_in_base hcan_u)
        have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) + 1 := by
          rw [hS0]; simp only [countConst, hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
        exact ⟨k', by omega, hcan2⟩
      · have hcc_step : countConst proj S0 ≤ countConst proj (z :: keep kx x (keep ky y r0)) := by
          rw [hS0]; simp only [countConst, hxc, hyc, ↓reduceIte]
          by_cases hzc2 : proj z = 0 ∨ proj z = BitVec.allOnes M <;> simp only [hzc2, ↓reduceIte] <;> omega
        have hxMem : proj x ∈ S0.map proj := List.mem_map_of_mem (hp.mem_iff.mp (.head _))
        have hyMem : proj y ∈ S0.map proj := List.mem_map_of_mem (hp.mem_iff.mp (.tail _ (.head _)))
        have hcan2 : CanU2 (S0.map proj) (k' + 1) (proj T) := by
          rcases hd_cases with rfl | rfl | rfl | rfl
          · refine .inr ⟨proj x, proj y, .inl hxMem, .inl hyMem, .inl ?_⟩
            have : proj u = proj x &&& proj y := hAnd x y; exact this ▸ hcan_u
          · refine .inr ⟨proj x, ~~~(proj y), .inl hxMem, .inr (by rw [BitVec.not_not]; exact hyMem), .inl ?_⟩
            have : proj u = proj x &&& ~~~(proj y) := by simp only [u, u2op, Nat.reduceEqDiff, ↓reduceIte, hAnd, hNot]
            exact this ▸ hcan_u
          · refine .inr ⟨~~~(proj x), proj y, .inr (by rw [BitVec.not_not]; exact hxMem), .inl hyMem, .inl ?_⟩
            have : proj u = ~~~(proj x) &&& proj y := by simp only [u, u2op, Nat.reduceEqDiff, ↓reduceIte, hAnd, hNot]
            exact this ▸ hcan_u
          · refine .inr ⟨proj x, proj y, .inl hxMem, .inl hyMem, .inr ?_⟩
            have : proj u = proj x ||| proj y := hOr x y; exact this ▸ hcan_u
        exact ⟨k' + 1, by omega, hcan2⟩

def canU2Check {M : Nat} (base : List (BitVec M)) : Nat → BitVec M → Bool
  | 0, f => f == 0 || f == BitVec.allOnes M || base.contains f || base.contains (~~~f)
  | k + 1, f =>
    let lits := base ++ base.map (~~~ ·)
    canU2Check base k f ||
      lits.any fun a => lits.any fun b =>
        canU2Check ((a &&& b) :: base) k f || canU2Check ((a ||| b) :: base) k f

theorem canU2_implies_check {M : Nat} : ∀ {k} {base : List (BitVec M)} {f : BitVec M},
    CanU2 base k f → canU2Check base k f = true
  | 0, base, f, h => by
    unfold canU2Check
    rcases h with rfl | rfl | hm | hnm
    · simp
    · simp
    · simp [List.contains_eq_mem, hm]
    · simp [List.contains_eq_mem, hnm]
  | k + 1, base, f, h => by
    unfold canU2Check
    rcases h with h0 | ⟨a, b, ha, hb, h1 | h2⟩
    · simp [canU2_implies_check h0]
    · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_append, List.mem_map]
      right
      have ha' : a ∈ base ∨ ∃ x ∈ base, ~~~x = a := ha.imp id (fun m => ⟨~~~a, m, BitVec.not_not⟩)
      have hb' : b ∈ base ∨ ∃ x ∈ base, ~~~x = b := hb.imp id (fun m => ⟨~~~b, m, BitVec.not_not⟩)
      exact ⟨a, ha', b, hb', .inl (canU2_implies_check h1)⟩
    · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_append, List.mem_map]
      right
      have ha' : a ∈ base ∨ ∃ x ∈ base, ~~~x = a := ha.imp id (fun m => ⟨~~~a, m, BitVec.not_not⟩)
      have hb' : b ∈ base ∨ ∃ x ∈ base, ~~~x = b := hb.imp id (fun m => ⟨~~~b, m, BitVec.not_not⟩)
      exact ⟨a, ha', b, hb', .inr (canU2_implies_check h2)⟩

def base2 : List (BitVec 4) := [BitVec.ofNat 4 3, BitVec.ofNat 4 5]

theorem xor2_not_canU2_6 : ¬ CanU2 base2 2 (BitVec.ofNat 4 6) := fun h => by
  have hc := canU2_implies_check h
  have hfalse : canU2Check base2 2 (BitVec.ofNat 4 6) = false := by decide
  rw [hfalse] at hc; cases hc

theorem xor2_not_canU2_9 : ¬ CanU2 base2 2 (BitVec.ofNat 4 9) := fun h => by
  have hc := canU2_implies_check h
  have hfalse : canU2Check base2 2 (BitVec.ofNat 4 9) = false := by decide
  rw [hfalse] at hc; cases hc

theorem canU2_to_subbase_aux {M : Nat} {sub : List (BitVec M)} :
    ∀ (base : List (BitVec M)),
      (∀ z ∈ base, z = 0 ∨ z = BitVec.allOnes M ∨ z ∈ sub ∨ ~~~z ∈ sub) →
      ∀ {k f}, CanU2 (base ++ sub) k f → CanU2 sub k f
  | [], _, _, _, h => h
  | x :: xs, hall, k, f, h => by
    have hxs : ∀ z ∈ xs, z = 0 ∨ z = BitVec.allOnes M ∨ z ∈ sub ∨ ~~~z ∈ sub :=
      fun z hz => hall z (.tail _ hz)
    rcases hall x (.head _) with rfl | rfl | hx | hnx
    · exact canU2_to_subbase_aux xs hxs (canU2_const_in_base (.inl rfl) h)
    · exact canU2_to_subbase_aux xs hxs (canU2_const_in_base (.inr rfl) h)
    · exact canU2_to_subbase_aux xs hxs (canU2_mono_base (fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e ▸ List.mem_append_right xs hx) id) h)
    · have h1 : CanU2 (~~~(~~~x) :: (xs ++ sub)) k f := by rw [BitVec.not_not]; exact h
      have h2 := canU2_not_in_base h1
      exact canU2_to_subbase_aux xs hxs (canU2_mono_base (fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e ▸ List.mem_append_right xs hnx) id) h2)

theorem canU2_to_subbase {M : Nat} {base sub : List (BitVec M)}
    (h : ∀ z ∈ base, z = 0 ∨ z = BitVec.allOnes M ∨ z ∈ sub ∨ ~~~z ∈ sub)
    {k f} (hcan : CanU2 base k f) : CanU2 sub k f :=
  canU2_to_subbase_aux base h (canU2_mono_base (fun _ hz => List.mem_append_left sub hz) hcan)

def proj4Nat (p0 p1 p2 p3 w : Nat) : Nat :=
  bget w p0 ||| (bget w p1 <<< 1) ||| (bget w p2 <<< 2) ||| (bget w p3 <<< 3)

def proj4 (p0 p1 p2 p3 : Fin 16) (w : W) : BitVec 4 :=
  BitVec.ofNat 4 (proj4Nat p0.val p1.val p2.val p3.val w.toNat)

theorem proj4Nat_lt (p0 p1 p2 p3 w : Nat) : proj4Nat p0 p1 p2 p3 w < 16 := by
  unfold proj4Nat bget
  have h0 : (w >>> p0) &&& 1 ≤ 1 := Nat.and_le_right
  have h1 : (w >>> p1) &&& 1 ≤ 1 := Nat.and_le_right
  have h2 : (w >>> p2) &&& 1 ≤ 1 := Nat.and_le_right
  have h3 : (w >>> p3) &&& 1 ≤ 1 := Nat.and_le_right
  have : ∀ a b c d : Nat, a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 →
      a ||| (b <<< 1) ||| (c <<< 2) ||| (d <<< 3) < 16 := by
    intro a b c d ha hb hc hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;> decide
  exact this _ _ _ _ h0 h1 h2 h3

theorem proj4_toNat (p0 p1 p2 p3 : Fin 16) (w : W) :
    (proj4 p0 p1 p2 p3 w).toNat = proj4Nat p0.val p1.val p2.val p3.val w.toNat := by
  unfold proj4
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (proj4Nat_lt _ _ _ _ _)

theorem proj4_getLsbD (p0 p1 p2 p3 : Fin 16) (w : W) (j : Nat) (hj : j < 4) :
    (proj4 p0 p1 p2 p3 w).getLsbD j =
      if j = 0 then w.getLsbD p0.val else if j = 1 then w.getLsbD p1.val
      else if j = 2 then w.getLsbD p2.val else w.getLsbD p3.val := by
  have hval : (proj4 p0 p1 p2 p3 w).getLsbD j =
      (proj4Nat p0.val p1.val p2.val p3.val w.toNat).testBit j := by
    change (proj4 p0 p1 p2 p3 w).toNat.testBit j = _
    rw [proj4_toNat]
  rw [hval]
  unfold proj4Nat
  rw [bget_eq w p0, bget_eq w p1, bget_eq w p2, bget_eq w p3]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    cases w.getLsbD p0.val <;> cases w.getLsbD p1.val <;> cases w.getLsbD p2.val <;> cases w.getLsbD p3.val <;> rfl

theorem proj4_and (p0 p1 p2 p3 : Fin 16) (a b : W) :
    proj4 p0 p1 p2 p3 (a &&& b) = proj4 p0 p1 p2 p3 a &&& proj4 p0 p1 p2 p3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, proj4_getLsbD _ _ _ _ _ j hj]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, Nat.reduceEqDiff]

theorem proj4_or (p0 p1 p2 p3 : Fin 16) (a b : W) :
    proj4 p0 p1 p2 p3 (a ||| b) = proj4 p0 p1 p2 p3 a ||| proj4 p0 p1 p2 p3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, proj4_getLsbD _ _ _ _ _ j hj]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, Nat.reduceEqDiff]

theorem proj4_not (p0 p1 p2 p3 : Fin 16) (a : W) :
    proj4 p0 p1 p2 p3 (~~~a) = ~~~(proj4 p0 p1 p2 p3 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and, proj4_getLsbD _ _ _ _ _ j hj]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [p0.isLt, p1.isLt, p2.isLt, p3.isLt, decide_true, Bool.true_and, ↓reduceIte, Nat.reduceEqDiff]

def isSimp2 (pr : Nat) : Bool := pr == 3 || pr == 12 || pr == 5 || pr == 10

def cutSub2Go (p0 p1 p2 p3 a : Nat) : List Nat → Nat → Bool
  | [], c => decide (a < 3 + c)
  | w :: ws, c =>
    let pr := proj4Nat p0 p1 p2 p3 w
    if pr == 0 || pr == 15 then cutSub2Go p0 p1 p2 p3 a ws (c + 1)
    else if isSimp2 pr then cutSub2Go p0 p1 p2 p3 a ws c
    else false

def cutSub2One (p0 p1 p2 p3 : Nat) (S : List Nat) (a : Nat) : Bool :=
  cutSub2Go p0 p1 p2 p3 a S 0

theorem bv4_of_isSimp2 (v : BitVec 4) (h : isSimp2 v.toNat = true) :
    v ∈ base2 ∨ ~~~v ∈ base2 := by
  unfold isSimp2 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · left; have : v = BitVec.ofNat 4 3 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · right; have : v = BitVec.ofNat 4 12 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · left; have : v = BitVec.ofNat 4 5 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · right; have : v = BitVec.ofNat 4 10 := BitVec.eq_of_toNat_eq h; rw [this]; decide

theorem cutSub2Go_spec (p0 p1 p2 p3 : Fin 16) (a : Nat) :
    ∀ (S : List W) (c : Nat),
      cutSub2Go p0.val p1.val p2.val p3.val a (S.map BitVec.toNat) c = true →
      a < 3 + (c + countConst (proj4 p0 p1 p2 p3) S) ∧
        ∀ w ∈ S, proj4 p0 p1 p2 p3 w = 0 ∨ proj4 p0 p1 p2 p3 w = BitVec.allOnes 4 ∨
          proj4 p0 p1 p2 p3 w ∈ base2 ∨ ~~~(proj4 p0 p1 p2 p3 w) ∈ base2
  | [], c, h => by
    simp only [List.map_nil, cutSub2Go, decide_eq_true_eq, countConst] at h ⊢
    exact ⟨by omega, fun _ hm => nomatch hm⟩
  | w :: ws, c, h => by
    simp only [List.map_cons, cutSub2Go] at h
    have hpr : proj4Nat p0.val p1.val p2.val p3.val w.toNat = (proj4 p0 p1 p2 p3 w).toNat :=
      (proj4_toNat p0 p1 p2 p3 w).symm
    rw [hpr] at h
    by_cases hc0 : ((proj4 p0 p1 p2 p3 w).toNat == 0 || (proj4 p0 p1 p2 p3 w).toNat == 15) = true
    · simp only [hc0, ↓reduceIte] at h
      obtain ⟨hlt, hall⟩ := cutSub2Go_spec p0 p1 p2 p3 a ws (c + 1) h
      have hcw : proj4 p0 p1 p2 p3 w = 0 ∨ proj4 p0 p1 p2 p3 w = BitVec.allOnes 4 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hc0
        rcases hc0 with h0 | h15
        · left; exact BitVec.eq_of_toNat_eq h0
        · right; exact BitVec.eq_of_toNat_eq h15
      refine ⟨by simp only [countConst, hcw, ↓reduceIte]; omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hws
      · exact hcw.imp id .inl
      · exact hall u hws
    · have hc0f : ((proj4 p0 p1 p2 p3 w).toNat == 0 || (proj4 p0 p1 p2 p3 w).toNat == 15) = false :=
        Bool.eq_false_iff.mpr hc0
      simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs : isSimp2 (proj4 p0 p1 p2 p3 w).toNat = true
      · simp only [hs, ↓reduceIte] at h
        obtain ⟨hlt, hall⟩ := cutSub2Go_spec p0 p1 p2 p3 a ws c h
        have hncw : ¬(proj4 p0 p1 p2 p3 w = 0 ∨ proj4 p0 p1 p2 p3 w = BitVec.allOnes 4) := by
          intro hbad; apply hc0
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hbad with e | e <;> simp [e]
        refine ⟨by simp only [countConst, hncw, ↓reduceIte]; omega, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hws
        · exact .inr (.inr (bv4_of_isSimp2 _ hs))
        · exact hall u hws
      · have hsf : isSimp2 (proj4 p0 p1 p2 p3 w).toNat = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h

theorem cutSub2One_sound_B2 {p0 p1 p2 p3 : Fin 16} {T : W} {a n : Nat} {S : List W}
    (hT : proj4 p0 p1 p2 p3 T = BitVec.ofNat 4 6 ∨ proj4 p0 p1 p2 p3 T = BitVec.ofNat 4 9)
    (hcut : cutSub2One p0.val p1.val p2.val p3.val (S.map BitVec.toNat) a = true) :
    ¬ ReachB2 T a n S := by
  intro hR
  have hTnc : proj4 p0 p1 p2 p3 T ≠ 0 ∧ proj4 p0 p1 p2 p3 T ≠ BitVec.allOnes 4 := by
    rcases hT with h | h <;> rw [h] <;> decide
  obtain ⟨k, hkc, hcan⟩ := proj_reachB2 (proj4 p0 p1 p2 p3) (proj4_and p0 p1 p2 p3)
    (proj4_or p0 p1 p2 p3) (proj4_not p0 p1 p2 p3) hTnc hR
  obtain ⟨hlt, hall⟩ := cutSub2Go_spec p0 p1 p2 p3 a S 0 hcut
  have hk2 : k ≤ 2 := by omega
  have hcan2 : CanU2 base2 2 (proj4 p0 p1 p2 p3 T) :=
    canU2_to_subbase (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hall w hw) (canU2_add_k hk2 hcan)
  rcases hT with h6 | h9
  · rw [h6] at hcan2; exact xor2_not_canU2_6 hcan2
  · rw [h9] at hcan2; exact xor2_not_canU2_9 hcan2

theorem cutSub2One_sound_U2 {p0 p1 p2 p3 : Fin 16} {T : W} {a : Nat} {S : List W}
    (hT : proj4 p0 p1 p2 p3 T = BitVec.ofNat 4 6 ∨ proj4 p0 p1 p2 p3 T = BitVec.ofNat 4 9)
    (hcut : cutSub2One p0.val p1.val p2.val p3.val (S.map BitVec.toNat) a = true) :
    ¬ ReachU2 T a S := by
  intro hR
  have hTnc : proj4 p0 p1 p2 p3 T ≠ 0 ∧ proj4 p0 p1 p2 p3 T ≠ BitVec.allOnes 4 := by
    rcases hT with h | h <;> rw [h] <;> decide
  obtain ⟨k, hkc, hcan⟩ := proj_reachU2 (proj4 p0 p1 p2 p3) (proj4_and p0 p1 p2 p3)
    (proj4_or p0 p1 p2 p3) (proj4_not p0 p1 p2 p3) hTnc hR
  obtain ⟨hlt, hall⟩ := cutSub2Go_spec p0 p1 p2 p3 a S 0 hcut
  have hk2 : k ≤ 2 := by omega
  have hcan2 : CanU2 base2 2 (proj4 p0 p1 p2 p3 T) :=
    canU2_to_subbase (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hall w hw) (canU2_add_k hk2 hcan)
  rcases hT with h6 | h9
  · rw [h6] at hcan2; exact xor2_not_canU2_6 hcan2
  · rw [h9] at hcan2; exact xor2_not_canU2_9 hcan2

def lift8 (v : BitVec 8) : W := BitVec.ofNat 16 (v.toNat ||| (v.toNat <<< 8))

theorem lift8_getLsbD (v : BitVec 8) (j : Nat) (hj : j < 16) :
    (lift8 v).getLsbD j = v.getLsbD (j % 8) := by
  unfold lift8
  rw [BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj8 : j < 8
  · have hge : ¬ (8 ≤ j) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false, Nat.mod_eq_of_lt hj8]
    rfl
  · have hge : 8 ≤ j := by omega
    have hlt : v.toNat < 2 ^ j := lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hge)
    have hmod : j % 8 = j - 8 := by omega
    rw [Nat.testBit_lt_two_pow hlt, hmod]
    simp only [hge, decide_true, Bool.true_and, Bool.false_or]
    rfl

theorem lift8_and (a b : BitVec 8) : lift8 (a &&& b) = lift8 a &&& lift8 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, lift8_getLsbD _ j hj]

theorem lift8_or (a b : BitVec 8) : lift8 (a ||| b) = lift8 a ||| lift8 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, lift8_getLsbD _ j hj]

theorem lift8_not (a : BitVec 8) : lift8 (~~~a) = ~~~(lift8 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hm : j % 8 < 8 := Nat.mod_lt j (by decide)
  simp only [BitVec.getLsbD_not, hj, hm, decide_true, Bool.true_and, lift8_getLsbD _ j hj]

theorem lift8_zero : lift8 0 = 0 := by decide
theorem lift8_allOnes : lift8 (BitVec.allOnes 8) = BitVec.allOnes 16 := by decide

theorem reachU2_nonConst {T k S} (h : ReachU2 T k S) : ∀ w ∈ S, nonConst w := by
  induction h with
  | base hp ht => intro w hw; rw [List.mem_singleton.mp (hp.mem_iff.mp hw)]; exact ht
  | @step _ _ _ a b _ _ _ _ hp ha hb _ _ _ _ _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp (hp.mem_iff.mpr hw) with rfl | m1
    · exact ha
    · rcases List.mem_cons.mp m1 with rfl | m2
      · exact hb
      · exact ih w (.tail _ (mem_keep_of_mem (mem_keep_of_mem m2)))

theorem canU2_to_reachU2 :
    ∀ {k} {base : List (BitVec 8)} {f : BitVec 8},
      CanU2 base k f → nonConst (lift8 f) →
      ∃ k' S, k' ≤ k ∧ ReachU2 (norm0 (lift8 f)) k' S ∧
        ∀ w ∈ S, w ∈ base.map (fun v => norm0 (lift8 v))
  | 0, base, f, h, hf => by
    rcases h with rfl | rfl | hm | hnm
    · exfalso; exact hf.1 lift8_zero
    · exfalso; exact hf.2 lift8_allOnes
    · refine ⟨0, [norm0 (lift8 f)], Nat.le_refl 0, .base (.refl _) (norm0_nonConst hf), fun w hw => ?_⟩
      rw [List.mem_singleton.mp hw]
      exact List.mem_map_of_mem hm
    · refine ⟨0, [norm0 (lift8 f)], Nat.le_refl 0, .base (.refl _) (norm0_nonConst hf), fun w hw => ?_⟩
      rw [List.mem_singleton.mp hw]
      have : norm0 (lift8 f) = norm0 (lift8 (~~~f)) := by rw [lift8_not, norm0_not]
      rw [this]
      exact List.mem_map_of_mem hnm
  | k + 1, base, f, h, hf => by
    rcases h with h0 | ⟨a, b, ha, hb, hstep⟩
    · obtain ⟨k', S, hk', hU, hsub⟩ := canU2_to_reachU2 h0 hf
      exact ⟨k', S, by omega, hU, hsub⟩
    · have haM : norm0 (lift8 a) ∈ base.map (fun v => norm0 (lift8 v)) := by
        rcases ha with m | nm
        · exact List.mem_map_of_mem m
        · have : norm0 (lift8 a) = norm0 (lift8 (~~~a)) := by rw [lift8_not, norm0_not]
          rw [this]; exact List.mem_map_of_mem nm
      have hbM : norm0 (lift8 b) ∈ base.map (fun v => norm0 (lift8 v)) := by
        rcases hb with m | nm
        · exact List.mem_map_of_mem m
        · have : norm0 (lift8 b) = norm0 (lift8 (~~~b)) := by rw [lift8_not, norm0_not]
          rw [this]; exact List.mem_map_of_mem nm
      have stepCase : ∀ (isOr : Bool), CanU2 ((if isOr then a ||| b else a &&& b) :: base) k f →
          ∃ k' S, k' ≤ k + 1 ∧ ReachU2 (norm0 (lift8 f)) k' S ∧
            ∀ w ∈ S, w ∈ base.map (fun v => norm0 (lift8 v)) := fun isOr hrec => by
        obtain ⟨k', S, hk', hU, hsub⟩ := canU2_to_reachU2 hrec hf
        let v := if isOr then lift8 a ||| lift8 b else lift8 a &&& lift8 b
        have hv_eq : lift8 (if isOr then a ||| b else a &&& b) = v := by
          cases isOr
          · exact lift8_and a b
          · exact lift8_or a b
        by_cases hvM : norm0 v ∈ base.map (fun u => norm0 (lift8 u))
        · refine ⟨k', S, by omega, hU, fun w hw => ?_⟩
          rcases List.mem_cons.mp (hsub w hw) with rfl | hbm
          · dsimp only; rw [hv_eq]; exact hvM
          · exact hbm
        · by_cases hvS : norm0 v ∈ S
          · have hvnc : nonConst (norm0 v) := reachU2_nonConst hU (norm0 v) hvS
            have hanc : nonConst (lift8 a) := by
              refine ⟨fun e => ?_, fun e => ?_⟩
              · cases isOr
                · apply hvnc.1; change norm0 (lift8 a &&& lift8 b) = 0; rw [e]; simp [norm0]
                · apply hvM; have : v = lift8 b := by change lift8 a ||| lift8 b = lift8 b; rw [e]; exact BitVec.zero_or
                  rw [this]; exact hbM
              · cases isOr
                · apply hvM; have : v = lift8 b := by change lift8 a &&& lift8 b = lift8 b; rw [e]; exact BitVec.allOnes_and
                  rw [this]; exact hbM
                · apply hvnc.1; change norm0 (lift8 a ||| lift8 b) = 0; rw [e, BitVec.allOnes_or]; decide
            have hbnc : nonConst (lift8 b) := by
              refine ⟨fun e => ?_, fun e => ?_⟩
              · cases isOr
                · apply hvnc.1; change norm0 (lift8 a &&& lift8 b) = 0; rw [e]; simp [norm0]
                · apply hvM; have : v = lift8 a := by change lift8 a ||| lift8 b = lift8 a; rw [e]; exact BitVec.or_zero
                  rw [this]; exact haM
              · cases isOr
                · apply hvM; have : v = lift8 a := by change lift8 a &&& lift8 b = lift8 a; rw [e]; exact BitVec.and_allOnes
                  rw [this]; exact haM
                · apply hvnc.1; change norm0 (lift8 a ||| lift8 b) = 0; rw [e, BitVec.or_allOnes]; decide
            have hne0 : norm0 (lift8 a) ≠ norm0 (lift8 b) := fun heq => by
              rcases eq_or_not_of_norm0_eq heq with he | hne
              · apply hvM
                have : v = lift8 b := by cases isOr <;> simp [v, he]
                rw [this]; exact hbM
              · apply hvnc.1
                cases isOr
                · have : v = 0 := by change lift8 a &&& lift8 b = 0; rw [hne]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
                  rw [this]; decide
                · have : v = BitVec.allOnes 16 := by change lift8 a ||| lift8 b = _; rw [hne]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
                  rw [this]; decide
            obtain ⟨d, hd, hvd⟩ := norm0_bin_u2op isOr (lift8 a) (lift8 b)
            have hndS := reachU2_nodup hU
            let r' := S.erase (norm0 v)
            have hpr' : (norm0 v :: r').Perm S := (List.perm_cons_erase hvS).symm
            have hndr' := hndS.erase (norm0 v)
            obtain ⟨hp2, hxr2, hyr2, hnd2⟩ := perm_erase_pair hndr' hne0
            let r2 := (r'.erase (norm0 (lift8 a))).erase (norm0 (lift8 b))
            let S' := norm0 (lift8 a) :: norm0 (lift8 b) :: r2
            have hsub_r' : ∀ w ∈ r', w ∈ base.map (fun u => norm0 (lift8 u)) := fun w hw => by
              rcases List.mem_cons.mp (hsub w (List.mem_of_mem_erase hw)) with e | hbm
              · exfalso; dsimp only at e; rw [hv_eq] at e; exact hndS.not_mem_erase (e ▸ hw)
              · exact hbm
            have hsub' : ∀ w ∈ S', w ∈ base.map (fun u => norm0 (lift8 u)) := fun w hw => by
              rcases List.mem_cons.mp hw with rfl | m1
              · exact haM
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact hbM
                · exact hsub_r' w (List.mem_of_mem_erase (List.mem_of_mem_erase m2))
            have hvS' : norm0 v ∉ S' := fun m => hvM (hsub' _ m)
            have hU' : ReachU2 (norm0 (lift8 f)) (k' + 1) S' := by
              refine ReachU2.step (d := d) (ka := r'.contains (norm0 (lift8 a))) (kb := r'.contains (norm0 (lift8 b)))
                hd (.refl S') (norm0_nonConst hanc) (norm0_nonConst hbnc) hne0
                (hvd ▸ hvnc) (hvd ▸ hvS') hxr2 hyr2 hnd2 ?_
              rw [← hvd]
              exact reachU2_perm (hpr'.symm.trans (List.Perm.cons (norm0 v) hp2.symm)) hU
            exact ⟨k' + 1, S', by omega, hU', hsub'⟩
          · refine ⟨k', S, by omega, hU, fun w hw => ?_⟩
            rcases List.mem_cons.mp (hsub w hw) with e | hbm
            · exfalso; dsimp only at e; rw [hv_eq] at e; exact hvS (e ▸ hw)
            · exact hbm
      rcases hstep with h1 | h2
      · exact stepCase false h1
      · exact stepCase true h2

def T3 : W := BitVec.ofNat 16 38550
def init3 : List W := [BitVec.ofNat 16 43690, BitVec.ofNat 16 52428, BitVec.ofNat 16 61680]
def base3 : List (BitVec 8) := [BitVec.ofNat 8 170, BitVec.ofNat 8 204, BitVec.ofNat 8 240]

def sub3Slices : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩),
   (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩),
   (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩),
   (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩),
   (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩),
   (⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩)]

theorem sub3Slices_T3 : ∀ sl ∈ sub3Slices,
    proj4 sl.1 sl.2.1 sl.2.2.1 sl.2.2.2 T3 = BitVec.ofNat 4 6 ∨
    proj4 sl.1 sl.2.1 sl.2.2.1 sl.2.2.2 T3 = BitVec.ofNat 4 9 := by
  intro sl hsl
  simp only [sub3Slices, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def chkDist3 (S : List W) : Bool :=
  (List.finRange 8).any fun p =>
    (List.finRange 8).any fun q =>
      (T3.getLsbD p.val != T3.getLsbD q.val) && S.all (fun w => w.getLsbD p.val == w.getLsbD q.val)

def okChild3 (S : List W) : Bool :=
  chkDist3 S ||
    sub3Slices.any fun sl => cutSub2One sl.1.val sl.2.1.val sl.2.2.1.val sl.2.2.2.val (S.map BitVec.toNat) 4

theorem okChild3_sound {k : Nat} {S : List W} (hk : k ≤ 4) (hok : okChild3 S = true) :
    ¬ ReachU2 T3 k S := by
  intro hR
  unfold okChild3 at hok
  rcases Bool.or_eq_true _ _ |>.mp hok with hd | hsub
  · unfold chkDist3 at hd
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at hd
    obtain ⟨p, _, q, _, hdpq, hall⟩ := hd
    have hR' := reachU2_distinguish hR (p := ⟨p.val, by omega⟩) (q := ⟨q.val, by omega⟩) hdpq
    obtain ⟨w, hw, hne⟩ := hR'
    exact hne (hall w hw)
  · simp only [List.any_eq_true] at hsub
    obtain ⟨sl, hsl, hcut⟩ := hsub
    have hcutk : cutSub2One sl.1.val sl.2.1.val sl.2.2.1.val sl.2.2.2.val (S.map BitVec.toNat) k = true := by
      have aux : ∀ (ws : List Nat) (c : Nat),
          cutSub2Go sl.1.val sl.2.1.val sl.2.2.1.val sl.2.2.2.val 4 ws c = true →
          cutSub2Go sl.1.val sl.2.1.val sl.2.2.1.val sl.2.2.2.val k ws c = true := by
        intro ws
        induction ws with
        | nil => intro c h; simp only [cutSub2Go, decide_eq_true_eq] at h ⊢; omega
        | cons w ws ih =>
          intro c h; simp only [cutSub2Go] at h ⊢
          split
          · rename_i h1; simp only [h1] at h; exact ih (c + 1) h
          · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
            split
            · rename_i h2; simp only [h2] at h; exact ih c h
            · rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      exact aux (S.map BitVec.toNat) 0 hcut
    exact cutSub2One_sound_U2 (sub3Slices_T3 sl hsl) hcutk hR

def allChild3Ok : Bool :=
  let perms : List (W × W × W) :=
    [(BitVec.ofNat 16 43690, BitVec.ofNat 16 52428, BitVec.ofNat 16 61680),
     (BitVec.ofNat 16 43690, BitVec.ofNat 16 61680, BitVec.ofNat 16 52428),
     (BitVec.ofNat 16 52428, BitVec.ofNat 16 43690, BitVec.ofNat 16 61680),
     (BitVec.ofNat 16 52428, BitVec.ofNat 16 61680, BitVec.ofNat 16 43690),
     (BitVec.ofNat 16 61680, BitVec.ofNat 16 43690, BitVec.ofNat 16 52428),
     (BitVec.ofNat 16 61680, BitVec.ofNat 16 52428, BitVec.ofNat 16 43690)]
  perms.all fun (x, y, w3) =>
    [0, 1, 2, 3].all fun d =>
      let z := norm0 (u2op d x y)
      if z == 0 || z == BitVec.allOnes 16 || init3.contains z then true
      else
        [false, true].all fun ka =>
          [false, true].all fun kb =>
            okChild3 (z :: keep ka x (keep kb y [w3]))

theorem allChild3Ok_true : allChild3Ok = true := by decide

theorem perm_init3_cases {x y : W} {r : List W} (hp : (x :: y :: r).Perm init3) :
    ∃ w3, r = [w3] ∧
      ((x = BitVec.ofNat 16 43690 ∧ y = BitVec.ofNat 16 52428 ∧ w3 = BitVec.ofNat 16 61680) ∨
       (x = BitVec.ofNat 16 43690 ∧ y = BitVec.ofNat 16 61680 ∧ w3 = BitVec.ofNat 16 52428) ∨
       (x = BitVec.ofNat 16 52428 ∧ y = BitVec.ofNat 16 43690 ∧ w3 = BitVec.ofNat 16 61680) ∨
       (x = BitVec.ofNat 16 52428 ∧ y = BitVec.ofNat 16 61680 ∧ w3 = BitVec.ofNat 16 43690) ∨
       (x = BitVec.ofNat 16 61680 ∧ y = BitVec.ofNat 16 43690 ∧ w3 = BitVec.ofNat 16 52428) ∨
       (x = BitVec.ofNat 16 61680 ∧ y = BitVec.ofNat 16 52428 ∧ w3 = BitVec.ofNat 16 43690)) := by
  have hlen := hp.length_eq
  cases r with
  | nil => simp [init3] at hlen
  | cons w3 tl =>
    cases tl with
    | cons _ _ => simp [init3] at hlen
    | nil =>
      refine ⟨w3, rfl, ?_⟩
      have hnd : (x :: y :: [w3]).Nodup := hp.nodup_iff.mpr (by decide)
      have hx : x ∈ init3 := hp.mem_iff.mp (.head _)
      have hy : y ∈ init3 := hp.mem_iff.mp (.tail _ (.head _))
      have hw : w3 ∈ init3 := hp.mem_iff.mp (.tail _ (.tail _ (.head _)))
      simp only [init3, List.mem_cons, List.not_mem_nil, or_false] at hx hy hw
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> simp_all

theorem not_reachU2_init3 {k : Nat} (hk : k ≤ 5) : ¬ ReachU2 T3 k init3 := by
  intro hR
  cases hR with
  | base hp _ => have := hp.length_eq; simp [init3] at this
  | @step k0 _ r x y d ka kb hd hp _ _ _ hzn hzmem _ _ _ htl =>
    obtain ⟨w3, rfl, hcases⟩ := perm_init3_cases hp
    have hall := allChild3Ok_true
    unfold allChild3Ok at hall
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    have hmem_p : (x, y, w3) ∈
        [(BitVec.ofNat 16 43690, BitVec.ofNat 16 52428, BitVec.ofNat 16 61680),
         (BitVec.ofNat 16 43690, BitVec.ofNat 16 61680, BitVec.ofNat 16 52428),
         (BitVec.ofNat 16 52428, BitVec.ofNat 16 43690, BitVec.ofNat 16 61680),
         (BitVec.ofNat 16 52428, BitVec.ofNat 16 61680, BitVec.ofNat 16 43690),
         (BitVec.ofNat 16 61680, BitVec.ofNat 16 43690, BitVec.ofNat 16 52428),
         (BitVec.ofNat 16 61680, BitVec.ofNat 16 52428, BitVec.ofNat 16 43690)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    have hd_mem : d ∈ [0, 1, 2, 3] := by simp; omega
    have h1 := hall (x, y, w3) (by simpa using hmem_p) d (by simpa using hd_mem)
    have hcond : (norm0 (u2op d x y) == 0 || norm0 (u2op d x y) == BitVec.allOnes 16 || init3.contains (norm0 (u2op d x y))) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨⟨hzn.1, hzn.2⟩, hzmem⟩
    rw [hcond] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h1
    have hok : okChild3 (norm0 (u2op d x y) :: keep ka x (keep kb y [w3])) = true :=
      h1 ka (by cases ka <;> simp) kb (by cases kb <;> simp)
    exact okChild3_sound (by omega) hok htl

theorem init3_essential : ∀ w ∈ init3, ∃ p q : Fin 16, T3.getLsbD p.val ≠ T3.getLsbD q.val ∧
    ∀ u ∈ init3, u ≠ w → u.getLsbD p.val = u.getLsbD q.val := by
  intro w hw
  simp only [init3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, fun u hu hne => by simp only [init3, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, fun u hu hne => by simp only [init3, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩
  · exact ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by decide, fun u hu hne => by simp only [init3, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> first | exact absurd rfl hne | decide⟩

theorem xor3_not_canU2_69 : ¬ CanU2 base3 5 (BitVec.ofNat 8 105) := by
  intro hcan
  have hnc : nonConst (lift8 (BitVec.ofNat 8 105)) := by unfold nonConst; decide
  obtain ⟨k', S, hk', hU, hsub⟩ := canU2_to_reachU2 hcan hnc
  have hnt : norm0 (lift8 (BitVec.ofNat 8 105)) = T3 := by decide
  have hnb : base3.map (fun v => norm0 (lift8 v)) = init3 := by decide
  rw [hnt] at hU; rw [hnb] at hsub
  have hsup : ∀ w ∈ init3, w ∈ S := fun w hw => by
    obtain ⟨p, q, hdpq, hiso⟩ := init3_essential w hw
    obtain ⟨u, huS, hdu⟩ := reachU2_distinguish hU hdpq
    by_cases e : u = w
    · exact e ▸ huS
    · exact False.elim (hdu (hiso u (hsub u huS) e))
  have hndS := reachU2_nodup hU
  have hnd3 : init3.Nodup := by decide
  have hperm := nodup_perm_of_subset hnd3 (Nat.le_antisymm (nodup_length_le hnd3 hsup) (nodup_length_le hndS hsub)) hsup
  exact not_reachU2_init3 hk' (reachU2_perm hperm.symm hU)

theorem xor3_not_canU2_96 : ¬ CanU2 base3 5 (BitVec.ofNat 8 150) := by
  intro hcan
  have hnc : nonConst (lift8 (BitVec.ofNat 8 150)) := by unfold nonConst; decide
  obtain ⟨k', S, hk', hU, hsub⟩ := canU2_to_reachU2 hcan hnc
  have hnt : norm0 (lift8 (BitVec.ofNat 8 150)) = T3 := by decide
  have hnb : base3.map (fun v => norm0 (lift8 v)) = init3 := by decide
  rw [hnt] at hU; rw [hnb] at hsub
  have hsup : ∀ w ∈ init3, w ∈ S := fun w hw => by
    obtain ⟨p, q, hdpq, hiso⟩ := init3_essential w hw
    obtain ⟨u, huS, hdu⟩ := reachU2_distinguish hU hdpq
    by_cases e : u = w
    · exact e ▸ huS
    · exact False.elim (hdu (hiso u (hsub u huS) e))
  have hndS := reachU2_nodup hU
  have hnd3 : init3.Nodup := by decide
  have hperm := nodup_perm_of_subset hnd3 (Nat.le_antisymm (nodup_length_le hnd3 hsup) (nodup_length_le hndS hsub)) hsup
  exact not_reachU2_init3 hk' (reachU2_perm hperm.symm hU)

def proj3Nat (w : Nat) : Nat := w &&& 255
def proj3 (w : W) : BitVec 8 := BitVec.ofNat 8 (proj3Nat w.toNat)

theorem proj3Nat_lt (w : Nat) : proj3Nat w < 256 := by
  unfold proj3Nat
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem proj3_toNat (w : W) : (proj3 w).toNat = proj3Nat w.toNat := by
  unfold proj3; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (proj3Nat_lt _)

theorem proj3_getLsbD (w : W) (j : Nat) (hj : j < 8) :
    (proj3 w).getLsbD j = w.getLsbD j := by
  have hval : (proj3 w).getLsbD j = (proj3Nat w.toNat).testBit j := by
    change (proj3 w).toNat.testBit j = _; rw [proj3_toNat]
  have h255 : (255 : Nat).testBit j = true := by
    have : ∀ k : Fin 8, (255 : Nat).testBit k.val = true := by decide
    exact this ⟨j, hj⟩
  rw [hval]; unfold proj3Nat
  rw [Nat.testBit_and, h255, Bool.and_true]; rfl

theorem proj3_and (a b : W) : proj3 (a &&& b) = proj3 a &&& proj3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, proj3_getLsbD _ j hj]

theorem proj3_or (a b : W) : proj3 (a ||| b) = proj3 a ||| proj3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, proj3_getLsbD _ j hj]

theorem proj3_not (a : W) : proj3 (~~~a) = ~~~(proj3 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and, proj3_getLsbD _ j hj, show j < 16 by omega]

def isSimp3 (pr : Nat) : Bool := pr == 170 || pr == 85 || pr == 204 || pr == 51 || pr == 240 || pr == 15

def cutSub3Go (a : Nat) : List Nat → Nat → Bool
  | [], c => decide (a < 6 + c)
  | w :: ws, c =>
    let pr := proj3Nat w
    if pr == 0 || pr == 255 then cutSub3Go a ws (c + 1)
    else if isSimp3 pr then cutSub3Go a ws c
    else false

def cutSub3 (S : List Nat) (a : Nat) : Bool := cutSub3Go a S 0

theorem bv8_of_isSimp3 (v : BitVec 8) (h : isSimp3 v.toNat = true) :
    v ∈ base3 ∨ ~~~v ∈ base3 := by
  unfold isSimp3 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · left; have : v = BitVec.ofNat 8 170 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · right; have : v = BitVec.ofNat 8 85 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · left; have : v = BitVec.ofNat 8 204 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · right; have : v = BitVec.ofNat 8 51 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · left; have : v = BitVec.ofNat 8 240 := BitVec.eq_of_toNat_eq h; rw [this]; decide
  · right; have : v = BitVec.ofNat 8 15 := BitVec.eq_of_toNat_eq h; rw [this]; decide

theorem cutSub3Go_spec (a : Nat) :
    ∀ (S : List W) (c : Nat),
      cutSub3Go a (S.map BitVec.toNat) c = true →
      a < 6 + (c + countConst proj3 S) ∧
        ∀ w ∈ S, proj3 w = 0 ∨ proj3 w = BitVec.allOnes 8 ∨ proj3 w ∈ base3 ∨ ~~~(proj3 w) ∈ base3
  | [], c, h => by
    simp only [List.map_nil, cutSub3Go, decide_eq_true_eq, countConst] at h ⊢
    exact ⟨by omega, fun _ hm => nomatch hm⟩
  | w :: ws, c, h => by
    simp only [List.map_cons, cutSub3Go] at h
    rw [(proj3_toNat w).symm] at h
    by_cases hc0 : ((proj3 w).toNat == 0 || (proj3 w).toNat == 255) = true
    · simp only [hc0, ↓reduceIte] at h
      obtain ⟨hlt, hall⟩ := cutSub3Go_spec a ws (c + 1) h
      have hcw : proj3 w = 0 ∨ proj3 w = BitVec.allOnes 8 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hc0
        rcases hc0 with h0 | h255
        · left; exact BitVec.eq_of_toNat_eq h0
        · right; exact BitVec.eq_of_toNat_eq h255
      refine ⟨by simp only [countConst, hcw, ↓reduceIte]; omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hws
      · exact hcw.imp id .inl
      · exact hall u hws
    · have hc0f : ((proj3 w).toNat == 0 || (proj3 w).toNat == 255) = false := Bool.eq_false_iff.mpr hc0
      simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs : isSimp3 (proj3 w).toNat = true
      · simp only [hs, ↓reduceIte] at h
        obtain ⟨hlt, hall⟩ := cutSub3Go_spec a ws c h
        have hncw : ¬(proj3 w = 0 ∨ proj3 w = BitVec.allOnes 8) := by
          intro hbad; apply hc0
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hbad with e | e <;> simp [e]
        refine ⟨by simp only [countConst, hncw, ↓reduceIte]; omega, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hws
        · exact .inr (.inr (bv8_of_isSimp3 _ hs))
        · exact hall u hws
      · have hsf : isSimp3 (proj3 w).toNat = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h

theorem cutSub3_sound_B2 {a n : Nat} {S : List W} (hcut : cutSub3 (S.map BitVec.toNat) a = true) :
    ¬ ReachB2 T0 a n S := by
  intro hR
  have hT : proj3 T0 = BitVec.ofNat 8 150 := by decide
  have hTnc : proj3 T0 ≠ 0 ∧ proj3 T0 ≠ BitVec.allOnes 8 := by rw [hT]; decide
  obtain ⟨k, hkc, hcan⟩ := proj_reachB2 proj3 proj3_and proj3_or proj3_not hTnc hR
  obtain ⟨hlt, hall⟩ := cutSub3Go_spec a S 0 hcut
  have hk5 : k ≤ 5 := by omega
  have hcan5 : CanU2 base3 5 (proj3 T0) :=
    canU2_to_subbase (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hall w hw) (canU2_add_k hk5 hcan)
  rw [hT] at hcan5; exact xor3_not_canU2_96 hcan5

theorem cutSub3_sound_U2 {a : Nat} {S : List W} (hcut : cutSub3 (S.map BitVec.toNat) a = true) :
    ¬ ReachU2 TU2 a S := by
  intro hR
  have hT : proj3 TU2 = BitVec.ofNat 8 150 := by decide
  have hTnc : proj3 TU2 ≠ 0 ∧ proj3 TU2 ≠ BitVec.allOnes 8 := by rw [hT]; decide
  obtain ⟨k, hkc, hcan⟩ := proj_reachU2 proj3 proj3_and proj3_or proj3_not hTnc hR
  obtain ⟨hlt, hall⟩ := cutSub3Go_spec a S 0 hcut
  have hk5 : k ≤ 5 := by omega
  have hcan5 : CanU2 base3 5 (proj3 TU2) :=
    canU2_to_subbase (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hall w hw) (canU2_add_k hk5 hcan)
  rw [hT] at hcan5; exact xor3_not_canU2_96 hcan5

def cutSub2Idx (si : Nat) (S : List Nat) (a : Nat) : Bool := match si with
  | 0 => cutSub2One 0 1 2 3 S a
  | 1 => cutSub2One 4 5 6 7 S a
  | 2 => cutSub2One 8 9 10 11 S a
  | 3 => cutSub2One 0 1 4 5 S a
  | 4 => cutSub2One 2 3 6 7 S a
  | 5 => cutSub2One 8 9 14 15 S a
  | 6 => cutSub2One 0 1 8 9 S a
  | 7 => cutSub2One 2 3 10 11 S a
  | 8 => cutSub2One 4 5 14 15 S a
  | 9 => cutSub2One 2 3 14 15 S a
  | 10 => cutSub2One 4 5 10 11 S a
  | 11 => cutSub2One 6 7 8 9 S a
  | 12 => cutSub2One 0 2 4 6 S a
  | 13 => cutSub2One 1 3 5 7 S a
  | 14 => cutSub2One 8 10 13 15 S a
  | 15 => cutSub2One 0 2 8 10 S a
  | 16 => cutSub2One 1 3 9 11 S a
  | 17 => cutSub2One 4 6 13 15 S a
  | 18 => cutSub2One 1 3 13 15 S a
  | 19 => cutSub2One 4 6 9 11 S a
  | 20 => cutSub2One 5 7 8 10 S a
  | 21 => cutSub2One 0 4 8 12 S a
  | 22 => cutSub2One 3 7 8 12 S a
  | 23 => cutSub2One 3 4 11 12 S a
  | _ => false

theorem cutSub2Idx_sound_B2 {si a n : Nat} {S : List W}
    (hcut : cutSub2Idx si (S.map BitVec.toNat) a = true) : ¬ ReachB2 T0 a n S := by
  match si with
  | 0 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨2, by omega⟩) (p3 := ⟨3, by omega⟩) (by decide) hcut
  | 1 => exact cutSub2One_sound_B2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨6, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 2 => exact cutSub2One_sound_B2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 3 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨5, by omega⟩) (by decide) hcut
  | 4 => exact cutSub2One_sound_B2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨6, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 5 => exact cutSub2One_sound_B2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 6 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 7 => exact cutSub2One_sound_B2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 8 => exact cutSub2One_sound_B2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 9 => exact cutSub2One_sound_B2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 10 => exact cutSub2One_sound_B2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 11 => exact cutSub2One_sound_B2 (p0 := ⟨6, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 12 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨6, by omega⟩) (by decide) hcut
  | 13 => exact cutSub2One_sound_B2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨5, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 14 => exact cutSub2One_sound_B2 (p0 := ⟨8, by omega⟩) (p1 := ⟨10, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 15 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨10, by omega⟩) (by decide) hcut
  | 16 => exact cutSub2One_sound_B2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 17 => exact cutSub2One_sound_B2 (p0 := ⟨4, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 18 => exact cutSub2One_sound_B2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 19 => exact cutSub2One_sound_B2 (p0 := ⟨4, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 20 => exact cutSub2One_sound_B2 (p0 := ⟨5, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨10, by omega⟩) (by decide) hcut
  | 21 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | 22 => exact cutSub2One_sound_B2 (p0 := ⟨3, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | 23 => exact cutSub2One_sound_B2 (p0 := ⟨3, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨11, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | si + 24 => simp [cutSub2Idx] at hcut

theorem cutSub2Idx_sound_U2 {si a : Nat} {S : List W}
    (hcut : cutSub2Idx si (S.map BitVec.toNat) a = true) : ¬ ReachU2 TU2 a S := by
  match si with
  | 0 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨2, by omega⟩) (p3 := ⟨3, by omega⟩) (by decide) hcut
  | 1 => exact cutSub2One_sound_U2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨6, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 2 => exact cutSub2One_sound_U2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 3 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨5, by omega⟩) (by decide) hcut
  | 4 => exact cutSub2One_sound_U2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨6, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 5 => exact cutSub2One_sound_U2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 6 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 7 => exact cutSub2One_sound_U2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 8 => exact cutSub2One_sound_U2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 9 => exact cutSub2One_sound_U2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 10 => exact cutSub2One_sound_U2 (p0 := ⟨4, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 11 => exact cutSub2One_sound_U2 (p0 := ⟨6, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 12 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨6, by omega⟩) (by decide) hcut
  | 13 => exact cutSub2One_sound_U2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨5, by omega⟩) (p3 := ⟨7, by omega⟩) (by decide) hcut
  | 14 => exact cutSub2One_sound_U2 (p0 := ⟨8, by omega⟩) (p1 := ⟨10, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 15 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨10, by omega⟩) (by decide) hcut
  | 16 => exact cutSub2One_sound_U2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 17 => exact cutSub2One_sound_U2 (p0 := ⟨4, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 18 => exact cutSub2One_sound_U2 (p0 := ⟨1, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 19 => exact cutSub2One_sound_U2 (p0 := ⟨4, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 20 => exact cutSub2One_sound_U2 (p0 := ⟨5, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨10, by omega⟩) (by decide) hcut
  | 21 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | 22 => exact cutSub2One_sound_U2 (p0 := ⟨3, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | 23 => exact cutSub2One_sound_U2 (p0 := ⟨3, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨11, by omega⟩) (p3 := ⟨12, by omega⟩) (by decide) hcut
  | si + 24 => simp [cutSub2Idx] at hcut

def sym1 (w : Nat) : Nat :=
  ((w &&& 3840) >>> 4) ||| (w &&& 61455) ||| ((w &&& 240) <<< 4)

def sym2 (w : Nat) : Nat :=
  ((w &&& 17476) >>> 1) ||| (w &&& 39321) ||| ((w &&& 8738) <<< 1)

def sym3 (w : Nat) : Nat :=
  ((w &&& 16388) >>> 1) ||| ((w &&& 512) >>> 3) ||| ((w &&& 2304) >>> 4) |||
    ((w &&& 1024) >>> 5) ||| (w &&& 36873) ||| ((w &&& 8194) <<< 1) |||
    ((w &&& 64) <<< 3) ||| ((w &&& 144) <<< 4) ||| ((w &&& 32) <<< 5)

def applySym (s w : Nat) : Nat :=
  if s == 0 then w else if s == 1 then sym1 w else if s == 2 then sym2 w else sym3 w

def norm0N (w : Nat) : Nat := if w &&& 1 == 1 then w ^^^ 65535 else w
def applySymU2 (s w : Nat) : Nat := norm0N (applySym s w)

theorem shr_and_lt (w m k : Nat) (h : m >>> k < 2 ^ 16) : (w &&& m) >>> k < 2 ^ 16 := by
  have h1 : w &&& m ≤ m := Nat.and_le_right
  have h2 : (w &&& m) >>> k ≤ m >>> k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right h1
  exact lt_of_le_of_lt h2 h

theorem shl_and_lt (w m k : Nat) (h : m <<< k < 2 ^ 16) : (w &&& m) <<< k < 2 ^ 16 := by
  have h1 : w &&& m ≤ m := Nat.and_le_right
  have h2 : (w &&& m) <<< k ≤ m <<< k := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ h1
  exact lt_of_le_of_lt h2 h

theorem sym1_lt (w : Nat) : sym1 w < 65536 := by
  change sym1 w < 2 ^ 16
  unfold sym1
  repeat apply Nat.or_lt_two_pow
  all_goals first
    | exact shr_and_lt _ _ _ (by decide)
    | exact shl_and_lt _ _ _ (by decide)
    | exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem sym2_lt (w : Nat) : sym2 w < 65536 := by
  change sym2 w < 2 ^ 16
  unfold sym2
  repeat apply Nat.or_lt_two_pow
  all_goals first
    | exact shr_and_lt _ _ _ (by decide)
    | exact shl_and_lt _ _ _ (by decide)
    | exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem sym3_lt (w : Nat) : sym3 w < 65536 := by
  change sym3 w < 2 ^ 16
  unfold sym3
  repeat apply Nat.or_lt_two_pow
  all_goals first
    | exact shr_and_lt _ _ _ (by decide)
    | exact shl_and_lt _ _ _ (by decide)
    | exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem applySym_lt (s : Nat) (w : W) : applySym s w.toNat < 65536 := by
  unfold applySym
  split
  · exact w.isLt
  · split
    · exact sym1_lt _
    · split
      · exact sym2_lt _
      · exact sym3_lt _

def p1 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 8 | 5 => 9 | 6 => 10 | 7 => 11
  | 8 => 4 | 9 => 5 | 10 => 6 | 11 => 7 | 12 => 12 | 13 => 13 | 14 => 14 | _ => 15

def p2 : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7
  | 8 => 8 | 9 => 10 | 10 => 9 | 11 => 11 | 12 => 12 | 13 => 14 | 14 => 13 | _ => 15

def p3 : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 8 | 5 => 10 | 6 => 9 | 7 => 11
  | 8 => 4 | 9 => 6 | 10 => 5 | 11 => 7 | 12 => 12 | 13 => 14 | 14 => 13 | _ => 15

theorem sym1_testBit (w : W) (i : Fin 16) : (sym1 w.toNat).testBit i.val = w.getLsbD (p1 i.val) := by
  fin_cases i <;>
    simp +ground only [sym1, p1, BitVec.getLsbD, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.or_false, Bool.false_or]

theorem sym2_testBit (w : W) (i : Fin 16) : (sym2 w.toNat).testBit i.val = w.getLsbD (p2 i.val) := by
  fin_cases i <;>
    simp +ground only [sym2, p2, BitVec.getLsbD, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.or_false, Bool.false_or]

theorem sym3_testBit (w : W) (i : Fin 16) : (sym3 w.toNat).testBit i.val = w.getLsbD (p3 i.val) := by
  fin_cases i <;>
    simp +ground only [sym3, p3, BitVec.getLsbD, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.or_false, Bool.false_or]

def symW (s : Nat) (w : W) : W := BitVec.ofNat 16 (applySym s w.toNat)

theorem symW_toNat (s : Nat) (w : W) : (symW s w).toNat = applySym s w.toNat := by
  unfold symW; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (applySym_lt s w)

theorem norm0_toNat (w : W) : (norm0 w).toNat = norm0N w.toNat := by
  unfold norm0 norm0N
  have h0 : (w.toNat &&& 1 == 1) = w.getLsbD 0 := by
    have h1 := bget_eq w ⟨0, by omega⟩
    unfold bget at h1
    simp only [Nat.shiftRight_zero] at h1
    cases h : w.getLsbD 0
    · rw [h] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; rw [h1]; rfl
    · rw [h] at h1; simp only [↓reduceIte] at h1; rw [h1]; rfl
  rw [h0]
  cases w.getLsbD 0
  · simp
  · simp only [↓reduceIte]; exact toNat_not16 w

theorem symW_getLsbD (s : Nat) (w : W) (i : Fin 16) :
    (symW s w).getLsbD i.val =
      if s = 0 then w.getLsbD i.val
      else if s = 1 then w.getLsbD (p1 i.val)
      else if s = 2 then w.getLsbD (p2 i.val)
      else w.getLsbD (p3 i.val) := by
  have h1 : (symW s w).getLsbD i.val = (applySym s w.toNat).testBit i.val := by
    change (symW s w).toNat.testBit i.val = _; rw [symW_toNat]
  rw [h1]; unfold applySym
  match s with
  | 0 => rfl
  | 1 => exact sym1_testBit w i
  | 2 => exact sym2_testBit w i
  | s + 3 => exact sym3_testBit w i

theorem p1_inv (i : Fin 16) : p1 (p1 i.val) = i.val := by revert i; decide
theorem p2_inv (i : Fin 16) : p2 (p2 i.val) = i.val := by revert i; decide
theorem p3_inv (i : Fin 16) : p3 (p3 i.val) = i.val := by revert i; decide
theorem p1_lt (i : Fin 16) : p1 i.val < 16 := by revert i; decide
theorem p2_lt (i : Fin 16) : p2 i.val < 16 := by revert i; decide
theorem p3_lt (i : Fin 16) : p3 i.val < 16 := by revert i; decide

theorem symW_zero (w : W) : symW 0 w = w := BitVec.eq_of_toNat_eq (symW_toNat 0 w)

theorem symW_inv (s : Nat) (w : W) : symW s (symW s w) = w := by
  match s with
  | 0 => rw [symW_zero, symW_zero]
  | 1 =>
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    let i : Fin 16 := ⟨j, hj⟩
    change (symW 1 (symW 1 w)).getLsbD i.val = w.getLsbD i.val
    rw [symW_getLsbD 1 (symW 1 w) i]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h2 := symW_getLsbD 1 w ⟨p1 i.val, p1_lt i⟩
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h2
    rw [h2, p1_inv i]
  | 2 =>
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    let i : Fin 16 := ⟨j, hj⟩
    change (symW 2 (symW 2 w)).getLsbD i.val = w.getLsbD i.val
    rw [symW_getLsbD 2 (symW 2 w) i]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h2 := symW_getLsbD 2 w ⟨p2 i.val, p2_lt i⟩
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h2
    rw [h2, p2_inv i]
  | s + 3 =>
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    let i : Fin 16 := ⟨j, hj⟩
    change (symW (s + 3) (symW (s + 3) w)).getLsbD i.val = w.getLsbD i.val
    rw [symW_getLsbD (s + 3) (symW (s + 3) w) i]
    simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte]
    have h2 := symW_getLsbD (s + 3) w ⟨p3 i.val, p3_lt i⟩
    simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte] at h2
    rw [h2, p3_inv i]

theorem symW_inj (s : Nat) {a b : W} (h : symW s a = symW s b) : a = b := by
  have := congrArg (symW s) h
  rwa [symW_inv, symW_inv] at this

theorem symW_not (s : Nat) (w : W) : symW s (~~~w) = ~~~(symW s w) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  let i : Fin 16 := ⟨j, hj⟩
  change (symW s (~~~w)).getLsbD i.val = (~~~(symW s w)).getLsbD i.val
  rw [BitVec.getLsbD_not, decide_eq_true i.isLt, Bool.true_and, symW_getLsbD s (~~~w) i, symW_getLsbD s w i]
  match s with
  | 0 => simp [i.isLt]
  | 1 => simp [p1_lt i]
  | 2 => simp [p2_lt i]
  | s + 3 => simp [show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, p3_lt i]

theorem symW_bin (s : Nat) (isOr : Bool) (a b : W) :
    symW s (if isOr then a ||| b else a &&& b) =
      if isOr then symW s a ||| symW s b else symW s a &&& symW s b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  let i : Fin 16 := ⟨j, hj⟩
  match s with
  | 0 =>
    cases isOr
    · change (symW 0 (a &&& b)).getLsbD i.val = (symW 0 a &&& symW 0 b).getLsbD i.val
      rw [symW_zero, symW_zero, symW_zero]
    · change (symW 0 (a ||| b)).getLsbD i.val = (symW 0 a ||| symW 0 b).getLsbD i.val
      rw [symW_zero, symW_zero, symW_zero]
  | 1 =>
    cases isOr
    · change (symW 1 (a &&& b)).getLsbD i.val = (symW 1 a &&& symW 1 b).getLsbD i.val
      rw [BitVec.getLsbD_and, symW_getLsbD 1 _ i, symW_getLsbD 1 a i, symW_getLsbD 1 b i]
      simp [BitVec.getLsbD_and]
    · change (symW 1 (a ||| b)).getLsbD i.val = (symW 1 a ||| symW 1 b).getLsbD i.val
      rw [BitVec.getLsbD_or, symW_getLsbD 1 _ i, symW_getLsbD 1 a i, symW_getLsbD 1 b i]
      simp [BitVec.getLsbD_or]
  | 2 =>
    cases isOr
    · change (symW 2 (a &&& b)).getLsbD i.val = (symW 2 a &&& symW 2 b).getLsbD i.val
      rw [BitVec.getLsbD_and, symW_getLsbD 2 _ i, symW_getLsbD 2 a i, symW_getLsbD 2 b i]
      simp [BitVec.getLsbD_and]
    · change (symW 2 (a ||| b)).getLsbD i.val = (symW 2 a ||| symW 2 b).getLsbD i.val
      rw [BitVec.getLsbD_or, symW_getLsbD 2 _ i, symW_getLsbD 2 a i, symW_getLsbD 2 b i]
      simp [BitVec.getLsbD_or]
  | s + 3 =>
    have hne1 : s + 3 ≠ 1 := by omega
    have hne2 : s + 3 ≠ 2 := by omega
    cases isOr
    · change (symW (s + 3) (a &&& b)).getLsbD i.val = (symW (s + 3) a &&& symW (s + 3) b).getLsbD i.val
      rw [BitVec.getLsbD_and, symW_getLsbD (s + 3) _ i, symW_getLsbD (s + 3) a i, symW_getLsbD (s + 3) b i]
      simp [hne1, hne2, BitVec.getLsbD_and]
    · change (symW (s + 3) (a ||| b)).getLsbD i.val = (symW (s + 3) a ||| symW (s + 3) b).getLsbD i.val
      rw [BitVec.getLsbD_or, symW_getLsbD (s + 3) _ i, symW_getLsbD (s + 3) a i, symW_getLsbD (s + 3) b i]
      simp [hne1, hne2, BitVec.getLsbD_or]

theorem symW_nonConst (s : Nat) {w : W} (h : nonConst w) : nonConst (symW s w) := by
  have h01 : symW s 0 = 0 ∧ symW s (BitVec.allOnes 16) = BitVec.allOnes 16 := by
    match s with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | s + 3 =>
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h1 := symW_getLsbD (s + 3) 0 ⟨j, hj⟩
        simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte, bv_zero_lsb] at h1
        rw [bv_zero_lsb]; exact h1
      · apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h1 := symW_getLsbD (s + 3) (BitVec.allOnes 16) ⟨j, hj⟩
        simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte, BitVec.getLsbD_allOnes, p3_lt ⟨j, hj⟩, decide_true] at h1
        rw [BitVec.getLsbD_allOnes, decide_eq_true hj]; exact h1
  obtain ⟨h0, h1⟩ := h01
  exact ⟨fun e => h.1 (symW_inj s (e.trans h0.symm)), fun e => h.2 (symW_inj s (e.trans h1.symm))⟩

theorem symW_T0 (s : Nat) (hs : s < 4) : symW s T0 = T0 := by
  have hc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem norm0_symW_TU2 (s : Nat) (hs : s < 4) : norm0 (symW s TU2) = TU2 := by
  have hc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem keep_map {α β : Type} (f : α → β) (b : Bool) (x : α) (xs : List α) :
    (keep b x xs).map f = keep b (f x) (xs.map f) := by
  cases b <;> rfl

theorem reachB2_sym {s a n : Nat} {S : List W} (hs : s < 4) (h : ReachB2 T0 a n S) :
    ReachB2 T0 a n (S.map (symW s)) := by
  induction h with
  | base hp =>
    have hp' := hp.map (symW s)
    simp only [List.map_cons, List.map_nil, symW_T0 s hs] at hp'
    exact .base hp'
  | @notStep a0 n0 S0 r0 x kx hp hx hzm hxr hnd _ ih =>
    have hp' := hp.map (symW s)
    simp only [List.map_cons] at hp'
    refine .notStep (kx := kx) hp' (symW_nonConst s hx)
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; rw [← symW_not] at he; exact hzm (symW_inj s he ▸ hu))
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; exact hxr (symW_inj s he ▸ hu))
      (hnd.map (fun _ _ e => symW_inj s e)) ?_
    simp only [List.map_cons, keep_map, symW_not] at ih
    exact ih
  | @binStep a0 n0 S0 r0 x y isOr kx ky hp hx hy hne hz hzm hxr hyr hnd _ ih =>
    have hp' := hp.map (symW s)
    simp only [List.map_cons] at hp'
    let isOr' := isOr
    have hbin := symW_bin s isOr x y
    change symW s (if isOr then x ||| y else x &&& y) = if isOr' then symW s x ||| symW s y else symW s x &&& symW s y at hbin
    refine .binStep (isOr := isOr') (kx := kx) (ky := ky) hp'
      (symW_nonConst s hx) (symW_nonConst s hy) (fun e => hne (symW_inj s e))
      (hbin ▸ symW_nonConst s hz)
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; rw [← hbin] at he; exact hzm (symW_inj s he ▸ hu))
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; exact hxr (symW_inj s he ▸ hu))
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; exact hyr (symW_inj s he ▸ hu))
      (hnd.map (fun _ _ e => symW_inj s e)) ?_
    simp only [List.map_cons, keep_map, hbin] at ih
    exact ih

def allNorm0 (S : List W) : Prop := ∀ w ∈ S, w.getLsbD 0 = false

def symU2 (s : Nat) (w : W) : W := norm0 (symW s w)

theorem symU2_toNat (s : Nat) (w : W) : (symU2 s w).toNat = applySymU2 s w.toNat := by
  unfold symU2 applySymU2; rw [norm0_toNat, symW_toNat]

theorem symU2_inj_on_norm0 (s : Nat) {a b : W} (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false)
    (h : symU2 s a = symU2 s b) : a = b := by
  rcases eq_or_not_of_norm0_eq h with e | e
  · exact symW_inj s e
  · rw [← symW_not] at e
    have hab : a = ~~~b := symW_inj s e
    have h0 : a.getLsbD 0 = (~~~b).getLsbD 0 := congrArg (fun v => v.getLsbD 0) hab
    simp only [ha, BitVec.getLsbD_not, show (0 : Nat) < 16 by decide, decide_true, Bool.true_and, hb, Bool.not_false] at h0
    cases h0

theorem symU2_u2op (s : Nat) (d : Nat) (hd : d < 4) (x y : W) :
    ∃ d', d' < 4 ∧ symU2 s (norm0 (u2op d x y)) = norm0 (u2op d' (symU2 s x) (symU2 s y)) := by
  have hnorm_sym : ∀ u : W, symU2 s (norm0 u) = symU2 s u := fun u => by
    unfold symU2
    cases h : u.getLsbD 0
    · rw [norm0_of_zero_false h]
    · have : norm0 u = ~~~u := by unfold norm0; simp [h]
      rw [this, symW_not, norm0_not]
  rw [hnorm_sym]
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have h1 := symW_bin s false x y
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op false (symW s x) (symW s y)
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s false x (~~~y)
    simp only [Bool.false_eq_true, ↓reduceIte, symW_not] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op false (symW s x) (~~~(symW s y))
    rw [norm0_not] at heq
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [Nat.reduceEqDiff, ↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s false (~~~x) y
    simp only [Bool.false_eq_true, ↓reduceIte, symW_not] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op false (~~~(symW s x)) (symW s y)
    rw [norm0_not] at heq
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [Nat.reduceEqDiff, ↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s true x y
    simp only [↓reduceIte] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op true (symW s x) (symW s y)
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [Nat.reduceEqDiff, ↓reduceIte, h1]; exact heq

theorem nodup_map_inj_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => .nil
  | u :: us, hnd, hinj => by
    obtain ⟨hu, hus⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun m => ?_, nodup_map_inj_on hus (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp m
    exact hu (hinj v (.tail _ hv) u (.head _) he ▸ hv)

theorem reachU2_sym {s k : Nat} {S : List W} (hs : s < 4) (hn0 : allNorm0 S) (h : ReachU2 TU2 k S) :
    ReachU2 TU2 k (S.map (symU2 s)) := by
  induction h with
  | base hp ht =>
    have hp' := hp.map (symU2 s)
    simp only [List.map_cons, List.map_nil, symU2, norm0_symW_TU2 s hs] at hp'
    exact .base hp' ht
  | @step k0 S0 r0 x y d kx ky hd hp hx hy hne hz hzm hxr hyr hnd _ ih =>
    have hx0 : x.getLsbD 0 = false := hn0 x (hp.mem_iff.mp (.head _))
    have hy0 : y.getLsbD 0 = false := hn0 y (hp.mem_iff.mp (.tail _ (.head _)))
    have hr0 : ∀ w ∈ r0, w.getLsbD 0 = false := fun w hw => hn0 w (hp.mem_iff.mp (.tail _ (.tail _ hw)))
    have hchild0 : allNorm0 (norm0 (u2op d x y) :: keep kx x (keep ky y r0)) := fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact norm0_getLsbD_zero _
      · rcases keep_mem hrest with rfl | h1
        · exact hx0
        · rcases keep_mem h1 with rfl | h2
          · exact hy0
          · exact hr0 w h2
    have ih' := ih hchild0
    obtain ⟨d', hd', hzd'⟩ := symU2_u2op s d hd x y
    have hp' := hp.map (symU2 s)
    simp only [List.map_cons] at hp'
    have hnd' : (r0.map (symU2 s)).Nodup :=
      nodup_map_inj_on hnd (fun a ha b hb e => symU2_inj_on_norm0 s (hr0 a ha) (hr0 b hb) e)
    refine .step (ka := kx) (kb := ky) hd' hp' (norm0_nonConst (symW_nonConst s hx)) (norm0_nonConst (symW_nonConst s hy))
      (fun e => hne (symU2_inj_on_norm0 s hx0 hy0 e))
      (hzd' ▸ norm0_nonConst (symW_nonConst s hz))
      (fun m => by
        obtain ⟨u, hu, he⟩ := List.mem_map.mp m
        rw [← hzd'] at he
        exact hzm (symU2_inj_on_norm0 s (hn0 u hu) (norm0_getLsbD_zero _) he ▸ hu))
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; exact hxr (symU2_inj_on_norm0 s (hr0 u hu) hx0 he ▸ hu))
      (fun m => by obtain ⟨u, hu, he⟩ := List.mem_map.mp m; exact hyr (symU2_inj_on_norm0 s (hr0 u hu) hy0 he ▸ hu))
      hnd' ?_
    simp only [List.map_cons, keep_map, hzd'] at ih'
    exact ih'

def z8 (w : Nat) : Nat :=
  bget w 0 ||| (bget w 3 <<< 1) ||| (bget w 5 <<< 2) ||| (bget w 6 <<< 3) |||
  (bget w 9 <<< 4) ||| (bget w 10 <<< 5) ||| (bget w 12 <<< 6) ||| (bget w 13 <<< 7)

def wireKM (w : Nat) : Nat :=
  let z := z8 w
  let nz := z ^^^ 255
  (if bget w 1 == 1 then nz else z) |||
  ((if bget w 2 == 1 then nz else z) <<< 8) |||
  ((if bget w 4 == 1 then nz else z) <<< 16) |||
  ((if bget w 7 == 1 then nz else z) <<< 24) |||
  ((if bget w 8 == 1 then nz else z) <<< 32) |||
  ((if bget w 11 == 1 then nz else z) <<< 40) |||
  ((if bget w 15 == 1 then nz else z) <<< 48) |||
  ((if bget w 1 == 1 then nz else z) <<< 56)

def ALL64 : Nat := 18446744073709551615

def oneIdx : Fin 8 → Fin 16
  | ⟨0, _⟩ => ⟨1, by omega⟩ | ⟨1, _⟩ => ⟨2, by omega⟩ | ⟨2, _⟩ => ⟨4, by omega⟩ | ⟨3, _⟩ => ⟨7, by omega⟩
  | ⟨4, _⟩ => ⟨8, by omega⟩ | ⟨5, _⟩ => ⟨11, by omega⟩ | ⟨6, _⟩ => ⟨15, by omega⟩ | ⟨7, _⟩ => ⟨1, by omega⟩

def zeroIdx : Fin 8 → Fin 16
  | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨3, by omega⟩ | ⟨2, _⟩ => ⟨5, by omega⟩ | ⟨3, _⟩ => ⟨6, by omega⟩
  | ⟨4, _⟩ => ⟨9, by omega⟩ | ⟨5, _⟩ => ⟨10, by omega⟩ | ⟨6, _⟩ => ⟨12, by omega⟩ | ⟨7, _⟩ => ⟨13, by omega⟩

theorem z8_lt (w : Nat) : z8 w < 256 := by
  change z8 w < 2 ^ 8
  unfold z8 bget
  have hb : ∀ k, ((w >>> k) &&& 1) ≤ 1 := fun _ => Nat.and_le_right
  repeat apply Nat.or_lt_two_pow
  · exact lt_of_le_of_lt (hb 0) (by decide)
  all_goals (rw [Nat.shiftLeft_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hb _)) (by decide))

theorem z8_testBit (w : W) (j : Fin 8) : (z8 w.toNat).testBit j.val = w.getLsbD (zeroIdx j).val := by
  have hb : ∀ p : Fin 16, (bget w.toNat p.val).testBit 0 = w.getLsbD p.val := fun p => by
    rw [bget_eq w p]; cases w.getLsbD p.val <;> rfl
  have hbgt : ∀ (p k : Nat), 0 < k → (bget w.toNat p).testBit k = false := fun p k hk => by
    have h1 : bget w.toNat p ≤ 1 := Nat.and_le_right
    have h2 : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (show 0 < 2 by decide) hk)
    exact Nat.testBit_lt_two_pow (by omega)
  fin_cases j <;>
    simp only [z8, zeroIdx, Nat.testBit_or, Nat.testBit_shiftLeft] <;>
    simp +ground only [hb ⟨0, by omega⟩, hb ⟨3, by omega⟩, hb ⟨5, by omega⟩, hb ⟨6, by omega⟩, hb ⟨9, by omega⟩, hb ⟨10, by omega⟩, hb ⟨12, by omega⟩, hb ⟨13, by omega⟩,
      hbgt _ _ (by decide : 0 < 1), hbgt _ _ (by decide : 0 < 2), hbgt _ _ (by decide : 0 < 3),
      hbgt _ _ (by decide : 0 < 4), hbgt _ _ (by decide : 0 < 5), hbgt _ _ (by decide : 0 < 6),
      hbgt _ _ (by decide : 0 < 7), Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or]

theorem wireKM_lt (w : Nat) : wireKM w < 2 ^ 64 := by
  unfold wireKM
  have h1 : z8 w < 2 ^ 8 := z8_lt w
  have h2 : (z8 w ^^^ 255) < 2 ^ 8 := Nat.xor_lt_two_pow h1 (by decide)
  have hbyte : ∀ c : Bool, (if c then z8 w ^^^ 255 else z8 w) < 2 ^ 8 := fun c => by cases c <;> assumption
  have hsh : ∀ (c : Bool) (k : Nat), k ≤ 56 → ((if c then z8 w ^^^ 255 else z8 w) <<< k) < 2 ^ 64 := fun c k hk => by
    rw [Nat.shiftLeft_eq]
    calc (if c then z8 w ^^^ 255 else z8 w) * 2 ^ k
        < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right (hbyte c) (Nat.pow_pos (show 0 < 2 by decide))
      _ = 2 ^ (8 + k) := (Nat.pow_add 2 8 k).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  repeat apply Nat.or_lt_two_pow
  · exact lt_trans (hbyte _) (by decide)
  all_goals exact hsh _ _ (by decide)

theorem wireKM_testBit (w : W) (i j : Fin 8) :
    (wireKM w.toNat).testBit (i.val * 8 + j.val) = (w.getLsbD (oneIdx i).val != w.getLsbD (zeroIdx j).val) := by
  have hbyte : ∀ (p : Fin 16),
      (if bget w.toNat p.val == 1 then z8 w.toNat ^^^ 255 else z8 w.toNat).testBit j.val =
        (w.getLsbD p.val != w.getLsbD (zeroIdx j).val) := fun p => by
    rw [bget_eq w p]
    cases hp : w.getLsbD p.val
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 == 1) = false by decide,
        z8_testBit w j, Bool.false_bne]
    · simp only [↓reduceIte, beq_self_eq_true, Nat.testBit_xor, z8_testBit w j, Bool.true_bne]
      have h255 : (255 : Nat).testBit j.val = true := by
        have : ∀ k : Fin 8, (255 : Nat).testBit k.val = true := by decide
        exact this j
      rw [h255, Bool.xor_true]
  have hbyte_ge : ∀ (p : Fin 16) (k : Nat), 8 ≤ k →
      (if bget w.toNat p.val == 1 then z8 w.toNat ^^^ 255 else z8 w.toNat).testBit k = false := fun p k hk => by
    have hlt1 : z8 w.toNat < 2 ^ k := lt_of_lt_of_le (z8_lt _) (Nat.pow_le_pow_right (show 0 < 2 by decide) hk)
    have hlt2 : (z8 w.toNat ^^^ 255) < 2 ^ k :=
      lt_of_lt_of_le (Nat.xor_lt_two_pow (z8_lt _) (by decide)) (Nat.pow_le_pow_right (show 0 < 2 by decide) hk)
    split
    · exact Nat.testBit_lt_two_pow hlt2
    · exact Nat.testBit_lt_two_pow hlt1
  have hsh_other : ∀ (p : Fin 16) (sh b : Nat), (b < sh ∨ sh + 8 ≤ b) →
      ((if bget w.toNat p.val == 1 then z8 w.toNat ^^^ 255 else z8 w.toNat) <<< sh).testBit b = false := fun p sh b h => by
    rw [Nat.testBit_shiftLeft]
    rcases h with hlt | hge
    · simp only [show ¬(sh ≤ b) by omega, decide_false, Bool.false_and]
    · simp only [show sh ≤ b by omega, decide_true, Bool.true_and]
      exact hbyte_ge p (b - sh) (by omega)
  have hsh_eq : ∀ (p : Fin 16) (sh : Nat),
      ((if bget w.toNat p.val == 1 then z8 w.toNat ^^^ 255 else z8 w.toNat) <<< sh).testBit (sh + j.val) =
        (w.getLsbD p.val != w.getLsbD (zeroIdx j).val) := fun p sh => by
    rw [Nat.testBit_shiftLeft]
    simp only [show sh ≤ sh + j.val by omega, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    exact hbyte p
  unfold wireKM
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have hj := j.isLt
  fin_cases i
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [Nat.zero_mul,
      Nat.zero_add,
      hbyte ⟨1, by omega⟩,
      hsh_other ⟨2, by omega⟩ 8 j.val (Or.inl (by omega)),
      hsh_other ⟨4, by omega⟩ 16 j.val (Or.inl (by omega)),
      hsh_other ⟨7, by omega⟩ 24 j.val (Or.inl (by omega)),
      hsh_other ⟨8, by omega⟩ 32 j.val (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 j.val (Or.inl (by omega)),
      hsh_other ⟨15, by omega⟩ 48 j.val (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 j.val (Or.inl (by omega)),
      Bool.or_false]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 1 * 8 + j.val = 8 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (8 + j.val) (by omega),
      hsh_eq ⟨2, by omega⟩ 8,
      hsh_other ⟨4, by omega⟩ 16 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨8, by omega⟩ 32 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨15, by omega⟩ 48 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 (8 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 2 * 8 + j.val = 16 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (16 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (16 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨4, by omega⟩ 16,
      hsh_other ⟨7, by omega⟩ 24 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨8, by omega⟩ 32 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨15, by omega⟩ 48 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 (16 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 3 * 8 + j.val = 24 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (24 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (24 + j.val) (Or.inr (by omega)),
      hsh_other ⟨4, by omega⟩ 16 (24 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨7, by omega⟩ 24,
      hsh_other ⟨8, by omega⟩ 32 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨15, by omega⟩ 48 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 (24 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 4 * 8 + j.val = 32 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (32 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (32 + j.val) (Or.inr (by omega)),
      hsh_other ⟨4, by omega⟩ 16 (32 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (32 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨8, by omega⟩ 32,
      hsh_other ⟨11, by omega⟩ 40 (32 + j.val) (Or.inl (by omega)),
      hsh_other ⟨15, by omega⟩ 48 (32 + j.val) (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 (32 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 5 * 8 + j.val = 40 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (40 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨4, by omega⟩ 16 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨8, by omega⟩ 32 (40 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨11, by omega⟩ 40,
      hsh_other ⟨15, by omega⟩ 48 (40 + j.val) (Or.inl (by omega)),
      hsh_other ⟨1, by omega⟩ 56 (40 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 6 * 8 + j.val = 48 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (48 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨4, by omega⟩ 16 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨8, by omega⟩ 32 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (48 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨15, by omega⟩ 48,
      hsh_other ⟨1, by omega⟩ 56 (48 + j.val) (Or.inl (by omega)),
      Bool.or_false,
      Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 7 * 8 + j.val = 56 + j.val by omega,
      hbyte_ge ⟨1, by omega⟩ (56 + j.val) (by omega),
      hsh_other ⟨2, by omega⟩ 8 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨4, by omega⟩ 16 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨8, by omega⟩ 32 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨15, by omega⟩ 48 (56 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨1, by omega⟩ 56,
      Bool.or_false,
      Bool.false_or]

theorem foldl_or_wireKM_lt (S : List W) (acc : Nat) (hacc : acc < 2 ^ 64) :
    S.foldl (fun a w => a ||| wireKM w.toNat) acc < 2 ^ 64 := by
  induction S generalizing acc with
  | nil => exact hacc
  | cons w ws ih => exact ih _ (Nat.or_lt_two_pow hacc (wireKM_lt w.toNat))

theorem foldl_or_wireKM_testBit (S : List W) (acc : Nat) (b : Nat) :
    (S.foldl (fun a w => a ||| wireKM w.toNat) acc).testBit b = false →
    acc.testBit b = false ∧ ∀ w ∈ S, (wireKM w.toNat).testBit b = false := by
  induction S generalizing acc with
  | nil => intro h; exact ⟨h, fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    intro h
    obtain ⟨h1, hws⟩ := ih _ h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
    refine ⟨h1.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hm
    · exact h1.2
    · exact hws u hm

theorem exists_false_bit_of_ne_ALL64 {x : Nat} (hlt : x < 2 ^ 64) (hne : x ≠ ALL64) :
    ∃ b < 64, x.testBit b = false := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 64
  · have h1 : x.testBit b = true := Bool.eq_true_of_not_eq_false (hall b hb)
    have h2 : ALL64.testBit b = true := by
      have : ∀ k : Fin 64, ALL64.testBit k.val = true := by decide
      exact this ⟨b, hb⟩
    rw [h1, h2]
  · have hge : 64 ≤ b := by omega
    have hlt1 : x < 2 ^ b := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge)
    have hlt2 : ALL64 < 2 ^ b := lt_of_lt_of_le (by decide : ALL64 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem T0_oneIdx (i : Fin 8) : T0.getLsbD (oneIdx i).val = true := by revert i; decide
theorem T0_zeroIdx (j : Fin 8) : T0.getLsbD (zeroIdx j).val = false := by revert j; decide
theorem TU2_oneIdx (i : Fin 8) : TU2.getLsbD (oneIdx i).val = true := by revert i; decide
theorem TU2_zeroIdx (j : Fin 8) : TU2.getLsbD (zeroIdx j).val = false := by revert j; decide

theorem wireKM_sound_B2 {a n : Nat} {S : List W}
    (hne : S.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ≠ ALL64) : ¬ ReachB2 T0 a n S := by
  intro hR
  obtain ⟨b, hb, hbf⟩ := exists_false_bit_of_ne_ALL64 (foldl_or_wireKM_lt S 0 (by decide)) hne
  have hall := (foldl_or_wireKM_testBit S 0 b hbf).2
  let i : Fin 8 := ⟨b / 8, by omega⟩
  let j : Fin 8 := ⟨b % 8, by omega⟩
  have hbij : i.val * 8 + j.val = b := by dsimp [i, j]; omega
  have hdpq : T0.getLsbD (oneIdx i).val ≠ T0.getLsbD (zeroIdx j).val := by
    rw [T0_oneIdx i, T0_zeroIdx j]; decide
  obtain ⟨w, hw, hne_w⟩ := reachB2_distinguish hR hdpq
  have hkm := hall w hw
  rw [← hbij, wireKM_testBit w i j, bne_eq_false_iff_eq] at hkm
  exact hne_w hkm

theorem wireKM_sound_U2 {a : Nat} {S : List W}
    (hne : S.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ≠ ALL64) : ¬ ReachU2 TU2 a S := by
  intro hR
  obtain ⟨b, hb, hbf⟩ := exists_false_bit_of_ne_ALL64 (foldl_or_wireKM_lt S 0 (by decide)) hne
  have hall := (foldl_or_wireKM_testBit S 0 b hbf).2
  let i : Fin 8 := ⟨b / 8, by omega⟩
  let j : Fin 8 := ⟨b % 8, by omega⟩
  have hbij : i.val * 8 + j.val = b := by dsimp [i, j]; omega
  have hdpq : TU2.getLsbD (oneIdx i).val ≠ TU2.getLsbD (zeroIdx j).val := by
    rw [TU2_oneIdx i, TU2_zeroIdx j]; decide
  obtain ⟨w, hw, hne_w⟩ := reachU2_distinguish hR hdpq
  have hkm := hall w hw
  rw [← hbij, wireKM_testBit w i j, bne_eq_false_iff_eq] at hkm
  exact hne_w hkm

def geOf (S : List Nat) (x : Nat) : Nat :=
  S.foldl (fun g w => if bget w x == 1 then g &&& w else g) 65535

def markov0 (S : List Nat) : Bool :=
  (geOf S 1 &&& 30313 != 0) || (geOf S 2 &&& 30313 != 0) ||
  (geOf S 4 &&& 30313 != 0) || (geOf S 7 &&& 30313 != 0) ||
  (geOf S 8 &&& 30313 != 0) || (geOf S 11 &&& 30313 != 0) ||
  (geOf S 15 &&& 30313 != 0) || (geOf S 1 &&& 30313 != 0)

def markov1 (S : List Nat) : Bool :=
  let g1 := geOf S 1; let g2 := geOf S 2; let g4 := geOf S 4; let g7 := geOf S 7; let g8 := geOf S 8; let g11 := geOf S 11; let g15 := geOf S 15
  let c10 := (if g1 &&& 30313 != 0 then 2 else 0) ||| (if g2 &&& 30313 != 0 then 4 else 0) |||
    (if g4 &&& 30313 != 0 then 16 else 0) ||| (if g7 &&& 30313 != 0 then 128 else 0) |||
    (if g8 &&& 30313 != 0 then 256 else 0) ||| (if g11 &&& 30313 != 0 then 2048 else 0) |||
    (if g15 &&& 30313 != 0 then 32768 else 0) ||| (if g1 &&& 30313 != 0 then 2 else 0)
  if c10 == 0 then false else
  let g0 := geOf S 0; let g3 := geOf S 3; let g5 := geOf S 5; let g6 := geOf S 6; let g9 := geOf S 9; let g10 := geOf S 10; let g12 := geOf S 12; let g13 := geOf S 13
  let c010 := (if g0 &&& c10 != 0 then 1 else 0) ||| (if g3 &&& c10 != 0 then 8 else 0) |||
    (if g5 &&& c10 != 0 then 32 else 0) ||| (if g6 &&& c10 != 0 then 64 else 0) |||
    (if g9 &&& c10 != 0 then 512 else 0) ||| (if g10 &&& c10 != 0 then 1024 else 0) |||
    (if g12 &&& c10 != 0 then 4096 else 0) ||| (if g13 &&& c10 != 0 then 8192 else 0)
  if c010 == 0 then false else
  (g1 &&& c010 != 0) || (g2 &&& c010 != 0) || (g4 &&& c010 != 0) || (g7 &&& c010 != 0) ||
  (g8 &&& c010 != 0) || (g11 &&& c010 != 0) || (g15 &&& c010 != 0) || (g1 &&& c010 != 0)

theorem geOf_foldl_testBit (S : List W) (x y : Fin 16) (acc : Nat) :
    ((S.map BitVec.toNat).foldl (fun g w => if bget w x.val == 1 then g &&& w else g) acc).testBit y.val = true →
    acc.testBit y.val = true ∧ leS S x y := by
  induction S generalizing acc with
  | nil => intro h; exact ⟨h, fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    intro h
    simp only [List.map_cons, List.foldl_cons] at h
    obtain ⟨h1, hws⟩ := ih _ h
    by_cases hwx : w.getLsbD x.val = true
    · have hbg : (bget w.toNat x.val == 1) = true := by rw [bget_eq w x, hwx]; rfl
      simp only [hbg, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at h1
      refine ⟨h1.1, fun u hu hux => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hm
      · exact h1.2
      · exact hws u hm hux
    · have hbg : (bget w.toNat x.val == 1) = false := by
        rw [bget_eq w x, Bool.eq_false_iff.mpr hwx]; rfl
      simp only [hbg, Bool.false_eq_true, ↓reduceIte] at h1
      refine ⟨h1, fun u hu hux => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hm
      · exact False.elim (hwx hux)
      · exact hws u hm hux

theorem geOf_lt (S : List Nat) (x : Nat) : geOf S x < 65536 := by
  unfold geOf
  have aux : ∀ (l : List Nat) (acc : Nat), acc < 65536 →
      l.foldl (fun g w => if bget w x == 1 then g &&& w else g) acc < 65536 := fun l => by
    induction l with
    | nil => intro acc h; exact h
    | cons w ws ih =>
      intro acc h; simp only [List.foldl_cons]; apply ih
      split
      · exact lt_of_le_of_lt Nat.and_le_left h
      · exact h
  exact aux S 65535 (by decide)

theorem exists_bit_of_and_ne_zero {a b : Nat} (ha : a < 65536) (hne : (a &&& b != 0) = true) :
    ∃ y : Fin 16, a.testBit y.val = true ∧ b.testBit y.val = true := by
  have hne' : a &&& b ≠ 0 := by simpa using hne
  by_contra hall; push Not at hall
  apply hne'
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 16
  · cases h1 : a.testBit k
    · rfl
    · exact Bool.eq_false_iff.mpr (hall ⟨k, hk⟩ h1)
  · have hlt : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 16 ≤ k by omega))
    rw [Nat.testBit_lt_two_pow hlt]; rfl

theorem geOf_and_sound (S : List W) (x : Fin 16) (mask : Nat)
    (h : (geOf (S.map BitVec.toNat) x.val &&& mask != 0) = true) :
    ∃ y : Fin 16, leS S x y ∧ mask.testBit y.val = true := by
  obtain ⟨y, hy1, hy2⟩ := exists_bit_of_and_ne_zero (geOf_lt _ _) h
  exact ⟨y, (geOf_foldl_testBit S x y 65535 hy1).2, hy2⟩

theorem testBit_zmask_false (y : Fin 16) (h : (30313 : Nat).testBit y.val = true) :
    T0.getLsbD y.val = false := by
  revert y h; decide

theorem markov0_sound {a : Nat} {S : List W} (hm : markov0 (S.map BitVec.toNat) = true) :
    ¬ ReachB2 T0 a 0 S := by
  intro hR
  unfold markov0 at hm
  simp only [Bool.or_eq_true] at hm
  have kill : ∀ x : Fin 16, T0.getLsbD x.val = true →
      (geOf (S.map BitVec.toNat) x.val &&& 30313 != 0) = true → False := fun x hx hg => by
    obtain ⟨y, hle, hy⟩ := geOf_and_sound S x 30313 hg
    have hyT := reachB2_mono0 hR hle hx
    rw [testBit_zmask_false y hy] at hyT; cases hyT
  rcases hm with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact kill ⟨1, by omega⟩ (by decide) h
  · exact kill ⟨2, by omega⟩ (by decide) h
  · exact kill ⟨4, by omega⟩ (by decide) h
  · exact kill ⟨7, by omega⟩ (by decide) h
  · exact kill ⟨8, by omega⟩ (by decide) h
  · exact kill ⟨11, by omega⟩ (by decide) h
  · exact kill ⟨15, by omega⟩ (by decide) h
  · exact kill ⟨1, by omega⟩ (by decide) h

theorem testBit_bit8_or (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (c0 c1 c2 c3 c4 c5 c6 c7 : Fin 16)
    (y : Fin 16)
    (h : ((if b0 then 2 ^ c0.val else 0) ||| (if b1 then 2 ^ c1.val else 0) |||
          (if b2 then 2 ^ c2.val else 0) ||| (if b3 then 2 ^ c3.val else 0) |||
          (if b4 then 2 ^ c4.val else 0) ||| (if b5 then 2 ^ c5.val else 0) |||
          (if b6 then 2 ^ c6.val else 0) ||| (if b7 then 2 ^ c7.val else 0)).testBit y.val = true) :
    (b0 = true ∧ y = c0) ∨ (b1 = true ∧ y = c1) ∨ (b2 = true ∧ y = c2) ∨ (b3 = true ∧ y = c3) ∨
    (b4 = true ∧ y = c4) ∨ (b5 = true ∧ y = c5) ∨ (b6 = true ∧ y = c6) ∨ (b7 = true ∧ y = c7) := by
  have h1 : ∀ (b : Bool) (c : Fin 16), (if b then 2 ^ c.val else 0).testBit y.val = true → b = true ∧ y = c := fun b c hc => by
    cases b
    · simp at hc
    · simp only [↓reduceIte, Nat.testBit_two_pow, decide_eq_true_eq] at hc
      exact ⟨rfl, Fin.ext hc.symm⟩
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact .inl (h1 b0 c0 h)
  · exact .inr (.inl (h1 b1 c1 h))
  · exact .inr (.inr (.inl (h1 b2 c2 h)))
  · exact .inr (.inr (.inr (.inl (h1 b3 c3 h))))
  · exact .inr (.inr (.inr (.inr (.inl (h1 b4 c4 h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (h1 b5 c5 h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (h1 b6 c6 h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (h1 b7 c7 h)))))))

theorem markov1_sound {a : Nat} {S : List W} (hm : markov1 (S.map BitVec.toNat) = true) :
    ¬ ReachB2 T0 a 1 S := by
  intro hR
  let SN := S.map BitVec.toNat
  let c10 := (if geOf SN 1 &&& 30313 != 0 then 2 else 0) |||
    (if geOf SN 2 &&& 30313 != 0 then 4 else 0) |||
    (if geOf SN 4 &&& 30313 != 0 then 16 else 0) |||
    (if geOf SN 7 &&& 30313 != 0 then 128 else 0) |||
    (if geOf SN 8 &&& 30313 != 0 then 256 else 0) |||
    (if geOf SN 11 &&& 30313 != 0 then 2048 else 0) |||
    (if geOf SN 15 &&& 30313 != 0 then 32768 else 0) |||
    (if geOf SN 1 &&& 30313 != 0 then 2 else 0)
  let c010 := (if geOf SN 0 &&& c10 != 0 then 1 else 0) |||
    (if geOf SN 3 &&& c10 != 0 then 8 else 0) |||
    (if geOf SN 5 &&& c10 != 0 then 32 else 0) |||
    (if geOf SN 6 &&& c10 != 0 then 64 else 0) |||
    (if geOf SN 9 &&& c10 != 0 then 512 else 0) |||
    (if geOf SN 10 &&& c10 != 0 then 1024 else 0) |||
    (if geOf SN 12 &&& c10 != 0 then 4096 else 0) |||
    (if geOf SN 13 &&& c10 != 0 then 8192 else 0)
  have hm' : (if c10 == 0 then false else if c010 == 0 then false else
      (geOf SN 1 &&& c010 != 0) || (geOf SN 2 &&& c010 != 0) || (geOf SN 4 &&& c010 != 0) || (geOf SN 7 &&& c010 != 0) ||
      (geOf SN 8 &&& c010 != 0) || (geOf SN 11 &&& c010 != 0) || (geOf SN 15 &&& c010 != 0) || (geOf SN 1 &&& c010 != 0)) = true := hm
  by_cases h1 : (c10 == 0) = true
  · simp only [h1, ↓reduceIte] at hm'; cases hm'
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hm'
    by_cases h2 : (c010 == 0) = true
    · simp only [h2, ↓reduceIte] at hm'; cases hm'
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm'
      have hc10 : ∀ x2 : Fin 16, c10.testBit x2.val = true →
          T0.getLsbD x2.val = true ∧ ∃ x3 : Fin 16, leS S x2 x3 ∧ T0.getLsbD x3.val = false := fun x2 hx2 => by
        have ht := testBit_bit8_or
          (geOf SN 1 &&& 30313 != 0) (geOf SN 2 &&& 30313 != 0) (geOf SN 4 &&& 30313 != 0) (geOf SN 7 &&& 30313 != 0) (geOf SN 8 &&& 30313 != 0) (geOf SN 11 &&& 30313 != 0) (geOf SN 15 &&& 30313 != 0) (geOf SN 1 &&& 30313 != 0)
          ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨11, by omega⟩ ⟨15, by omega⟩ ⟨1, by omega⟩ x2 hx2
        rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨1, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨2, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨4, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨7, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨8, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨11, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨15, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨1, by omega⟩ 30313 hg; exact ⟨by decide, x3, h23, testBit_zmask_false x3 h3⟩
      have hc010 : ∀ x1 : Fin 16, c010.testBit x1.val = true →
          T0.getLsbD x1.val = false ∧ ∃ x2 x3 : Fin 16, leS S x1 x2 ∧ leS S x2 x3 ∧
            T0.getLsbD x2.val = true ∧ T0.getLsbD x3.val = false := fun x1 hx1 => by
        have ht := testBit_bit8_or
          (geOf SN 0 &&& c10 != 0) (geOf SN 3 &&& c10 != 0) (geOf SN 5 &&& c10 != 0) (geOf SN 6 &&& c10 != 0) (geOf SN 9 &&& c10 != 0) (geOf SN 10 &&& c10 != 0) (geOf SN 12 &&& c10 != 0) (geOf SN 13 &&& c10 != 0)
          ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟨12, by omega⟩ ⟨13, by omega⟩ x1 hx1
        rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨0, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨3, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨5, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨6, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨9, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨10, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨12, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨13, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
      have kill : ∀ x0 : Fin 16, T0.getLsbD x0.val = true →
          (geOf SN x0.val &&& c010 != 0) = true → False := fun x0 hf0 hg => by
        obtain ⟨x1, h01, h1⟩ := geOf_and_sound S x0 c010 hg
        obtain ⟨hf1, x2, x3, h12, h23, hf2, hf3⟩ := hc010 x1 h1
        exact reachB2_mono1 hR h01 h12 h23 hf0 hf1 hf2 hf3
      rcases hm' with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact kill ⟨1, by omega⟩ (by decide) h
      · exact kill ⟨2, by omega⟩ (by decide) h
      · exact kill ⟨4, by omega⟩ (by decide) h
      · exact kill ⟨7, by omega⟩ (by decide) h
      · exact kill ⟨8, by omega⟩ (by decide) h
      · exact kill ⟨11, by omega⟩ (by decide) h
      · exact kill ⟨15, by omega⟩ (by decide) h
      · exact kill ⟨1, by omega⟩ (by decide) h

def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

def sortL : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortL xs)

theorem insSort_perm (x : Nat) (l : List Nat) : (insSort x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insSort
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (.swap x y ys)

theorem sortL_perm (l : List Nat) : (sortL l).Perm l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact (insSort_perm x (sortL xs)).trans (.cons x ih)

theorem exists_W_of_perm_map {S : List W} {l : List Nat} (hp : l.Perm (S.map BitVec.toNat)) :
    ∃ S' : List W, S'.Perm S ∧ S'.map BitVec.toNat = l := by
  induction l generalizing S with
  | nil =>
    have h0 : S = [] := by
      have := hp.length_eq; simp at this; exact List.eq_nil_of_length_eq_zero this.symm
    exact ⟨[], h0 ▸ .nil, rfl⟩
  | cons a as ih =>
    have hm : a ∈ S.map BitVec.toNat := hp.mem_iff.mp (.head _)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    have hpS : (w :: S.erase w).Perm S := (List.perm_cons_erase hw).symm
    have hp1 : (w.toNat :: as).Perm (w.toNat :: (S.erase w).map BitVec.toNat) :=
      hp.trans (by simpa [List.map_cons] using hpS.symm.map BitVec.toNat)
    have hp2 : as.Perm ((S.erase w).map BitVec.toNat) := (List.perm_cons w.toNat).mp hp1
    obtain ⟨S', hS'p, hS'm⟩ := ih hp2
    exact ⟨w :: S', (List.Perm.cons w hS'p).trans hpS, by simp [hS'm]⟩

def ltL : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x > y then false else ltL xs ys

def cmpKey (a b : List Nat) : Ordering :=
  if a.length < b.length then .lt
  else if a.length > b.length then .gt
  else if a == b then .eq
  else if ltL a b then .lt
  else .gt

inductive BH
  | e
  | l (v h : List Nat)
  | n (v h : List Nat) (a b : BH)

def bMemH (k : List Nat) : BH → Bool
  | .e => false
  | .l v _ => k == v
  | .n v _ a b => match cmpKey k v with
    | .eq => true
    | .lt => bMemH k a
    | .gt => bMemH k b

def bAllH (f : List Nat → List Nat → Bool) : BH → Bool
  | .e => true
  | .l v h => f v h
  | .n v h a b => f v h && bAllH f a && bAllH f b

theorem cmpKey_eq_iff {a b : List Nat} : cmpKey a b = .eq → a = b := by
  unfold cmpKey
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · rename_i heq; intro _; exact eq_of_beq heq
      · split <;> (intro h; cases h)

theorem bAllH_of_bMemH {f : List Nat → List Nat → Bool} {t : BH} {k : List Nat}
    (hall : bAllH f t = true) (hmem : bMemH k t = true) : ∃ h, f k h = true := by
  induction t with
  | e => cases hmem
  | l v h =>
    simp only [bAllH] at hall
    simp only [bMemH, beq_iff_eq] at hmem
    exact ⟨h, hmem ▸ hall⟩
  | n v h a b iha ihb =>
    simp only [bAllH, Bool.and_eq_true] at hall
    simp only [bMemH] at hmem
    cases hc : cmpKey k v
    · rw [hc] at hmem; exact iha hall.1.2 hmem
    · exact ⟨h, cmpKey_eq_iff hc ▸ hall.1.1⟩
    · rw [hc] at hmem; exact ihb hall.2 hmem

abbrev HS := Nat × Nat × List Nat

def popH : HS → Nat × HS
  | (w, r + 1, ws) => (w &&& 31, (w >>> 5, r, ws))
  | (_, 0, w :: ws) => (w &&& 31, (w >>> 5, 11, ws))
  | (_, 0, []) => (31, (0, 0, []))

def chkChildU2H (nxt : BH) (S : List Nat) (a km : Nat) (hs : HS) : Option HS :=
  if a + 1 < S.length || km != ALL64 then some hs
  else
    let (h, hs') := popH hs
    let ok := if h < 4 then bMemH (sortL (S.map (applySymU2 h))) nxt
      else if h == 6 then cutSub3 S a
      else cutSub2Idx (h - 7) S a
    if ok then some hs' else none

def chkChildB2H (nxt : BH) (S : List Nat) (a n km : Nat) (hs : HS) : Option HS :=
  if a + 1 < S.length || km != ALL64 then some hs
  else
    let (h, hs') := popH hs
    let ok := if h < 4 then bMemH (sortL (S.map (applySym h))) nxt
      else if h == 4 then (n == 0 && markov0 S)
      else if h == 5 then (n == 1 && markov1 S)
      else if h == 6 then cutSub3 S a
      else cutSub2Idx (h - 7) S a
    if ok then some hs' else none

def chkStateU2GoB (nxt : BH) (a : Nat) (S : List Nat) (x kx : Nat) (preA : List (Nat × Nat)) (kPreA : Nat) :
    List (Nat × Nat) → Nat → HS → List (Nat × Nat) → Option HS
  | _, _, hsb, [] => some hsb
  | preB, kPreB, hsb, (y, ky) :: sufB =>
    let rest := (preA.map Prod.fst) ++ (preB.map Prod.fst) ++ (sufB.map Prod.fst)
    let kRest := sufB.foldl (fun acc p => acc ||| p.2) (kPreA ||| kPreB)
    let chkOp (z : Nat) (hc : HS) : Option HS :=
      if z == 0 || S.contains z then some hc else
      let kz := wireKM z; let k0 := kRest ||| kz
      match chkChildU2H nxt (z :: rest) (a - 1) k0 hc with
      | none => none
      | some h1 => match chkChildU2H nxt (z :: y :: rest) (a - 1) (k0 ||| ky) h1 with
        | none => none
        | some h2 => match chkChildU2H nxt (z :: x :: rest) (a - 1) (k0 ||| kx) h2 with
          | none => none
          | some h3 => chkChildU2H nxt (z :: x :: y :: rest) (a - 1) (k0 ||| kx ||| ky) h3
    match chkOp (norm0N (x &&& y)) hsb with
    | none => none
    | some h1 => match chkOp (norm0N (x &&& (y ^^^ 65535))) h1 with
      | none => none
      | some h2 => match chkOp (norm0N ((x ^^^ 65535) &&& y)) h2 with
        | none => none
        | some h3 => match chkOp (norm0N (x ||| y)) h3 with
          | none => none
          | some h4 => chkStateU2GoB nxt a S x kx preA kPreA ((y, ky) :: preB) (kPreB ||| ky) h4 sufB

def chkStateU2GoA (nxt : BH) (a : Nat) (S : List Nat) :
    List (Nat × Nat) → Nat → HS → List (Nat × Nat) → Option HS
  | _, _, hs, [] => some hs
  | preA, kPreA, hs, (x, kx) :: sufA =>
    match chkStateU2GoB nxt a S x kx preA kPreA [] 0 hs sufA with
    | none => none
    | some h' => chkStateU2GoA nxt a S ((x, kx) :: preA) (kPreA ||| kx) h' sufA

def chkStateU2H (nxt : BH) (a : Nat) (S : List Nat) (hw : List Nat) : Bool :=
  let pairs := S.map (fun w => (w, wireKM w))
  (chkStateU2GoA nxt a S [] 0 (0, 0, hw) pairs).isSome

def chkStateB2GoN (nxtN : BH) (a n : Nat) (S : List Nat) :
    List (Nat × Nat) → Nat → HS → List (Nat × Nat) → Option HS
  | _, _, hs, [] => some hs
  | pre, preK, hs, (x, kx) :: suf =>
    let z := x ^^^ 65535
    let hs1 : Option HS :=
      if z == 0 || z == 65535 || S.contains z then some hs else
      let rest := (pre.map Prod.fst) ++ (suf.map Prod.fst)
      let kRest := suf.foldl (fun acc p => acc ||| p.2) preK
      let kz := wireKM z
      match chkChildB2H nxtN (z :: rest) a (n - 1) (kRest ||| kz) hs with
      | none => none
      | some h1 => chkChildB2H nxtN (z :: x :: rest) a (n - 1) (kRest ||| kz ||| kx) h1
    match hs1 with
    | none => none
    | some h2 => chkStateB2GoN nxtN a n S ((x, kx) :: pre) (preK ||| kx) h2 suf

def chkStateB2GoB (nxtA : BH) (a n : Nat) (S : List Nat) (x kx : Nat) (preA : List (Nat × Nat)) (kPreA : Nat) :
    List (Nat × Nat) → Nat → HS → List (Nat × Nat) → Option HS
  | _, _, hsb, [] => some hsb
  | preB, kPreB, hsb, (y, ky) :: sufB =>
    let rest := (preA.map Prod.fst) ++ (preB.map Prod.fst) ++ (sufB.map Prod.fst)
    let kRest := sufB.foldl (fun acc p => acc ||| p.2) (kPreA ||| kPreB)
    let chkOp (z : Nat) (hc : HS) : Option HS :=
      if z == 0 || z == 65535 || S.contains z then some hc else
      let kz := wireKM z; let k0 := kRest ||| kz
      match chkChildB2H nxtA (z :: rest) (a - 1) n k0 hc with
      | none => none
      | some h1 => match chkChildB2H nxtA (z :: y :: rest) (a - 1) n (k0 ||| ky) h1 with
        | none => none
        | some h2 => match chkChildB2H nxtA (z :: x :: rest) (a - 1) n (k0 ||| kx) h2 with
          | none => none
          | some h3 => chkChildB2H nxtA (z :: x :: y :: rest) (a - 1) n (k0 ||| kx ||| ky) h3
    match chkOp (x &&& y) hsb with
    | none => none
    | some h1 => match chkOp (x ||| y) h1 with
      | none => none
      | some h2 => chkStateB2GoB nxtA a n S x kx preA kPreA ((y, ky) :: preB) (kPreB ||| ky) h2 sufB

def chkStateB2GoA (nxtA : BH) (a n : Nat) (S : List Nat) :
    List (Nat × Nat) → Nat → HS → List (Nat × Nat) → Option HS
  | _, _, hs, [] => some hs
  | preA, kPreA, hs, (x, kx) :: sufA =>
    match chkStateB2GoB nxtA a n S x kx preA kPreA [] 0 hs sufA with
    | none => none
    | some h' => chkStateB2GoA nxtA a n S ((x, kx) :: preA) (kPreA ||| kx) h' sufA

def chkStateB2H (nxtN nxtA : BH) (a n : Nat) (S : List Nat) (hw : List Nat) : Bool :=
  let pairs := S.map (fun w => (w, wireKM w))
  let hs0 : HS := (0, 0, hw)
  let hsAfterN := if n == 0 then some hs0 else chkStateB2GoN nxtN a n S [] 0 hs0 pairs
  match hsAfterN with
  | none => false
  | some hs1 => (chkStateB2GoA nxtA a n S [] 0 hs1 pairs).isSome

theorem foldl_or_pairs_eq (l : List W) (acc : Nat) :
    (l.map (fun w => (w.toNat, wireKM w.toNat))).foldl (fun a p => a ||| p.2) acc =
      l.foldl (fun a w => a ||| wireKM w.toNat) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem foldl_or_shift (l : List W) (a b : Nat) :
    l.foldl (fun acc w => acc ||| wireKM w.toNat) (a ||| b) =
      a ||| l.foldl (fun acc w => acc ||| wireKM w.toNat) b := by
  induction l generalizing b with
  | nil => rfl
  | cons w ws ih => simp only [List.foldl_cons, Nat.or_assoc]; exact ih (b ||| wireKM w.toNat)

theorem foldl_or_comm_app (l1 l2 : List W) :
    (l1 ++ l2).foldl (fun acc w => acc ||| wireKM w.toNat) 0 =
      (l1.foldl (fun acc w => acc ||| wireKM w.toNat) 0) |||
      (l2.foldl (fun acc w => acc ||| wireKM w.toNat) 0) := by
  rw [List.foldl_append]
  have h0 := foldl_or_shift l2 (l1.foldl (fun acc w => acc ||| wireKM w.toNat) 0) 0
  simpa [Nat.or_zero] using h0

theorem foldl_or_cons (w : W) (l : List W) :
    (w :: l).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
      l.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat := by
  have h := foldl_or_comm_app [w] l
  simp only [List.singleton_append] at h
  rw [h, Nat.or_comm]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or]

theorem chkChildU2H_sound {nxt : BH} {a : Nat} {S : List W} {hs hs' : HS}
    (hnxt : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) nxt = true → ¬ ReachU2 TU2 a T)
    (hn0 : allNorm0 S)
    (hchk : chkChildU2H nxt (S.map BitVec.toNat) a (S.foldl (fun acc w => acc ||| wireKM w.toNat) 0) hs = some hs') :
    ¬ ReachU2 TU2 a S := by
  intro hR
  unfold chkChildU2H at hchk
  by_cases hfast : (a + 1 < (S.map BitVec.toNat).length || (S.foldl (fun acc w => acc ||| wireKM w.toNat) 0 != ALL64)) = true
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_map, bne_iff_ne] at hfast
    rcases hfast with hlen | hkm
    · have := reachU2_len hR; omega
    · exact wireKM_sound_U2 hkm hR
  · simp only [Bool.eq_false_iff.mpr hfast, Bool.false_eq_true, ↓reduceIte] at hchk
    generalize hpop : popH hs = pr at hchk
    rcases pr with ⟨h, hs1⟩
    dsimp only at hchk
    by_cases hok : (if h < 4 then bMemH (sortL ((S.map BitVec.toNat).map (applySymU2 h))) nxt
        else if h == 6 then cutSub3 (S.map BitVec.toNat) a else cutSub2Idx (h - 7) (S.map BitVec.toNat) a) = true
    · by_cases hh4 : h < 4
      · simp only [hh4, ↓reduceIte] at hok
        have hsym : ReachU2 TU2 a (S.map (symU2 h)) := reachU2_sym hh4 hn0 hR
        have hmap : (S.map (symU2 h)).map BitVec.toNat = (S.map BitVec.toNat).map (applySymU2 h) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left; intro w _; exact symU2_toNat h w
        have hp := sortL_perm ((S.map BitVec.toNat).map (applySymU2 h))
        rw [← hmap] at hp hok
        obtain ⟨S', hS'p, hS'm⟩ := exists_W_of_perm_map hp
        have hR' := reachU2_perm hS'p.symm hsym
        have hn0' : allNorm0 S' := fun w hw => by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp (hS'p.mem_iff.mp hw)
          exact norm0_getLsbD_zero _
        exact hnxt S' hn0' (reachU2_nodup hR') (hS'm ▸ hok) hR'
      · simp only [hh4, ↓reduceIte] at hok
        by_cases hh6 : (h == 6) = true
        · simp only [hh6, ↓reduceIte] at hok
          exact cutSub3_sound_U2 hok hR
        · simp only [Bool.eq_false_iff.mpr hh6, Bool.false_eq_true, ↓reduceIte] at hok
          exact cutSub2Idx_sound_U2 hok hR
    · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk

theorem chkChildB2H_sound {nxt : BH} {a n : Nat} {S : List W} {hs hs' : HS}
    (hnxt : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) nxt = true → ¬ ReachB2 T0 a n T)
    (hchk : chkChildB2H nxt (S.map BitVec.toNat) a n (S.foldl (fun acc w => acc ||| wireKM w.toNat) 0) hs = some hs') :
    ¬ ReachB2 T0 a n S := by
  intro hR
  unfold chkChildB2H at hchk
  by_cases hfast : (a + 1 < (S.map BitVec.toNat).length || (S.foldl (fun acc w => acc ||| wireKM w.toNat) 0 != ALL64)) = true
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_map, bne_iff_ne] at hfast
    rcases hfast with hlen | hkm
    · have := reachB2_len hR; omega
    · exact wireKM_sound_B2 hkm hR
  · simp only [Bool.eq_false_iff.mpr hfast, Bool.false_eq_true, ↓reduceIte] at hchk
    generalize hpop : popH hs = pr at hchk
    rcases pr with ⟨h, hs1⟩
    dsimp only at hchk
    by_cases hok : (if h < 4 then bMemH (sortL ((S.map BitVec.toNat).map (applySym h))) nxt
        else if h == 4 then (n == 0 && markov0 (S.map BitVec.toNat))
        else if h == 5 then (n == 1 && markov1 (S.map BitVec.toNat))
        else if h == 6 then cutSub3 (S.map BitVec.toNat) a
        else cutSub2Idx (h - 7) (S.map BitVec.toNat) a) = true
    · by_cases hh4 : h < 4
      · simp only [hh4, ↓reduceIte] at hok
        have hsym : ReachB2 T0 a n (S.map (symW h)) := reachB2_sym hh4 hR
        have hmap : (S.map (symW h)).map BitVec.toNat = (S.map BitVec.toNat).map (applySym h) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left; intro w _; exact symW_toNat h w
        have hp := sortL_perm ((S.map BitVec.toNat).map (applySym h))
        rw [← hmap] at hp hok
        obtain ⟨S', hS'p, hS'm⟩ := exists_W_of_perm_map hp
        have hR' := reachB2_perm hS'p.symm hsym
        exact hnxt S' (reachB2_nodup hR') (hS'm ▸ hok) hR'
      · simp only [hh4, ↓reduceIte] at hok
        by_cases hh4e : (h == 4) = true
        · simp only [hh4e, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
          rcases hok with ⟨rfl, hm0⟩
          exact markov0_sound hm0 hR
        · simp only [Bool.eq_false_iff.mpr hh4e, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hh5 : (h == 5) = true
          · simp only [hh5, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨rfl, hm1⟩
            exact markov1_sound hm1 hR
          · simp only [Bool.eq_false_iff.mpr hh5, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hh6 : (h == 6) = true
            · simp only [hh6, ↓reduceIte] at hok
              exact cutSub3_sound_B2 hok hR
            · simp only [Bool.eq_false_iff.mpr hh6, Bool.false_eq_true, ↓reduceIte] at hok
              exact cutSub2Idx_sound_B2 hok hR
    · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk

theorem list_split_pair {α : Type} :
    ∀ (l : List α) {x y : α}, x ∈ l → y ∈ l → x ≠ y →
      (∃ a b c, l = a ++ x :: b ++ y :: c) ∨ (∃ a b c, l = a ++ y :: b ++ x :: c)
  | [], _, _, hx, _, _ => nomatch hx
  | u :: us, x, y, hx, hy, hne => by
    rcases List.mem_cons.mp hx with rfl | hxu
    · rcases List.mem_cons.mp hy with rfl | hyu
      · exact absurd rfl hne
      · obtain ⟨b, c, rfl⟩ := List.append_of_mem hyu
        exact .inl ⟨[], b, c, rfl⟩
    · rcases List.mem_cons.mp hy with rfl | hyu
      · obtain ⟨b, c, rfl⟩ := List.append_of_mem hxu
        exact .inr ⟨[], b, c, rfl⟩
      · rcases list_split_pair us hxu hyu hne with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
        · exact .inl ⟨u :: a, b, c, rfl⟩
        · exact .inr ⟨u :: a, b, c, rfl⟩

theorem chkStateB2GoN_extract {nxtN : BH} {a n : Nat} {S : List W}
    (l1 l2 : List W) (x : W) (pre : List W) (hs hs' : HS)
    (hgo : chkStateB2GoN nxtN a n (S.map BitVec.toNat)
      (pre.map (fun w => (w.toNat, wireKM w.toNat)))
      (pre.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      hs ((l1 ++ x :: l2).map (fun w => (w.toNat, wireKM w.toNat))) = some hs') :
    let rest := l1.reverse ++ pre ++ l2
    let z := ~~~x
    nonConst z → z ∉ S →
    ∀ kx : Bool, ∃ h1 h2,
      chkChildB2H nxtN ((z :: keep kx x rest).map BitVec.toNat) a (n - 1)
        ((z :: keep kx x rest).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 := by
  induction l1 generalizing pre hs with
  | nil =>
    intro rest z hzn hzmem kx
    simp only [List.nil_append, List.map_cons, chkStateB2GoN] at hgo
    have hzx : x.toNat ^^^ 65535 = z.toNat := (toNat_not16 x).symm
    have hcond : (z.toNat == 0 || z.toNat == 65535 || (S.map BitVec.toNat).contains z.toNat) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not]
      refine ⟨⟨(nonConst_iff_toNat z).mp hzn |>.1, (nonConst_iff_toNat z).mp hzn |>.2⟩, fun hm => ?_⟩
      obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
      exact hzmem (BitVec.eq_of_toNat_eq he ▸ hu)
    rw [hzx, hcond] at hgo
    simp only [Bool.false_eq_true, ↓reduceIte] at hgo
    have hrest_map : ((pre.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst ++
        (l2.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst) = rest.map BitVec.toNat := by
      simp [rest, List.map_map, Function.comp_def]
    have hk_eq : (l2.map (fun w => (w.toNat, wireKM w.toNat))).foldl (fun acc p => acc ||| p.2)
        (pre.foldl (fun acc w => acc ||| wireKM w.toNat) 0) =
        rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 := by
      rw [foldl_or_pairs_eq]; simp [rest, List.foldl_append]
    rw [hrest_map, hk_eq] at hgo
    cases h1 : chkChildB2H nxtN (z.toNat :: rest.map BitVec.toNat) a (n - 1)
        (rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM z.toNat) hs with
    | none => rw [h1] at hgo; cases hgo
    | some hs1 =>
      rw [h1] at hgo
      dsimp only at hgo
      cases h2 : chkChildB2H nxtN (z.toNat :: x.toNat :: rest.map BitVec.toNat) a (n - 1)
          (rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM z.toNat ||| wireKM x.toNat) hs1 with
      | none => rw [h2] at hgo; cases hgo
      | some hs2 =>
        cases kx
        · refine ⟨hs, hs1, ?_⟩
          simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, foldl_or_cons]
          exact h1
        · refine ⟨hs1, hs2, ?_⟩
          have hkm1 : (z :: x :: rest).foldl (fun acc w => acc ||| wireKM w.toNat) 0 =
              rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM z.toNat ||| wireKM x.toNat := by
            rw [foldl_or_cons, foldl_or_cons, Nat.or_assoc, Nat.or_comm (wireKM x.toNat), ← Nat.or_assoc]
          simp only [keep, ↓reduceIte, List.map_cons, hkm1]
          exact h2
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, chkStateB2GoN] at hgo
    split at hgo
    · cases hgo
    · rename_i hs2 _
      have hpre : (u.toNat, wireKM u.toNat) :: pre.map (fun w => (w.toNat, wireKM w.toNat)) =
          (u :: pre).map (fun w => (w.toNat, wireKM w.toNat)) := rfl
      have hkpre : pre.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM u.toNat =
          (u :: pre).foldl (fun acc w => acc ||| wireKM w.toNat) 0 := (foldl_or_cons u pre).symm
      rw [hpre, hkpre] at hgo
      have hrec := ih (u :: pre) hs2 hgo
      have hreq : us.reverse ++ (u :: pre) ++ l2 = (u :: us).reverse ++ pre ++ l2 := by
        simp [List.reverse_cons, List.append_assoc]
      simpa only [hreq] using hrec

theorem chkStateB2GoB_extract {nxtA : BH} {a n : Nat} {S : List W} {x : W} {preA : List W}
    (l1 l2 : List W) (y : W) (preB : List W) (hs hs' : HS)
    (hgo : chkStateB2GoB nxtA a n (S.map BitVec.toNat) x.toNat (wireKM x.toNat)
      (preA.map (fun w => (w.toNat, wireKM w.toNat)))
      (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      (preB.map (fun w => (w.toNat, wireKM w.toNat)))
      (preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      hs ((l1 ++ y :: l2).map (fun w => (w.toNat, wireKM w.toNat))) = some hs') :
    let rest := preA ++ (l1.reverse ++ preB) ++ l2
    ∀ (isOr kx ky : Bool),
      let z := if isOr then x ||| y else x &&& y
      nonConst z → z ∉ S →
      ∃ h1 h2,
        chkChildB2H nxtA ((z :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1) n
          ((z :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 := by
  induction l1 generalizing preB hs with
  | nil =>
    intro rest isOr kx ky z hzn hzmem
    simp only [List.nil_append, List.map_cons, chkStateB2GoB] at hgo
    have hrest_map : ((preA.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst ++
        (preB.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst ++
        (l2.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst) = rest.map BitVec.toNat := by
      simp [rest, List.map_map, Function.comp_def]
    have hk_eq : (l2.map (fun w => (w.toNat, wireKM w.toNat))).foldl (fun acc p => acc ||| p.2)
        (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0 |||
         preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0) =
        rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 := by
      rw [foldl_or_pairs_eq, ← foldl_or_comm_app preA preB]
      simp [rest, List.foldl_append]
    rw [hrest_map, hk_eq] at hgo
    have extractOp : ∀ (w : W) (ha hb : HS), nonConst w → w ∉ S →
        (if (w.toNat == 0 || w.toNat == 65535 || (S.map BitVec.toNat).contains w.toNat) = true then some ha
         else
          match chkChildB2H nxtA (w.toNat :: rest.map BitVec.toNat) (a - 1) n
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat) ha with
          | none => none
          | some h1 => match chkChildB2H nxtA (w.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1) n
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat) h1 with
            | none => none
            | some h2 => match chkChildB2H nxtA (w.toNat :: x.toNat :: rest.map BitVec.toNat) (a - 1) n
                (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat) h2 with
              | none => none
              | some h3 => chkChildB2H nxtA (w.toNat :: x.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1) n
                  (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat ||| wireKM y.toNat) h3) = some hb →
        ∃ c1 c2, chkChildB2H nxtA ((w :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1) n
          ((w :: keep kx x (keep ky y rest)).foldl (fun acc u => acc ||| wireKM u.toNat) 0) c1 = some c2 := fun w ha hb hwn hwmem hop => by
      have hcond : (w.toNat == 0 || w.toNat == 65535 || (S.map BitVec.toNat).contains w.toNat) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not]
        refine ⟨⟨(nonConst_iff_toNat w).mp hwn |>.1, (nonConst_iff_toNat w).mp hwn |>.2⟩, fun hm => ?_⟩
        obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        exact hwmem (BitVec.eq_of_toNat_eq he ▸ hu)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hop
      cases h1 : chkChildB2H nxtA (w.toNat :: rest.map BitVec.toNat) (a - 1) n
          (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat) ha with
      | none => rw [h1] at hop; cases hop
      | some s1 =>
        rw [h1] at hop; dsimp only at hop
        cases h2 : chkChildB2H nxtA (w.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1) n
            (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat) s1 with
        | none => rw [h2] at hop; cases hop
        | some s2 =>
          rw [h2] at hop; dsimp only at hop
          cases h3 : chkChildB2H nxtA (w.toNat :: x.toNat :: rest.map BitVec.toNat) (a - 1) n
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat) s2 with
          | none => rw [h3] at hop; cases hop
          | some s3 =>
            rw [h3] at hop; dsimp only at hop
            cases kx <;> cases ky
            · refine ⟨ha, s1, ?_⟩
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, foldl_or_cons]
              exact h1
            · refine ⟨s1, s2, ?_⟩
              have hkm : (w :: y :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat := by
                rw [foldl_or_cons, foldl_or_cons, Nat.or_assoc, Nat.or_comm (wireKM y.toNat), ← Nat.or_assoc]
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, hkm]
              exact h2
            · refine ⟨s2, s3, ?_⟩
              have hkm : (w :: x :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat := by
                rw [foldl_or_cons, foldl_or_cons, Nat.or_assoc, Nat.or_comm (wireKM x.toNat), ← Nat.or_assoc]
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, hkm]
              exact h3
            · refine ⟨s3, hb, ?_⟩
              have hkm : (w :: x :: y :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat ||| wireKM y.toNat := by
                rw [foldl_or_cons, foldl_or_cons, foldl_or_cons]
                ac_rfl
              simp only [keep, ↓reduceIte, List.map_cons, hkm]
              exact hop
    have hxyA : (x &&& y).toNat = x.toNat &&& y.toNat := rfl
    have hxyO : (x ||| y).toNat = x.toNat ||| y.toNat := rfl
    split at hgo
    · cases hgo
    · rename_i hs1 hop1
      split at hgo
      · cases hgo
      · rename_i hs2 hop2
        cases isOr
        · exact extractOp (x &&& y) hs hs1 hzn hzmem (by simpa [hxyA] using hop1)
        · exact extractOp (x ||| y) hs1 hs2 hzn hzmem (by simpa [hxyO] using hop2)
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, chkStateB2GoB] at hgo
    split at hgo
    · cases hgo
    · split at hgo
      · cases hgo
      · rename_i _ hs2 _
        have hpre : (u.toNat, wireKM u.toNat) :: preB.map (fun w => (w.toNat, wireKM w.toNat)) =
            (u :: preB).map (fun w => (w.toNat, wireKM w.toNat)) := rfl
        have hkpre : preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM u.toNat =
            (u :: preB).foldl (fun acc w => acc ||| wireKM w.toNat) 0 := (foldl_or_cons u preB).symm
        rw [hpre, hkpre] at hgo
        have hrec := ih (u :: preB) hs2 hgo
        have hreq : preA ++ (us.reverse ++ (u :: preB)) ++ l2 = preA ++ ((u :: us).reverse ++ preB) ++ l2 := by
          simp [List.reverse_cons, List.append_assoc]
        simpa only [hreq] using hrec

theorem chkStateB2GoA_extract {nxtA : BH} {a n : Nat} {S : List W}
    (lA lB lC : List W) (x y : W) (preA : List W) (hs hs' : HS)
    (hgo : chkStateB2GoA nxtA a n (S.map BitVec.toNat)
      (preA.map (fun w => (w.toNat, wireKM w.toNat)))
      (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      hs ((lA ++ x :: lB ++ y :: lC).map (fun w => (w.toNat, wireKM w.toNat))) = some hs') :
    let rest := (lA.reverse ++ preA) ++ lB.reverse ++ lC
    ∀ (isOr kx ky : Bool),
      let z := if isOr then x ||| y else x &&& y
      nonConst z → z ∉ S →
      ∃ h1 h2,
        chkChildB2H nxtA ((z :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1) n
          ((z :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 := by
  induction lA generalizing preA hs with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.map_cons, chkStateB2GoA] at hgo
    split at hgo
    · cases hgo
    · rename_i hs1 hgob
      have hres := chkStateB2GoB_extract lB lC y [] hs hs1 (by simpa using hgob)
      simpa using hres
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, chkStateB2GoA] at hgo
    split at hgo
    · cases hgo
    · rename_i hs1 _
      have hpre : (u.toNat, wireKM u.toNat) :: preA.map (fun w => (w.toNat, wireKM w.toNat)) =
          (u :: preA).map (fun w => (w.toNat, wireKM w.toNat)) := rfl
      have hkpre : preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM u.toNat =
          (u :: preA).foldl (fun acc w => acc ||| wireKM w.toNat) 0 := (foldl_or_cons u preA).symm
      rw [hpre, hkpre] at hgo
      have hrec := ih (u :: preA) hs1 hgo
      have hreq : (us.reverse ++ (u :: preA)) ++ lB.reverse ++ lC = ((u :: us).reverse ++ preA) ++ lB.reverse ++ lC := by
        simp [List.reverse_cons, List.append_assoc]
      simpa only [hreq] using hrec

theorem chkStateU2GoB_extract {nxt : BH} {a : Nat} {S : List W} {x : W} {preA : List W}
    (l1 l2 : List W) (y : W) (preB : List W) (hs hs' : HS)
    (hgo : chkStateU2GoB nxt a (S.map BitVec.toNat) x.toNat (wireKM x.toNat)
      (preA.map (fun w => (w.toNat, wireKM w.toNat)))
      (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      (preB.map (fun w => (w.toNat, wireKM w.toNat)))
      (preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      hs ((l1 ++ y :: l2).map (fun w => (w.toNat, wireKM w.toNat))) = some hs') :
    let rest := preA ++ (l1.reverse ++ preB) ++ l2
    ∀ (d : Nat), d < 4 → ∀ (kx ky : Bool),
      let z := norm0 (u2op d x y)
      nonConst z → z ∉ S →
      ∃ h1 h2,
        chkChildU2H nxt ((z :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1)
          ((z :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 := by
  induction l1 generalizing preB hs with
  | nil =>
    intro rest d hd kx ky z hzn hzmem
    simp only [List.nil_append, List.map_cons, chkStateU2GoB] at hgo
    have hrest_map : ((preA.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst ++
        (preB.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst ++
        (l2.map (fun w => (w.toNat, wireKM w.toNat))).map Prod.fst) = rest.map BitVec.toNat := by
      simp [rest, List.map_map, Function.comp_def]
    have hk_eq : (l2.map (fun w => (w.toNat, wireKM w.toNat))).foldl (fun acc p => acc ||| p.2)
        (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0 |||
         preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0) =
        rest.foldl (fun acc w => acc ||| wireKM w.toNat) 0 := by
      rw [foldl_or_pairs_eq, ← foldl_or_comm_app preA preB]
      simp [rest, List.foldl_append]
    rw [hrest_map, hk_eq] at hgo
    have extractOp : ∀ (w : W) (ha hb : HS), nonConst w → w ∉ S →
        (if (w.toNat == 0 || (S.map BitVec.toNat).contains w.toNat) = true then some ha
         else
          match chkChildU2H nxt (w.toNat :: rest.map BitVec.toNat) (a - 1)
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat) ha with
          | none => none
          | some h1 => match chkChildU2H nxt (w.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1)
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat) h1 with
            | none => none
            | some h2 => match chkChildU2H nxt (w.toNat :: x.toNat :: rest.map BitVec.toNat) (a - 1)
                (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat) h2 with
              | none => none
              | some h3 => chkChildU2H nxt (w.toNat :: x.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1)
                  (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat ||| wireKM y.toNat) h3) = some hb →
        ∃ c1 c2, chkChildU2H nxt ((w :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1)
          ((w :: keep kx x (keep ky y rest)).foldl (fun acc u => acc ||| wireKM u.toNat) 0) c1 = some c2 := fun w ha hb hwn hwmem hop => by
      have hcond : (w.toNat == 0 || (S.map BitVec.toNat).contains w.toNat) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_false_iff_not]
        refine ⟨(nonConst_iff_toNat w).mp hwn |>.1, fun hm => ?_⟩
        obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        exact hwmem (BitVec.eq_of_toNat_eq he ▸ hu)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hop
      cases h1 : chkChildU2H nxt (w.toNat :: rest.map BitVec.toNat) (a - 1)
          (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat) ha with
      | none => rw [h1] at hop; cases hop
      | some s1 =>
        rw [h1] at hop; dsimp only at hop
        cases h2 : chkChildU2H nxt (w.toNat :: y.toNat :: rest.map BitVec.toNat) (a - 1)
            (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat) s1 with
        | none => rw [h2] at hop; cases hop
        | some s2 =>
          rw [h2] at hop; dsimp only at hop
          cases h3 : chkChildU2H nxt (w.toNat :: x.toNat :: rest.map BitVec.toNat) (a - 1)
              (rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat) s2 with
          | none => rw [h3] at hop; cases hop
          | some s3 =>
            rw [h3] at hop; dsimp only at hop
            cases kx <;> cases ky
            · refine ⟨ha, s1, ?_⟩
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, foldl_or_cons]
              exact h1
            · refine ⟨s1, s2, ?_⟩
              have hkm : (w :: y :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM y.toNat := by
                rw [foldl_or_cons, foldl_or_cons, Nat.or_assoc, Nat.or_comm (wireKM y.toNat), ← Nat.or_assoc]
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, hkm]
              exact h2
            · refine ⟨s2, s3, ?_⟩
              have hkm : (w :: x :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat := by
                rw [foldl_or_cons, foldl_or_cons, Nat.or_assoc, Nat.or_comm (wireKM x.toNat), ← Nat.or_assoc]
              simp only [keep, Bool.false_eq_true, ↓reduceIte, List.map_cons, hkm]
              exact h3
            · refine ⟨s3, hb, ?_⟩
              have hkm : (w :: x :: y :: rest).foldl (fun acc u => acc ||| wireKM u.toNat) 0 =
                  rest.foldl (fun acc u => acc ||| wireKM u.toNat) 0 ||| wireKM w.toNat ||| wireKM x.toNat ||| wireKM y.toNat := by
                rw [foldl_or_cons, foldl_or_cons, foldl_or_cons]
                ac_rfl
              simp only [keep, ↓reduceIte, List.map_cons, hkm]
              exact hop
    have h0 : (norm0 (u2op 0 x y)).toNat = norm0N (x.toNat &&& y.toNat) := by
      rw [norm0_toNat]; rfl
    have h1 : (norm0 (u2op 1 x y)).toNat = norm0N (x.toNat &&& (y.toNat ^^^ 65535)) := by
      rw [norm0_toNat]; simp only [u2op, Nat.reduceEqDiff, ↓reduceIte, BitVec.toNat_and, toNat_not16]
    have h2 : (norm0 (u2op 2 x y)).toNat = norm0N ((x.toNat ^^^ 65535) &&& y.toNat) := by
      rw [norm0_toNat]; simp only [u2op, Nat.reduceEqDiff, ↓reduceIte, BitVec.toNat_and, toNat_not16]
    have h3 : (norm0 (u2op 3 x y)).toNat = norm0N (x.toNat ||| y.toNat) := by
      rw [norm0_toNat]; simp only [u2op, Nat.reduceEqDiff, ↓reduceIte, BitVec.toNat_or]
    split at hgo
    · cases hgo
    · rename_i hs1 hop1
      split at hgo
      · cases hgo
      · rename_i hs2 hop2
        split at hgo
        · cases hgo
        · rename_i hs3 hop3
          split at hgo
          · cases hgo
          · rename_i hs4 hop4
            have hdc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
            rcases hdc with rfl | rfl | rfl | rfl
            · exact extractOp (norm0 (u2op 0 x y)) hs hs1 hzn hzmem (by simpa [h0] using hop1)
            · exact extractOp (norm0 (u2op 1 x y)) hs1 hs2 hzn hzmem (by simpa [h1] using hop2)
            · exact extractOp (norm0 (u2op 2 x y)) hs2 hs3 hzn hzmem (by simpa [h2] using hop3)
            · exact extractOp (norm0 (u2op 3 x y)) hs3 hs4 hzn hzmem (by simpa [h3] using hop4)
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, chkStateU2GoB] at hgo
    split at hgo
    · cases hgo
    · split at hgo
      · cases hgo
      · split at hgo
        · cases hgo
        · split at hgo
          · cases hgo
          · rename_i _ _ _ hs4 _
            have hpre : (u.toNat, wireKM u.toNat) :: preB.map (fun w => (w.toNat, wireKM w.toNat)) =
                (u :: preB).map (fun w => (w.toNat, wireKM w.toNat)) := rfl
            have hkpre : preB.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM u.toNat =
                (u :: preB).foldl (fun acc w => acc ||| wireKM w.toNat) 0 := (foldl_or_cons u preB).symm
            rw [hpre, hkpre] at hgo
            have hrec := ih (u :: preB) hs4 hgo
            have hreq : preA ++ (us.reverse ++ (u :: preB)) ++ l2 = preA ++ ((u :: us).reverse ++ preB) ++ l2 := by
              simp [List.reverse_cons, List.append_assoc]
            simpa only [hreq] using hrec

theorem chkStateU2GoA_extract {nxt : BH} {a : Nat} {S : List W}
    (lA lB lC : List W) (x y : W) (preA : List W) (hs hs' : HS)
    (hgo : chkStateU2GoA nxt a (S.map BitVec.toNat)
      (preA.map (fun w => (w.toNat, wireKM w.toNat)))
      (preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0)
      hs ((lA ++ x :: lB ++ y :: lC).map (fun w => (w.toNat, wireKM w.toNat))) = some hs') :
    let rest := (lA.reverse ++ preA) ++ lB.reverse ++ lC
    ∀ (d : Nat), d < 4 → ∀ (kx ky : Bool),
      let z := norm0 (u2op d x y)
      nonConst z → z ∉ S →
      ∃ h1 h2,
        chkChildU2H nxt ((z :: keep kx x (keep ky y rest)).map BitVec.toNat) (a - 1)
          ((z :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 := by
  induction lA generalizing preA hs with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.map_cons, chkStateU2GoA] at hgo
    split at hgo
    · cases hgo
    · rename_i hs1 hgob
      have hres := chkStateU2GoB_extract lB lC y [] hs hs1 (by simpa using hgob)
      simpa using hres
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, chkStateU2GoA] at hgo
    split at hgo
    · cases hgo
    · rename_i hs1 _
      have hpre : (u.toNat, wireKM u.toNat) :: preA.map (fun w => (w.toNat, wireKM w.toNat)) =
          (u :: preA).map (fun w => (w.toNat, wireKM w.toNat)) := rfl
      have hkpre : preA.foldl (fun acc w => acc ||| wireKM w.toNat) 0 ||| wireKM u.toNat =
          (u :: preA).foldl (fun acc w => acc ||| wireKM w.toNat) 0 := (foldl_or_cons u preA).symm
      rw [hpre, hkpre] at hgo
      have hrec := ih (u :: preA) hs1 hgo
      have hreq : (us.reverse ++ (u :: preA)) ++ lB.reverse ++ lC = ((u :: us).reverse ++ preA) ++ lB.reverse ++ lC := by
        simp [List.reverse_cons, List.append_assoc]
      simpa only [hreq] using hrec

theorem keep_perm {α : Type} (b : Bool) (x : α) {xs ys : List α} (p : xs.Perm ys) :
    (keep b x xs).Perm (keep b x ys) := by
  cases b
  · exact p
  · exact .cons x p

theorem keep_swap {α : Type} (ka kb : Bool) (x y : α) (r : List α) :
    (keep ka x (keep kb y r)).Perm (keep kb y (keep ka x r)) := by
  cases ka <;> cases kb
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · exact .swap y x r

theorem chkStateU2H_sound {nxt : BH} {a : Nat} {S : List W} {hw : List Nat}
    (hnxt : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) nxt = true → ¬ ReachU2 TU2 a T)
    (hn0 : allNorm0 S) (hchk : chkStateU2H nxt (a + 1) (S.map BitVec.toNat) hw = true) :
    ¬ ReachU2 TU2 (a + 1) S := by
  intro hR
  unfold chkStateU2H at hchk
  have hpairs : (S.map BitVec.toNat).map (fun w => (w, wireKM w)) = S.map (fun w : W => (w.toNat, wireKM w.toNat)) := by
    rw [List.map_map]; rfl
  rw [hpairs] at hchk
  obtain ⟨hs', hgo⟩ := Option.isSome_iff_exists.mp hchk
  cases hR with
  | @step _ _ r0 x y d kx ky hd hp _ _ hne hzn hzmem _ _ _ htl =>
    have hxS : x ∈ S := hp.mem_iff.mp (.head _)
    have hyS : y ∈ S := hp.mem_iff.mp (.tail _ (.head _))
    rcases list_split_pair S hxS hyS hne with ⟨lA, lB, lC, hS⟩ | ⟨lA, lB, lC, hS⟩
    · have hgo' : chkStateU2GoA nxt (a + 1) (S.map BitVec.toNat)
          (([] : List W).map (fun w : W => (w.toNat, wireKM w.toNat)))
          (([] : List W).foldl (fun acc w => acc ||| wireKM w.toNat) 0)
          (0, 0, hw) ((lA ++ x :: lB ++ y :: lC).map (fun w : W => (w.toNat, wireKM w.toNat))) = some hs' := by
        simpa [← hS] using hgo
      obtain ⟨h1, h2, hchild⟩ := chkStateU2GoA_extract lA lB lC x y [] (0, 0, hw) hs' hgo' d hd kx ky hzn hzmem
      let rest := (lA.reverse ++ []) ++ lB.reverse ++ lC
      have hrest_perm : rest.Perm r0 := by
        have h1p : (x :: y :: (lA ++ lB ++ lC)).Perm S := by
          rw [hS]
          have p1 : (x :: (lA ++ (lB ++ y :: lC))).Perm (lA ++ x :: lB ++ y :: lC) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := lA) (l₂ := lB ++ y :: lC) (a := x)).symm
          have p2 : (y :: (lA ++ lB ++ lC)).Perm (lA ++ (lB ++ y :: lC)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := lA ++ lB) (l₂ := lC) (a := y)).symm
          exact (List.Perm.cons x p2).trans p1
        have h2p : (lA ++ lB ++ lC).Perm r0 :=
          (List.perm_cons y).mp ((List.perm_cons x).mp (h1p.trans hp.symm))
        have h3p : rest.Perm (lA ++ lB ++ lC) := by
          simp only [rest, List.append_nil]
          exact ((lA.reverse_perm.append lB.reverse_perm).append (.refl lC))
        exact h3p.trans h2p
      have hchild_perm : (norm0 (u2op d x y) :: keep kx x (keep ky y rest)).Perm
          (norm0 (u2op d x y) :: keep kx x (keep ky y r0)) :=
        .cons _ (keep_perm kx x (keep_perm ky y hrest_perm))
      have hRchild := reachU2_perm hchild_perm.symm htl
      have hn0c : allNorm0 (norm0 (u2op d x y) :: keep kx x (keep ky y rest)) := fun w hw => by
        rcases List.mem_cons.mp hw with he | hrest
        · rw [he]; exact norm0_getLsbD_zero _
        · rcases keep_mem hrest with he | h1m
          · rw [he]; exact hn0 x hxS
          · rcases keep_mem h1m with he | h2m
            · rw [he]; exact hn0 y hyS
            · exact hn0 w (hp.mem_iff.mp (.tail _ (.tail _ (hrest_perm.mem_iff.mp h2m))))
      change chkChildU2H nxt ((norm0 (u2op d x y) :: keep kx x (keep ky y rest)).map BitVec.toNat) a
        ((norm0 (u2op d x y) :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 at hchild
      exact chkChildU2H_sound hnxt hn0c hchild hRchild
    · have hgo' : chkStateU2GoA nxt (a + 1) (S.map BitVec.toNat)
          (([] : List W).map (fun w : W => (w.toNat, wireKM w.toNat)))
          (([] : List W).foldl (fun acc w => acc ||| wireKM w.toNat) 0)
          (0, 0, hw) ((lA ++ y :: lB ++ x :: lC).map (fun w : W => (w.toNat, wireKM w.toNat))) = some hs' := by
        simpa [← hS] using hgo
      let d' := if d = 1 then 2 else if d = 2 then 1 else d
      have hd' : d' < 4 := by dsimp [d']; split <;> (try split) <;> omega
      have hswap : u2op d x y = u2op d' y x := by
        dsimp [d']
        have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> simp [u2op, BitVec.and_comm, BitVec.or_comm]
      obtain ⟨h1, h2, hchild⟩ := chkStateU2GoA_extract lA lB lC y x [] (0, 0, hw) hs' hgo' d' hd' ky kx
        (hswap ▸ hzn) (hswap ▸ hzmem)
      let rest := (lA.reverse ++ []) ++ lB.reverse ++ lC
      have hrest_perm : rest.Perm r0 := by
        have h1p : (y :: x :: (lA ++ lB ++ lC)).Perm S := by
          rw [hS]
          have p1 : (y :: (lA ++ (lB ++ x :: lC))).Perm (lA ++ y :: lB ++ x :: lC) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := lA) (l₂ := lB ++ x :: lC) (a := y)).symm
          have p2 : (x :: (lA ++ lB ++ lC)).Perm (lA ++ (lB ++ x :: lC)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := lA ++ lB) (l₂ := lC) (a := x)).symm
          exact (List.Perm.cons y p2).trans p1
        have h2p : (lA ++ lB ++ lC).Perm r0 :=
          (List.perm_cons y).mp ((List.perm_cons x).mp (((List.Perm.swap y x _).trans h1p).trans hp.symm))
        have h3p : rest.Perm (lA ++ lB ++ lC) := by
          simp only [rest, List.append_nil]
          exact ((lA.reverse_perm.append lB.reverse_perm).append (.refl lC))
        exact h3p.trans h2p
      have hchild_perm : (norm0 (u2op d' y x) :: keep ky y (keep kx x rest)).Perm
          (norm0 (u2op d x y) :: keep kx x (keep ky y r0)) := by
        rw [← hswap]
        exact .cons _ ((keep_swap ky kx y x rest).trans (keep_perm kx x (keep_perm ky y hrest_perm)))
      have hRchild := reachU2_perm hchild_perm.symm htl
      have hn0c : allNorm0 (norm0 (u2op d' y x) :: keep ky y (keep kx x rest)) := fun w hw => by
        rcases List.mem_cons.mp hw with he | hrest
        · rw [he]; exact norm0_getLsbD_zero _
        · rcases keep_mem hrest with he | h1m
          · rw [he]; exact hn0 y hyS
          · rcases keep_mem h1m with he | h2m
            · rw [he]; exact hn0 x hxS
            · exact hn0 w (hp.mem_iff.mp (.tail _ (.tail _ (hrest_perm.mem_iff.mp h2m))))
      change chkChildU2H nxt ((norm0 (u2op d' y x) :: keep ky y (keep kx x rest)).map BitVec.toNat) a
        ((norm0 (u2op d' y x) :: keep ky y (keep kx x rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 at hchild
      exact chkChildU2H_sound hnxt hn0c hchild hRchild

theorem chkStateB2H_sound {nxtN nxtA : BH} {a n : Nat} {S : List W} {hw : List Nat}
    (hnxtN : ∀ n0, n = n0 + 1 → ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) nxtN = true → ¬ ReachB2 T0 (a + 1) n0 T)
    (hnxtA : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) nxtA = true → ¬ ReachB2 T0 a n T)
    (hchk : chkStateB2H nxtN nxtA (a + 1) n (S.map BitVec.toNat) hw = true) :
    ¬ ReachB2 T0 (a + 1) n S := by
  intro hR
  unfold chkStateB2H at hchk
  have hpairs : (S.map BitVec.toNat).map (fun w => (w, wireKM w)) = S.map (fun w : W => (w.toNat, wireKM w.toNat)) := by
    rw [List.map_map]; rfl
  dsimp only at hchk
  rw [hpairs] at hchk
  cases hN : (if n == 0 then some ((0, 0, hw) : HS)
      else chkStateB2GoN nxtN (a + 1) n (S.map BitVec.toNat) [] 0 (0, 0, hw) (S.map (fun w : W => (w.toNat, wireKM w.toNat)))) with
  | none => rw [hN] at hchk; cases hchk
  | some hs1 =>
    rw [hN] at hchk
    obtain ⟨hs', hgoA⟩ := Option.isSome_iff_exists.mp hchk
    cases hR with
    | @notStep _ n0 _ r0 x kx hp hx hzmem _ _ htl =>
      have hne0 : (n0 + 1 == 0) = false := by simp
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hN
      have hxS : x ∈ S := hp.mem_iff.mp (.head _)
      obtain ⟨l1, l2, hS⟩ := List.append_of_mem hxS
      have hN' : chkStateB2GoN nxtN (a + 1) (n0 + 1) (S.map BitVec.toNat)
          (([] : List W).map (fun w : W => (w.toNat, wireKM w.toNat)))
          (([] : List W).foldl (fun acc w => acc ||| wireKM w.toNat) 0)
          (0, 0, hw) ((l1 ++ x :: l2).map (fun w : W => (w.toNat, wireKM w.toNat))) = some hs1 := by
        simpa [← hS] using hN
      have hzn : nonConst (~~~x) := ⟨fun e => hx.2 (by have := congrArg (~~~ ·) e; simpa [BitVec.not_not] using this),
        fun e => hx.1 (by have := congrArg (~~~ ·) e; simpa [BitVec.not_not] using this)⟩
      obtain ⟨h1, h2, hchild⟩ := chkStateB2GoN_extract l1 l2 x [] (0, 0, hw) hs1 hN' hzn hzmem kx
      let rest := l1.reverse ++ [] ++ l2
      have hrest_perm : rest.Perm r0 := by
        have h1p : (x :: (l1 ++ l2)).Perm S := by
          rw [hS]; exact (List.perm_middle (l₁ := l1) (l₂ := l2) (a := x)).symm
        have h2p : (l1 ++ l2).Perm r0 := (List.perm_cons x).mp (h1p.trans hp.symm)
        have h3p : rest.Perm (l1 ++ l2) := by
          simp only [rest, List.append_nil]
          exact l1.reverse_perm.append (.refl l2)
        exact h3p.trans h2p
      have hchild_perm : (~~~x :: keep kx x rest).Perm (~~~x :: keep kx x r0) :=
        .cons _ (keep_perm kx x hrest_perm)
      have hRchild := reachB2_perm hchild_perm.symm htl
      change chkChildB2H nxtN ((~~~x :: keep kx x rest).map BitVec.toNat) (a + 1) n0
        ((~~~x :: keep kx x rest).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 at hchild
      exact chkChildB2H_sound (hnxtN n0 rfl) hchild hRchild
    | @binStep _ _ _ r0 x y isOr kx ky hp _ _ hne hzn hzmem _ _ _ htl =>
      have hxS : x ∈ S := hp.mem_iff.mp (.head _)
      have hyS : y ∈ S := hp.mem_iff.mp (.tail _ (.head _))
      rcases list_split_pair S hxS hyS hne with ⟨lA, lB, lC, hS⟩ | ⟨lA, lB, lC, hS⟩
      · have hgo' : chkStateB2GoA nxtA (a + 1) n (S.map BitVec.toNat)
            (([] : List W).map (fun w : W => (w.toNat, wireKM w.toNat)))
            (([] : List W).foldl (fun acc w => acc ||| wireKM w.toNat) 0)
            hs1 ((lA ++ x :: lB ++ y :: lC).map (fun w : W => (w.toNat, wireKM w.toNat))) = some hs' := by
          simpa [← hS] using hgoA
        obtain ⟨h1, h2, hchild⟩ := chkStateB2GoA_extract lA lB lC x y [] hs1 hs' hgo' isOr kx ky hzn hzmem
        let rest := (lA.reverse ++ []) ++ lB.reverse ++ lC
        have hrest_perm : rest.Perm r0 := by
          have h1p : (x :: y :: (lA ++ lB ++ lC)).Perm S := by
            rw [hS]
            have p1 : (x :: (lA ++ (lB ++ y :: lC))).Perm (lA ++ x :: lB ++ y :: lC) := by
              simpa [List.append_assoc] using (List.perm_middle (l₁ := lA) (l₂ := lB ++ y :: lC) (a := x)).symm
            have p2 : (y :: (lA ++ lB ++ lC)).Perm (lA ++ (lB ++ y :: lC)) := by
              simpa [List.append_assoc] using (List.perm_middle (l₁ := lA ++ lB) (l₂ := lC) (a := y)).symm
            exact (List.Perm.cons x p2).trans p1
          have h2p : (lA ++ lB ++ lC).Perm r0 :=
            (List.perm_cons y).mp ((List.perm_cons x).mp (h1p.trans hp.symm))
          have h3p : rest.Perm (lA ++ lB ++ lC) := by
            simp only [rest, List.append_nil]
            exact ((lA.reverse_perm.append lB.reverse_perm).append (.refl lC))
          exact h3p.trans h2p
        have hchild_perm : ((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y rest)).Perm
            ((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y r0)) :=
          .cons _ (keep_perm kx x (keep_perm ky y hrest_perm))
        change chkChildB2H nxtA (((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y rest)).map BitVec.toNat) a n
          (((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 at hchild
        exact chkChildB2H_sound hnxtA hchild (reachB2_perm hchild_perm.symm htl)
      · have hgo' : chkStateB2GoA nxtA (a + 1) n (S.map BitVec.toNat)
            (([] : List W).map (fun w : W => (w.toNat, wireKM w.toNat)))
            (([] : List W).foldl (fun acc w => acc ||| wireKM w.toNat) 0)
            hs1 ((lA ++ y :: lB ++ x :: lC).map (fun w : W => (w.toNat, wireKM w.toNat))) = some hs' := by
          simpa [← hS] using hgoA
        have hcomm : (if isOr then x ||| y else x &&& y) = (if isOr then y ||| x else y &&& x) := by
          cases isOr <;> simp [BitVec.and_comm, BitVec.or_comm]
        obtain ⟨h1, h2, hchild⟩ := chkStateB2GoA_extract lA lB lC y x [] hs1 hs' hgo' isOr ky kx
          (hcomm ▸ hzn) (hcomm ▸ hzmem)
        let rest := (lA.reverse ++ []) ++ lB.reverse ++ lC
        have hrest_perm : rest.Perm r0 := by
          have h1p : (y :: x :: (lA ++ lB ++ lC)).Perm S := by
            rw [hS]
            have p1 : (y :: (lA ++ (lB ++ x :: lC))).Perm (lA ++ y :: lB ++ x :: lC) := by
              simpa [List.append_assoc] using (List.perm_middle (l₁ := lA) (l₂ := lB ++ x :: lC) (a := y)).symm
            have p2 : (x :: (lA ++ lB ++ lC)).Perm (lA ++ (lB ++ x :: lC)) := by
              simpa [List.append_assoc] using (List.perm_middle (l₁ := lA ++ lB) (l₂ := lC) (a := x)).symm
            exact (List.Perm.cons y p2).trans p1
          have h2p : (lA ++ lB ++ lC).Perm r0 :=
            (List.perm_cons y).mp ((List.perm_cons x).mp (((List.Perm.swap y x _).trans h1p).trans hp.symm))
          have h3p : rest.Perm (lA ++ lB ++ lC) := by
            simp only [rest, List.append_nil]
            exact ((lA.reverse_perm.append lB.reverse_perm).append (.refl lC))
          exact h3p.trans h2p
        have hchild_perm : ((if isOr then y ||| x else y &&& x) :: keep ky y (keep kx x rest)).Perm
            ((if isOr then x ||| y else x &&& y) :: keep kx x (keep ky y r0)) := by
          rw [← hcomm]
          exact .cons _ ((keep_swap ky kx y x rest).trans (keep_perm kx x (keep_perm ky y hrest_perm)))
        change chkChildB2H nxtA (((if isOr then y ||| x else y &&& x) :: keep ky y (keep kx x rest)).map BitVec.toNat) a n
          (((if isOr then y ||| x else y &&& x) :: keep ky y (keep kx x rest)).foldl (fun acc w => acc ||| wireKM w.toNat) 0) h1 = some h2 at hchild
        exact chkChildB2H_sound hnxtA hchild (reachB2_perm hchild_perm.symm htl)

theorem bAllH_sound_U2 {cur nxt : BH} {a : Nat}
    (hnxt : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) nxt = true → ¬ ReachU2 TU2 a T)
    (hall : bAllH (chkStateU2H nxt (a + 1)) cur = true) :
    ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) cur = true → ¬ ReachU2 TU2 (a + 1) T := fun T hn0 _ hmem => by
  obtain ⟨hw, hchk⟩ := bAllH_of_bMemH hall hmem
  exact chkStateU2H_sound hnxt hn0 hchk

theorem bAllH_sound_B2 {cur nxtN nxtA : BH} {a n : Nat}
    (hnxtN : ∀ n0, n = n0 + 1 → ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) nxtN = true → ¬ ReachB2 T0 (a + 1) n0 T)
    (hnxtA : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) nxtA = true → ¬ ReachB2 T0 a n T)
    (hall : bAllH (chkStateB2H nxtN nxtA (a + 1) n) cur = true) :
    ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) cur = true → ¬ ReachB2 T0 (a + 1) n T := fun T _ hmem => by
  obtain ⟨hw, hchk⟩ := bAllH_of_bMemH hall hmem
  exact chkStateB2H_sound hnxtN hnxtA hchk

theorem empty_sound_U2 (a : Nat) :
    ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) BH.e = true → ¬ ReachU2 TU2 a T :=
  fun _ _ _ h => by cases h

theorem empty_sound_B2 (a n : Nat) :
    ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) BH.e = true → ¬ ReachB2 T0 a n T :=
  fun _ _ h => by cases h

theorem bAllH_n_split {f : List Nat → List Nat → Bool} {v h : List Nat} {a b : BH}
    (hv : f v h = true) (ha : bAllH f a = true) (hb : bAllH f b = true) :
    bAllH f (BH.n v h a b) = true := by
  simp only [bAllH, hv, ha, hb, Bool.and_true]

abbrev E := BH.e
abbrev L := BH.l
abbrev N := BH.n
abbrev A : Nat := 52428
abbrev B : Nat := 43690
abbrev C : Nat := 61680
abbrev D : Nat := 65280
abbrev F : Nat := 65520
abbrev G : Nat := 34952
abbrev H : Nat := 61166
abbrev I : Nat := 64250
abbrev J : Nat := 41120
abbrev K : Nat := 65484
abbrev M : Nat := 65450
abbrev O : Nat := 43680
abbrev P : Nat := 65440
abbrev Q : Nat := 64764
abbrev R : Nat := 64240
abbrev S : Nat := 61440
abbrev U : Nat := 43176
abbrev V : Nat := 63736
abbrev X : Nat := 65530
abbrev Y : Nat := 170
abbrev Z : Nat := 65278
def u2_4 : BH := (N [B,64752,K] [] (L [B,C,62412] []) E)
theorem u2_4_ok : bAllH (chkStateU2H E 4) u2_4 = true := by decide +kernel
theorem u2_4_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_4 = true → ¬ ReachU2 TU2 4 T := bAllH_sound_U2 (empty_sound_U2 3) u2_4_ok
def u2_5 : BH := (N [G,H,C,D] [407938959795366219,11622192586763627] (N [13260,B,52224,C] [] (N [Y,A,R,D] [223146133134026025,223146097665875175] (N [160,A,I,D] [260332715926330599,260337113943515400] (L [B,64752,K] []) (L [Y,A,C,62720] [223146133134026025,223146097665875175])) (N [12336,B,A,65472] [368423505003519207,8135534810736970] (L [12336,B,52236,D] [296365910963494119,8135534810734856]) (L [12528,B,52224,K] []))) (N [26214,G,C,D] [371910166101535082,371910162776405322,10570] (N [13260,B,C,D] [223146133134059850,223146097665875175,202950] (L [13260,B,A,C] [296401059866552650,260372332779220298,269544]) (L [13260,B,C,K] [])) (N [26214,H,C,D] [481123557651687754,373036097044065643,11595] (L [26214,B,C,D] [696595262519716171,382043574507058794,648456810]) E))) (N [B,A,C,65504] [260351407594780013,260337118238448871,236775] (N [B,A,61600,F] [224273098192893357,260477851431836903,242457831] (N [J,A,I,P] [260352513555012839,260337113983366375,231] (L [J,A,I,D] [260337113944530151,260337149411564771,236775]) (L [O,A,C,M] [259176029630995687,334719075562528007,236775])) (N [B,A,C,65408] [260337113943583050,260337113943481575] (L [B,A,C,65312] [260337113943616875,260337113943481575]) (L [B,A,C,P] [692541940682896813,260337113943481575,7576807]))) (N [B,Q,K,F] [] (N [B,C,64752,K] [] (L [B,A,R,M] [297491952707153226,369550503310532839,8865949033]) (L [B,C,Q,65472] [])) (N [B,A,I,K,F] [260337152598266087,7943751999786] (L [G,H,C,D,F] [409064859702208843,372015715927305578,10666]) E))))
theorem u2_5_ok : bAllH (chkStateU2H u2_4 5) u2_5 = true := by decide +kernel
theorem u2_5_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_5 = true → ¬ ReachU2 TU2 5 T := bAllH_sound_U2 u2_4_s u2_5_ok
def u2_6 : BH := (N [32896,B,A,C,D] [260301929571491059,371906757602285767,260337113943481578,7944858213607] (N [240,B,A,C,F] [261463013851372775,483482963332503750,260337113944530151,6973351020175591] (N [Y,2570,A,C,D] [334717942731316456,333556893913193705,225433152787849480,261464114436775174,7576808] (N [34,B,A,C,D] [332466245026030890,334721382062794024,334719146498762025,9741609] (N [B,A,C,P] [38393935692248525,262595517271483638,7576809] (N [J,A,I,D] [255825833702634727,332465118641356899,269575] (L [G,H,C,D] [479996557155201024,366493128011118]) E) (L [10,B,A,C,D] [297633752056863975,333534227633283336,261464182116032775,7944859263208])) (N [136,B,A,C,D] [332466245025998123,334720281477424424,334719146498762025,9741609] (L [48,B,A,C,D] [260338227426335975,260341619464838375,260337113943481575,7758650599]) (L [160,B,A,C,D] [260477954511052008,260555029846655207,260337114345905383,8135534810733799]))) (N [Y,B,A,C,M] [334719146498660550,335082339566819625,334719143173727529,9975407913] (N [Y,43520,A,C,D] [260337184879614150,223146097665841350,260337078475364550,212808702150] (N [Y,21760,A,C,D] [260337184879614150,223146097665841350,223146133133924550,207820998] (L [Y,21760,B,A,C] [264948533321472198,223146097668005128,261463154647832774,276045063]) E) (L [Y,B,A,C,D] [262731955564746950,407793684603707655,223146168568520042,223146099849009350,6342])) (N [238,B,A,C,D] [334715850108216614,333591046492826918,334719148681930025,406776740536690025,9975407913] (L [Y,A,C,I,D] [260373399967409449,297492911522815208,296402230280691976,289386547880167]) (L [240,12336,B,A,D] [260337079550156007,260337114036804839,259211248832584935,260481290626899143,242457831])))) (N [8874,B,A,C,D] [264984857105701062,223146099881517319,297496315353700550,261461878870581511,6809878468808] (N [8738,17476,B,C,D] [376520449391709824,372019014462188875,382043574507058506,648456810] (N [4112,B,A,C,D] [260301929571523828,260341653858131143,260337113943481575,7758650599] (N [250,B,A,C,D] [298655129603906822,297490746790125832,261464127769780488,261464114436807944,7792237800] (L [240,B,A,I,D] [296367045907553888,268437422298374408,300905829908094183,296331825061829896]) E) (L [8224,B,A,C,D] [260301929571523827,409096638900181191,260337113943481579,7944858213607])) (N [8738,B,A,C,D] [404594276596820298,371944243374397800,373040568205683306,373036062684326219,11] (L [8738,G,A,C,D] [409101144649182534,371910162776402250,371910162776402250,10570]) (L [8738,B,H,C,D] [409101179048799840,412587833773370731,409101179054042475,11627]))) (N [12528,B,52224,A,D] [260337078475398375,223146097665841350,223146097665976650,6809878468806] (N [12336,B,A,D,F] [259176030751923431,373032657743977703,260337114010590443,260337182663023847,231] (N [12336,B,A,C,D] [260338227426335975,407830000666122471,260337113943481706,260337113943481671,7399] (L [12336,B,49344,A,D] [260340412477316327,263823768394374375,8135534810832103,7758650599]) E) (L [12336,B,C,Q,D] [260338179095370983,261499332093779175,260337113943514343,236775])) (N [13104,B,A,C,D] [260338227426335975,224308282531224775,260337118343404775,260337113943481575,7758650599] (L [12850,B,A,C,D] [261499449269132651,228883351559446795,477851442417610024,297531428859817224,9182920322315]) (L [28784,B,A,C,D] [260337115029806311,224308282564780266,260759332958051559,260337217022696679,7944858213607]))))) (N [B,A,H,C,D] [479996553867906368,371946482094651822,404594276562184555,407973040393361768,362] (N [41634,B,A,C,D] [268362560047390984,232261051282071821,297710720221788456,297704132623737101,8867031306] (N [J,B,A,C,P] [267099110454304353,483482998799572194,260337126821043431,260337113943481575] (N [34986,B,A,C,D] [264984857038624966,223146099881517319,297496349714487494,261461878870581511,6809878468808] (N [G,B,H,C,D] [375393425589022059,483700914807712074,519729605837662836,679955979938155] (L [G,B,A,C,D] [368530260811393355,371909058968754504,372019120737419594,371910162776402250,330]) E) (L [J,B,A,C,D] [260477954511052008,252455779162101991,252455814803404007,260337113943481587,242457831])) (N [J,A,C,I,D] [260338076016155879,261463013845081319,260337149411565799,260337113943481576,7399] (L [J,B,A,I,D] [274284288146645256,520637709007703283,262659282501581229,262591114090292519,8424]) (L [41130,B,A,C,D] [262731955564746950,223146099881517319,296510087611226310,223146097665908968,223146097667973350,6]))) (N [B,45232,A,C,D] [480102014503854311,260337113957113063,260301929572444391,260337217022696647,7944858213607] (N [B,43758,A,C,D] [345980380092114217,228955920433194324,228849304277855594,373000842843989290,9975407945] (N [O,B,A,C,D] [260477954511052008,259211178603158727,706615689283344615,260350301640563955,260337114345905383,7758650599] (L [U,B,A,C,D] [264988155509547272,231135151375229197,297707459168351528,297633866958774541,8867032331]) E) (L [B,43770,A,C,D] [260372306040626407,297633752055816424,225469367950975240,261464114469216519,7979251507432])) (N [B,A,57568,C,D] [274973813806314861,260337113957113063,264840713575046376,224308282564779239,8135534810504422] (L [B,47802,A,C,D] [728716017256537319,411315522388611303,296380238977578315,267094781095877844,8592945608631531]) (L [B,A,60138,C,D] [728711475428145482,299851431611191527,262595514055637354,332373851633884393,7944860376265])))) (N [B,A,C,D,X] [296401129728266867,369550505493634279,296365912070922504,8659208] (N [B,A,C,V,D] [303157629760743850,299779930034806024,297527030711591176,297528130221121800,9079770849480] (N [B,A,C,62194,D] [304283529668572525,297528130221120776,297531428754956555,297528130221121800,9079770849480] (N [B,A,C,61690,D] [295275230863708787,298618844682099942,297529229733797127,296367011582450951,9078697106631] (L [B,A,61488,C,D] [274973825617471850,259210114525011175,260337117164708071,260301929537838311,7758650599]) E) (L [B,A,C,62448,D] [260338213455243626,260300794627333352,261463014924067047,223146097665841350,6809878468806])) (N [B,A,C,I,D] [260373410704995789,261464147756293351,261464148930732360,259212313581854984,277059848] (L [B,A,C,R,D] [261463014924200298,223146134207701223,296365945321101510,223147267005357287,223146097665841350,212808702150]) (L [B,A,C,Z,D] [297704052081667435,297531428756005128,225470536183193864,8866963720]))) (N [8738,B,A,C,D,F] [405617784378469706,300869650247522598,418072091103042920,409101462798970478,479996657987333450,11] (N [B,C,Q,D,K] [] (L [B,A,C,M,F] [729661523063624307,260374510216353992,334895067014930664,332394709895061737,261533451078015240,263]) (L [Y,B,A,C,Q,D] [298652929645389031,333556928319070473,332466176284445960,295274131384147176])) (N [B,A,H,C,D,F] [707474651942866240,407940094775120531,226529365980324075,264877134897784166,371913495705559399,365] (L [G,B,A,C,D,F] [369587887847844171,299743715979893030,360651161493282120,371920377593810355,371913461311285578,333]) (L [B,A,C,I,D,K] [731386621340165353,296365980756844873,295276294973694216,297528131328452870,271624]))))))
theorem u2_6_ok : bAllH (chkStateU2H u2_5 6) u2_6 = true := by decide +kernel
theorem u2_6_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_6 = true → ¬ ReachU2 TU2 6 T := bAllH_sound_U2 u2_5_s u2_6_ok
def u2_7 : BH := (N [G,B,A,C,D] [468727648414157824,684900436968544672,696595159999119682,479996553937103466,10] (N [240,B,A,C,D] [252450343908247776,519251176095746307,223146159972294093,223146097728782599,6297798] (N [Y,B,A,C,D] [22610469865920710,706150563654476809,223146572373829268,223146091347220486,6342] (L [B,A,C,D] [223145887038179328,223146097665704034]) E) (N [12336,B,A,C,D] [84445448690172128,411201103309543648,252526252563045741,252458015770293347,7175] (L [8738,B,A,C,D] [507043464010025984,684935655733959104,418120584706158594,412478878774573523,0]) E)) (N [B,A,C,I,D] [723111070596223702,802436858071240770,290772470665959496,295268633557599264,268704000] (N [B,A,H,C,D] [526994413882048576,520552806919557591,396810929346817387,517176569614408032,11] (L [J,B,A,C,D] [86779065824988193,36278598994467042,249144020514016,332606020439547584,242457895]) E) (L [B,A,C,D,F] [223210998984607744,288479140892573894,218642498102460679,223146162117675234,217709952571584])))
theorem u2_7_ok : bAllH (chkStateU2H u2_6 7) u2_7 = true := by decide +kernel
theorem u2_7_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_7 = true → ¬ ReachU2 TU2 7 T := bAllH_sound_U2 u2_6_s u2_7_ok
def u2_8 : BH := (L [B,A,C,D] [42790795710826496,6762106105954402])
theorem u2_8_ok : bAllH (chkStateU2H u2_7 8) u2_8 = true := by decide +kernel
theorem u2_8_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_8 = true → ¬ ReachU2 TU2 8 T := bAllH_sound_U2 u2_7_s u2_8_ok

def b2_4_1 : BH := (N [G,65264,65518] [399477194231940] (L [G,65262,F] [399477194231940]) (L [O,A,64716,X] [297491704464937092]))
theorem b2_4_1_ok : bAllH (chkStateB2H E E 4 1) b2_4_1 = true := by decide +kernel
theorem b2_4_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_4_1 = true → ¬ ReachB2 T0 4 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 4 0)) (empty_sound_B2 3 1) b2_4_1_ok
def b2_5_1 : BH := (N [B,A,65264,65518] [382032054013005956,12192141931] (N [B,A,61600,F] [188497116803502212,254239757802693] (N [G,C,65262,D] [371909949967700100,11349897783659] (N [G,H,C,D] [371909949967700100,346368363] (N [G,57568,Z,D] [409173498544656516,12192230443] (N [G,B,64752,K] [479993042489708676,10824013] (L [G,B,64716,F] [371906651432816772,354992606528]) E) (L [G,H,S,F] [371909949967700100,390115688778])) (N [G,H,C,P] [483482892396269700,14410003885] (L [G,H,C,65408] [371909949967700100,11083789738]) (L [G,H,C,65504] [483482892396269700,472083858884013]))) (N [O,A,C,M] [188279413501202564,7947072806117] (N [43168,A,65274,D] [260337007539130500,248283111687] (L [43168,A,I,D] [188279413501202564,7944859294949]) (L [O,A,S,X] [188279413501202564,283702959333])) (N [O,A,R,M] [258085207725445252,242535655] (L [O,A,64170,F] [258085207725445252,242458227]) (L [B,A,61568,F] [188388265152352388,254234389093573])))) (N [B,A,64160,F] [188609266989535364,260477864247532741,7] (N [B,A,C,65504] [728858703343784068,254235467029735] (N [B,A,C,65408] [260445859190280324,248276819175] (L [B,A,61664,F] [728858703343784068,248281013479]) (L [B,A,C,P] [188497116803502212,8135534810734181])) (N [B,A,63728,65416] [479820419164147844,11349797448013] (L [B,A,63624,F] [371734028107255940,263823634357098661,330]) (L [B,A,V,P] [483201417419559044,303303870316301477]))) (N [B,A,R,M] [402309247452450948,289491809211623] (N [B,A,64234,F] [268327158538178692,324606361970983] (L [B,A,64200,F] [732197920157339780,9367025514521290]) (L [B,A,R,P] [188609266989535364,260337112800534117,231])) (N [B,A,I,65504] [268436010189328516,10146036430119] (L [B,A,R,65472] [260445859190280324,254235465981575]) (L [B,A,65262,F] [382032054013005956,390015046251]))))) (N [B,A,R,M,K] [191548261570580612,299817344470132903,311732487] (N [O,A,I,K,F] [260228155887980676,7758684391] (N [G,H,C,65416,F] [371692246665400452,11622192605670730] (N [G,H,C,65264,D] [371692246665400452,371945485695822154,330] (L [G,B,Q,K,F] [404343343963836548,363193518336331]) (L [G,H,C,D,65528] [427987242007531652])) (N [O,A,C,Q,M] [185918762036367492,284817530087] (L [O,B,A,64716,F] [260228155887980676,273840641450286439,7]) (L [O,A,I,M,F] [188170561850052740,260337113943482664]))) (N [B,A,64170,F,65532] [191548261570580612,368252013344214183,9020007] (N [B,A,V,M,F] [185918762036367492,475424889653972229,392] (L [B,A,V,65416,F] [330033950112223364,371910162776335976,330]) (L [B,A,64170,Q,F] [191548261570580612,303125639761933581,8592653])) (N [B,A,R,Q,M] [191548261570580612,693773425863576743,8] (L [B,A,64234,K,F] [371692246665400452,260410853166392649,9]) (L [B,A,R,65276,M] [191548261570580612,696076902723767463,8])))) (N [O,B,A,I,K,F] [277226782820798596] (N [G,B,A,I,K,F] [364434556063876] (N [B,A,R,K,F] [333411649832751236,8135534810733832] (L [B,A,R,M,F] [191548261570580612,333553524517639335,9044369841415]) (L [B,A,64248,K,F] [333411649832751236,10425784315748680])) (N [G,H,C,D,F,65528] [354473349252] (L [G,61152,H,C,D,F] [409206799573586052]) (L [U,B,A,Q,M,F] [455405080708]))) (N [B,A,61162,C,K,F] [333521710517194884,7399] (N [B,A,60138,Q,D,F] [296401029732372612,236777] (L [O,B,A,Q,K,F] [260374531594653828,7]) (L [B,A,61162,C,D,65532] [10002130714890372])) (N [B,A,H,C,65416,F] [337016989262418052,10588] (L [B,A,H,C,D,65528] [10003745622593668]) (L [B,A,64200,I,K,F] [8728481924]))))))
theorem b2_5_1_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1 = true := by decide +kernel
theorem b2_5_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_5_1 = true → ¬ ReachB2 T0 5 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 5 0)) b2_4_1_s b2_5_1_ok
def b2_6_1 : BH := (N [B,A,61600,M,F] [706084518997659780,478585842732045479,10212603045161] (N [J,B,A,I,P] [273738954770092164,519362262471194044,302375] (N [G,B,A,C,P] [476400938001764484,490224313097958816,483483218253296749,13] (N [32896,B,A,C,65408] [371692246665400452,254235462835431] (N [B,A,C,65504] [8388316080771204,254304378397942] (N [B,A,C,65408] [801018551963095172,248344124711] (N [B,A,61600,F] [188532301175591044,324804998843589] (L [O,A,C,M] [189018285315068036,10146424265733]) E) (L [B,A,C,P] [188532301175591044,8137740278552613])) (N [32896,G,H,C,D] [371692246665400452,375393415607953728,10570] (N [B,A,R,M] [726876283878903940,725285782296160] (L [B,A,64170,F] [726876283878903940,741968128824186464]) E) (L [32896,B,A,C,D] [259102255981138052,260337114047290592,236775]))) (N [G,J,H,C,D] [479778637722292356,489781111134008749,14410003885] (N [34944,B,A,C,D] [260228155887980676,371801197203659974,254235462835431] (N [32896,B,A,V,D] [47433073494724740,371910269071599946,338250] (L [32896,B,A,C,P] [483156337442820228,260337113943872679,7]) E) (L [G,J,A,I,D] [474149138188079236,688396994646285741,673686402477])) (N [G,B,A,C,D] [368314546944872580,483384138420001096,354681170250] (L [G,B,A,S,F] [367188647038029956,382032264671078720,371899177626085450,330]) (L [G,B,A,C,65408] [368314546944872580,382032265744820641,363193518336429])))) (N [41088,B,A,C,D] [260228155887980676,260445965587290342,248276819175] (N [G,H,C,V,D] [366062747131187332,516132109884500298,13969470506] (N [G,57568,H,C,D] [479778637722292356,469512713720477101,14683800450061] (N [G,B,C,64716,D] [366062747131187332,372226478631626922,363196729076042] (L [G,B,60652,C,D] [474149138188079236,411425555213628781,14339648947]) E) (L [G,H,S,C,D] [371692246665400452,373025067566967114,357891909995])) (N [G,H,C,D,F] [47433073494724740,373074191255404877,366481350095214] (N [G,H,C,Z,D] [483156337442820228,409101179054096747,372074] (L [G,H,C,I,D] [483156337442820228,484821256292979309,692693652]) E) (L [40960,B,A,C,P] [260228155887980676,260337524045952237,7576807]))) (N [J,B,A,C,P] [260228155887980676,260337126759380205,236775] (N [J,B,A,C,D] [260228155887980676,186245423386826987,254235462835443] (N [J,B,A,S,F] [260228155887980676,188497223200512235,254241905286757] (L [J,43520,A,C,M] [257976356074295428,188279517758069984,7947072806117]) E) (L [J,B,A,C,65408] [260228155887980676,186245423386828013,254235462835443])) (N [J,B,A,V,D] [479778637722292356,186245361325146381,290726618964243] (L [J,B,A,C,65472] [260228155887980676,798734972709215469,254235469126887]) (L [J,B,A,R,D] [260228155887980676,188714926502811883,260337126759177829,231]))))) (N [B,A,57568,I,D] [483156337442820228,483267426238698670,10387863744323019] (N [O,B,A,C,D] [260228155887980676,252454715049352427,252456226711522535,248276819187] (N [U,B,A,C,D] [479778637722292356,411421040036978027,297633689075196331] (N [43168,B,A,C,D] [260228155887980676,252454715049352427,260337526025663719,7576807] (N [43144,B,A,C,D] [371692246665400452,371909058967706950,11622192586765738] (L [J,B,A,64752,D] [260228155887980676,692900381467056363,254241905286375]) E) (L [43168,B,A,64752,D] [260228155887980676,252673517891590379,8135740969164019])) (N [U,A,C,Z,D] [408846943591207044,297528130318639368,8456] (N [U,A,C,I,D] [483156337442820228,297533624558040229,9079837958408] (L [U,A,H,C,D] [360433247596974212,409100972897774957,12192165131]) E) (L [O,B,A,S,F] [260228155887980676,8570941407992043,260329417764511335]))) (N [O,A,C,M,F] [260228155887980676,260409675268461735,8013577690345] (N [O,A,C,I,D] [260228155887980676,260334846200749221,260337113944562951,231] (N [O,B,A,C,M] [692573720115548292,800782826411235527,317076479589] (L [O,B,A,C,P] [260228155887980676,44599738426957038,260337114345905767,7]) E) (L [O,A,C,D,X] [260228155887980676,262588948116905191,7758643464])) (N [B,A,57568,C,D] [411098743404892292,404452302455558375,260329416288349415,231] (L [43688,B,A,C,D] [695951419836076164,418035701989547371,298654065594999083,8]) (L [B,A,57568,C,65504] [483156337442820228,476509896560597223,248276825319])))) (N [B,A,H,C,65504] [468519638653866116,411353057623422390,519437269685700007] (N [B,A,61152,C,D] [427987242007531652,260354706565746919,223182424533998827,254235455494375] (N [B,A,60138,C,D] [371692246665400452,268362554474634414,262659262133806317,7] (N [B,A,60096,C,D] [371692246665400452,260862611782095079,223182417020820679,254235457591527] (L [B,A,57568,Z,D] [396462044615938180,409101179057253748,381008225]) E) (L [B,A,60138,C,65472] [371692246665400452,268468107658075310,334647039297363388,231])) (N [B,A,H,C,D] [360433247596974212,404561294468265299,389073410408] (N [B,A,H,S,F] [360433247596974212,373047368441047379,405719081275431274] (L [B,A,61162,C,D] [371692246665400452,267106947810185460,8149897161481450]) E) (L [B,A,H,C,P] [468519638653866116,483490016137491891,16235713215804654]))) (N [B,A,61600,C,P] [483156337442820228,260757058678330599,260090823339056359,7] (N [B,A,S,F,X] [742113316016623748,290736823511684263,277096711] (N [B,A,S,I,F] [519185134461784196,369373517407982759,9078697074952] (L [B,A,S,C,P] [483156337442820228,260757058678330599,259211214036835559,230]) E) (L [B,A,61600,C,D] [483156337442820228,260757058664699111,8100350438776039,248269479143])) (N [B,A,61600,I,D] [483156337442820228,330141119326361029,260772314456798631,265] (L [B,A,61600,C,F] [483156337442820228,260353537898386599,7945059540391]) (L [B,A,61600,D,X] [706084518997659780,332465145845556391,7642377])))))) (N [J,B,A,Q,D,F] [148764065110560900,260408651992309095,7758650599] (N [B,A,C,65416,F] [11404276475760772,327963757791978537,10457764641187017,304423] (N [B,A,C,I,P] [483156337442820228,277293782279558597,253594977402533121,271591] (N [B,A,C,64200,D] [371692246665400452,369621905143310601,360578526045546698,311695638] (N [B,A,C,V,D] [479778637722292356,297598498965463309,297457761476944138,8] (N [B,A,C,63728,D] [407721043684364420,260300831133507815,223146097701526760,202950] (L [B,A,C,63624,D] [191548261570580612,371910019800970666,371839690952878410,353603237184]) E) (L [B,A,C,64170,F] [483156337442820228,260386521112286661,9269378285820165,282638032115])) (N [B,A,C,64248,D] [515807434741256324,299776631500284179,295276330407436616,264] (N [B,A,C,R,M] [709462218718187652,252505221764388485,345940718094914803,8845021427] (L [B,A,C,R,D] [407721043684364420,221985049928769767,223147267005357286,6650271942]) E) (L [B,A,C,I,D] [519185134461784196,297598464503827621,290518273859816]))) (N [B,A,C,Z,D] [408846943591207044,225470536183193864,8456] (N [B,A,C,65264,D] [407721043684364420,259174931226665191,223146098807774471,207820998] (N [B,A,C,65262,D] [360433247596974212,263824872309173587,406808700519787787] (L [B,A,C,I,65472] [519185134461784196,304461645144628933,9113089187111]) E) (L [B,A,C,65274,D] [735357916575568004,261499401888047347,283709251816])) (N [B,A,C,D,X] [742113316016623748,297530328169585927,231] (L [B,A,C,D,65528] [11404276475760772,297528130232656136,277094666]) (L [B,A,C,D,65534] [408846943591207044,290554814669064])))) (N [G,B,A,C,D,X] [148764065110560900,12459318746375] (N [B,A,C,65518,F] [412224643311734916,324586049484662409,319210661159] (N [B,A,C,P,65516] [519185134461784196,262661895990842535,334646509942774889] (N [B,A,C,P,K] [519185134461784196,262661895990842535,332394673688878185,9973244937] (L [B,A,C,P,M] [706084518997659780,262589325841634471,334646506723517865]) E) (L [B,A,C,P,F] [519185134461784196,262588912683226279,252458013620935719,231])) (N [G,B,A,C,Z,D] [148764065110560900,409171616517693709,362] (N [B,A,I,K,F] [504548435672830084,291722805454579329,9327440816003392] (L [B,A,I,M,F] [686944220581335172,742272199791116933,310966373547450441,278496296]) E) (L [G,B,A,C,D,65528] [148764065110560900,11632407082213641]))) (N [G,B,C,Q,D,K] [148764065110560900,371910165987175589,338250] (N [G,B,H,C,Q,D] [148764065110560900,481123588787058085,398413358544237] (N [G,B,A,C,M,F] [148764065110560900,709409016022409223,21864256246959731] (L [G,B,A,C,65416,F] [148764065110560900,706291405632648201,11622192586762867]) E) (L [G,B,H,C,D,F] [148764065110560900,706760152259865203,382089580251860595,13])) (N [J,B,A,I,D,K] [148764065110560900,695354489482487073,9274827941] (L [J,B,A,I,Q,D] [148764065110560900,294050380215918637,296402230487299239]) (L [J,B,A,I,D,F] [148764065110560900,330072477146324039,260372368140180711,8625383]))))) (N [B,A,H,C,V,D] [148764065110560900,186278619395568973,483477714048988810,10785926408] (N [O,B,A,C,K,F] [148764065110560900,252458082337234279,260337113710699808,7399] (N [U,B,A,Q,D,F] [148764065110560900,297531427849805162,9303251798472032] (N [U,B,A,C,D,F] [148764065110560900,260549387368013034,297927252945150221,277258669] (N [U,B,A,C,D,K] [148764065110560900,406781174013500714,9257102986507] (L [U,B,A,C,Z,D] [148764065110560900,297528236521562475,8659301]) E) (L [U,B,A,C,D,65532] [148764065110560900,302652662750506])) (N [O,B,A,C,D,65532] [148764065110560900,261463082569833831,288660776] (N [O,B,A,C,D,X] [148764065110560900,742222342791633991,320081346048564487,7411] (L [O,B,A,C,Q,D] [148764065110560900,261498198222445927,800524291526598055,7576805]) E) (L [O,B,A,C,M,F] [148764065110560900,692436950206061639,260337116092867817,295]))) (N [B,A,60138,C,D,65472] [148764065110560900,371871573530025130,262588913759266026,8135536960314601] (N [43688,B,A,C,D,65532] [148764065110560900,297528133441297770] (N [43688,B,A,C,D,F] [148764065110560900,260408649879657706,694971896851341587,290933443928328] (L [43688,B,A,C,Q,D] [148764065110560900,296402242130681194,297531325676801291]) E) (L [B,A,60138,C,Q,D] [148764065110560900,294367211623200077,483477707538214157,316763519240])) (N [B,A,60138,C,D,F] [148764065110560900,405648570735317162,332464423924178208,7958883998951] (L [B,A,60138,C,D,K] [148764065110560900,263647848784270506,332467346718663880]) (L [B,A,61162,C,D,F] [148764065110560900,252249154727957130,260351409722204384,242897128])))) (N [B,A,C,I,K,F] [148764065110560900,807519008727475493,332923539824517353] (N [B,A,C,64170,Q,D] [148764065110560900,186060643203454122,477848028585503045,8799887624] (N [B,A,C,V,D,65416] [148764065110560900,371874976256800165,335881297038059528,278145354] (N [B,A,H,C,65264,D] [148764065110560900,407974498814872896,297632552687344875,12450383902923] (L [B,A,H,C,R,D] [148764065110560900,408285138767170902,300869649140260202,389074426216]) E) (L [B,A,C,V,D,M] [148764065110560900,371834122355185253,295276713733011784,277095021])) (N [B,A,C,R,D,K] [148764065110560900,261465314809879815,297491809760909480,8171818693368007] (N [B,A,C,R,D,M] [148764065110560900,188279552050631850,367263521305695493,297491809760909513,297491809760909511,7] (L [B,A,C,64234,D,K] [148764065110560900,263647848784270506,335846142693909512,297]) E) (L [B,A,C,64248,D,K] [148764065110560900,9192270781915433,297565511469017352,264]))) (N [U,B,A,C,Q,D,M] [302876150345109636] (N [G,B,A,C,D,F,65528] [360649988826599556] (N [G,B,A,C,I,D,K] [481266620552056964,11584] (L [G,B,A,H,C,D,F] [720927822893420676,373673814865072759]) E) (L [G,B,A,C,D,F,X] [729839605154713732,627])) (N [B,A,61152,H,C,D,F] [517292737511428228,363] (L [O,B,A,H,C,D,F] [851864608196137092,646161684]) (L [B,A,C,64200,I,D,K] [281651208917124])))))))
theorem b2_6_1_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1 = true := by decide +kernel
theorem b2_6_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_6_1 = true → ¬ ReachB2 T0 6 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 6 0)) b2_5_1_s b2_6_1_ok
def b2_7_1 : BH := (N [J,43520,B,A,C,D] [148764065110560900,264840713563512006,260344810524869862,252469002707901664,248276819187] (N [B,A,C,64170,D] [686944220581335172,24986613945308805,7459739926135394,6650271750] (N [J,B,A,I,D] [1030343692168335492,201593450149184563,22113014483] (N [32896,B,A,C,D] [259102255981138052,476580780435537952,236839] (N [B,A,S,F] [186899526408343684,72776274679813] (L [G,H,C,D] [37154838798274692,33792]) (L [B,A,C,P] [180144126967287940,105293807653])) (N [J,B,A,C,P] [252346856540082308,476580772612355490,236839] (L [G,B,H,C,D] [814170910054551684,746015995491615347,20115]) E)) (N [B,A,60138,C,D] [795030611638227076,815175812193605812,743151340777112192,0] (N [O,B,A,C,D] [252346856540082308,36281926493111170,36299311280966880,248075263584] (L [U,B,A,C,D] [468519638653866116,15306754925953442,14651453733536188]) (L [B,A,57568,C,D] [519185134461784196,80019421883203808,252237010775214317,231])) (N [B,A,C,V,D] [14781976196288644,302937727166325152,9227144605731234,8] (L [B,A,S,C,F] [519185134461784196,225435075588658342,282664863938]) E))) (N [G,J,B,A,C,D] [148764065110560900,468839915736967392,483468914732735917,468853095931675050,472151574039987] (N [B,A,C,M,F] [828807608843505796,46478555553469609,10449758814765154,304128] (N [B,A,C,Z,D] [396462044615938180,225224348664471822,8200] (L [B,A,C,R,D] [24915075357872260,5812293577475296,223148160191601734,6650271942]) (L [B,A,C,D,X] [720721217786613892,288303262024900873,264])) (N [32896,J,B,A,C,D] [148764065110560900,260335118931165415,260350237423672544,242457831] (L [32896,G,B,A,C,D] [148764065110560900,368532555397661002,371910269086269769,338250]) E)) (N [G,B,A,C,I,D] [148764065110560900,743164961614111158,15003303326174624,704351753896372] (N [G,B,A,S,C,D] [148764065110560900,369655064417347782,362902973174850886,371899167660225875,357891909962] (L [G,B,A,H,C,D] [148764065110560900,723299775699910990,361786982854659402,11374493532589]) (L [G,B,A,C,V,D] [148764065110560900,493601899975879072,480006453065069997,11625181884101962,13])) (N [40960,J,B,A,C,D] [148764065110560900,260329421657060583,260337113955997101,231] (L [G,B,A,C,D,F] [148764065110560900,360604980015793479,70369012951264,119346063999326253,375276583912802637]) E)))) (N [B,A,57568,H,C,D] [148764065110560900,412797849959848352,409101179121153492,406844981283076128,459] (N [J,B,A,C,Q,D] [148764065110560900,483271681042197741,186098130919620773,9331803226938605] (N [J,B,A,H,C,D] [148764065110560900,468882370426482094,519512221269792179,507366037993895] (N [J,B,52224,A,C,D] [148764065110560900,264840713564560582,483278489637850342,260329417362099365,7758845159] (L [J,B,49344,A,C,D] [148764065110560900,474258096236240096,186027720086625509,260337129980605686,260337120316726496]) (L [J,B,A,60652,C,D] [148764065110560900,483271715404879269,190538636135445933,334646720396041639,231])) (N [J,B,A,C,I,D] [148764065110560900,483281574499354870,483292799460154821,298617703272586510] (L [J,B,A,S,C,D] [148764065110560900,260329417327488231,186027932692742374,267092513397052659,248269479143]) E)) (N [J,B,A,C,D,F] [148764065110560900,519294085000038631,260407482754760869,260090892058402016,7] (N [J,B,A,C,D,M] [148764065110560900,706195737278712041,332465089603226789,10457703435773229] (L [J,B,A,C,D,P] [148764065110560900,186280607758911719,260339312968834291,260337116090967271,236775]) (L [J,B,A,C,D,K] [148764065110560900,324515668859071721,324441087895964903,260546089941519655,311663849])) (N [O,B,A,C,D,F] [148764065110560900,259211178603153639,260125801330220256,260126000187408608,254227939302624] (L [U,B,A,C,Q,D] [148764065110560900,469790816141159853,9288949386620269,288526419937736101]) E))) (N [B,A,C,I,Q,D] [148764065110560900,297543514785486285,297533621330419880,297246654975975688,9079837958408] (N [B,A,H,C,D,F] [148764065110560900,32254573718536256,408803214624144020,412396410033669575,412466784034124000] (N [B,A,H,C,I,D] [148764065110560900,527119571180212288,745361834110767182,304388821200419086,726377372793492] (L [B,A,H,S,C,D] [148764065110560900,519449052894809408,223291409433963882,367439579671003467,384139625]) (L [B,A,H,C,Z,D] [148764065110560900,409101179157860704,409101179050896832,11627])) (N [B,A,61600,C,D,M] [148764065110560900,690360577189717619,262590941049230505,260409441161356713,319203550496] (L [B,A,S,C,I,D] [148764065110560900,273775393307337165,297598464403185831,9296584764301544]) E)) (N [B,A,C,I,D,F] [148764065110560900,9822116920858262,297317022713519815,261490537069281512,288485675727298758,264] (N [B,A,C,I,D,M] [148764065110560900,310930123519563362,347449291029743881,225472128274386952,298385059881460358,8] (L [B,A,C,I,Z,D] [148764065110560900,81355245040604628,297528130221121608,270600]) (L [B,A,C,I,D,K] [148764065110560900,722485972767512000,9292153526493481,9332869723529219,8867807946])) (N [B,A,C,D,F,X] [148764065110560900,252448154522492544,290772689978892551,243532040] (L [B,A,C,I,D,X] [148764065110560900,81355245040604820,297528130019795208,270593]) E)))))
theorem b2_7_1_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1 = true := by decide +kernel
theorem b2_7_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_7_1 = true → ¬ ReachB2 T0 7 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 7 0)) b2_6_1_s b2_7_1_ok
def b2_8_1 : BH := (N [B,A,S,C,D] [145277407334532,223145885058634950,211312598649026] (N [J,B,A,C,D] [145277407334532,185773484662593538,0] (L [G,B,A,C,D] [145277407334532,68754118656,103876641]) (L [B,A,H,C,D] [72202871445262468,108922552713216,34641920])) (N [B,A,C,D,F] [145277407334532,110338190904328224,216383959282583746] (L [B,A,C,I,D] [145277407334532,2322237446160549,40803237984]) E))
theorem b2_8_1_ok : bAllH (chkStateB2H E b2_7_1 8 1) b2_8_1 = true := by decide +kernel
theorem b2_8_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_8_1 = true → ¬ ReachB2 T0 8 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 8 0)) b2_7_1_s b2_8_1_ok
def b2_9_1 : BH := (L [B,A,C,D] [141872468100,103876641])
theorem b2_9_1_ok : bAllH (chkStateB2H E b2_8_1 9 1) b2_9_1 = true := by decide +kernel
theorem b2_9_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_9_1 = true → ¬ ReachB2 T0 9 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact (empty_sound_B2 9 0)) b2_8_1_s b2_9_1_ok


end PEqualNP.Outside.L_meta_133542


theorem PEqualNP.Outside.L_meta_133542 :
    (¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (35222 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10) := by
  intro ⟨C, hF, hlen, hEv⟩
  obtain ⟨a, n, han, hB2⟩ := PEqualNP.Outside.L_meta_133542.extract_B2 hF hEv
  have hlen' : a + n ≤ 10 := le_trans han hlen
  obtain ⟨a', ha', hU2⟩ := PEqualNP.Outside.L_meta_133542.reachB2_to_u2_init hB2
  have hau : 9 ≤ a' := by
    by_contra hlt
    have hn0 : PEqualNP.Outside.L_meta_133542.allNorm0 PEqualNP.Outside.L_meta_133542.initW := by
      intro w hw
      simp only [PEqualNP.Outside.L_meta_133542.initW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> decide
    have hc : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 ∨ a' = 4 ∨ a' = 5 ∨ a' = 6 ∨ a' = 7 ∨ a' = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.cutSub3_sound_U2 (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.u2_7_s _ hn0 PEqualNP.Outside.L_meta_133542.initW_nodup (by decide) hU2
    · exact PEqualNP.Outside.L_meta_133542.u2_8_s _ hn0 PEqualNP.Outside.L_meta_133542.initW_nodup (by decide) hU2
  have hnm : 1 ≤ n := by
    by_contra hlt
    have hc : n = 0 := by omega
    subst hc
    exact PEqualNP.Outside.L_meta_133542.markov0_sound (by decide) hB2
  have haeq : a = 9 := by omega
  have hneq : n = 1 := by omega
  subst haeq; subst hneq
  exact PEqualNP.Outside.L_meta_133542.b2_9_1_s _ PEqualNP.Outside.L_meta_133542.initW_nodup (by decide) hB2
