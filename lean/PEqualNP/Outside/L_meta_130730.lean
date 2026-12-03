import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130730

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W := BitVec 16

def T0 : W := BitVec.ofNat 16 27337
def TU2 : W := BitVec.ofNat 16 38198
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
    (hEv : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = (27337 : Nat).testBit (tableIndex x)) :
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
    (hEv : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = (27337 : Nat).testBit (tableIndex x)) :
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
    obtain ⟨p, q, hdpq, hiso⟩ := initW_essential w hw
    refine ⟨p, q, ?_, hiso⟩
    have h1 : TU2.getLsbD p.val = !T0.getLsbD p.val := by
      have : TU2 = ~~~T0 := by decide
      rw [this, BitVec.getLsbD_not]; simp [p.isLt]
    have h2 : TU2.getLsbD q.val = !T0.getLsbD q.val := by
      have : TU2 = ~~~T0 := by decide
      rw [this, BitVec.getLsbD_not]; simp [q.isLt]
    rw [h1, h2]; intro he; exact hdpq (by cases h1' : T0.getLsbD p.val <;> cases h2' : T0.getLsbD q.val <;> simp_all)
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

def proj3Nat (w : Nat) : Nat := (w &&& 15) ||| ((w >>> 8) &&& 240)
def proj3 (w : W) : BitVec 8 := BitVec.ofNat 8 (proj3Nat w.toNat)

theorem proj3Nat_lt (w : Nat) : proj3Nat w < 256 := by
  unfold proj3Nat
  have h1 : (w &&& 15) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have h2 : ((w >>> 8) &&& 240) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.or_lt_two_pow h1 h2

theorem proj3_toNat (w : W) : (proj3 w).toNat = proj3Nat w.toNat := by
  unfold proj3; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (proj3Nat_lt _)

theorem proj3_getLsbD (w : W) (j : Nat) (hj : j < 8) :
    (proj3 w).getLsbD j = if j < 4 then w.getLsbD j else w.getLsbD (j + 8) := by
  have hval : (proj3 w).getLsbD j = (proj3Nat w.toNat).testBit j := by
    change (proj3 w).toNat.testBit j = _; rw [proj3_toNat]
  rw [hval]; unfold proj3Nat
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, show ¬((4 : Nat) < 4) by decide, show ¬((5 : Nat) < 4) by decide, show ¬((6 : Nat) < 4) by decide, show ¬((7 : Nat) < 4) by decide, ↓reduceIte,
      show Nat.testBit 15 0 = true by decide, show Nat.testBit 15 1 = true by decide, show Nat.testBit 15 2 = true by decide, show Nat.testBit 15 3 = true by decide,
      show Nat.testBit 15 4 = false by decide, show Nat.testBit 15 5 = false by decide, show Nat.testBit 15 6 = false by decide, show Nat.testBit 15 7 = false by decide,
      show Nat.testBit 240 0 = false by decide, show Nat.testBit 240 1 = false by decide, show Nat.testBit 240 2 = false by decide, show Nat.testBit 240 3 = false by decide,
      show Nat.testBit 240 4 = true by decide, show Nat.testBit 240 5 = true by decide, show Nat.testBit 240 6 = true by decide, show Nat.testBit 240 7 = true by decide,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]

theorem proj3_and (a b : W) : proj3 (a &&& b) = proj3 a &&& proj3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, proj3_getLsbD _ j hj]
  split <;> rfl

theorem proj3_or (a b : W) : proj3 (a ||| b) = proj3 a ||| proj3 b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, proj3_getLsbD _ j hj]
  split <;> rfl

theorem proj3_not (a : W) : proj3 (~~~a) = ~~~(proj3 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and, proj3_getLsbD _ j hj]
  split
  · simp only [show j < 16 by omega, decide_true, Bool.true_and]
  · simp only [show j + 8 < 16 by omega, decide_true, Bool.true_and]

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
  have hT : proj3 T0 = BitVec.ofNat 8 105 := by decide
  have hTnc : proj3 T0 ≠ 0 ∧ proj3 T0 ≠ BitVec.allOnes 8 := by rw [hT]; decide
  obtain ⟨k, hkc, hcan⟩ := proj_reachB2 proj3 proj3_and proj3_or proj3_not hTnc hR
  obtain ⟨hlt, hall⟩ := cutSub3Go_spec a S 0 hcut
  have hk5 : k ≤ 5 := by omega
  have hcan5 : CanU2 base3 5 (proj3 T0) :=
    canU2_to_subbase (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact hall w hw) (canU2_add_k hk5 hcan)
  rw [hT] at hcan5; exact xor3_not_canU2_69 hcan5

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
  | 0 => cutSub2One 5 7 13 15 S a
  | 1 => cutSub2One 0 2 4 6 S a
  | 2 => cutSub2One 0 1 8 9 S a
  | 3 => cutSub2One 10 11 14 15 S a
  | 4 => cutSub2One 0 1 2 3 S a
  | 5 => cutSub2One 12 13 14 15 S a
  | 6 => cutSub2One 0 4 10 14 S a
  | 7 => cutSub2One 0 2 12 14 S a
  | 8 => cutSub2One 1 7 9 15 S a
  | 9 => cutSub2One 0 5 8 13 S a
  | 10 => cutSub2One 2 6 11 15 S a
  | 11 => cutSub2One 2 3 14 15 S a
  | 12 => cutSub2One 0 1 10 11 S a
  | 13 => cutSub2One 8 9 14 15 S a
  | _ => false

theorem cutSub2Idx_sound_B2 {si a n : Nat} {S : List W}
    (hcut : cutSub2Idx si (S.map BitVec.toNat) a = true) : ¬ ReachB2 T0 a n S := by
  match si with
  | 0 => exact cutSub2One_sound_B2 (p0 := ⟨5, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 1 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨6, by omega⟩) (by decide) hcut
  | 2 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 3 => exact cutSub2One_sound_B2 (p0 := ⟨10, by omega⟩) (p1 := ⟨11, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 4 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨2, by omega⟩) (p3 := ⟨3, by omega⟩) (by decide) hcut
  | 5 => exact cutSub2One_sound_B2 (p0 := ⟨12, by omega⟩) (p1 := ⟨13, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 6 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨14, by omega⟩) (by decide) hcut
  | 7 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨12, by omega⟩) (p3 := ⟨14, by omega⟩) (by decide) hcut
  | 8 => exact cutSub2One_sound_B2 (p0 := ⟨1, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 9 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨13, by omega⟩) (by decide) hcut
  | 10 => exact cutSub2One_sound_B2 (p0 := ⟨2, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨11, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 11 => exact cutSub2One_sound_B2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 12 => exact cutSub2One_sound_B2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 13 => exact cutSub2One_sound_B2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | si + 14 => simp [cutSub2Idx] at hcut

theorem cutSub2Idx_sound_U2 {si a : Nat} {S : List W}
    (hcut : cutSub2Idx si (S.map BitVec.toNat) a = true) : ¬ ReachU2 TU2 a S := by
  match si with
  | 0 => exact cutSub2One_sound_U2 (p0 := ⟨5, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨13, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 1 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨4, by omega⟩) (p3 := ⟨6, by omega⟩) (by decide) hcut
  | 2 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨9, by omega⟩) (by decide) hcut
  | 3 => exact cutSub2One_sound_U2 (p0 := ⟨10, by omega⟩) (p1 := ⟨11, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 4 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨2, by omega⟩) (p3 := ⟨3, by omega⟩) (by decide) hcut
  | 5 => exact cutSub2One_sound_U2 (p0 := ⟨12, by omega⟩) (p1 := ⟨13, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 6 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨4, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨14, by omega⟩) (by decide) hcut
  | 7 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨2, by omega⟩) (p2 := ⟨12, by omega⟩) (p3 := ⟨14, by omega⟩) (by decide) hcut
  | 8 => exact cutSub2One_sound_U2 (p0 := ⟨1, by omega⟩) (p1 := ⟨7, by omega⟩) (p2 := ⟨9, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 9 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨5, by omega⟩) (p2 := ⟨8, by omega⟩) (p3 := ⟨13, by omega⟩) (by decide) hcut
  | 10 => exact cutSub2One_sound_U2 (p0 := ⟨2, by omega⟩) (p1 := ⟨6, by omega⟩) (p2 := ⟨11, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 11 => exact cutSub2One_sound_U2 (p0 := ⟨2, by omega⟩) (p1 := ⟨3, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | 12 => exact cutSub2One_sound_U2 (p0 := ⟨0, by omega⟩) (p1 := ⟨1, by omega⟩) (p2 := ⟨10, by omega⟩) (p3 := ⟨11, by omega⟩) (by decide) hcut
  | 13 => exact cutSub2One_sound_U2 (p0 := ⟨8, by omega⟩) (p1 := ⟨9, by omega⟩) (p2 := ⟨14, by omega⟩) (p3 := ⟨15, by omega⟩) (by decide) hcut
  | si + 14 => simp [cutSub2Idx] at hcut

def sym1 (w : Nat) : Nat :=
  ((w &&& 1024) >>> 5) ||| ((w &&& 2304) >>> 4) ||| ((w &&& 512) >>> 3) |||
  ((w &&& 16388) >>> 1) ||| (w &&& 36873) ||| ((w &&& 8194) <<< 1) |||
  ((w &&& 64) <<< 3) ||| ((w &&& 144) <<< 4) ||| ((w &&& 32) <<< 5)

def sym2 (w : Nat) : Nat :=
  ((((w &&& 32768) >>> 15) ||| ((w &&& 16384) >>> 13) ||| ((w &&& 8192) >>> 11) |||
    ((w &&& 4096) >>> 9) ||| ((w &&& 2176) >>> 3) ||| ((w &&& 1088) >>> 1) |||
    ((w &&& 544) <<< 1) ||| ((w &&& 272) <<< 3) ||| ((w &&& 8) <<< 9) |||
    ((w &&& 4) <<< 11) ||| ((w &&& 2) <<< 13) ||| ((w &&& 1) <<< 15)) ^^^ 65535)

def sym3 (w : Nat) : Nat :=
  ((((w &&& 32768) >>> 15) ||| ((w &&& 24576) >>> 12) ||| ((w &&& 4096) >>> 9) |||
    ((w &&& 2048) >>> 7) ||| ((w &&& 1536) >>> 4) ||| ((w &&& 256) >>> 1) |||
    ((w &&& 128) <<< 1) ||| ((w &&& 96) <<< 4) ||| ((w &&& 16) <<< 7) |||
    ((w &&& 8) <<< 9) ||| ((w &&& 6) <<< 12) ||| ((w &&& 1) <<< 15)) ^^^ 65535)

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
  apply Nat.xor_lt_two_pow _ (by decide)
  repeat apply Nat.or_lt_two_pow
  all_goals first
    | exact shr_and_lt _ _ _ (by decide)
    | exact shl_and_lt _ _ _ (by decide)

theorem sym3_lt (w : Nat) : sym3 w < 65536 := by
  change sym3 w < 2 ^ 16
  unfold sym3
  apply Nat.xor_lt_two_pow _ (by decide)
  repeat apply Nat.or_lt_two_pow
  all_goals first
    | exact shr_and_lt _ _ _ (by decide)
    | exact shl_and_lt _ _ _ (by decide)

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
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 8 | 5 => 10 | 6 => 9 | 7 => 11
  | 8 => 4 | 9 => 6 | 10 => 5 | 11 => 7 | 12 => 12 | 13 => 14 | 14 => 13 | _ => 15

def p2 : Nat → Nat
  | 0 => 15 | 1 => 14 | 2 => 13 | 3 => 12 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4
  | 8 => 11 | 9 => 10 | 10 => 9 | 11 => 8 | 12 => 3 | 13 => 2 | 14 => 1 | _ => 0

def p3 : Nat → Nat
  | 0 => 15 | 1 => 13 | 2 => 14 | 3 => 12 | 4 => 11 | 5 => 9 | 6 => 10 | 7 => 8
  | 8 => 7 | 9 => 5 | 10 => 6 | 11 => 4 | 12 => 3 | 13 => 1 | 14 => 2 | _ => 0

theorem sym1_testBit (w : W) (i : Fin 16) : (sym1 w.toNat).testBit i.val = w.getLsbD (p1 i.val) := by
  fin_cases i <;>
    simp +ground only [sym1, p1, BitVec.getLsbD, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.or_false, Bool.false_or]

theorem sym2_testBit (w : W) (i : Fin 16) : (sym2 w.toNat).testBit i.val = !(w.getLsbD (p2 i.val)) := by
  fin_cases i <;>
    simp +ground only [sym2, p2, BitVec.getLsbD, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.xor_true]

theorem sym3_testBit (w : W) (i : Fin 16) : (sym3 w.toNat).testBit i.val = !(w.getLsbD (p3 i.val)) := by
  fin_cases i <;>
    simp +ground only [sym3, p3, BitVec.getLsbD, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.xor_true]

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
      else if s = 2 then !(w.getLsbD (p2 i.val))
      else !(w.getLsbD (p3 i.val)) := by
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
    rw [h2, p2_inv i, Bool.not_not]
  | s + 3 =>
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    let i : Fin 16 := ⟨j, hj⟩
    change (symW (s + 3) (symW (s + 3) w)).getLsbD i.val = w.getLsbD i.val
    rw [symW_getLsbD (s + 3) (symW (s + 3) w) i]
    simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte]
    have h2 := symW_getLsbD (s + 3) w ⟨p3 i.val, p3_lt i⟩
    simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte] at h2
    rw [h2, p3_inv i, Bool.not_not]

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
      if (if s < 2 then isOr else !isOr) then symW s a ||| symW s b else symW s a &&& symW s b := by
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
    · change (symW 2 (a &&& b)).getLsbD i.val = (symW 2 a ||| symW 2 b).getLsbD i.val
      rw [BitVec.getLsbD_or, symW_getLsbD 2 _ i, symW_getLsbD 2 a i, symW_getLsbD 2 b i]
      simp [BitVec.getLsbD_and, Bool.not_and]
    · change (symW 2 (a ||| b)).getLsbD i.val = (symW 2 a &&& symW 2 b).getLsbD i.val
      rw [BitVec.getLsbD_and, symW_getLsbD 2 _ i, symW_getLsbD 2 a i, symW_getLsbD 2 b i]
      simp [BitVec.getLsbD_or, Bool.not_or]
  | s + 3 =>
    have hlt : ¬ (s + 3 < 2) := by omega
    have hne1 : s + 3 ≠ 1 := by omega
    have hne2 : s + 3 ≠ 2 := by omega
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte, hlt, Bool.not_false]
      change (symW (s + 3) (a &&& b)).getLsbD i.val = (symW (s + 3) a ||| symW (s + 3) b).getLsbD i.val
      rw [BitVec.getLsbD_or, symW_getLsbD (s + 3) _ i, symW_getLsbD (s + 3) a i, symW_getLsbD (s + 3) b i]
      simp [hne1, hne2, BitVec.getLsbD_and, Bool.not_and]
    · simp only [↓reduceIte, hlt, Bool.not_true, Bool.false_eq_true]
      change (symW (s + 3) (a ||| b)).getLsbD i.val = (symW (s + 3) a &&& symW (s + 3) b).getLsbD i.val
      rw [BitVec.getLsbD_and, symW_getLsbD (s + 3) _ i, symW_getLsbD (s + 3) a i, symW_getLsbD (s + 3) b i]
      simp [hne1, hne2, BitVec.getLsbD_or, Bool.not_or]

theorem symW_nonConst (s : Nat) {w : W} (h : nonConst w) : nonConst (symW s w) := by
  have h01 : (symW s 0 = 0 ∧ symW s (BitVec.allOnes 16) = BitVec.allOnes 16) ∨
      (symW s 0 = BitVec.allOnes 16 ∧ symW s (BitVec.allOnes 16) = 0) := by
    match s with
    | 0 => left; decide
    | 1 => left; decide
    | 2 => right; decide
    | s + 3 =>
      right; constructor
      · apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h1 := symW_getLsbD (s + 3) 0 ⟨j, hj⟩
        simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte, bv_zero_lsb, Bool.not_false] at h1
        rw [BitVec.getLsbD_allOnes, decide_eq_true hj]; exact h1
      · apply BitVec.eq_of_getLsbD_eq; intro j hj
        have h1 := symW_getLsbD (s + 3) (BitVec.allOnes 16) ⟨j, hj⟩
        simp only [show s + 3 ≠ 0 by omega, show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega, ↓reduceIte, BitVec.getLsbD_allOnes, p3_lt ⟨j, hj⟩, decide_true, Bool.not_true] at h1
        rw [bv_zero_lsb]; exact h1
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨fun e => h.1 (symW_inj s (e.trans h0.symm)), fun e => h.2 (symW_inj s (e.trans h1.symm))⟩
  · exact ⟨fun e => h.2 (symW_inj s (e.trans h1.symm)), fun e => h.1 (symW_inj s (e.trans h0.symm))⟩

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
    let isOr' := if s < 2 then isOr else !isOr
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
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op (if s < 2 then false else true) (symW s x) (symW s y)
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s false x (~~~y)
    simp only [Bool.false_eq_true, ↓reduceIte, symW_not] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op (if s < 2 then false else true) (symW s x) (~~~(symW s y))
    rw [norm0_not] at heq
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [Nat.reduceEqDiff, ↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s false (~~~x) y
    simp only [Bool.false_eq_true, ↓reduceIte, symW_not] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op (if s < 2 then false else true) (~~~(symW s x)) (symW s y)
    rw [norm0_not] at heq
    refine ⟨d', hd', ?_⟩
    unfold symU2 u2op; simp only [Nat.reduceEqDiff, ↓reduceIte, h1]; exact heq
  · have h1 := symW_bin s true x y
    simp only [↓reduceIte] at h1
    obtain ⟨d', hd', heq⟩ := norm0_bin_u2op (if s < 2 then true else false) (symW s x) (symW s y)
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
  bget w 1 ||| (bget w 2 <<< 1) ||| (bget w 4 <<< 2) ||| (bget w 5 <<< 3) |||
  (bget w 8 <<< 4) ||| (bget w 10 <<< 5) ||| (bget w 12 <<< 6) ||| (bget w 15 <<< 7)

def wireKM (w : Nat) : Nat :=
  let z := z8 w
  let nz := z ^^^ 255
  (if bget w 0 == 1 then nz else z) |||
  ((if bget w 3 == 1 then nz else z) <<< 8) |||
  ((if bget w 6 == 1 then nz else z) <<< 16) |||
  ((if bget w 7 == 1 then nz else z) <<< 24) |||
  ((if bget w 9 == 1 then nz else z) <<< 32) |||
  ((if bget w 11 == 1 then nz else z) <<< 40) |||
  ((if bget w 13 == 1 then nz else z) <<< 48) |||
  ((if bget w 14 == 1 then nz else z) <<< 56)

def ALL64 : Nat := 18446744073709551615

def oneIdx : Fin 8 → Fin 16
  | ⟨0, _⟩ => ⟨0, by omega⟩ | ⟨1, _⟩ => ⟨3, by omega⟩ | ⟨2, _⟩ => ⟨6, by omega⟩ | ⟨3, _⟩ => ⟨7, by omega⟩
  | ⟨4, _⟩ => ⟨9, by omega⟩ | ⟨5, _⟩ => ⟨11, by omega⟩ | ⟨6, _⟩ => ⟨13, by omega⟩ | ⟨7, _⟩ => ⟨14, by omega⟩

def zeroIdx : Fin 8 → Fin 16
  | ⟨0, _⟩ => ⟨1, by omega⟩ | ⟨1, _⟩ => ⟨2, by omega⟩ | ⟨2, _⟩ => ⟨4, by omega⟩ | ⟨3, _⟩ => ⟨5, by omega⟩
  | ⟨4, _⟩ => ⟨8, by omega⟩ | ⟨5, _⟩ => ⟨10, by omega⟩ | ⟨6, _⟩ => ⟨12, by omega⟩ | ⟨7, _⟩ => ⟨15, by omega⟩

theorem z8_lt (w : Nat) : z8 w < 256 := by
  change z8 w < 2 ^ 8
  unfold z8 bget
  have hb : ∀ k, ((w >>> k) &&& 1) ≤ 1 := fun _ => Nat.and_le_right
  repeat apply Nat.or_lt_two_pow
  · exact lt_of_le_of_lt (hb 1) (by decide)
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
    simp +ground only [hb ⟨1, by omega⟩, hb ⟨2, by omega⟩, hb ⟨4, by omega⟩, hb ⟨5, by omega⟩,
      hb ⟨8, by omega⟩, hb ⟨10, by omega⟩, hb ⟨12, by omega⟩, hb ⟨15, by omega⟩,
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
    simp only [Nat.zero_mul, Nat.zero_add, hbyte ⟨0, by omega⟩,
      hsh_other ⟨3, by omega⟩ 8 j.val (Or.inl (by omega)),
      hsh_other ⟨6, by omega⟩ 16 j.val (Or.inl (by omega)),
      hsh_other ⟨7, by omega⟩ 24 j.val (Or.inl (by omega)),
      hsh_other ⟨9, by omega⟩ 32 j.val (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 j.val (Or.inl (by omega)),
      hsh_other ⟨13, by omega⟩ 48 j.val (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 j.val (Or.inl (by omega)), Bool.or_false]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 1 * 8 + j.val = 8 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (8 + j.val) (by omega),
      hsh_eq ⟨3, by omega⟩ 8,
      hsh_other ⟨6, by omega⟩ 16 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨9, by omega⟩ 32 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨13, by omega⟩ 48 (8 + j.val) (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 (8 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 2 * 8 + j.val = 16 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (16 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (16 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨6, by omega⟩ 16,
      hsh_other ⟨7, by omega⟩ 24 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨9, by omega⟩ 32 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨13, by omega⟩ 48 (16 + j.val) (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 (16 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 3 * 8 + j.val = 24 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (24 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (24 + j.val) (Or.inr (by omega)),
      hsh_other ⟨6, by omega⟩ 16 (24 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨7, by omega⟩ 24,
      hsh_other ⟨9, by omega⟩ 32 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨13, by omega⟩ 48 (24 + j.val) (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 (24 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 4 * 8 + j.val = 32 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (32 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (32 + j.val) (Or.inr (by omega)),
      hsh_other ⟨6, by omega⟩ 16 (32 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (32 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨9, by omega⟩ 32,
      hsh_other ⟨11, by omega⟩ 40 (32 + j.val) (Or.inl (by omega)),
      hsh_other ⟨13, by omega⟩ 48 (32 + j.val) (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 (32 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 5 * 8 + j.val = 40 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (40 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨6, by omega⟩ 16 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (40 + j.val) (Or.inr (by omega)),
      hsh_other ⟨9, by omega⟩ 32 (40 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨11, by omega⟩ 40,
      hsh_other ⟨13, by omega⟩ 48 (40 + j.val) (Or.inl (by omega)),
      hsh_other ⟨14, by omega⟩ 56 (40 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 6 * 8 + j.val = 48 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (48 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨6, by omega⟩ 16 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨9, by omega⟩ 32 (48 + j.val) (Or.inr (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (48 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨13, by omega⟩ 48,
      hsh_other ⟨14, by omega⟩ 56 (48 + j.val) (Or.inl (by omega)), Bool.or_false, Bool.false_or]
  · dsimp only [Fin.val_mk, oneIdx]
    simp only [show 7 * 8 + j.val = 56 + j.val by omega,
      hbyte_ge ⟨0, by omega⟩ (56 + j.val) (by omega),
      hsh_other ⟨3, by omega⟩ 8 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨6, by omega⟩ 16 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨7, by omega⟩ 24 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨9, by omega⟩ 32 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨11, by omega⟩ 40 (56 + j.val) (Or.inr (by omega)),
      hsh_other ⟨13, by omega⟩ 48 (56 + j.val) (Or.inr (by omega)),
      hsh_eq ⟨14, by omega⟩ 56, Bool.or_false, Bool.false_or]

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
theorem TU2_oneIdx (i : Fin 8) : TU2.getLsbD (oneIdx i).val = false := by revert i; decide
theorem TU2_zeroIdx (j : Fin 8) : TU2.getLsbD (zeroIdx j).val = true := by revert j; decide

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
  (geOf S 0 &&& 38198 != 0) || (geOf S 3 &&& 38198 != 0) ||
  (geOf S 6 &&& 38198 != 0) || (geOf S 7 &&& 38198 != 0) ||
  (geOf S 9 &&& 38198 != 0) || (geOf S 11 &&& 38198 != 0) ||
  (geOf S 13 &&& 38198 != 0) || (geOf S 14 &&& 38198 != 0)

def markov1 (S : List Nat) : Bool :=
  let g0 := geOf S 0; let g3 := geOf S 3; let g6 := geOf S 6; let g7 := geOf S 7
  let g9 := geOf S 9; let g11 := geOf S 11; let g13 := geOf S 13; let g14 := geOf S 14
  let c10 := (if g0 &&& 38198 != 0 then 1 else 0) ||| (if g3 &&& 38198 != 0 then 8 else 0) |||
    (if g6 &&& 38198 != 0 then 64 else 0) ||| (if g7 &&& 38198 != 0 then 128 else 0) |||
    (if g9 &&& 38198 != 0 then 512 else 0) ||| (if g11 &&& 38198 != 0 then 2048 else 0) |||
    (if g13 &&& 38198 != 0 then 8192 else 0) ||| (if g14 &&& 38198 != 0 then 16384 else 0)
  if c10 == 0 then false else
  let g1 := geOf S 1; let g2 := geOf S 2; let g4 := geOf S 4; let g5 := geOf S 5
  let g8 := geOf S 8; let g10 := geOf S 10; let g12 := geOf S 12; let g15 := geOf S 15
  let c010 := (if g1 &&& c10 != 0 then 2 else 0) ||| (if g2 &&& c10 != 0 then 4 else 0) |||
    (if g4 &&& c10 != 0 then 16 else 0) ||| (if g5 &&& c10 != 0 then 32 else 0) |||
    (if g8 &&& c10 != 0 then 256 else 0) ||| (if g10 &&& c10 != 0 then 1024 else 0) |||
    (if g12 &&& c10 != 0 then 4096 else 0) ||| (if g15 &&& c10 != 0 then 32768 else 0)
  if c010 == 0 then false else
  (g0 &&& c010 != 0) || (g3 &&& c010 != 0) || (g6 &&& c010 != 0) || (g7 &&& c010 != 0) ||
  (g9 &&& c010 != 0) || (g11 &&& c010 != 0) || (g13 &&& c010 != 0) || (g14 &&& c010 != 0)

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

theorem testBit_38198_false (y : Fin 16) (h : (38198 : Nat).testBit y.val = true) :
    T0.getLsbD y.val = false := by
  revert y h; decide

theorem markov0_sound {a : Nat} {S : List W} (hm : markov0 (S.map BitVec.toNat) = true) :
    ¬ ReachB2 T0 a 0 S := by
  intro hR
  unfold markov0 at hm
  simp only [Bool.or_eq_true] at hm
  have kill : ∀ x : Fin 16, T0.getLsbD x.val = true →
      (geOf (S.map BitVec.toNat) x.val &&& 38198 != 0) = true → False := fun x hx hg => by
    obtain ⟨y, hle, hy⟩ := geOf_and_sound S x 38198 hg
    have hyT := reachB2_mono0 hR hle hx
    rw [testBit_38198_false y hy] at hyT; cases hyT
  rcases hm with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact kill ⟨0, by omega⟩ (by decide) h
  · exact kill ⟨3, by omega⟩ (by decide) h
  · exact kill ⟨6, by omega⟩ (by decide) h
  · exact kill ⟨7, by omega⟩ (by decide) h
  · exact kill ⟨9, by omega⟩ (by decide) h
  · exact kill ⟨11, by omega⟩ (by decide) h
  · exact kill ⟨13, by omega⟩ (by decide) h
  · exact kill ⟨14, by omega⟩ (by decide) h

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
  let c10 := (if geOf SN 0 &&& 38198 != 0 then 1 else 0) |||
    (if geOf SN 3 &&& 38198 != 0 then 8 else 0) |||
    (if geOf SN 6 &&& 38198 != 0 then 64 else 0) |||
    (if geOf SN 7 &&& 38198 != 0 then 128 else 0) |||
    (if geOf SN 9 &&& 38198 != 0 then 512 else 0) |||
    (if geOf SN 11 &&& 38198 != 0 then 2048 else 0) |||
    (if geOf SN 13 &&& 38198 != 0 then 8192 else 0) |||
    (if geOf SN 14 &&& 38198 != 0 then 16384 else 0)
  let c010 := (if geOf SN 1 &&& c10 != 0 then 2 else 0) |||
    (if geOf SN 2 &&& c10 != 0 then 4 else 0) |||
    (if geOf SN 4 &&& c10 != 0 then 16 else 0) |||
    (if geOf SN 5 &&& c10 != 0 then 32 else 0) |||
    (if geOf SN 8 &&& c10 != 0 then 256 else 0) |||
    (if geOf SN 10 &&& c10 != 0 then 1024 else 0) |||
    (if geOf SN 12 &&& c10 != 0 then 4096 else 0) |||
    (if geOf SN 15 &&& c10 != 0 then 32768 else 0)
  have hm' : (if c10 == 0 then false else if c010 == 0 then false else
      (geOf SN 0 &&& c010 != 0) || (geOf SN 3 &&& c010 != 0) || (geOf SN 6 &&& c010 != 0) || (geOf SN 7 &&& c010 != 0) ||
      (geOf SN 9 &&& c010 != 0) || (geOf SN 11 &&& c010 != 0) || (geOf SN 13 &&& c010 != 0) || (geOf SN 14 &&& c010 != 0)) = true := hm
  by_cases h1 : (c10 == 0) = true
  · simp only [h1, ↓reduceIte] at hm'; cases hm'
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hm'
    by_cases h2 : (c010 == 0) = true
    · simp only [h2, ↓reduceIte] at hm'; cases hm'
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hm'
      have hc10 : ∀ x2 : Fin 16, c10.testBit x2.val = true →
          T0.getLsbD x2.val = true ∧ ∃ x3 : Fin 16, leS S x2 x3 ∧ T0.getLsbD x3.val = false := fun x2 hx2 => by
        have ht := testBit_bit8_or
          (geOf SN 0 &&& 38198 != 0) (geOf SN 3 &&& 38198 != 0) (geOf SN 6 &&& 38198 != 0) (geOf SN 7 &&& 38198 != 0)
          (geOf SN 9 &&& 38198 != 0) (geOf SN 11 &&& 38198 != 0) (geOf SN 13 &&& 38198 != 0) (geOf SN 14 &&& 38198 != 0)
          ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩
          ⟨9, by omega⟩ ⟨11, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩ x2 hx2
        rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨0, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨3, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨6, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨7, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨9, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨11, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨13, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
        · obtain ⟨x3, h23, h3⟩ := geOf_and_sound S ⟨14, by omega⟩ 38198 hg; exact ⟨by decide, x3, h23, testBit_38198_false x3 h3⟩
      have hc010 : ∀ x1 : Fin 16, c010.testBit x1.val = true →
          T0.getLsbD x1.val = false ∧ ∃ x2 x3 : Fin 16, leS S x1 x2 ∧ leS S x2 x3 ∧
            T0.getLsbD x2.val = true ∧ T0.getLsbD x3.val = false := fun x1 hx1 => by
        have ht := testBit_bit8_or
          (geOf SN 1 &&& c10 != 0) (geOf SN 2 &&& c10 != 0) (geOf SN 4 &&& c10 != 0) (geOf SN 5 &&& c10 != 0)
          (geOf SN 8 &&& c10 != 0) (geOf SN 10 &&& c10 != 0) (geOf SN 12 &&& c10 != 0) (geOf SN 15 &&& c10 != 0)
          ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
          ⟨8, by omega⟩ ⟨10, by omega⟩ ⟨12, by omega⟩ ⟨15, by omega⟩ x1 hx1
        rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨1, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨2, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨4, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨5, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨8, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨10, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨12, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
        · obtain ⟨x2, h12, h2⟩ := geOf_and_sound S ⟨15, by omega⟩ c10 hg; obtain ⟨hf2, x3, h23, hf3⟩ := hc10 x2 h2; exact ⟨by decide, x2, x3, h12, h23, hf2, hf3⟩
      have kill : ∀ x0 : Fin 16, T0.getLsbD x0.val = true →
          (geOf SN x0.val &&& c010 != 0) = true → False := fun x0 hf0 hg => by
        obtain ⟨x1, h01, h1⟩ := geOf_and_sound S x0 c010 hg
        obtain ⟨hf1, x2, x3, h12, h23, hf2, hf3⟩ := hc010 x1 h1
        exact reachB2_mono1 hR h01 h12 h23 hf0 hf1 hf2 hf3
      rcases hm' with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact kill ⟨0, by omega⟩ (by decide) h
      · exact kill ⟨3, by omega⟩ (by decide) h
      · exact kill ⟨6, by omega⟩ (by decide) h
      · exact kill ⟨7, by omega⟩ (by decide) h
      · exact kill ⟨9, by omega⟩ (by decide) h
      · exact kill ⟨11, by omega⟩ (by decide) h
      · exact kill ⟨13, by omega⟩ (by decide) h
      · exact kill ⟨14, by omega⟩ (by decide) h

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
abbrev A : Nat := 43690
abbrev B : Nat := 61680
abbrev C : Nat := 52428
abbrev D : Nat := 65280
abbrev F : Nat := 13107
abbrev G : Nat := 43520
abbrev H : Nat := 64250
abbrev I : Nat := 49344
abbrev J : Nat := 34952
abbrev K : Nat := 65484
abbrev M : Nat := 41120
abbrev O : Nat := 60138
abbrev P : Nat := 8738
abbrev Q : Nat := 51400
abbrev R : Nat := 43656
abbrev S : Nat := 13056
abbrev U : Nat := 61440
abbrev V : Nat := 4403
abbrev X : Nat := 40960
abbrev Y : Nat := 65520
abbrev Z : Nat := 61132
def u2_4 : BH := (N [R,C,O,B,D] [] (N [36014,A,C,B,D] [] (L [34986,44718,C,B,D] []) E) (L [A,C,60104,B,D] []))
theorem u2_4_ok : bAllH (chkStateU2H E 4) u2_4 = true := by decide +kernel
def u2_5 : BH := (N [14906,A,I,C,D] [408956007949245671,369895] (N [G,A,53196,B] [260337115051859207,260337113943481575,7399] (N [13260,A,C,B] [334719145391497544,334719146464158984] (N [204,A,49392,D] [297563350061293832,9297754069410056] (N [170,A,53196,B] [223182383766314247,260337113943481576,236775] (L [170,A,C,62448] [223182383766314247,260337113943481576,236775]) E) (L [240,A,I,K] [334718046987134249,371873843422471465,9742666])) (N [41634,C,H,D] [260337148303219943,260338248922143975,7] (N [26214,A,B,D] [297528094753004775,260337113943481575] (L [13260,A,B,D] [297528200082497800,297528130221121800]) E) (L [G,A,C,62448] [260337115051859207,260337113943481575,7399]))) (N [A,47872,C,B] [260337113943481575,260337113943515400] (N [A,44800,C,B] [260337113943481575,260337113978118375,231] (N [A,43776,C,B] [260337113943481575,260337113978118375,231] (L [G,C,61690,D] [368423506075197704,261499401921633607,7399]) E) (L [A,45824,C,B] [260337113943481575,260338213489746151,236775])) (N [A,C,57584,D] [260337113943481575,260337149411564775] (L [A,48896,C,B] [260337113943481575,260337113943515400]) (L [11822,A,C,B,D] [261463013850324199,332394779958844649,7463])))) (N [43528,A,C,B,65292] [260337114046342471,296365910965591274,7400] (N [G,A,C,56780,B] [260337113978118407,242457831] (N [26214,A,C,B,D] [260337113977036039,297528094753004775,260337113943482600,297528094753004808] (N [16140,A,C,B,D] [261569735231250664,332396941401105672,370747943517760905,10790185] (L [14906,A,C,B,D] [332394707981409511,264840713672663271,378772713]) E) (L [G,A,C,53196,B] [260337149411598599,260337113943481575,231])) (N [G,A,C,B,65348] [260337114046275847,260373397828246760] (L [G,A,C,B,65292] [260337114046342471,254270896315623]) (L [G,A,C,B,K] [260478988592652552,242491723]))) (N [P,A,I,C,H,D] [237863] (N [A,47872,C,B,65348] [260337113977036007,297491810869355784,242457864] (N [A,44556,C,B,D] [298655094171475175,260337113943481575,7582055] (L [A,43724,C,B,D] [296401130903280904,297601796425360617]) E) (L [170,35980,A,C,B,D] [360890038756616])) (N [14906,A,I,C,H,D] [233] (L [10794,A,I,C,H,D] [302345]) (L [G,A,Q,C,B,D] [443893982931461384])))))
theorem u2_5_ok : bAllH (chkStateU2H u2_4 5) u2_5 = true := by decide +kernel
def u2_6 : BH := (N [M,A,C,B,D] [260337113977068775,260336014430806247,260337113943481575,260338248922143975,7] (N [204,A,I,B,D] [334613558955648297,334789513095453993,373003041866294569,334718046953579851,10008962345] (N [170,S,A,C,B] [297563314593210632,296402230315163912,9297719709737192,369585724259049735,10570] (N [10,A,C,B,D] [80298750684404967,260337113943514343,260337113943482599,248276853000] (N [A,47872,C,B] [260337113978084616,262591114928825608] (N [A,44800,C,B] [260126007745551624,262591113722077410,233] (L [43530,C,B,D] [297528268733883656,223283602220426537,202950]) E) (N [A,C,B,D] [260373397827198216,223146237355074793] (L [A,C,61520,D] [297528268733883656,223283602220426537,202950]) E)) (N [136,A,C,B,D] [223217634710429960,297528130221083912,334718011519017224,9297754102964489] (N [68,A,C,B,D] [259211212962929895,260337113943575783,333520607888252135,242457896] (L [34,A,C,B,D] [223217634710462728,297528130221082888,371907892816912648,9079837958410]) E) (L [170,3840,A,C,B] [259247533354884359,260337113943513287,260337209506503911,260337113943481575,7399]))) (N [170,A,C,B,65450] [260372299423948039,260337113943514311,261463013850324199,248276819175] (N [170,G,C,B,D] [297528130221121798,297528130221124616,299852566521717000,9368122813653256] (N [170,21760,C,B,D] [296367045942190339,297491810869320808,296471568266271975,7759733000] (L [170,21760,A,C,B] [261499332127334627,260337113943481607,260337113943481578,248276819175]) E) (N [170,A,C,B,D] [225540939287109896,260372127623093480,297491810869321959,297527098421255400,7944859296072] (L [170,A,C,61520,D] [81425751211254024,297528130221121804,371907892816912648,369585724326158602,8]) E)) (N [170,A,C,61690,D] [299782129058062592,260338247814881670,263714813698645223,260373435442798826,231] (N [170,A,C,B,Y] [367297574056762695,260340377044851943,260337113943481575,260337113946627303,7758650602] (L [170,A,C,B,K] [371910118683746624,297565584551420169,297600698054682947,374158660831816076,263718216386554186,10]) E) (L [204,12336,A,B,D] [262659353437578537,298690349479798089,371909027796656425,9741610])))) (N [P,A,C,53456,D] [297527883260567816,297529229732749576,334718011519017224,9079837958409] (N [250,A,C,B,D] [332499128401762568,224311584424765770,261498198225553672,260340448012508391,369658291018869063,7944859361546] (N [204,A,C,B,K] [334719146498565417,334719146499712297,334719147607139625,319213053257] (N [204,A,C,B,D] [225470569469222152,297564483865486569,334682827181531433,298689248859825449,9481] (L [204,A,52224,B,D] [334719112102289672,297528130221121832,297528131294863624,270600]) E) (N [240,A,I,C,D] [334719137640391977,334719146498753832,334719146498763049,298689249969252681,335528387056805161,9] (L [238,A,C,B,D] [297599563043413256,260441567647836424,296365910963526887,371836492272868584,7944861395272]) E)) (N [P,17476,A,B,D] [260372298349125856,260337113944563975,260337113943481575,242457831] (N [2730,A,C,B,D] [225540939287109896,259212314654481640,261463049283836168,260373433261728039,297532528267601129,236775] (L [252,A,C,B,D] [331341375910157608,260406383242156328,368423505002536167,332467277965597930,8135537027491113]) E) (L [P,J,C,B,D] [297528130222170374,297528130254676232,297528165689205000,270600]))) (N [J,A,C,B,D] [298617746209612040,297528130221121767,261498198222415079,261499333201141031,7] (N [10794,A,C,B,D] [296367080300847368,297492911490112744,260408617667404040,297528095827860712,297528130188584167,231] (N [8874,A,C,B,D] [297492980208771336,297526824551882984,298654030094409992,333556927240085768,297528198940599593,8] (L [P,A,C,B,D] [325639343973835016,297528130187528456,260337113945612552,297527064027963655,7577864]) E) (L [32896,A,C,B,D] [225470537222299912,296365912070758664,296436348427181319,7759733000])) (N [35020,A,C,B,D] [332394708016012552,298689213393837289,260337113944565064,296438480944472327,7947041382696] (N [34986,A,C,B,D] [297598464605561096,297528130187600104,297528198940598504,299842705276805384,8867029256] (L [J,A,61166,B,D] [296365910995770631,260337113943482632,260337113943481575,231]) E) (L [X,A,C,B,D] [333592145971912968,261463014957620488,332465077832918248,260338248956780807,7]))))) (N [A,C,61520,B,D] [260337149411564808,260373403198005480,262661552460834089,223255021360489769,223146097665841350,6973315552057542] (N [43530,A,C,B,D] [297598533325035718,260338247815961832,296471533906567431,297528129280580871,117384144085097735,6650271944] (N [43176,A,C,B,D] [260337113977068775,260372332675308775,260337113944530151,296365910962445543,7758651656] (N [41130,A,C,B,D] [260337113977067718,261463008481615079,260337113943481576,260337115017223399,223146168602041575] (N [M,C,B,H,D] [332394501822979303,260337182662958311,261463016033492199,248276819175] (L [M,A,C,H,D] [260126007710981351,260338213455109383,260337113944530151,254235497472231]) E) (N [41634,A,C,B,D] [260337113977068775,261463008481615079,260337115017223400,260337113708600551,260338248922143975,7] (L [41200,A,C,B,D] [332393574110042343,261463013850324263,260337113942432998,262588913757166823,260338283316485351,231]) E)) (N [G,A,C,B,Y] [260337117300006215,260337113943485671,264840713570852071,260337118238448871,7] (N [G,A,C,B,K] [297565274172072266,441705990217346409,409061282999054696,265970050559977836,10] (L [G,A,C,B,D] [297598533325037832,297491810836847816,260373402122198247,9297753061825768,7758651656]) E) (L [G,C,B,H,D] [264911117784296712,264846352862915948,297638084705759468,369549404934611207,242556139]))) (N [A,47872,C,B,D] [260373397827232008,260337149411564775,259247535537004808,296436348426098953,261534517406474536,7399] (N [43680,A,C,B,D] [260337113977068775,260301963897576647,260337113943481543,296365910962446567,7758651656] (N [R,A,C,B,D] [297598464605561096,261499333168636136,297528198940598536,373843033281798536,9079837958410] (L [43554,A,C,B,D] [297492980208771336,261499333168636136,297528131294863624,334718011519017352,9297753901637897]) E) (N [A,45232,C,B,D] [260337113943481575,261463013850324199,224343501296606441,332394708048485607,7758652713] (L [A,44800,C,B,D] [260373396752441608,260373433264872711,297530330318119143,332465076724573414,333556755441426695,7576808]) E)) (N [A,C,U,B,Y] [260337113943481575,260408651992505575,223146133136055527,207820998] (N [A,C,U,B,D] [260337149411564808,297491846303817959,297494012075712777,223146097665910024,6494406] (L [A,C,57568,B,D] [260337113943481575,262588913757166823,260339312966738151,260301963931198761,7944860310727]) E) (L [A,C,61488,B,D] [332465146587030825,333630666497631529,334719146496664873,223146097769751849,6973315552057542])))) (N [P,A,I,C,B,D] [334716945258749225,332395845177911521,298655162883677417,362092896265450] (N [204,21760,A,C,B,D] [404558989040560385,333559160623081735,299885483154219275,10504] (N [170,17476,A,C,B,D] [332398076344115425,260372298315570439,260375597957749991,8138867705388264] (N [A,C,61632,B,D] [332465146587030825,334756566404474153,334719146498760999,223146097665942825,6809878468806] (L [A,C,61600,B,D] [260337113943481575,261463013850324199,297491810869289191,223146097665841416,6650271942]) E) (N [170,A,I,C,B,D] [47614636933290315,47614601568003403,371981524662459719,372963492768226535,371912361796509002,239943] (L [170,20560,A,C,B,D] [332389280251093217,8135534810733831,260375597957749994,302030732307733735,236775]) E)) (N [204,A,43758,C,B,D] [297528130253595913,334719146499745001,369622043609802058,319178450248] (N [204,43554,A,C,B,D] [297529230806492423,333556928308618537,298654030129045769,10179350667529] (L [204,G,A,C,B,D] [404558989040560384,297599598476992519,405616720401932649,11016610058]) E) (L [P,17476,A,C,B,D] [296436279707672800,260372299423948007,296404394976713959,261498198222413032,9079836876007]))) (N [J,A,C,B,D,Y] [297528094753004807,260338217750077672,262588913757166824,296365910963496169] (N [J,A,C,61166,B,D] [296365912028847367,260337113944563976,260338213456190695,261498198223495431,7] (N [10794,A,I,C,B,D] [332465147592547625,298656334470153513,396643641375038761,262593348346617067,11840809] (L [P,A,C,53456,B,D] [261499332093779208,260408617667402792,332396942472748296,297528130221155625,264]) E) (L [J,A,C,B,H,D] [260337115018272007,260337149411598563,332465145478618343,7945965542631])) (N [G,A,C,B,H,D] [260338214363209991,296367044834854119,260338213455110375,266001900694248679,260337149376961799,231] (N [G,A,C,Z,B,D] [299817313430151432,260373433295416584,297601797500182888,296367044934609160,10758400] (L [M,A,C,B,D,K] [333558027860058376,440517349670658312,297528131294832871,333556928313861351,278109481]) E) (L [G,A,C,B,D,K] [297634782917173512,297528130291376449,297528198942792936,9366991192467720]))))))
theorem u2_6_ok : bAllH (chkStateU2H u2_5 6) u2_6 = true := by decide +kernel
def u2_7 : BH := (N [P,A,C,B,D] [37437548778299392,289638029238274048,81357366466183426,299782189992911107,10758410] (N [204,A,C,B,D] [226306984008515872,370773025925112873,324611360901440841,335529273958114313,10633] (N [170,A,C,B,D] [227548372372824064,85570673547681800,288652872420434176,11551825652097024,11003716970504] (L [A,C,B,D] [75435364659037184,79024206013106209]) E) (L [240,A,C,B,D] [223000961923356870,79024309293750470,373105399560479942,363992544068272459,6809878468930])) (N [G,A,C,B,D] [106695686660096,297522463920693448,291889551226478657,9113030840655938,11819592960] (N [M,A,C,B,D] [80052186108664865,297486309048713442,261497950182802663,262616438088703271,7] (L [J,A,C,B,D] [326793822653685760,288514328519509283,297519368479180065,298646334621394216,0]) E) (L [A,C,U,B,D] [290766125111780616,289646831001176328,333593246585589025,223146097666034947,11535558])))
theorem u2_7_ok : bAllH (chkStateU2H u2_6 7) u2_7 = true := by decide +kernel
def u2_8 : BH := (L [A,C,B,D] [75435364659037184,73183600246360097])
theorem u2_8_ok : bAllH (chkStateU2H u2_7 8) u2_8 = true := by decide +kernel

theorem u2_4_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_4 = true → ¬ ReachU2 TU2 4 T := bAllH_sound_U2 (empty_sound_U2 3) u2_4_ok
theorem u2_5_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_5 = true → ¬ ReachU2 TU2 5 T := bAllH_sound_U2 u2_4_s u2_5_ok
theorem u2_6_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_6 = true → ¬ ReachU2 TU2 6 T := bAllH_sound_U2 u2_5_s u2_6_ok
theorem u2_7_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_7 = true → ¬ ReachU2 TU2 7 T := bAllH_sound_U2 u2_6_s u2_7_ok
theorem u2_8_s : ∀ T : List W, allNorm0 T → T.Nodup → bMemH (T.map BitVec.toNat) u2_8 = true → ¬ ReachU2 TU2 8 T := bAllH_sound_U2 u2_7_s u2_8_ok

def b2_3_0 : BH := (L [10923,21845,I,K] [])
theorem b2_3_0_ok : bAllH (chkStateB2H E E 3 0) b2_3_0 = true := by decide +kernel
theorem b2_3_0_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_3_0 = true → ¬ ReachB2 T0 3 0 T := bAllH_sound_B2 (fun _ h => by cases h) (empty_sound_B2 2 0) b2_3_0_ok
def b2_2_1 : BH := (L [16380,A,60104] [4228])
theorem b2_2_1_ok : bAllH (chkStateB2H E E 2 1) b2_2_1 = true := by decide +kernel
def b2_3_1 : BH := (N [13106,G,45875,H] [135300] (N [5431,X,C,65530] [135300] (N [51,32802,O,B] [9572484] (L [3,A,49152,60104] [2232452]) E) (L [10794,16188,R,D] [10621060])) (N [16380,R,A,I] [135300] (N [F,G,45874,H] [132228] (L [F,X,60104,65530] [135300]) E) (L [16380,A,O,K] [135300])))
theorem b2_3_1_ok : bAllH (chkStateB2H b2_3_0 b2_2_1 3 1) b2_3_1 = true := by decide +kernel
def b2_4_1 : BH := (N [255,R,C,57568,H] [4329604] (N [51,A,49203,O,B] [9905339764868] (N [51,J,G,I,H] [4329604] (N [3,G,R,A,I] [5540810884] (N [51,A,49203,49392] [297563172720742532,9] (N [F,41472,64506] [254270792405124] (L [204,43770,49407] [290590109601924]) (L [51,43571,A,49392] [333662338483884164,11])) (N [14906,16140,A,D] [446043421958869124,357] (L [F,41472,C,64506] [260373326890930308]) (L [16380,A,I,K] [326696825917572]))) (N [3,A,I,60104,D] [172101764] (N [3,R,I,O,D] [4329604] (L [3,R,A,49152,I] [5440147588]) (L [3,A,49152,O,K] [10069722927236])) (N [51,32930,O,B,D] [306319492] (L [51,32802,A,I,B] [306319492]) (L [51,32930,60155,B,D] [4329604])))) (N [51,43571,C,O,B] [9969995908] (N [51,X,C,Z,H] [280418717828] (N [51,J,59904,O,B] [306319492] (L [51,J,G,O,B] [306319492]) (L [51,35003,O,B,D] [9969995908])) (N [51,G,Q,O,B] [306319492] (L [51,G,I,61166,H] [272765060]) (L [51,G,Q,61166,B] [4329604]))) (N [51,A,49152,O,H] [9835778180] (N [51,R,52224,O,B] [306319492] (L [51,R,49152,O,B] [306319492]) (L [51,A,49152,60104,B] [172101764])) (N [51,A,49152,60155,B] [272765060] (L [51,A,49152,O,65532] [9835778180]) E)))) (N [119,G,C,O,B] [4329604] (N [51,43707,49152,O,B] [318972760196] (N [51,A,Q,59904,B] [4329604] (N [51,A,49392,60155,D] [272765060] (L [51,A,49392,60104,D] [272765060]) (L [51,A,49395,60154,D] [290657956663428])) (N [51,A,52224,60104,B] [4329604] (L [51,A,Q,60928,B] [4329604]) (L [51,A,52224,60155,B] [272765060]))) (N [55,G,C,O,B] [4329604] (N [51,43707,52224,O,B] [9969995908] (L [51,43707,49392,60154,D] [290590310928516]) (L [55,G,Q,61166,B] [4329604])) (N [85,G,Q,Z,B] [4329604] (L [55,A,C,59904,B] [4329604]) (L [85,G,C,60104,B] [4329604])))) (N [255,X,Q,Z,H] [8762036356] (N [255,J,I,Z,H] [272765060] (N [255,32938,C,O,H] [4329604] (L [255,32938,C,O,61690] [4329604]) (L [255,32938,C,O,64764] [4329604])) (N [255,J,60096,61166,B] [4329604] (L [255,J,57536,Z,H] [272765060]) (L [255,J,O,Z,B] [4329604]))) (N [255,G,C,60104,61690] [172101764] (N [255,M,Q,Z,H] [272765060] (L [255,X,C,60104,H] [4329604]) (L [255,M,C,60104,H] [4329604])) (N [255,R,C,57536,H] [4329604] (L [255,R,I,Z,H] [11010183300]) E))))) (N [V,45491,C,H,D] [8862699652] (N [V,J,61939,H,D] [8862699652] (N [4369,J,B,64200,D] [172101764] (N [255,A,C,57536,64248] [4329604] (N [255,A,49392,C,60104] [272765060] (L [255,R,C,O,B] [4329604]) (L [255,A,49402,Q,C] [4329604])) (N [1335,J,61166,B,D] [4329604] (L [255,A,C,60104,B] [4329604]) (L [4369,J,60096,B,D] [172101764]))) (N [4369,R,Q,B,D] [4329604] (N [4369,G,Q,B,65480] [4329604] (L [4369,G,I,H,K] [272765060]) (L [4369,G,Q,B,K] [4329604])) (N [V,J,57536,H,D] [272765060] (L [V,J,I,H,D] [272765060]) (L [V,J,O,B,D] [4329604])))) (N [V,R,I,H,D] [272765060] (N [V,X,C,H,65530] [8762036356] (N [V,X,Q,H,D] [272765060] (L [V,39355,B,H,D] [8963362948]) (L [V,X,C,H,K] [272765060])) (N [V,G,Q,B,65450] [4329604] (L [V,M,Q,H,D] [272765060]) (L [V,G,Q,B,65530] [172101764]))) (N [V,A,53747,H,D] [283740606596] (N [V,A,I,64248,D] [4329604] (L [V,A,I,63736,D] [4329604]) (L [V,A,Q,B,D] [4329604])) (N [V,45363,C,H,D] [283740606596] (L [V,A,55803,B,D] [8862699652]) E)))) (N [F,X,60104,H,D] [4329604] (N [12850,A,45875,H,D] [272765060] (N [5431,A,C,B,D] [4329604] (N [5431,X,C,H,D] [4329604] (L [V,48059,I,H,D] [388967305348]) (L [5431,M,C,H,D] [4329604])) (N [10794,16188,A,D,K] [389034414212] (L [10794,16188,A,C,D] [387860009092]) (L [12850,G,45875,H,D] [272765060]))) (N [13106,F,G,I,H] [7944854966404] (N [13090,F,G,Q,B] [7755403396] (L [13090,F,G,I,H] [7755403396]) (L [13106,F,X,G,H] [7704101916804])) (N [F,X,G,Q,65530] [172101764] (L [13106,F,G,Q,B] [7944854966404]) E))) (N [F,R,O,B,D] [4329604] (N [F,G,45618,H,D] [239210628] (N [F,M,60104,H,D] [4329604] (L [F,X,Z,H,K] [172101764]) (L [F,G,A,47922,B] [239210628])) (N [F,G,O,B,65416] [4329604] (L [F,G,O,B,65314] [4329604]) (L [F,G,O,B,65480] [4329604]))) (N [F,A,57536,64248,D] [4329604] (N [F,A,45618,62194,D] [4329604] (L [F,A,45232,64200,D] [4329604]) (L [F,A,47872,B,64200] [4329604])) (N [14906,16140,A,C,D] [10279169691780] (L [F,A,60104,B,D] [4329604]) E))))))
theorem b2_4_1_ok : bAllH (chkStateB2H E b2_3_1 4 1) b2_4_1 = true := by decide +kernel
def b2_5_1_p0 : BH := (N [51,J,O,B,D] [5774776941547652,309549376805] (N [819,A,49392,D] [334682685274460292,9079837958312] (N [255,35020,A,57584] [260373291422847108,7944858213607] (N [51,A,49392,65331] [334753054018637956,319213019432] (N [51,A,I,61488] [438408413215592580,10214817703209] (N [51,G,A,49392] [297243214837059716,9182917176648] (N [15,G,C,61690] [260334808515874948,8135538065448165] (L [15,G,A,49356] [260334808515874948,7945965509799]) E) (L [51,A,49152,49392] [5919912476414084,9079837959464])) (N [51,A,49392,U] [334682685274460292,9297754069410181] (N [51,A,49392,52224] [334682685274460292,9297754069410117] (L [51,A,I,65328] [366280450433486980,11315438724394]) E) (L [51,A,49392,D] [370711482293424260,9297754069410085]))) (N [204,255,A,49392] [334682685274460292,277094664] (N [119,A,C,61552] [189441597291761796,10213709324552] (N [119,A,52292,B] [189441597291761796,10213709324552] (L [51,43706,I,D] [366280450433486980,370749079603684522]) E) (L [204,240,A,49407] [297564272232370308,8867061768])) (N [255,32928,C,60154] [297527988348653700,10213709324552] (N [250,255,A,49356] [367263413828718724,261499298803624263] (L [204,255,43770,I] [226632578101284996,334718037324539177]) E) (L [255,35020,A,49392] [297527988348653700,291655433593096])))) (N [255,A,49356,49392] [297527988348653700,10458803988603080] (N [255,41200,C,O] [334646401390743684,7944858213607] (N [255,41200,A,49356] [260335908027502724,260337113908879623] (N [255,M,C,60154] [296365804558094468,248276851944] (L [255,35020,O,B] [260409575306563716,248276819175]) E) (L [255,41200,A,51404] [260337007539130500,7944858213640])) (N [255,R,C,61690] [297492803976564868,11347580690696] (N [255,G,C,61690] [296363605534838916,8241123393970437] (L [255,G,49356,H] [296363605534838916,259768452391173]) E) (L [255,43680,C,61690] [296365804558094468,7944858213608]))) (N [255,A,49356,65530] [260334808515874948,7944858244360] (N [255,A,49356,63736] [297491704464937092,254235462835432] (N [255,A,49356,61690] [296365804558094468,8135534810733832] (L [255,A,49356,61688] [297491704464937092,254235462835432]) E) (L [255,A,49356,H] [296365804558094468,248276819208])) (N [255,A,49402,C] [297527988348653700,363122582102280] (L [255,A,49392,C] [297527988348653700,10213709324552]) (L [255,A,C,57584] [297491704464937092,248276819175]))))) (N [F,A,45824,62448] [297491704464937092,248276819175] (N [F,41634,62208,H] [297491704464937092,248276820199] (N [F,41472,B,64426] [260373291422847108,254227946642663] (N [S,A,45875,B] [297527988348653700,319178416392] (N [V,A,56576,B] [297527988348653700,283744936266] (L [V,A,53488,D] [371837382200266884,283744936200]) E) (L [F,41472,A,62448] [260373291422847108,7758421223])) (N [F,41506,H,D] [338060384994988164,283744936200] (N [F,41472,H,D] [266002790957060228,242491656] (L [F,41472,62208,H] [297527988348653700,249343253896]) E) (L [F,41632,H,D] [260337007539130500,7758651656]))) (N [F,G,62208,H] [297527988348653700,249385197804] (N [F,G,A,62448] [260373291422847108,248276819175] (N [F,41634,H,D] [260337007539130500,7758651656] (L [F,41634,63736,D] [260337007539130500,7944858213640]) E) (L [F,G,A,62450] [260373291422847108,7944858213607])) (N [F,R,62194,D] [371837382200266884,283744936200] (L [F,R,B,65314] [371837382200266884,283744936200]) (L [F,A,45824,B] [297491704464937092,254235462835431])))) (N [3,A,49152,I,K] [77832370979475588,319079748937] (N [3,J,A,I,D] [257976356074295428,254338539951269] (N [F,A,47872,62448] [297491704464937092,254235462835431] (N [F,A,47872,62194] [297491704464937092,248276819175] (L [F,A,47872,B] [297491704464937092,248276819175]) E) (L [F,A,60928,62448] [297491704464937092,254235462835431])) (N [3,G,A,C,61632] [366062747131187332,7895951525] (N [3,G,A,I,K] [185918762036367492,12414781396138] (L [3,G,A,I,C] [257976356074295428,7948077339813]) E) (L [3,R,A,I,D] [366062747131187332,351854636733610,10]))) (N [51,34816,A,61166,B] [366062747131187332,9740554] (N [17,G,R,C,B] [185918762036367492,440482230793737386] (N [17,J,G,C,B] [185918762036367492,255335981030567] (L [15,G,A,49356,C] [257976356074295428,7945965509799]) E) (L [51,34816,A,Z,B] [185918762036367492,10282425652394])) (N [51,34867,A,C,B] [189296461756895364,327972569781509] (L [51,34850,A,C,B] [185918762036367492,21682652943919273]) (L [51,J,G,61166,B] [366062747131187332,325])))))) (N [51,A,49152,O,B] [180289262502154372,316978561843205] (N [51,G,43706,C,B] [366062747131187332,11658509722757285] (N [51,G,A,I,65532] [366062747131187332,355721193637] (N [51,40994,A,C,B] [442623940796485764,421083226373] (N [51,X,A,C,64240] [438120341169115268,11804933] (N [51,X,G,C,H] [185918762036367492,13202905804972] (L [51,34986,G,C,B] [185918762036367492,12381593968810]) E) (L [51,X,A,C,H] [438120341169115268,311697580])) (N [51,G,A,I,H] [438120341169115268,378876076] (N [51,M,G,C,H] [185918762036367492,13477783711916] (L [51,41011,A,C,B] [294005153093259396,10313600865544]) E) (L [51,G,A,I,64764] [366062747131187332,355753830725]))) (N [51,G,A,C,B] [366062747131187332,390045278373] (N [51,G,A,49395,B] [398713844429623428,12675588109412524] (N [51,G,A,49392,K] [185960578911703172,11115179269] (L [51,G,A,49392,C] [366062747131187332,297633683337385125,331]) E) (L [51,G,A,Q,B] [438120341169115268,400232203818156])) (N [51,G,A,52462,B] [366062747131187332,12222472458] (L [51,G,A,C,61682] [366062747131187332,13942091084376229]) (L [51,G,A,52476,B] [366062747131187332,352467592520])))) (N [51,43571,A,C,B] [185918762036367492,381985032] (N [51,43554,A,I,B] [444875740610171012,13376014296453] (N [51,43552,A,C,B] [191548261570580612,11903240] (N [51,G,C,O,B] [5774776941547652,12772248428647781] (L [51,G,I,C,H] [438120341169115268,13580866072741]) E) (L [51,43554,R,C,B] [185918762036367492,425478758570])) (N [51,43568,A,C,B] [191548261570580612,364328427790666] (N [51,43554,43707,C,B] [185918762036367492,405768] (L [51,43554,A,C,B] [371692246665400452,9974325509]) E) (L [51,43571,A,I,B] [77832370979475588,13699203302992267]))) (N [51,A,49152,I,65532] [185918762036367492,11005087520069] (N [51,A,43707,49392,D] [294005153093259396,297528121664733509] (N [51,A,43706,I,D] [371692246665400452,407974179566168234,9547] (L [51,43571,A,52479,B] [405469243870679172,286700872968]) E) (L [51,A,49152,I,H] [193800061384265860,312874373])) (N [51,A,49152,49395,B] [438120341169115268,318108607781] (L [51,A,49152,49392,K] [191584580887777412,9974325509]) (L [51,A,49152,C,H] [193800061384265860,9940768133]))))) (N [255,32896,C,61166,H] [297382852813787268,7399] (N [55,G,A,C,B] [366062747131187332,412390565] (N [51,A,49392,49395,D] [366062747131187332,334682897032413477] (N [51,A,49203,C,B] [77832370979475588,10458842710320389] (N [51,A,49203,I,B] [77832370979475588,338099825718633861,297] (L [51,A,49152,61166,B] [191548261570580612,310649157]) E) (L [51,A,I,52224,H] [193800061384265860,319213088940])) (N [51,A,52224,O,B] [180289262502154372,326874166502419] (N [51,A,49395,52224,B] [366062747131187332,334718012630532389] (L [51,A,49392,60154,D] [145277407334532,297528233300366346,8659208]) E) (L [51,A,C,59904,B] [185918762036367492,286966072488]))) (N [204,255,A,43770,I] [334537549739593860,334683928875244745,9] (N [85,G,I,C,H] [257976356074295428,12085009573] (N [85,35020,G,C,B] [188170561850052740,7792235751] (L [63,A,49152,C,H] [192674161477423236,9387]) E) (L [85,G,Q,C,B] [257976356074295428,7937104977125])) (N [238,35071,A,C,B] [185918762036367492,169125] (L [204,255,A,49392,60154] [334537549739593860,9079837958441]) (L [255,32896,C,O,H] [336789349553279108,236903])))) (N [255,34986,43770,C,B] [296256952906944644,349209697544] (N [255,J,A,I,65532] [190422361663737988,7576869] (N [255,32972,A,C,H] [261354055794823300,248276819176] (N [255,32960,A,C,H] [261354055794823300,7399] (L [255,32938,C,O,B] [406595143777521796,302440]) E) (L [255,33008,A,C,H] [297382852813787268,311665928])) (N [255,J,Z,B,H] [297382852813787268,8456] (N [255,J,O,B,K] [402091544150151300,9737381] (L [255,J,I,61166,H] [145277407334532]) E) (L [255,34986,43758,C,B] [296256952906944644,5351]))) (N [255,35020,A,C,61690] [297382852813787268,8133335787478279] (N [255,34986,C,60154,B] [297382852813787268,9179695947016] (N [255,34986,C,O,B] [406595143777521796,173288] (L [255,34986,49392,C,60154] [297382852813787268,183886946568]) E) (L [255,35020,A,I,H] [262479955701665924,242457928])) (N [255,35054,A,C,B] [296256952906944644,244587752] (L [255,35020,A,Z,B] [261354055794823300,9805160]) (L [255,35066,A,C,B] [296256952906944644,366172907877114120])))))))
def b2_5_1_p1 : BH := (N [F,X,G,H,K] [290627453372731524,237733] (N [V,34816,A,B,K] [185918762036367492,11282082337962] (N [255,A,I,C,64248] [441498040889643140,236777] (N [255,A,43770,I,C] [263605855608508548,7944925390090] (N [255,R,43770,C,B] [261354055794823300,11280975207688] (N [255,G,49352,C,61690] [257976356074295428,443613542103651498,10474] (N [255,M,C,Z,H] [297382852813787268,243540231] (L [255,X,C,Z,H] [294005153093259396,9079736148133]) E) (L [255,G,49356,C,H] [257976356074295428,441643215214616741,236])) (N [255,A,43720,C,B] [335663449646436484,8207008534960391] (N [255,R,C,O,B] [368314546944872580,270631] (L [255,R,I,C,H] [296256952906944644,11150565708]) E) (L [255,A,43724,C,B] [297382852813787268,395042748604679]))) (N [255,A,I,51450,C] [300760552534315140,10723690] (N [255,A,I,49402,C] [371692246665400452,10975717704] (N [255,A,I,49356,H] [332285749925908612,242460968] (L [255,A,43770,49392,C] [297382852813787268,334682861540221192,7]) E) (L [255,A,I,51404,H] [296256952906944644,236905])) (N [255,A,I,C,61690] [368314546944872580,7758653768] (L [255,A,I,C,60154] [296256952906944644,7825826121]) (L [255,A,I,C,63738] [296256952906944644,7576907])))) (N [255,A,49392,C,O] [336789349553279108,284819760394] (N [255,A,49356,60108,B] [297382852813787268,8017906245895] (N [255,A,49352,C,61690] [368314546944872580,254235462838600] (N [255,A,49352,49356,H] [332285749925908612,7944858216744] (L [255,A,I,C,H] [296256952906944644,236873]) E) (L [255,A,49356,Q,H] [332285749925908612,7758650760])) (N [255,A,49386,C,61690] [263605855608508548,11277920643400] (N [255,A,49386,C,B] [263605855608508548,368425738551175496,10] (L [255,A,49376,C,61690] [263605855608508548,11277819980104]) E) (L [255,A,49392,49402,C] [297382852813787268,370784191933325576]))) (N [4369,32896,C,H,D] [185918762036367492,282667949223] (N [255,A,51434,C,B] [264731755515351172,250457858408] (N [255,A,49402,C,B] [261354055794823300,297597399420117256,346299624] (L [255,A,49392,C,61690] [261354055794823300,370780893364887816]) E) (L [255,A,C,60104,B] [262479955701665924,244587752])) (N [4369,X,C,H,D] [257976356074295428,9907115237] (L [4369,J,G,B,K] [366062747131187332,325]) (L [4369,G,Q,B,D] [257976356074295428,7521670373]))))) (N [12850,F,41634,H,D] [260228155887980676,13060185480] (N [V,A,I,H,D] [180289262502154372,11282085582144] (N [V,M,C,H,D] [5774776941547652,281758721545477] (N [V,39355,A,B,D] [185918762036367492,8659304] (N [V,39219,A,B,D] [185918762036367492,300905833159726437,10] (L [V,J,B,H,D] [5774776941547652,277094656]) E) (L [V,X,C,H,D] [5774776941547652,281758721545477])) (N [V,G,48042,C,B] [366062747131187332,405614521174201509,11] (N [V,G,A,56780,B] [366062747131187332,377754789] (L [V,G,A,C,61936] [366062747131187332,405614521174201509,11]) E) (L [V,A,47872,C,B] [185918762036367492,12678752221009061]))) (N [P,F,45232,H,D] [257976356074295428,8559851] (N [V,A,53747,B,D] [366062747131187332,11381942525960] (N [V,A,C,B,61696] [185918762036367492,283845596328] (L [V,A,Q,B,D] [185918762036367492,279188640]) E) (L [5431,A,C,B,D] [185918762036367492,173184165])) (N [P,F,47872,48059,62194] [261354055794823300] (L [P,F,46003,H,D] [261354055794823300,7610600]) (L [P,F,47872,B,H] [189296461756895364,243506343])))) (N [S,F,A,62259,62448] [297382852813787268,336138] (N [12850,F,A,62208,H] [260228155887980676,253643365768] (N [12850,F,A,B,64256] [260228155887980676,183796020518119] (N [12850,F,A,B,62208] [260228155887980676,260266676648647911] (L [12850,F,A,47872,B] [260228155887980676,8135463943773256]) E) (L [12850,F,A,62208,62451] [440372140982800516,7495])) (N [S,F,A,61488,H] [408846943591207044,267560] (N [S,F,43554,B,H] [297382852813787268,267561] (L [S,F,G,62451,H] [260228155887980676,283845733735]) E) (L [S,F,A,B,64050] [446001640517013636,303369]))) (N [13106,F,A,B,64000] [260228155887980676,8116656910567] (N [13106,F,G,A,B] [252346856540082308,260337113775709415,7] (N [13090,F,G,B,H] [261354055794823300,9044403395815] (L [S,F,A,62259,H] [297382852813787268,12853516]) E) (L [13106,F,G,B,H] [254598656353767556,260337113775709415,0])) (N [F,32896,61166,H,D] [257976356074295428,8833373445] (L [F,32896,O,H,D] [257976356074295428,243569960]) (L [F,J,G,B,65530] [257976356074295428,7612645])))))) (N [F,43554,47802,B,D] [296256952906944644,176395561] (N [F,G,A,I,65532] [185918762036367492,242554085] (N [F,41472,C,62208,H] [189332781074092164,252461485195010213,8] (N [F,M,G,H,K] [182541062315839620,242491653] (N [F,X,A,H,K] [298508752720629892,270501] (N [F,X,A,64240,K] [198303661011636356,8453] (L [F,X,G,H,65530] [290627453372731524,7]) E) (L [F,X,Z,H,D] [77832370979475588,70643895932165])) (N [F,41472,A,B,K] [190422361663737988,7946071449861] (N [F,41472,A,C,62448] [185955081353564292,7944850873608] (L [F,M,Z,H,D] [77832370979475588,7705414767877]) E) (L [F,41472,C,B,64426] [185955081353564292,253994944666888]))) (N [F,41634,I,H,D] [185918762036367492,411409639] (N [F,41506,C,H,D] [185955081353564292,10428056351285416] (N [F,41506,A,B,K] [334537549739593860,290593469374629] (L [F,41472,C,H,D] [185955081353564292,8312729060516008]) E) (L [F,41632,C,H,D] [185955081353564292,8865947879])) (N [F,41634,C,62208,H] [185955081353564292,248277901543] (L [F,41634,Q,H,D] [185918762036367492,259772749354279]) (L [F,41634,C,H,D] [185955081353564292,8865947879])))) (N [F,G,A,62448,K] [190422361663737988,252572967173] (N [F,G,A,B,65330] [371692246665400452,242397418] (N [F,G,A,Z,62448] [366062747131187332,258770982838437] (N [F,G,A,C,62450] [258012675391492228,260337115050811557] (L [F,G,A,C,62448] [185955081353564292,248276819208]) E) (L [F,G,A,61632,65532] [188170561850052740,10602])) (N [F,G,A,62192,K] [191548261570580612,242589957] (N [F,G,A,B,K] [190422361663737988,242589957] (L [F,G,A,B,65480] [298508752720629892,236937]) E) (L [F,G,A,62194,K] [370566346758557828,248315650213]))) (N [F,43552,A,B,K] [190422361663737988,11804933] (N [F,G,C,62208,H] [185955081353564292,282805412104] (N [F,G,I,H,K] [185918762036367492,243635372] (L [F,G,47802,B,K] [185918762036367492,251502176426]) E) (L [F,G,O,B,K] [330033950112223364,248413263013])) (N [F,43554,A,B,65472] [334537549739593860,5548328] (L [F,43554,R,B,K] [190422361663737988,348397829]) (L [F,43554,A,B,K] [334537549739593860,8900583589]))))) (N [51,32930,A,I,B,D] [10496115304697988] (N [F,A,47872,C,62448] [185955081353564292,248277900519] (N [F,A,45824,B,K] [185918762036367492,262625198749258921] (N [F,R,O,B,D] [296256952906944644,336105] (N [F,R,A,B,65328] [371692246665400452,10889386] (L [F,43554,O,B,D] [334537549739593860,5512489]) E) (L [F,A,45824,C,62448] [185955081353564292,248311422183])) (N [F,A,47666,B,D] [296256952906944644,351358132521] (N [F,A,47664,B,K] [185918762036367492,11279936956585] (L [F,A,47616,B,K] [185918762036367492,249351640233]) E) (L [F,A,47872,C,62194] [185955081353564292,242491623]))) (N [F,A,60104,B,D] [261354055794823300,309568744] (N [F,A,I,64248,D] [257976356074295428,243506346] (N [F,A,47872,B,K] [185918762036367492,256468880463017] (L [F,A,47872,Z,B] [185918762036367492,8207007362585861]) E) (L [F,A,Q,62448,D] [185918762036367492,8242187438625959])) (N [3,A,I,O,D,K] [408883262908403844,11264] (L [3,G,R,A,C,B] [177305948292]) (L [15,J,G,A,I,C] [246025425028])))) (N [51,J,A,49395,B,D] [9337470567190660] (N [51,34867,G,A,C,B] [369655986564239492] (N [51,34816,43571,A,C,B] [8973398970500] (N [51,32947,A,C,B,D] [9080773152900] (L [51,32930,A,49395,B,D] [281795090321540]) E) (L [51,34816,A,43707,C,B] [9145197662340])) (N [51,J,43571,A,C,B] [11549447444107396] (N [51,J,G,C,B,H] [8973398970500] (L [51,J,G,A,I,B] [13616258617476]) E) (L [51,J,A,I,H,D] [314744901764]))) (N [51,35003,A,I,B,D] [10217865744516] (N [51,J,61166,B,H,D] [9298887802228868] (N [51,J,O,B,D,K] [9836826756] (L [51,J,A,O,B,D] [314744901764]) E) (L [51,35003,G,A,C,B] [369585617820061828])) (N [51,X,A,43707,C,B] [417824116868] (L [51,X,43571,A,C,B] [13023449220]) (L [51,X,A,C,Z,B] [8973398970500])))))))
def b2_5_1_p2 : BH := (N [255,32938,A,C,B,64764] [7979114041476] (N [51,A,49392,60154,D,K] [300902425002381444,10494312] (N [51,43554,A,43707,C,B] [5507256452] (N [51,G,A,43707,C,B] [5507256452] (N [51,41139,G,A,C,B] [421045342340] (N [51,M,C,61166,H,D] [297563208154222724] (N [51,M,43571,A,C,B] [421045342340] (L [51,41011,G,A,C,B] [13944290069844100]) E) (L [51,41136,A,43707,I,D] [12443732545668])) (N [51,G,A,43706,C,B] [12271933853828] (N [51,G,R,A,I,B] [13611963650180] (L [51,G,43571,A,C,B] [5507256452]) E) (L [51,G,A,43707,I,B] [12512452022404]))) (N [51,G,A,C,O,B] [13520871792709764] (N [51,G,A,49395,C,B] [410153195617259652,10504] (N [51,G,A,I,61166,B] [11003844759684] (L [51,G,A,I,C,H] [9332832002510980,320]) E) (L [51,G,A,Q,C,B] [397204082790532])) (N [51,G,C,61166,B,H] [10455433374470276,11616] (N [51,G,C,Z,B,H] [12566495699800196,363] (L [51,G,C,O,B,K] [9836826756]) E) (L [51,43554,43571,A,C,B] [349104640132])))) (N [51,A,43707,I,52224,B] [10450170965790852] (N [51,R,A,I,52224,B] [13524302397837444] (N [51,43571,A,I,C,B] [432672396344955012,10] (N [51,43571,A,43707,C,B] [10875965572] (L [51,43571,R,A,C,B] [290448375681156]) E) (L [51,R,A,49152,I,B] [432768091437535364])) (N [51,A,43707,49152,I,B] [324589028945039492] (N [51,R,C,O,B,D] [397101003575428] (L [51,R,I,O,B,D] [422600224411780]) E) (L [51,A,43707,49152,C,B] [9302214254399620]))) (N [51,A,I,O,D,65532] [372685347257192580] (N [51,A,I,O,H,D] [387417999806596] (N [51,A,I,60104,B,D] [400227739766916] (L [51,A,49152,O,B,K] [10072945201284]) E) (L [51,A,I,O,64764,D] [407904834998636676])) (N [51,A,I,61166,H,D] [407857521638903940] (L [51,A,I,60155,B,D] [12404004098180]) (L [51,A,49392,C,60154,D] [297419172130984068,8869159275]))))) (N [55,A,C,O,B,D] [5674864087172] (N [51,A,C,O,B,D] [336966406358831236,265] (N [51,A,52224,O,B,K] [314779504772] (N [51,A,Q,O,B,D] [10143172072181892] (N [51,A,49395,60155,B,D] [12736742834704516] (L [51,A,49395,O,B,D] [337008016001994884,364]) E) (L [51,A,Q,61166,B,D] [8801600278660])) (N [51,A,C,59904,O,B] [10520304560509060] (N [51,A,C,57568,H,D] [337036775103008900,8] (L [51,A,52224,61166,B,H] [334682828082122884]) E) (L [51,A,C,60104,B,D] [281789721612420]))) (N [51,43707,I,O,B,D] [12711768673620100,12] (N [51,A,C,60928,B,H] [405716669420408964,8448] (N [51,A,C,60155,B,D] [290280871956612] (L [51,A,C,60154,B,D] [297419172130984068,8867032363]) E) (L [51,A,C,61166,U,H] [290589035860100])) (N [55,G,A,Q,C,B] [314744901764] (L [51,43707,C,O,B,D] [12710669161992324]) (L [55,A,Q,61166,B,D] [316836654747780])))) (N [250,255,M,A,Q,C] [188139881824915588,7] (N [170,255,J,C,O,B] [252467875972] (N [119,G,A,I,C,B] [11681491918655620] (N [85,G,C,Z,B,H] [405611116304142468,352] (L [85,J,G,I,C,B] [254233211441284]) E) (L [119,A,C,O,B,D] [9012874118828164])) (N [234,255,J,C,O,B] [5750026014852] (N [204,255,A,I,61166,H] [325634895253636] (L [204,255,A,I,O,H] [10075058081924]) E) (L [238,255,J,A,I,B] [254166639448196]))) (N [255,32938,A,I,C,H] [419971600516] (N [250,255,A,49392,C,60154] [294041579784638596] (N [250,255,A,I,C,O] [185957213804826756,11] (L [250,255,A,I,Q,C] [185891142175428740,5]) E) (L [255,32938,A,I,C,61690] [351252123780])) (N [255,32938,A,49386,C,B] [9184926109828] (L [255,32938,A,I,C,64764] [7947975528580]) (L [255,32938,A,C,O,B] [8803747762308])))))) (N [255,R,A,I,C,H] [11373733889577092] (N [255,34986,A,Q,C,B] [400607844372612] (N [255,J,A,C,B,64200] [3359772804] (N [255,J,A,I,52462,B] [253541617796] (N [255,J,G,I,61166,B] [11505541067182212] (N [255,J,G,I,C,H] [360582816611831940] (L [255,J,G,A,I,64764] [11246510411908]) E) (L [255,J,G,C,O,B] [314744901764])) (N [255,J,A,49386,C,B] [258090949022978180,5] (N [255,J,A,I,H,K] [7873887342724] (L [255,J,A,I,Z,B] [252204989475328132]) E) (L [255,J,A,C,60096,B] [9253497514102916]))) (N [255,J,C,Z,B,H] [8728481924] (N [255,J,I,61166,H,D] [135300] (N [255,J,A,O,B,K] [5507256452] (L [255,J,A,57536,Z,B] [351852449370244]) E) (L [255,J,C,59904,O,B] [314744901764])) (N [255,34986,A,I,C,63738] [7654740100] (L [255,J,O,B,D,K] [9836826756]) (L [255,34986,A,I,C,H] [7654740100])))) (N [255,G,A,Q,C,B] [260188711982076036] (N [255,X,G,Q,C,H] [432354537626538116] (N [255,34986,A,C,B,61692] [289454090752132] (N [255,34986,A,C,O,B] [138547332] (L [255,34986,A,51434,C,B] [11949707396]) E) (L [255,35066,A,C,B,H] [282532647044])) (N [255,G,A,49352,C,B] [260435002586697860,236935] (N [255,G,A,I,C,63736] [12634768499937412] (L [255,M,G,Q,C,H] [252210552531718276]) E) (L [255,G,A,49352,C,61690] [263575104716411012,7740648]))) (N [255,G,Q,Z,B,H] [264595451506987140] (N [255,G,I,Q,C,H] [13371445481604] (N [255,G,A,C,60104,B] [246025425028] (L [255,G,A,Q,Z,B] [7976966557828]) E) (L [255,G,Q,C,O,B] [8011326296196])) (N [255,R,A,I,C,B] [360545263565279364,332] (L [255,G,C,60104,B,H] [387205398925444]) (L [255,R,A,I,C,64248] [11684620802330756]))))) (N [255,A,Q,C,60104,B] [3359772804] (N [255,A,I,49386,C,61690] [138547332] (N [255,R,A,C,60104,B] [138547332] (N [255,R,A,C,57536,B] [8728481924] (N [255,R,A,Q,C,B] [3381005910151300] (L [255,R,A,I,Z,B] [11270105992401028]) E) (L [255,R,A,C,57568,B] [7945828044932])) (N [255,R,C,O,B,D] [351286726788] (N [255,R,I,C,O,B] [425862252073092] (L [255,R,A,C,O,B] [138547332]) E) (L [255,A,49152,C,O,H] [9802223748]))) (N [255,A,49352,49386,C,61690] [354473349252] (N [255,A,I,C,60104,B] [7810536575108] (N [255,A,I,49402,C,H] [138547332] (L [255,A,I,49386,C,H] [138547332]) E) (L [255,A,49352,49386,C,B] [359894775632004])) (N [255,A,Q,51434,C,B] [13023449220] (L [255,A,49386,C,O,B] [13446607409284]) (L [255,A,Q,C,59904,B] [105833501429892])))) (N [4369,G,C,B,H,K] [326732259397764] (N [4369,J,G,I,B,D] [368177315223572612,7] (N [1335,J,A,C,B,D] [5507256452] (N [255,A,C,60104,B,D] [316926988420] (L [255,A,Q,C,60928,B] [116828617707652]) E) (L [1335,A,C,61166,B,D] [177305948292])) (N [4369,G,A,I,B,K] [8973398970500] (N [4369,M,C,H,D,K] [9298850221265028] (L [4369,J,B,H,D,K] [298655126279819396,0]) E) (L [4369,G,Q,C,B,D] [5507256452]))) (N [4369,A,C,B,64200,D] [8162951630557316] (N [4369,A,C,60096,B,D] [5507256452] (N [4369,R,C,B,H,D] [1379896791172] (L [4369,R,C,B,64248,D] [44157771059332]) E) (L [4369,A,C,U,H,K] [291650966524036])) (N [V,J,A,57536,B,D] [8728481924] (L [V,J,A,I,B,D] [8728481924]) (L [V,J,A,B,61939,D] [8804821504132])))))))
def b2_5_1_p3 : BH := (N [S,F,G,Q,B,H] [12568770958725252] (N [5431,R,A,C,B,D] [177305948292] (N [V,A,I,Z,H,D] [352124140654724] (N [V,G,C,61939,H,D] [9403406905118852] (N [V,G,A,Q,B,D] [280385163396] (N [V,X,C,Z,H,D] [280419766404] (N [V,X,A,C,B,K] [280385163396] (L [V,J,Z,B,H,D] [8763084932]) E) (L [V,M,C,Z,H,D] [283640991876])) (N [V,G,C,B,H,K] [12397170909122692] (N [V,G,C,B,H,65450] [405611116304142468,0] (L [V,G,Q,B,H,D] [387308478140548]) E) (L [V,G,C,B,H,65530] [396709470165667972,0]))) (N [V,A,47872,47923,C,B] [9145197662340] (N [V,A,45363,C,B,D] [290279798214788] (N [V,R,C,B,H,D] [290448375681156] (L [V,R,A,I,B,D] [8728481924]) E) (L [V,A,45491,C,B,D] [9071109476484])) (N [V,A,48059,I,B,D] [399397737336964] (L [V,A,47872,48059,C,B] [8728481924]) (L [V,A,I,C,H,D] [11267972467396740])))) (N [V,A,C,B,H,D] [405611116304142468,0] (N [V,A,C,60104,B,D] [5507256452] (N [V,A,Q,B,H,D] [12393872374239364] (N [V,A,Q,Z,B,D] [5378180] (L [V,A,Q,C,B,D] [5507256452]) E) (L [V,A,C,57536,H,D] [12666551257927812])) (N [V,A,C,B,63736,D] [5674864087172] (N [V,A,C,B,61696,61939] [383464378500] (L [V,A,C,O,B,D] [5674864087172]) E) (L [V,A,C,B,64248,D] [5674864087172]))) (N [V,47923,C,B,H,D] [12784302081314948] (N [V,A,C,61939,64240,D] [290654534111364] (N [V,A,C,B,64507,D] [275016454276] (L [V,A,C,B,64499,D] [286827614340]) E) (L [V,A,C,61939,H,D] [297633405099708548])) (N [5431,G,A,C,B,D] [2376329203844] (L [V,48059,C,B,H,D] [398409894858884]) (L [5431,G,C,B,H,D] [70546050125956]))))) (N [P,F,A,B,64200,D] [294290072633741444] (N [P,F,G,B,H,K] [9191239815663748] (N [8704,F,48059,B,H,D] [9151640113284] (N [8704,F,A,B,64507,D] [282532647044] (N [8704,F,A,Q,B,D] [240656715908] (L [5431,A,C,60104,B,D] [135300]) E) (L [8704,F,A,62451,H,D] [9079699411076])) (N [P,F,G,Q,B,D] [6065156459204740] (N [P,F,G,I,H,D] [294919436636292] (L [P,12850,F,M,H,D] [7944754303108]) E) (L [P,F,G,O,B,D] [176172180836484]))) (N [P,F,A,60096,B,D] [5702316548296836] (N [P,F,A,I,H,D] [282532647044] (N [P,F,A,I,64240,D] [248172908676] (L [P,F,G,62451,H,D] [9298991955185796]) E) (L [P,F,A,Q,62194,D] [8975546454148])) (N [P,F,A,61632,H,D] [282532647044] (L [P,F,A,61488,H,D] [8980915163268]) (L [P,F,A,B,64050,D] [184822141060])))) (N [12850,F,G,Q,B,D] [5819035505791108] (N [12850,F,X,G,H,D] [13469155987588] (N [12850,S,F,A,U,H] [330107029950596] (N [12850,S,F,G,B,H] [446110632828342404] (L [12800,F,A,Q,B,D] [253541617796]) E) (L [12850,F,32896,A,H,D] [7979114041476])) (N [12850,F,41634,C,H,D] [9838923908] (N [12850,F,M,G,H,D] [259767276802180] (L [12850,F,X,A,H,D] [277163937924]) E) (L [12850,F,G,I,H,D] [181839390183556]))) (N [12850,F,A,Q,62194,D] [10455435521953924] (N [12850,F,A,I,64000,D] [5818932426576004] (N [12850,F,A,I,O,D] [185957351243780228,9] (L [12850,F,A,49152,H,D] [5682380279940]) E) (L [12850,F,A,I,H,D] [5677011570820])) (N [S,F,G,A,Q,B] [294119608602988676,11] (L [12850,F,A,C,62208,H] [9838923908]) (L [S,F,G,A,62451,H] [299813979323240580,264])))))) (N [F,G,A,I,B,65416] [263883071051403396] (N [F,J,A,47664,B,D] [359820687446148] (N [13106,F,G,C,B,H] [7944858112132] (N [13090,F,G,A,I,B] [8065165962645636] (N [S,F,A,Q,B,64000] [9191071238197380] (N [S,F,G,61166,B,H] [405578201822269572,11] (L [S,F,G,C,62451,H] [386794655876]) E) (L [S,F,A,Q,62448,D] [287901356164])) (N [13090,F,A,Q,B,D] [248172908676] (N [13090,F,A,I,H,D] [248172908676] (L [13090,F,G,C,B,H] [5677115379844]) E) (L [13104,F,J,G,A,B] [183866614747268]))) (N [F,J,G,I,B,65450] [359788475191428] (N [F,J,G,A,I,Y] [351252123780] (N [13106,F,A,Q,B,D] [360542205548564612] (L [13106,F,A,I,H,D] [8135603426300036,17]) E) (L [F,J,G,47802,B,D] [8051054743684])) (N [F,J,G,O,B,D] [7881614092800132] (L [F,J,G,I,H,D] [365325761777796]) (L [F,J,G,B,H,K] [7976966557828])))) (N [F,X,C,Z,H,D] [280419766404] (N [F,X,G,Q,H,D] [422492850229380] (N [F,J,59904,O,B,D] [8011326296196] (N [F,J,A,B,64200,D] [138547332] (L [F,J,A,60096,B,D] [7704236134532]) E) (L [F,J,Z,B,H,D] [8973398970500])) (N [F,X,A,C,64240,K] [8763084932] (N [F,X,G,C,H,65530] [252280921310498948] (L [F,X,G,C,H,K] [280419766404]) E) (L [F,X,A,Z,B,K] [5507256452]))) (N [F,G,R,A,B,65532] [10875965572] (N [F,M,C,Z,H,D] [8763084932] (N [F,M,G,C,H,K] [8763084932] (L [F,M,G,Q,H,D] [8303792198127748]) E) (L [F,41472,A,C,B,K] [421079945348])) (N [F,G,A,47802,B,K] [7942606819460] (L [F,G,A,47666,B,D] [351252123780]) (L [F,G,A,I,B,65314] [260505165172445316]))))) (N [F,43554,A,O,B,D] [138547332] (N [F,G,I,Q,H,D] [2616847372420] (N [F,G,A,Q,B,65480] [246605349523588] (N [F,G,A,I,H,K] [260373326856327300] (N [F,G,A,I,63736,D] [260477883540181124] (L [F,G,A,I,62194,D] [260162220623794308,7499]) E) (L [F,G,A,Q,B,D] [368415840527323268])) (N [F,G,A,O,B,K] [7942606819460] (N [F,G,A,60104,B,D] [11071490494596] (L [F,G,A,Q,B,K] [8277300839846020]) E) (L [F,G,47666,B,H,D] [424266567812]))) (N [F,43554,A,47666,B,D] [9802223748] (N [F,G,C,O,B,K] [9836826756] (N [F,G,Q,O,B,D] [246605349523588] (L [F,G,I,C,H,K] [173150340]) E) (L [F,G,60104,B,H,D] [83940979380356])) (N [F,43554,A,I,64242,D] [325632747769988] (L [F,43554,A,47802,B,D] [138547332]) (L [F,43554,A,60130,B,D] [9802223748])))) (N [F,R,I,O,B,D] [419971600516] (N [F,R,A,Q,B,D] [246025425028] (N [F,R,A,I,B,D] [13518503118246020] (N [F,R,A,47800,B,D] [10875965572] (L [F,R,A,45232,B,D] [2611589362618500]) E) (L [F,R,A,I,64248,D] [419971600516])) (N [F,R,A,60104,B,D] [138547332] (N [F,R,A,57568,B,D] [2259745641730180] (L [F,R,A,57536,B,D] [2251808542167172]) E) (L [F,R,A,O,B,D] [138547332]))) (N [F,A,Q,60104,B,D] [5507256452] (N [F,A,I,60104,B,D] [7654740100] (N [F,A,45232,B,D,65314] [249246650500] (L [F,R,C,O,B,D] [282567250052]) E) (L [F,A,Q,59904,B,D] [70649129341060])) (N [F,A,Q,Z,B,D] [138547332] (L [F,A,Q,60928,B,D] [363119222329476]) (L [F,A,C,60104,B,D] [282567250052])))))))
def b2_5_1 : BH := (N [51,41008,43571,A,C,B] [400645425336452] (N [255,35066,43770,C,B] [296256952906944644,349210746120] b2_5_1_p0 b2_5_1_p1) (N [V,J,C,B,H,D] [280385163396] b2_5_1_p2 b2_5_1_p3))
theorem b2_5_1_p0_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1_p0 = true := by decide +kernel
theorem b2_5_1_p1_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1_p1 = true := by decide +kernel
theorem b2_5_1_p2_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1_p2 = true := by decide +kernel
theorem b2_5_1_p3_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1_p3 = true := by decide +kernel
theorem b2_5_1_ok : bAllH (chkStateB2H E b2_4_1 5 1) b2_5_1 = true := (bAllH_n_split (by decide +kernel) (bAllH_n_split (by decide +kernel) b2_5_1_p0_ok b2_5_1_p1_ok) (bAllH_n_split (by decide +kernel) b2_5_1_p2_ok b2_5_1_p3_ok))
def b2_6_1_p0 : BH := (N [51,A,C,B,64000] [189296461756895364,621932340044898476,441675344895017352,11529] (N [17,G,A,C,B] [185918762036367492,296295542151156967,8135534810504426] (N [3,A,C,61632,D] [191548261570580612,334714783747352746,335845047513657642,10] (N [F,41634,H,D] [252456807702859908,7792230792] (N [255,A,49356,H] [440341354657222788,240761679880] (N [204,255,A,49392] [334858607134904452,8660232] (N [51,A,49392,D] [11267937033916548,11540757513250821] (L [15,43530,C,B] [188420150989557892,8199308735355050]) E) (N [255,A,49356,B] [298618703883407492,256426969929926] (L [255,G,C,61690] [369406361991254148,11272479100283141]) E)) (N [255,A,51404,B] [298618703883407492,250424303814] (N [255,A,49392,C] [298653888255496324,10215851565344] (L [255,A,49356,Y] [368456383944855684,8276031781935272]) E) (N [255,A,C,B] [298618703883407492,250424303814] (L [255,A,C,57584] [298618703883407492,250424303849]) E))) (N [F,A,B,D] [262589906864443524,212844387624] (N [F,A,47872,B] [333521600995528836,249350562025] (N [F,A,45824,B] [333521600995528836,246573073408233] (L [F,G,A,62448] [261288085097156740,242908135659]) E) (N [F,A,B,64256] [262589906864443524,212844387624] (L [F,A,B,62208] [262589906864443524,217917252771112]) E)) (N [3,G,A,C,B] [257976356074295428,372927035906168039,260088624315604197] (N [1,A,C,B,D] [257976356074295428,260337045221907623,260445965695294695] (L [F,A,62208,62448] [441607992052420740,242908135659]) E) (N [3,A,I,D,K] [191548261570580612,371734235379471530,11611197134929931] (L [3,A,I,C,D] [188170561850052740,334714783752590503,371874940812764167]) E)))) (N [15,G,C,B,65450] [257976356074295428,296365842240871591,260334914920324330] (N [10,15,G,C,B] [403217444056993924,260334914912885991,260442670314525925] (N [3,A,C,61683,D] [188170561850052740,260337113941384359,8133442088015079] (N [3,A,C,B,65283] [260228155887980676,260337113943416037,254168957953191] (L [3,A,C,B,D] [257976356074295428,260334914853115109,370675405745790183,7397]) E) (N [7,A,C,B,D] [257976356074295428,260266743049721061,369549507986431207,236709] (L [3,A,52431,B,D] [260228155887980676,260337113943416037,254170065250471]) E)) (N [15,G,A,C,B] [257976356074295428,296363709791640807,260477851431836842] (N [15,G,A,I,C] [402091544150151300,366171846853434699,246543313907051] (L [10,21855,C,B,D] [260228155887980676,188279519903456483,248311422183]) E) (N [15,G,C,B,H] [257976356074295428,258085314060588263,8135539105830251] (L [15,G,A,C,61695] [257976356074295428,260267879070604519,253994709785831]) E))) (N [15,A,C,57568,D] [188170561850052740,260337045221905639,186135472332053735,231] (N [15,43530,C,B,D] [257976356074295428,223110912353211717,332468412879184200,212808673608] (N [15,43530,A,C,B] [260228155887980676,295202625512774887,260337113945578666,7393] (L [15,G,C,B,65530] [257976356074295428,368421305907911847,248276917482]) E) (N [15,43535,A,C,B] [257976356074295428,264804429619961063,404452302019275111,231] (L [15,43530,C,B,Y] [258083112855146628,264840818762880229,7944925325543]) E)) (N [15,A,C,B,65290] [257976356074295428,259209014946208999,260442666085620967,242390344] (N [15,A,C,B,D] [257976356074295428,223110912252548325,369549507986431207,202917] (L [15,A,C,61632,D] [191548261570580612,370638951101568298,222164340221226345,6]) E) (L [15,A,C,B,65292] [257976356074295428,188277320813090021,44164331829696679,254164698635591]))))) (N [51,A,I,U,B] [446001640517013636,334714748455265669,326869874681129] (N [51,34816,A,C,B] [185918762036367492,333593245480132896,319213020168] (N [17,43707,C,B,D] [257976356074295428,260337113941382375,248380628199] (N [17,A,C,B,D] [257976356074295428,260334912770645159,260443766571375847] (N [17,A,C,60928,B] [257976356074295428,188209151092169895,260340446838103271,7] (L [17,R,C,B,D] [185918762036367492,299847065809458506,369658365040668938,10508]) E) (N [17,A,52445,B,D] [257976356074295428,260337113943416039,248311422215] (L [17,A,C,B,65297] [257976356074295428,260337113876372647,248380628199]) E)) (N [31,A,C,B,D] [257976356074295428,222019097206166757,370675304814058726,6341] (N [21,A,C,B,D] [257976356074295428,260266676412652711,371801204718804199,231] (L [19,A,C,B,D] [257976356074295428,260266676412716261,369549336187739367,7397]) E) (N [48,51,A,I,D] [10278376568918148,371909818105997632,371946411187841194,10537] (L [34,21879,C,B,D] [191548261570580612,297528124852538632,290554883875080]) E))) (N [51,43554,A,C,B] [9152476662075524,369625341033971968,334405887722828041] (N [51,G,A,C,B] [5774776941547652,298791537797502208,373073512648515882] (N [51,G,A,I,B] [5774776941547652,406842782158848395,396505173846240555] (L [51,X,A,C,B] [5774776941547652,333593109118222601,10214808133928]) E) (N [51,G,C,B,H] [438120341169115268,438410888231627948,446290675951997963,12] (L [51,G,A,52479,B] [5774776941547652,297528130224333064,290557767557384]) E)) (N [51,A,49152,C,B] [9152476662075524,297564448461455525,10214808232968] (N [51,A,49152,I,B] [13656076289446020,334719146192568485,9673408809] (L [51,43571,A,C,B] [366062747131187332,360604629951905952,11259424280686601]) E) (L [51,A,I,52224,B] [11404276475760772,324586047347532805,334719146489324841,297])))) (N [51,A,Q,B,D] [193800061384265860,10459838976241836,442801139579486601,12585] (N [51,A,I,D,65532] [366062747131187332,12747920689670314,11339060029760] (N [51,A,I,H,D] [446001640517013636,12820490677006508,444005175302433797] (N [51,A,I,B,65331] [443749840703328388,10565526444352901,10459963664405801] (L [51,A,I,B,D] [443749840703328388,406776605111037317,334754326611602825,330]) E) (N [51,A,I,D,Y] [371692246665400452,409059362143906117,363222509365579] (L [51,A,I,64764,D] [366062747131187332,334714782841383082,334754331968743712,330]) E)) (N [51,A,49392,B,D] [441498040889643140,405650705439075721,11550550318756104,10821928] (N [51,A,49392,52479,D] [297382852813787268,297528130221184330,9079569522952] (L [51,A,49392,C,D] [294005153093259396,334577270873429317,370817168761430024,363123647521065]) E) (N [51,A,49395,B,D] [443749840703328388,446243402348374341,372678790862612832,338284] (L [51,A,49392,D,K] [366275091388043396,297519059319297349,363194589653320]) E))) (N [51,A,C,60928,B] [189296461756895364,369652865399267498,335882463077474560,328] (N [51,A,52224,61166,B] [369440446851715204,297248888627472554,353572749320] (N [51,A,52224,52479,B] [297382852813787268,297528130223251781,9079863124232] (L [51,A,52224,C,B] [369440446851715204,297564448461465765,10459972254311752]) E) (N [51,A,52416,B,D] [371692246665400452,335845042139998533,335844908968782187,329] (L [51,A,52275,C,B] [366062747131187332,371558146015302981,370749077392238921,9523]) E)) (N [51,A,C,61488,B] [443749840703328388,334719249581122917,334402487015843113,297] (N [51,A,C,U,H] [441498040889643140,180439079820992684,432530318860544] (L [51,A,C,U,B] [441498040889643140,334683824690733317,334719112004903176]) E) (L [51,A,C,61491,B] [366062747131187332,445867680656076972,334719250651591049,12])))))) (N [136,255,A,C,61688] [297382852813787268,10458838348341416] (N [85,A,49360,C,D] [294005153093259396,297422472851135655,297600663625638120,8456] (N [63,G,A,C,B] [402091544150151300,336831338436012363,373072381028443467] (N [51,A,52462,B,D] [294005153093259396,299847071111058762,299676647882240266,336266] (N [51,A,C,B,65314] [294005153093259396,299815013542270282,298550749049139466,336170] (N [51,A,C,B,D] [294005153093259396,334579370947777861,330215614474232136,10757448] (L [51,A,C,B,64512] [369440446851715204,298655195168284933,334683824687685929,296]) E) (N [51,A,C,61682,D] [294005153093259396,191590081802610853,371978253105439050,11018772805] (L [51,A,C,B,65328] [366062747131187332,334714783881570474,334756221754418505,11049182501]) E)) (N [51,A,52479,B,65331] [369440446851715204,370431248835027273,319281239305] (N [51,A,52479,U,B] [297382852813787268,297528130224300421,290555619975336] (L [51,A,52476,B,D] [371692246665400452,334714783881568549,190605117024645418,345286953]) E) (N [55,A,C,B,D] [366062747131187332,330246328931358021,334719181633399081,337194] (L [51,43706,C,B,D] [366062747131187332,191760507083232581,372684208290997545,11314362881321]) E))) (N [85,J,G,C,B] [294005153093259396,297489612852699304,7889279674195208] (N [63,A,C,U,B] [407721043684364420,334715707199759529,326874166601001] (N [63,A,52224,C,B] [371692246665400452,334719146364545189,10214817703209] (L [63,A,49152,C,B] [407721043684364420,334719146364546213,9975113001]) E) (N [68,13175,A,B,D] [257976356074295428,297491810869222631,242457831] (L [63,A,C,B,D] [366062747131187332,222019097306895685,334719182001449254,202954]) E)) (N [85,G,C,B,H] [257976356074295428,258085311915201767,260090815822692615] (N [85,G,43775,C,B] [257976356074295428,252455850026966247,242457831] (L [85,G,A,C,B] [185918762036367492,296295540070782183,8135534810766568]) E) (N [85,R,C,B,D] [294005153093259396,297528027041240328,297528201088079112,264] (L [85,43605,A,C,B] [257976356074295428,260337045156830375,260337113977037063,7]) E)))) (N [87,A,C,B,D] [257976356074295428,258083112956957925,297491810869288167,7397] (N [85,A,C,B,D] [257976356074295428,260266676412652711,297491810867191015,231] (N [85,A,C,61520,D] [294005153093259396,297422472851135655,369658257663566056,272648] (N [85,A,C,60928,B] [257976356074295428,188209151092167911,260373397827196135,231] (L [85,A,52224,B,K] [294005153093259396,297524831585572008,11619922627272968]) E) (N [85,A,C,B,64000] [257976356074295428,260334846133638375,260373397827198183] (L [85,A,C,61520,65365] [294005153093259396,188314739644044519,8867096840]) E)) (N [85,43758,C,B,D] [257976356074295428,260266676479825127,369549404905118951,231] (N [85,A,C,B,65360] [257976356074295428,188277252095646887,260334914920225959,248380726506] (L [85,A,C,B,65348] [257976356074295428,188209082439736487,260334914920225959,242559207]) E) (N [85,43775,C,B,65365] [260228155887980676,296365908814961895,236808] (L [85,43770,C,B,D] [257976356074295428,258014876598967525,260334914920225959,248313552106]) E))) (N [119,A,C,U,B] [297382852813787268,297524831686140072,10458838348341512] (N [119,34816,A,C,B] [185918762036367492,297528130120458504,9974325416] (N [95,A,C,B,D] [257976356074295428,222019097206166757,297491810869288166,6341] (L [95,G,A,C,B] [257976356074295428,296295540070718695,8135534810733736]) E) (N [119,A,52224,C,B] [297382852813787268,297528126999896229,10458838348338440] (L [119,G,A,C,B] [294005153093259396,297524831585572104,11268216345338120]) E)) (N [127,A,C,B,D] [294005153093259396,222019097239753989,297564414104838406,202952] (N [119,A,C,B,65399] [297382852813787268,297422577104855208,9298844992143657] (L [119,A,C,B,D] [294005153093259396,294147128741336325,297564414104838408,270600]) E) (L [136,255,A,C,B] [295131053000102020,297528027141906659,9740552]))))) (N [204,255,A,I,61692] [334537549739593860,334719009127965993,9839913] (N [170,255,A,C,61688] [297382852813787268,296398897380860170,8241087960490245] (N [170,255,G,C,61690] [291753353279574148,294150427281465608,11347580690600] (N [160,255,A,C,61690] [297382852813787268,260372333782638858,7495] (N [136,255,43758,C,B] [117238867718967428,334718045912376615,304425] (L [136,255,A,C,61690] [297382852813787268,371837524072731912]) E) (N [170,255,G,C,B] [295131053000102020,297422580057645320,371837524069589160] (L [168,255,A,C,B] [297382852813787268,189406520393603334,256434487137544]) E)) (N [170,255,A,49356,B] [297382852813787268,296398897377712387,404487487463104773,7] (N [170,255,43680,C,B] [225325258775859332,189406511842467079,260338211342164200,234] (L [170,255,R,C,B] [225325258775859332,297660071517888776,297524831585575080,338184]) E) (N [170,255,A,C,B] [297382852813787268,296398897380858122,8241087960490245] (L [170,255,A,49392,C] [297382852813787268,297524833833721856,371837524069589253]) E))) (N [192,255,A,C,61692] [118364767625810052,334719146499843367,304425] (N [170,255,43770,C,B] [298508752720629892,368461991124408650,8244386465030472] (N [170,255,43758,C,B] [298508752720629892,369654995607588106,7859313991] (L [170,255,A,C,61690] [297382852813787268,296296673975735562,7675111]) E) (N [170,255,43775,C,61690] [297382852813787268,263714814738833674] (L [170,255,43775,C,B] [297382852813787268,260372333782637672,7495]) E)) (N [204,255,A,49152,B] [297382852813787268,297524831720842502,8867029256] (N [204,240,255,A,I] [190422361663737988,326874065839401,324587181208249641,304424] (L [200,255,A,C,B] [333411649832751236,371873768259495110,10459973328086185]) E) (L [204,255,A,I,B] [334537549739593860,337006126389568713,10565526444352773])))) (N [204,255,A,52416,B] [334537549739593860,335880226482726089,334719146498761989] (N [204,255,A,49392,B] [333411649832751236,297563315701589289,330137266823465] (N [204,255,A,I,Y] [370566346758557828,371734235512646857,371911226815750313] (N [204,255,A,I,64764] [334537549739593860,334719009094411561,9774377] (L [204,255,A,I,H] [442623940796485764,409137495083581740,321462313129]) E) (N [204,255,A,49392,C] [297382852813787268,189337285594228003,334719147537899784] (L [204,255,A,49356,B] [297382852813787268,333553628737739047,326874266116361]) E)) (N [204,255,A,Q,B] [118364767625810052,332256240449398055,334719146461016457,304425] (N [204,255,A,49407,B] [297382852813787268,297528131026428201,283745722632] (L [204,255,A,49392,D] [291934914432077956,297524828461864202,285892419848]) E) (N [204,255,A,52360,B] [189296461756895364,297529264125976841,297528130221121797] (L [204,255,A,52224,B] [297382852813787268,297524831720842502,283744936200]) E))) (N [204,255,43754,C,B] [334537549739593860,366280627700668711,326874166502697] (N [204,255,A,C,61690] [297382852813787268,189512175623416035,11624458179848456] (N [204,255,A,C,61688] [297382852813787268,294150463821227235,326874132914472] (L [204,255,A,C,B] [297382852813787268,333553628737739047,319213020424]) E) (N [204,255,A,52476,B] [334537549739593860,334719145426101541,9975398697] (L [204,255,A,52462,B] [294005153093259396,297424776195221834,346337546]) E)) (N [236,255,A,C,B] [297382852813787268,261463081562186983,330142909239435433,7] (N [234,255,A,C,B] [369440446851715204,255938074323953862,258194100285778154,245603562] (L [204,255,43770,C,B] [334537549739593860,366280627700668711,334709250894113065,9]) E) (L [238,255,A,C,B] [297382852813787268,189405521921778919,368423539296179527,7])))))))
def b2_6_1_p1 : BH := (N [255,G,C,O,B] [257976356074295428,332328735273751911,264840850775057771] (N [255,34986,A,49392,C] [297382852813787268,297528130221121800,294150155624784131,331] (N [255,32904,A,49356,B] [297382852813787268,9296654557749512,8205937912618247] (N [250,255,A,C,U] [225325258775859332,294150499054461254,297528130217973000,264] (N [240,255,A,C,61690] [297382852813787268,368530264032520419,8243286951303496] (N [240,255,A,49392,C] [297382852813787268,294150465968710659,334719112104289576] (N [240,255,A,I,K] [118364767625810052,366279529397004611,334579469863163205,338281] (L [240,255,A,I,C] [118364767625810052,330215546861954336,334714748451071306,297]) E) (N [240,255,A,C,57568] [118364767625810052,368493635443137831,260339313975530791,7465] (L [240,255,A,49407,C] [117238867718967428,297528954855924040,9079768752392]) E)) (N [248,255,A,C,B] [297382852813787268,255902851263603910,296398966039486697,244620519] (N [240,255,43770,I,C] [334537549739593860,335880093338740003,10459973193868613] (L [240,255,A,C,61692] [118364767625810052,226632687796133159,256402240281895]) E) (N [250,255,A,I,C] [119490667532652676,371910162430372160,407763037862570309,10560] (L [250,255,G,C,B] [403217444056993924,299676647616227658,372965622999752874,330]) E))) (N [254,255,A,C,B] [369440446851715204,263714915773392103,368423608015721799,234] (N [250,255,43770,C,B] [370566346758557828,368526862310512970,371801207945210181,7] (N [250,255,A,C,61690] [297382852813787268,263645650835712227,371801205795627178,7] (L [250,255,A,C,B] [297382852813787268,255938074323953862,294220698281484522,251598707975]) E) (N [252,255,A,C,B] [333411649832751236,263714881375872231,330142910313178281,233] (L [252,255,A,I,C] [118364767625810052,334755430382478633,326874166371625]) E)) (N [255,32896,A,C,63736] [297382852813787268,296363746333564168,7463] (N [255,32896,A,C,B] [295131053000102020,296367011582419208,7463] (L [255,32768,A,C,B] [294005153093259396,297528130217976072,9512]) E) (N [255,32896,C,O,B] [406595143777521796,332465147596809513,7347433] (L [255,32896,A,C,H] [297382852813787268,332149517996761352,7]) E)))) (N [255,J,A,49356,B] [297382852813787268,225469436671533320,190566538217267462,244556007] (N [255,32972,A,C,B] [334537549739593860,261498268051284232,332148417410344231,233] (N [255,32928,A,C,B] [295131053000102020,295276330407436552,9974325512] (N [255,32928,A,49392,C] [297382852813787268,333556927240085768,10213709325320] (L [255,32904,A,C,B] [297382852813787268,255869799308173576,256435559768296]) E) (N [255,32960,A,C,B] [331159850019065988,223253887490174248,8013342811369] (L [255,32938,A,C,B] [297382852813787268,369585724259049736,297528130219909384,11]) E)) (N [255,34816,A,Z,B] [294005153093259396,297524831585572104,355688784136] (N [255,34816,A,C,B] [294005153093259396,295276330404290824,311697672] (L [255,33008,A,C,B] [331159850019065988,225470537257984264,324550828504687910,9513]) E) (N [255,J,A,I,64764] [334537549739593860,334719077779283273,7445737] (L [255,34944,A,C,B] [295131053000102020,259247499028701448,244554984]) E))) (N [255,J,43758,C,B] [298508752720629892,190531354147200328,244620519] (N [255,J,A,C,61688] [297382852813787268,260373398935544072,7825759397] (N [255,J,A,C,B] [297382852813787268,260373398935544072,7825759397] (L [255,J,A,49392,C] [297382852813787268,333556927240085768,10213605516552]) E) (N [255,J,A,Z,B] [297382852813787268,189441739164229896,335806728] (L [255,J,A,C,61690] [297382852813787268,261498233689481480,257940493479]) E)) (N [255,34984,A,C,B] [297382852813787268,295276330407436552,10458838247677192] (N [255,J,C,O,B] [406595143777521796,332467277889053993,242459877] (L [255,J,43770,C,B] [298508752720629892,261533419137378571,8015725172007]) E) (L [255,34986,G,C,B] [297382852813787268,297422573883626757,294150533579809030,10854664]))))) (N [255,41130,G,C,B] [297382852813787268,296296673975702757,296405252863924486,7892899080] (N [255,41088,A,C,B] [295131053000102020,298654030127964423,319178318088] (N [255,35020,A,C,B] [334537549739593860,261498268051284232,334646507828651303,7] (N [255,35016,43770,C,B] [334537549739593860,262659525236205867,8015725173927] (N [255,35016,A,C,B] [334537549739593860,223253887490173224,260337047371556073,233] (L [255,34986,A,C,B] [297382852813787268,369585724259049736,372963420758319368]) E) (N [255,35020,A,52224,B] [297382852813787268,297528130217976069,297526927664882950,8456] (L [255,35020,A,I,B] [334537549739593860,332465147660770665,262344824258340134,229607]) E)) (N [255,X,A,C,B] [257976356074295428,333555724646096135,8013609147656] (N [255,X,G,C,H] [185918762036367492,297422573883626760,12893298952] (L [255,35064,A,C,B] [334537549739593860,225470537257984264,298619980634957094,9975406885]) E) (N [255,X,A,C,H] [257976356074295428,297527030608797959,7642216] (L [255,X,A,C,64240] [257976356074295428,297528095858236679,246653159]) E))) (N [255,M,A,C,63736] [260228155887980676,188279554266373351,7758648551] (N [255,M,A,49392,C] [297382852813787268,9297754069410056,296428618626900201,304392] (N [255,M,A,49356,B] [259102255981138052,260372299423915239,248276753639] (L [255,M,G,C,H] [189296461756895364,258121530367712517,252483336780619016]) E) (N [255,M,A,C,61690] [261354055794823300,260372299422866663,7944856116455] (L [255,M,A,C,B] [259102255981138052,260338213489712359,7758648551]) E)) (N [255,M,C,O,B] [260228155887980676,260339313033848103,248209710311] (N [255,M,43770,C,B] [259102255981138052,260407482723310823,254304180215015] (L [255,M,A,C,64240] [260228155887980676,260337148304301287,7576807]) E) (L [255,41128,A,C,B] [261354055794823300,260338213489712359,260266745199299815,231])))) (N [255,43008,A,C,B] [257976356074295428,333555724646096135,262586714767433992] (N [255,41196,A,C,B] [262479955701665924,260337113979133159,188279519905553641,7574759] (N [255,41130,A,C,61690] [261354055794823300,260372299422866663,248276753639] (N [255,41130,A,C,B] [261354055794823300,260371165551500519,258085314129665255,7399] (L [255,41130,A,49356,B] [261354055794823300,261426696714165479,260337113936141543,7576805]) E) (N [255,41184,A,C,B] [259102255981138052,223182417086880999,260266745199305959,231] (L [255,41130,A,C,H] [260228155887980676,260338213489712359,236775]) E)) (N [255,41200,A,C,B] [259102255981138052,224308316960169191,258085314129861862,236839] (N [255,41200,A,C,U] [295131053000102020,224308249212723429,261462978450464038,8866995368] (L [255,41200,A,I,C] [334537549739593860,3634205141802343,332326606981833961,244555040]) E) (N [255,41200,43770,C,B] [259102255981138052,260407482756865255,7947005631719] (L [255,41200,A,C,H] [260228155887980676,260337113979133159,254304182311943]) E))) (N [255,G,A,49392,C] [294005153093259396,294150427279270152,405614584628784392,10854664] (N [255,43176,A,C,B] [261354055794823300,260338213489712359,260334914853117159] (N [255,43168,A,C,B] [259102255981138052,260338213489712359,8135466091256039] (L [255,43144,A,C,B] [297382852813787268,298654030127964423,334679528511380744]) E) (N [255,G,A,49356,B] [257976356074295428,258121630259257607,261464077963100424,7892904967] (L [255,43178,A,C,B] [261354055794823300,260371165551500519,260266743051820263,7]) E)) (N [255,G,43770,C,B] [257976356074295428,261395975953885511,404459997562743049,240999] (N [255,G,A,C,61690] [257976356074295428,189438439552360711,369584590387749127,7523933447] (L [255,G,A,C,B] [257976356074295428,296296673975640327,264840747898118472,235]) E) (L [255,G,I,C,H] [402091544150151300,407968682074084715,422602614350181])))))) (N [255,A,49356,B,65450] [257976356074295428,260338144736714983,8100350472199399,7399] (N [255,A,43770,C,B] [263605855608508548,331232560698075367,260337182662958311,242228455] (N [255,R,C,B,65450] [294005153093259396,297524831585572103,9368124963234056] (N [255,G,C,B,65450] [257976356074295428,297528025967501479,8047938480360] (N [255,G,C,B,61690] [257976356074295428,371802233469408583,404594143348990181,7740747] (N [255,G,C,U,H] [294005153093259396,294150430396781832,13942091185132808] (L [255,G,C,61098,B] [257976356074295428,297421374480457991,8047940575464]) E) (N [255,G,C,B,H] [257976356074295428,192888704798561639,265971148997700871] (L [255,G,C,B,64170] [257976356074295428,296296676023604487,8276273377026216]) E)) (N [255,43648,A,C,B] [295131053000102020,369585724259049735,372966722514395400] (N [255,G,C,61690,D] [294150324061606020,371837524069586181,285892421896] (L [255,G,C,B,65530] [257976356074295428,371730868125051047,8048041238856]) E) (N [255,R,C,B,H] [261354055794823300,183812379216585096,13551037067528] (L [255,R,A,C,B] [297382852813787268,369585724259049735,9438493705216264,10]) E))) (N [255,A,43724,C,B] [299634652627472516,297530329311455528,335884632145076647,347451627] (N [255,43680,C,B,65450] [260228155887980676,260337114950115591,7758650599] (N [255,43680,C,B,H] [260228155887980676,188279523126780263,248276950247] (L [255,43680,A,C,B] [259102255981138052,260372299422867687,260337113943448807]) E) (N [255,43688,A,C,B] [261354055794823300,260372299422867687,260337113943481575,7] (L [255,43680,C,B,65530] [260228155887980676,260337214875214151,242457927]) E)) (N [255,A,43770,I,C] [371692246665400452,335835218444626155,370667677054966889,7] (N [255,A,43760,C,B] [263605855608508548,260337115117886663,260407482687658214,248411004135] (L [255,A,43754,C,B] [263605855608508548,262552735100152039,260337116090965223,236775]) E) (L [255,A,43770,C,U] [297382852813787268,295202659906101480,261498266976525640,8456])))) (N [255,A,I,C,63736] [265857655422193796,262624169065489673,250491182313] (N [255,A,49152,C,Y] [297382852813787268,297528126999896325,345252104] (N [255,A,49152,C,B] [297382852813787268,297528130120458501,10213709324551] (N [255,A,49152,49392,C] [297382852813787268,297422577004192005,326838698385672] (L [255,A,49152,49356,B] [297382852813787268,297528130120458501,10213709324551]) E) (N [255,A,49152,C,64752] [297382852813787268,297528130221121797,311697672] (L [255,A,49152,C,H] [297382852813787268,297528126999896232,412360968]) E)) (N [255,A,I,49392,C] [407721043684364420,333593246591918377,322476119696672] (N [255,A,I,49356,B] [264731755515351172,333522877847740710,256365531735271] (L [255,A,49280,C,B] [261354055794823300,297492945849032966,8013611245799]) E) (N [255,A,I,C,61690] [407721043684364420,296474869086038343,8250976015752427] (L [255,A,I,C,B] [263605855608508548,333522877847740710,256365531735271]) E))) (N [255,A,49352,C,61690] [119490667532652676,296474869077649735,368282630073359600,7] (N [255,A,I,C,64752] [263605855608508548,332465147661821193,250359294183] (N [255,A,I,C,H] [409972843498049668,333526212893057319,245669159] (L [255,A,I,C,64240] [264731755515351172,264876037667925259,8045923933424]) E) (N [255,A,49352,C,B] [263605855608508548,333522877847740713,255906077788579047,7825630441] (L [255,A,I,C,Y] [366062747131187332,262661416096702759,8045857152233]) E)) (N [255,A,49356,B,H] [260228155887980676,260302101370249511,260339312959397031] (N [255,A,49356,U,B] [261354055794823300,261425594986832040,333592110537350408,7] (L [255,A,49356,52224,B] [297382852813787268,297528130217973000,225400167439015176,9077623366952]) E) (L [255,A,49356,B,D] [294111944233848964,296366973932180741,225611272630280455,6494406]))))) (N [255,A,52424,C,B] [263605855608508548,262624169065488681,262588984624127271,7] (N [255,A,51200,C,B] [297382852813787268,261499333101494533,10458769628864776] (N [255,A,49392,52224,C] [297382852813787268,297524831686140072,334683926658556168] (N [255,A,49356,D,Y] [294111944233848964,260373398866269445,8049112915207] (N [255,A,49356,H,D] [261390478191235204,261460850191373573,302031699749118208,242483464] (L [255,A,49356,B,Y] [257976356074295428,223110913292673319,264840713570852071,242459879]) E) (N [255,A,49386,C,B] [407721043684364420,300978468713408843,371557280780386528,11350927707497] (L [255,A,49376,C,B] [407721043684364420,333593246591918374,334613593181168935,297]) E)) (N [255,A,49392,C,D] [294147128605937796,297528126999794949,297530329278980360,272643] (N [255,A,49392,C,B] [297382852813787268,297529264127090982,226632548176110824,9741609] (L [255,A,49392,C,U] [297382852813787268,297524828465009926,297564414104838408,291648957588678]) E) (N [255,A,49392,C,Y] [294005153093259396,334577310437221544,334720281409298792,10569] (L [255,A,49392,C,65450] [294005153093259396,297528027141906696,299779932182358280]) E))) (N [255,A,52224,C,B] [297382852813787268,261499333101494533,10458769628864776] (N [255,A,Q,C,B] [265857655422193796,262624169065488681,262588984624127271,7] (N [255,A,51392,C,B] [264731755515351172,262624169065488678,258155650728828199] (L [255,A,51336,C,B] [261354055794823300,261498233690530056,262588949190644999]) E) (N [255,A,51404,B,D] [294111944233848964,297491811907343621,223146172897010919] (L [255,A,51404,B,H] [260228155887980676,260336019800564007,254237610089701]) E)) (N [255,A,52394,C,B] [297382852813787268,297528130221121800,297530329244377351,338183] (N [255,A,52360,C,B] [261354055794823300,261498233690530056,262588949190644999] (L [255,A,52352,C,B] [261354055794823300,261498233690530054,8205870302469383]) E) (L [255,A,52416,C,B] [263605855608508548,262624169065488678,258155650728828199])))) (N [255,A,C,60576,B] [260228155887980676,260337113943480584,260337113944530151,230] (N [255,A,C,57568,Y] [257976356074295428,260339244247197991,8135534911397095] (N [255,A,C,57504,B] [260228155887980676,260337115017222408,260337115017223399] (N [255,A,C,57344,B] [261354055794823300,261460850260484264,333592110537350408,7] (L [255,A,C,52464,B] [297382852813787268,333556961600807209,334715847962828040,9874744329]) E) (N [255,A,C,57568,B] [260228155887980676,260337116090964265,260337116090965223,7] (L [255,A,C,57536,B] [407721043684364420,298690349477697833,334719146492470505,9]) E)) (N [255,A,C,59904,B] [189296461756895364,261460849184740615,264879231911304456,235784] (N [255,A,C,57584,D] [294111944233848964,297491811940963589,260373435442767079] (L [255,A,C,57584,B] [260228155887980676,260337116090964233,260339312966737127,236777]) E) (N [255,A,C,60416,B] [261354055794823300,296401027688734888,296437449045023976,7368] (L [255,A,C,60096,B] [408846943591207044,405429909724698987,406849378164518247,358]) E))) (N [255,A,C,U,Y] [261354055794823300,261464077860279560,250458938631] (N [255,A,C,U,B] [261354055794823300,261425594986832040,333592110537350408,7] (N [255,A,C,61152,B] [260228155887980676,260337113943480650,260337113945578727,230] (L [255,A,C,60928,B] [189296461756895364,261460849184740615,263753332004461832,235784]) E) (N [255,A,C,U,64752] [261354055794823300,261464077893833992,250458938631] (L [255,A,C,U,64240] [261354055794823300,296399960354758824,258668976413928]) E)) (N [255,A,C,61632,B] [407721043684364420,298686944540563753,334719146501907689,9] (N [255,A,C,61600,B] [260228155887980676,260335978963736840,260337115017223399] (L [255,A,C,61568,B] [297382852813787268,297525860261632264,334683926658556136]) E) (L [255,A,C,61664,B] [260228155887980676,260335978963736873,260337116090965223,7])))))))
def b2_6_1_p2 : BH := (N [S,F,A,B,64000] [261354055794823300,297525862478321928,297528130251533672,8456] (N [P,F,A,B,D] [297382852813787268,332462913170415842,7979251507463] (N [V,J,A,B,D] [5774776941547652,297528129954780424,9079837696264] (N [1911,A,C,B,D] [294005153093259396,294147128741336325,297564414104838405,264] (N [307,A,C,B,D] [294005153093259396,189338284038821189,294223101351438602,10506] (N [255,A,C,B,65024] [189296461756895364,261426660105262343,299779897787949287,202950] (N [255,A,C,B,64512] [261354055794823300,260371162261037224,225505719514013959,6342] (L [255,A,C,B,64000] [189296461756895364,261426660105262343,299779898861691111,202950]) E) (N [273,A,C,B,D] [257976356074295428,258083112956959911,260443766571375847] (L [255,A,C,B,D] [294111944233848964,297491811907343621,223146170749527271]) E)) (N [819,A,C,B,D] [294005153093259396,189337183453451557,294186748745098505,9481] (N [819,A,I,B,D] [334537549739593860,334714748318033189,10495157567071625] (L [341,A,C,B,D] [257976356074295428,188209082374724775,297491810802179303,231]) E) (N [1335,A,C,B,D] [438120341169115268,438403191878849925,446292195331277189,396] (L [855,A,C,B,D] [257976356074295428,258083112956957925,297491810869288165,231]) E))) (N [4369,A,53456,56797,D] [366062747131187332,261499229049170151,8659208] (N [4369,A,47872,C,B] [257976356074295428,258083115039366311,369549404905184487,236775] (N [4369,R,C,B,D] [366062747131187332,294217502758805674,369656163635298570] (L [4369,M,C,H,D] [257976356074295428,252455745874009255,8127872589077511]) E) (N [4369,A,C,B,65296] [257976356074295428,258085243260738727,263714813663941861,7579943] (L [4369,A,C,B,D] [257976356074295428,258083112956959911,369549404907216037,231]) E)) (N [4369,48059,56797,B,D] [260228155887980676,263714813663941863,7577863] (N [4369,A,56780,B,D] [257976356074295428,260334914853117095,296365910962445477,7402] (L [4369,A,56540,B,D] [257976356074295428,188279519838444711,370675407893273829,231]) E) (N [V,34816,A,B,D] [185918762036367492,297528130323882240,9182917173608] (L [4371,A,C,B,D] [257976356074295428,188209082374788325,296363711939189927,7402]) E)))) (N [8704,F,A,62194,D] [369440446851715204,9297754069412168] (N [8192,F,A,B,D] [297382852813787268,290554814669097] (N [V,A,C,B,D] [294005153093259396,189338284038821189,299853597045498122,336200] (N [V,A,52224,B,D] [297382852813787268,297528027144069445,9368122813587720] (L [V,A,I,B,D] [11404276475760772,405681663329512453,371945379361816939]) E) (N [4915,A,C,B,D] [294005153093259396,189337183453451557,298690314045268233,303400] (L [4437,A,C,B,D] [257976356074295428,188209082374724775,296365908814961831,7400]) E)) (N [8704,F,A,B,D] [297382852813787268,297528201088082118,270600] (N [8224,F,A,62194,D] [297382852813787268,261463049286951176,232] (L [8224,F,A,B,D] [297382852813787268,261463049285902598,232]) E) (N [8704,F,A,62192,D] [297382852813787268,290554814669130] (L [8704,F,A,B,65314] [297382852813787268,297528130290329864,264]) E))) (N [P,F,M,H,D] [9152476662075524,252448050403089671,7792238856] (N [8736,F,A,B,D] [297382852813787268,263715946496237766,249351609608] (N [8704,F,48042,B,D] [297382852813787268,297528132370768136,270600] (L [8704,F,A,62448,D] [297382852813787268,297528130221187402,8]) E) (N [P,F,J,62194,D] [290627453372731524,297565515663286536,277094664] (L [P,F,J,B,D] [295131053000102020,334683823579341064,283744936200]) E)) (N [P,F,A,47872,B] [297382852813787268,296434081749803272,261455317303534853] (N [P,F,R,B,D] [225325258775859332,297246655370240264,297528132435744008,8456] (L [P,F,43176,B,D] [225325258775859332,330179226442669319,8170753543642407]) E) (L [P,F,A,B,62208] [297382852813787268,332462913170415842,8171819769241863]))))) (N [12848,F,A,B,D] [369440446851715204,367404260908147943,368426738040088810,7495] (N [12336,F,A,I,D] [82335970606846084,330215547945133257,326909599978793] (N [P,F,48042,B,D] [297382852813787268,261498301369819399,243507463] (N [P,F,A,62448,D] [297382852813787268,368526894561468642,8171819801747719] (N [P,F,A,62194,D] [297382852813787268,296367044934571272,7431] (L [P,F,A,62192,D] [297382852813787268,368526894561468642,7979251507463]) E) (N [P,F,47872,48059,B] [297382852813787268,262588948186143752] (L [P,F,47802,B,D] [330033950112223364,368531259391289578,250427448613]) E)) (N [12288,F,A,62448,D] [297382852813787268,297528130256773383,270600] (N [12288,F,A,B,D] [297382852813787268,297528027176509703,8456] (L [P,F,48059,B,D] [369440446851715204,261533384775606535,232]) E) (N [12336,F,A,47872,B] [333411649832751236,190463152217170151,250424306921] (L [12320,F,A,B,D] [297382852813787268,189407619941933287,7792237800]) E))) (N [12336,F,A,62208,62451] [262479955701665924,332399176897048871,7] (N [12336,F,A,B,62208] [333411649832751236,332462879915942119,258702363303205] (N [12336,F,A,61632,D] [82335970606846084,334714645372934441,335880230643475625,9] (L [12336,F,A,57568,D] [262479955701665924,262662649822782693,332500263180149929,7]) E) (N [12336,F,A,62194,D] [333411649832751236,368497175604535527,7859412201] (L [12336,F,A,B,D] [333411649832751236,332462879915942119,250427448613]) E)) (N [12800,F,A,B,D] [297382852813787268,371837524003528967,9079837958312] (N [12336,F,A,62451,D] [262479955701665924,263714884533135655,7465] (L [12336,F,A,62448,D] [333411649832751236,368497175600341223,8052235672809]) E) (L [12834,F,A,B,D] [297382852813787268,297528095821537511,261463046096198824,232])))) (N [S,F,A,47872,B] [297382852813787268,330179227477614855,9297754069411112] (N [S,F,X,A,B] [9152476662075524,288520927745155336,290451770056969] (N [12850,F,A,62194,D] [369440446851715204,263644379525488871,8048038095018] (N [12850,F,A,B,D] [369440446851715204,371907860564845799,260405386842250410,238826] (L [12850,F,A,I,D] [83461870513688708,190464355914287178,11586997442488618]) E) (N [S,F,34816,A,B] [288375653559046276,297529126653534472,8867029289] (L [12850,F,A,62451,D] [263605855608508548,260410884305004871,7667946]) E)) (N [S,F,G,48042,B] [297382852813787268,297422577065009416,286966164808] (N [S,F,G,A,62448] [297382852813787268,189441698362040576,300905830044410114] (L [S,F,G,A,B] [9152476662075524,296120755297722632,297531497475511560,8552]) E) (N [S,F,43554,A,B] [297382852813787268,333558026751713544,8804960052520] (L [S,F,G,B,H] [405469243870679172,301010077491628296,12675354740141413]) E))) (N [S,F,A,U,62448] [297382852813787268,288415377850046728,283744936234] (N [S,F,A,52224,62448] [297382852813787268,335810822997811400,283744936200] (N [S,F,A,52224,B] [297382852813787268,298548477011697926,290554814669097] (L [S,F,A,49152,B] [297382852813787268,298548477011697926,283744936233]) E) (N [S,F,A,U,B] [297382852813787268,297528126999894216,9297754070491429] (L [S,F,A,60928,B] [81210070700003460,296120755335471367,297530397994262792,8659208]) E)) (N [S,F,A,B,62208] [297382852813787268,334682827077722375,297528130221121829,8] (N [S,F,A,61488,B] [407721043684364420,334719146500859241,309549375785] (L [S,F,A,U,H] [297382852813787268,189441739164229704,283741815040]) E) (L [S,F,A,B,62259] [297382852813787268,324550862965056520,311731464])))))) (N [F,M,A,45824,B] [261354055794823300,260338213489712359,248276817127] (N [F,34816,A,B,D] [330033950112223364,295276330408517896,277094664] (N [13090,F,A,62450,D] [297382852813787268,296471396467613927,255369368804613] (N [S,F,A,62194,D] [297382852813787268,371837524032889095,9297754069410117] (N [S,F,A,B,65314] [297382852813787268,297563385460171016,8867029256] (N [S,F,A,B,D] [297382852813787268,334682827077722375,9297754069410085] (L [S,F,A,B,64512] [297382852813787268,333556925025493160,297528130221151497,8]) E) (N [S,F,A,62192,D] [297382852813787268,371837524003528967,9297754069410117] (L [S,F,A,B,65328] [371692246665400452,335846145951868074,11314363903273]) E)) (N [13088,F,A,B,D] [297382852813787268,295276295978492135,261498199230096616,7429] (N [S,F,A,62448,D] [297382852813787268,297528195788579079,8659208] (L [S,F,A,62208,62448] [297382852813787268,297531497203900679,8456]) E) (N [13090,F,A,B,D] [297382852813787268,297528095821537511,297491843115195560,7431] (L [13090,F,G,A,B] [297382852813787268,296400855891151112,8136637538279688,7]) E))) (N [F,32768,A,B,D] [330033950112223364,297528130222203144,8456] (N [13104,F,A,B,D] [369440446851715204,367404260908115175,404454435547423978,7640298] (N [13104,F,A,I,D] [83461870513688708,366245478870101194,11587009320883529] (L [13104,F,G,A,B] [407721043684364420,368564005195974987,260475646975912293,235]) E) (N [13106,F,A,B,D] [369440446851715204,371907860564878567,263647746670796010,245606407] (L [13104,F,A,62448,D] [369440446851715204,368526862414323943,257671541529925]) E)) (N [F,32896,A,H,D] [257976356074295428,297528130179145991,237800] (N [F,32896,A,63736,D] [257976356074295428,261499333169619207,243507432] (L [F,32896,A,B,D] [257976356074295428,261428964456963335,243507432]) E) (N [F,34816,A,47872,B] [330033950112223364,261500466972860680,8867029256] (L [F,32896,O,B,D] [257976356074295428,334719008992697639,252639026183]) E)))) (N [F,J,O,B,D] [257976356074295428,262661414954706183,8013342811433] (N [F,J,43554,B,D] [330033950112223364,225470537290391816,297528027142955272,270600] (N [F,34944,A,B,D] [257976356074295428,296331861569084679,7979251507400] (N [F,34816,A,B,K] [330033950112223364,298653928152929545,9976423689] (L [F,34816,A,B,65416] [330033950112223364,297528130255721736,277094664]) E) (N [F,J,G,B,65450] [257976356074295428,297527030678033671,240760659176] (L [F,J,41634,B,D] [257976356074295428,259247532347138311,261464147755016424,237800]) E)) (N [F,J,A,B,D] [257976356074295428,261499332160823559,8170753543643399] (N [F,J,A,B,62208] [257976356074295428,81355347066003719,261464114470329607,7432] (L [F,J,A,47872,B] [257976356074295428,297494042138288391,261463014924099848]) E) (N [F,J,A,62448,D] [257976356074295428,261499332194377991,297492944741736711,7] (L [F,J,A,62194,D] [257976356074295428,261499332194377991,296402194880798983,7]) E))) (N [F,X,A,64240,D] [81210070700003460,296401130801700104,7431] (N [F,X,G,H,D] [81210070700003460,288520931092209928] (N [F,J,61166,B,D] [257976356074295428,297492980176265383,243507431] (L [F,J,61098,B,D] [257976356074295428,294115246095966471,7792237800]) E) (N [F,X,A,B,K] [333411649832751236,5920051162162441,307540233] (L [F,X,A,B,D] [297382852813787268,294115246095966473,240393479]) E)) (N [F,41088,A,B,D] [297382852813787268,295276330442039559,283744936104] (N [F,40992,A,B,D] [297382852813787268,225470536217796873,9079837955336] (L [F,X,A,H,D] [81210070700003460,261499333160182024,232]) E) (L [F,M,G,H,D] [81210070700003460,261499333160214791,248310374663]))))) (N [F,43176,A,B,D] [261354055794823300,260338247814848743,260337111795997959] (N [F,41632,A,B,D] [261354055794823300,223182452451155175,260336873424265447,7399] (N [F,M,A,63736,D] [260228155887980676,260338248888589575,7758650597] (N [F,M,A,B,D] [261354055794823300,259212348981746919,7758650597] (N [F,M,A,B,62208] [261354055794823300,259212348981746919,248276819173] (L [F,M,A,47872,B] [261354055794823300,260338213489712359,248276817127]) E) (N [F,M,A,62448,D] [261354055794823300,224239083125447911,254235462835431] (L [F,M,A,62194,D] [261354055794823300,260338248888589543,7758650599]) E)) (N [F,41472,A,B,62208] [297382852813787268,225470536152752393,260364602934795526,7577608] (N [F,M,O,B,D] [260228155887980676,260339383833763047,248276819173] (L [F,M,A,64240,D] [260228155887980676,260337149410516199,7576807]) E) (N [F,41506,A,B,D] [297382852813787268,297528131328450825,301750254871781602,8659208] (L [F,41472,A,B,D] [297382852813787268,225470536152752393,296367011674692870,231]) E))) (N [F,41634,C,H,D] [5881568082137220,288484647113069797,8176389646951431] (N [F,41634,A,B,D] [261354055794823300,80194262720027879,260329417362119911,236775] (N [F,41634,A,B,62208] [261354055794823300,80194262720027879,260329417362119911,242457831] (L [F,41632,A,62448,D] [261354055794823300,260364637167656167,260337113943476454]) E) (N [F,41634,A,H,D] [260228155887980676,260373432186936583,242457832] (L [F,41634,A,62194,D] [261354055794823300,260373432186936551,7944858213383]) E)) (N [F,43144,A,B,D] [297382852813787268,261499334309454087,297528126999896328] (N [F,43008,A,B,D] [297382852813787268,225470536150655241,7877213525223] (L [F,41634,B,H,D] [260228155887980676,260268978582297839,8135534844292327]) E) (L [F,43168,A,B,D] [261354055794823300,259211249470119143,8135534743623912])))) (N [F,G,A,B,K] [333411649832751236,405649702565087490,11247788765576] (N [F,G,A,B,D] [297382852813787268,225470536151703817,254269820480743] (N [F,G,A,C,62448] [293936022373404804,288582503580898533,260482244109639943] (N [F,G,A,I,Y] [191548261570580612,408953809997569355,7588781419] (L [F,G,A,47872,B] [297382852813787268,261498336769712393,8136638617329735]) E) (N [F,G,A,B,62448] [405469243870679172,261392649401117927,260331616385342695,7576647] (L [F,G,A,B,62208] [297382852813787268,225470536152752393,396572135436590342,260364636094800104]) E)) (N [F,G,A,B,65416] [333411649832751236,297528130225381640,282671161612] (N [F,G,A,B,65328] [371692246665400452,408888938940664139,359929237319019] (L [F,G,A,B,65314] [297382852813787268,297528130357430536,9045477073164]) E) (N [F,G,A,B,65472] [335663449646436484,409098944496601419,11247788666219] (L [F,G,A,B,65440] [297382852813787268,260337045225053415,248276817127]) E))) (N [F,G,47802,B,D] [371692246665400452,264773750730595659,254372899822951] (N [F,G,A,62192,D] [297382852813787268,225470536151703810,254269820480743] (N [F,G,A,B,65532] [83461870513688708,260266880490771687,242457831] (L [F,G,A,B,Y] [405469243870679172,260334915054443751,242392295]) E) (N [F,G,A,62448,D] [297382852813787268,297533627747770626,260373397760220390] (L [F,G,A,62194,D] [297382852813787268,297528129213243650,8136634255416551]) E)) (N [F,G,U,H,D] [297382852813787268,297524831690563976,274600] (N [F,G,O,B,D] [336789349553279108,260480192323361803,7949153119467] (L [F,G,I,H,D] [192674161477423236,405716882285768875,12169097096459]) E) (L [F,G,B,64170,D] [297382852813787268,404453333919834347,248210758919])))))))
def b2_6_1_p3 : BH := (N [F,A,B,62400,D] [335663449646436484,442805571849299242,223146240646556939,223146097665841350] (N [F,A,I,D,Y] [263605855608508548,262586821099461861,11309968235851] (N [F,A,47872,C,B] [294111944233848964,260373398898906405,260409682844459239] (N [F,A,45216,B,D] [260228155887980676,260337149376961768,8135500484549863] (N [F,43680,A,B,D] [261354055794823300,259211249470119143,260334914920225000] (N [F,43554,A,B,K] [333411649832751236,298653928152933641,370781722461413388] (N [F,43554,A,B,D] [297382852813787268,297528131328450825,294150567939547399,264] (L [F,43552,A,B,D] [297382852813787268,225470536285954313,297422580326015240,8]) E) (N [F,R,A,B,D] [297382852813787268,261499337564233991,297528134516089096,8] (L [F,43648,A,B,D] [297382852813787268,295276330510196999,297524831786899720]) E)) (N [F,A,45056,47872,B] [261354055794823300,261498268050269448,7977071516935] (N [F,43688,A,B,D] [261354055794823300,260338247814848743,260337113943481607,7] (L [F,43682,A,B,D] [261354055794823300,260338247814847719,260266745199303943,7]) E) (N [F,A,45104,B,D] [334537549739593860,333593246591919401,334613561237120295,9] (L [F,A,45056,B,D] [261354055794823300,261499333169653000,7877213528295]) E))) (N [F,A,45984,B,D] [260228155887980676,260337149376961768,260300830059764967,7942709681408] (N [F,A,45232,B,D] [260228155887980676,260339381686213865,260336015505595623] (N [F,A,45232,I,D] [262479955701665924,80261367286961449,262555932703361319,311666983] (L [F,A,45232,47872,B] [260228155887980676,260337114012687593,260337115017223399,7]) E) (N [F,A,45824,B,D] [261354055794823300,297529229700244744,225469402310778087,7759731974] (L [F,A,45824,C,B] [294111944233848964,260373398898906405,334638847487122503,231]) E)) (N [F,A,47664,B,D] [83461870513688708,405687195146757450,405717979594337639,339270] (N [F,A,47616,B,D] [261354055794823300,261499333170701576,261461949772209383,7] (L [F,A,47288,B,D] [262479955701665924,260409681710914855,261463013850324199,236775]) E) (N [F,A,47872,52224,B] [297382852813787268,297529264122893576,297525931197865128,276046088] (L [F,A,47872,I,B] [262479955701665924,264838585414493353,406739114406480168,240937]) E)))) (N [F,A,49152,B,K] [189296461756895364,298653928152933545,319245551880] (N [F,A,47872,B,Y] [260228155887980676,260337114077699368,7942710729959] (N [F,A,47872,B,64764] [260228155887980676,260337180515472681,8135569170472167] (N [F,A,47872,B,64496] [260228155887980676,260337114077699368,255266254986471] (L [F,A,47872,U,B] [261354055794823300,296401165195944200,297455562420100328,237736]) E) (N [F,A,47872,B,K] [294005153093259396,9294490868424873,336935794117779720,10473] (L [F,A,47872,B,D] [261354055794823300,297529229700244744,259247497954958567,236808]) E)) (N [F,A,49152,B,62208] [297382852813787268,261499230124024101,9079837958408] (N [F,A,48048,B,D] [260228155887980676,260339416045952234,288483512102919399,7756552423] (L [F,A,48008,B,D] [297382852813787268,297529230840013064,9262569697321223,283744936200]) E) (N [F,A,49152,B,65472] [334537549739593860,334719146465207589,311766306] (L [F,A,49152,B,D] [297382852813787268,261499230124024101,8976758743304]) E))) (N [F,A,I,63736,D] [262479955701665924,262626230582680805,8243357850541127] (N [F,A,I,B,62208] [262479955701665924,333588846263704805,334613556940053735,235] (N [F,A,I,61488,D] [334537549739593860,334578408876188965,334610295988233506,10008962217] (L [F,A,49280,B,D] [261354055794823300,260373430073072869,258121564761103623]) E) (N [F,A,I,62448,D] [263605855608508548,333588880624524517,367369077778357479,239979] (L [F,A,I,B,D] [262479955701665924,333588846263704805,334613556940053735,234]) E)) (N [F,A,I,64764,D] [330033950112223364,262657154410060967,257604931886407] (N [F,A,I,64752,D] [262479955701665924,262657152132619493,8243357750205767] (L [F,A,I,64240,D] [252346856540082308,405716877767417061,263860087715760359]) E) (L [F,A,I,D,65328] [335663449646436484,334579542748636485,370784228509821291,10]))))) (N [F,A,59904,B,D] [261354055794823300,261499333171750152,261461949772209383,7] (N [F,A,52416,B,D] [262479955701665924,262626230578486501,226595268965244135,7465] (N [F,A,52224,B,D] [297382852813787268,261499230124024101,9297685349933320] (N [F,A,51392,B,D] [262479955701665924,262626230578486501,226595268965276903,7465] (N [F,A,51336,B,D] [189296461756895364,261499230090402983,297526996348706023,7432] (L [F,A,51200,B,D] [297382852813787268,261499230124024101,9297685349933320]) E) (N [F,A,52224,B,62208] [297382852813787268,261499230124024101,297420378081599752,283744934088] (L [F,A,Q,B,D] [190422361663737988,333588846263639207,333520678747872487,238890]) E)) (N [F,A,52224,62448,D] [297382852813787268,261499230124056901,297525931197866248,8] (N [F,A,52224,B,65472] [334537549739593860,334719146465207589,319213054281] (L [F,A,52224,B,65416] [189296461756895364,297524831720842408,290554814669064]) E) (N [F,A,52360,B,D] [189296461756895364,261499230090402983,297526996348706023,7432] (L [F,A,52352,B,D] [261354055794823300,260373430073072869,295276293900181735,232]) E))) (N [F,A,57344,B,D] [261354055794823300,261499333169653000,251968794894567] (N [F,A,C,B,64256] [330140741252812932,260337149442004197,223258318753539304] (N [F,A,C,B,62208] [330140741252812932,80193164347184357,226737172472175879,198] (L [F,A,52424,B,D] [190422361663737988,333588846263639207,333520678758358247,238890]) E) (N [F,A,C,62208,62448] [294111944233848964,288484647046026533,260411989216692455] (L [F,A,C,B,D] [330140741252812932,260337149442004197,223256119730283752]) E)) (N [F,A,57568,B,D] [260228155887980676,260339381688311016,260336015505595623,7] (N [F,A,57536,B,D] [334537549739593860,262626368088743208,370744643944745257,9] (L [F,A,57504,B,D] [260228155887980676,260337149376961768,258085279803612391]) E) (L [F,A,57568,D,Y] [260228155887980676,260337114046340327,248207613159])))) (N [F,A,61472,B,D] [297382852813787268,261499333236761864,187117300716151048,6] (N [F,A,61152,B,D] [260228155887980676,260337220243922152,259212312474524903,231] (N [F,A,60576,B,D] [260228155887980676,260337149376961768,259212312474524903,231] (N [F,A,60416,B,D] [261354055794823300,261499333169653000,258120465249475815] (L [F,A,60096,B,D] [72202871445262468,404594280891784552,403468375614139755,363]) E) (N [F,A,60928,B,Y] [260228155887980676,260337114044144968,248207613159] (L [F,A,60928,B,D] [261354055794823300,261499333170701576,261461949772209383,7]) E)) (N [F,A,U,B,65472] [334537549739593860,334719146465207593,6616853804] (N [F,A,U,B,D] [261354055794823300,261499333169653000,6774480675047] (L [F,A,U,B,62208] [261354055794823300,261499333169653000,6775554416871]) E) (N [F,A,U,64240,D] [261354055794823300,260373433294365064,6616752360] (L [F,A,U,62448,D] [261354055794823300,261499333170704648,6938132322951399]) E))) (N [F,A,61664,B,D] [260228155887980676,260339381688311016,223146097700478183,6] (N [F,A,61600,B,D] [260228155887980676,260337149376961768,222020197760081127] (N [F,A,61568,B,D] [297382852813787268,296402230348881160,222020197761163528] (L [F,A,61488,B,D] [334537549739593860,333593246591919401,223146102131926311,197]) E) (N [F,A,61632,B,D] [334537549739593860,262626368088743208,223146097805406505,6] (L [F,A,61616,B,D] [260228155887980676,260339381686213865,187117300681514215,6]) E)) (N [F,A,B,62208,62448] [260228155887980676,260337118306606315,222021332738743527] (N [F,A,B,62192,D] [260228155887980676,260443766574521578,223146133133958375,202950] (L [F,A,B,61952,D] [261354055794823300,261464148831117546,223146098775268616,6493382]) E) (L [F,A,B,62208,D] [261354055794823300,296403329826955497,223147233752883463,212775147718])))))) (N [51,G,43571,A,C,B] [148764065110560900,301752175695140005,12226765056] (N [21,A,I,C,B,D] [148764065110560900,186025450134476005,263712720939097319] (N [15,J,G,A,C,B] [148764065110560900,296293274473436327,246127271144] (N [3,J,A,C,B,D] [148764065110560900,260266676410555557,186058223560999] (N [F,A,B,64000,D] [261354055794823300,296367045943238891,223146097700510952,6] (N [F,A,B,63728,D] [260228155887980676,260339347326541031,223146097700478183,6] (L [F,A,B,63488,D] [261354055794823300,296367045943238889,222020197760113896]) E) (N [F,A,B,64560,D] [334537549739593860,334719146498762025,223146097804352808,202950] (L [F,A,B,64512,D] [261354055794823300,296367045943238889,222020197760113896]) E)) (N [3,R,A,C,B,D] [148764065110560900,191590078648330405,13873645477996778,413478922] (N [3,G,A,C,B,K] [148764065110560900,366275160142162085,264938677244801321] (L [3,G,A,C,B,D] [148764065110560900,332324270448483493,260446066524265706]) E) (N [7,J,A,C,B,D] [148764065110560900,260266674263071909,5679260803335] (L [3,A,I,C,B,D] [148764065110560900,260266676412650661,366169611390129383,7337]) E))) (N [17,J,A,C,B,D] [148764065110560900,260264477389397157,183867555356935] (N [15,G,A,C,B,K] [148764065110560900,191584581090191525,408957140814961832,7711082] (N [15,G,A,C,Z,B] [148764065110560900,366101437305137317,409096674703912197,7679338] (L [15,34954,A,C,B,D] [148764065110560900,186025450199489701,402236786089366757,5417192]) E) (N [15,R,A,C,B,D] [148764065110560900,185958380090858661,297491812043789573,280525808010] (L [15,43530,A,C,B,D] [148764065110560900,258014874516495525,260337218060752037,260376696363130087,212779411687]) E)) (N [17,R,A,C,B,D] [148764065110560900,263642178186815653,13803552718953738,8864014600] (N [17,G,A,C,B,K] [148764065110560900,294041575529556133,8316955396549002] (L [17,G,A,C,B,D] [148764065110560900,296293274408361125,8138867638279402]) E) (L [17,A,I,C,B,D] [148764065110560900,186025452281959653,263712718793710823])))) (N [51,35003,A,C,B,D] [148764065110560900,299780923142182053,11445134675976456,304288] (N [51,34816,A,C,B,K] [191584545454297220,334753265580512421,9] (N [51,32896,A,C,B,D] [148764065110560900,334573872312647845,290452809195784] (N [48,51,G,A,C,B] [148764065110560900,366280319298709856,11658509722757285] (L [34,51,G,A,C,B] [148764065110560900,186068162614141184,446146914700039338]) E) (N [51,34816,A,C,B,D] [148764065110560900,298545075293694117,325773446881545] (L [51,34816,G,A,C,B] [148764065110560900,12672151924670629,12189016330]) E)) (N [51,J,A,C,B,D] [148764065110560900,298545075293694117,297423676515819817] (N [51,J,A,I,B,D] [148764065110560900,338096704475796485,10144413490917673,345281536] (L [51,J,G,A,C,B] [148764065110560900,298548370702762149,292478960148744]) E) (N [51,34986,A,C,B,D] [148764065110560900,294217394473312421,298794769830974629,9294558605350152] (L [51,J,A,61166,B,D] [148764065110560900,185958380090856773,294185606014304521,8]) E))) (N [51,M,A,C,H,D] [148764065110560900,186060875022865573,193945055323496741,264] (N [51,X,A,C,B,K] [193836345267982468,338064822804681893,297] (N [51,X,A,C,B,D] [148764065110560900,298545075293696165,10424750300209321] (L [51,X,G,A,C,B] [148764065110560900,299776628169539749,386916428800]) E) (N [51,M,G,A,C,B] [148764065110560900,298548370439410856,12678477446979848] (L [51,41088,A,C,B,D] [148764065110560900,298545075293696165,297423676515819817]) E)) (N [51,41139,A,C,B,D] [148764065110560900,297598530000000165,330276118795134281,9] (N [51,41136,A,C,B,D] [148764065110560900,186166187855619237,298689251074413957,10455575350875465] (L [51,41122,A,C,B,D] [148764065110560900,294287763284598949,298656297937933477,9076750947592]) E) (L [51,43176,A,C,B,D] [148764065110560900,186060634672242853,186064040551031077,8656168]))))) (N [51,43554,A,C,B,D] [148764065110560900,294217394473312421,369577065672119461,299776768838344968,10] (N [51,G,A,C,B,64240] [148764065110560900,438162398600402309,409136394561399819,10857835] (N [51,G,A,C,52479,B] [148764065110560900,333556923914954917,408992212408606984,8662026] (N [51,G,A,I,C,B] [148764065110560900,334579572640224261,12394083070027112,355408904192] (N [51,G,A,43707,C,B] [148764065110560900,360293648314831877,12951820] (L [51,G,R,A,C,B] [148764065110560900,294147028614807717,13233301768]) E) (N [51,G,A,52224,C,B] [148764065110560900,297560012900963653,294153729104683274,11870568] (L [51,G,A,I,B,K] [193836345267982468,409028403846845605,388706468229]) E)) (N [51,G,A,C,U,B] [148764065110560900,335805562635851141,302031837222678792,388968492424] (N [51,G,A,C,61166,B] [148764065110560900,189332887414412613,11646036087185696] (L [51,G,A,C,Z,B] [148764065110560900,5916652630878373,364316650111242]) E) (N [51,G,A,C,B,61683] [148764065110560900,338096876346840453,409066025855103241,267] (L [51,G,A,C,61632,B] [148764065110560900,334579607174026629,445166260929735945,347417963]) E))) (N [51,G,A,C,B,K] [191584545454297220,407870754467878053,331] (N [51,G,A,C,B,D] [148764065110560900,299670975200536741,369655993142193418] (N [51,G,A,C,B,64764] [148764065110560900,294047141807166789,372684152388232489] (L [51,G,A,C,B,H] [148764065110560900,373980469145022853,300615284019212453,10750001504]) E) (N [51,G,A,C,B,65450] [148764065110560900,294041575692080453,369655993279455557] (L [51,G,A,C,B,65331] [148764065110560900,302173636540929349,347346282]) E)) (N [51,G,A,C,B,65532] [148764065110560900,366274988511237445,355419304233] (N [51,G,A,C,B,Y] [148764065110560900,366274988444128581,407975238244279621,10570] (L [51,G,A,C,B,65518] [148764065110560900,294041575692080453,11119503754]) E) (L [51,G,A,52479,B,K] [191584545454297220,300624358186161317,10854720])))) (N [51,A,43706,C,B,D] [148764065110560900,366104564208937125,442840717662000453,360569867491148096,311601504] (N [51,R,A,52224,C,B] [148764065110560900,298548375976059205,371837661513851144,8584] (N [51,43571,A,C,B,D] [148764065110560900,299782022656857253,180577511585886504,11150890346] (N [51,43554,A,C,B,K] [366099031014903940,10455436630496421,370854562560780554] (L [51,43554,A,C,B,65331] [148764065110560900,190603958421727562,311694633]) E) (N [51,R,A,I,B,D] [148764065110560900,10560992128969093,446278919553167753,348132672] (L [51,43571,A,C,B,K] [185955045920084100,360710526563849386,10636]) E)) (N [51,R,A,C,B,65331] [148764065110560900,13838768227395909,441542165110531338] (N [51,R,A,C,B,D] [148764065110560900,185958380023752869,302102098328430858,8656264] (L [51,R,A,C,U,B] [148764065110560900,369484462885609861,441645521749418249,12850444]) E) (N [51,43688,A,C,B,D] [148764065110560900,294044771147751589,297519471634224293,283648467338] (L [51,43680,A,C,B,D] [148764065110560900,186060634672242853,300905821452443973,8656229]) E))) (N [51,A,43707,52479,B,D] [148764065110560900,445021018151785733,290451861283080] (N [51,A,43707,C,U,B] [148764065110560900,445867543085885605,6062020198932876,12] (N [51,A,43707,52224,C,B] [148764065110560900,371909816863593797,13836538070704428,0] (L [51,A,43707,I,B,D] [148764065110560900,445869734764914853,12785131240859660,10879145]) E) (N [51,A,43707,C,B,65331] [148764065110560900,335835175598757189,13543517726732] (L [51,A,43707,C,B,D] [148764065110560900,13873815063013541,366349586396389642,12]) E)) (N [51,A,49152,C,B,K] [185955045920084100,335813194789688490,297] (N [51,A,49152,C,B,D] [148764065110560900,298545075298931877,330175826979201192,9384] (L [51,A,49152,I,B,K] [185955045920084100,13520876122543276,9765164]) E) (L [51,A,I,49395,B,D] [148764065110560900,397101043455141,337041384851647872,10790185])))))))
def b2_6_1_p4 : BH := (N [250,255,A,Q,C,B] [148764065110560900,118645115346885932,186138700066956675,11611091104863624,7175] (N [192,255,A,I,C,H] [148764065110560900,334749934839700585] (N [85,A,I,C,H,D] [148764065110560900,258012677573614757,260513070290541733] (N [51,A,C,O,B,D] [148764065110560900,5814395029427365,432732901860480165,9020712665065760,298] (N [51,A,49395,C,B,D] [148764065110560900,298545077441336485,371837628318099456,11622225837074761,10791210] (N [51,A,I,O,B,D] [148764065110560900,406846967604641952,12817328105696265,378875243] (N [51,A,I,C,H,D] [148764065110560900,366105671069209765,333266750382810277,365460210397516] (L [51,A,I,C,B,D] [148764065110560900,186095824250508453,371872746162127113,353606346025]) E) (N [51,A,49392,C,B,D] [148764065110560900,186060806307353765,441713412193719465,407901540932953451,333594345029806377,10] (L [51,A,I,61166,B,D] [148764065110560900,298545249407800645,371945347113811968,10538]) E)) (N [51,A,52224,C,B,H] [148764065110560900,180474195339515052,334709249820337160,9513] (N [51,A,52224,C,B,61683] [148764065110560900,302103229306836133,334719146465207596,8] (L [51,A,Q,C,B,D] [148764065110560900,298545079595996325,334754296510808352,9839913]) E) (N [51,A,C,57568,B,D] [148764065110560900,186131006470034597,334791395331314857,370783093530076457] (L [51,A,C,52479,U,B] [148764065110560900,297528126901228709,333556962707120392,8457]) E))) (N [85,35020,A,C,B,D] [148764065110560900,258012744212716709,297491810869286053,8832418021] (N [63,J,A,C,B,D] [148764065110560900,185955081555977381,339253566811448613,9] (N [55,A,Q,C,B,D] [148764065110560900,185955218834494629,335845046395863337,9609] (L [51,A,C,61166,U,B] [148764065110560900,10420254408974506,326874132948224]) E) (N [63,A,C,O,B,D] [148764065110560900,402133361060320421,335847316295816357,10011127145] (L [63,A,I,C,H,D] [148764065110560900,186166194063381669,336656556920837445,10857770]) E)) (N [85,G,A,C,Z,B] [148764065110560900,294043774550712485,261499333202157829,240992] (N [85,G,A,I,C,B] [148764065110560900,188209080294349989,260083126757469544,229] (L [85,35020,43775,C,B,D] [148764065110560900,258121598011350247,8625408]) E) (N [85,A,I,C,B,65365] [148764065110560900,260334912770579685,10977814757] (L [85,G,A,C,B,K] [148764065110560900,185958379926233253,404488625666138279,235]) E)))) (N [170,255,A,I,C,H] [148764065110560900,441534566337216617,10753349] (N [170,255,35020,A,C,B] [148764065110560900,9299781298954504,294147128741241095,385648797930] (N [85,A,Q,C,B,D] [148764065110560900,188206949923460325,260342370983449765,400712] (N [85,A,49360,C,B,D] [148764065110560900,185955150109775077,258085314127697063,7980294873319] (L [85,A,49348,C,B,D] [148764065110560900,258012744147703013,258085314127633573,7790141671]) E) (N [136,255,A,43758,C,B] [148764065110560900,333448075588934888,9975374120] (L [119,A,I,C,B,D] [148764065110560900,186095921959965861,297251113421411621,11315403073865]) E)) (N [170,255,A,43770,C,B] [148764065110560900,258016042749761864,368423608079621285] (N [170,255,A,43758,C,B] [148764065110560900,258016042749762888,254236536578213] (L [170,255,41200,A,C,B] [148764065110560900,260336977578238182,263714742794949800,376610151]) E) (N [170,255,A,I,C,61690] [148764065110560900,191760680112628040,365287146957061] (L [170,255,A,I,C,B] [148764065110560900,368179518750335270,261395878174173509,10412]) E))) (N [170,255,A,49392,C,B] [148764065110560900,9297822791770374,189336182726071563,11349795282184] (N [170,255,A,49356,C,B] [148764065110560900,299604008184684808,189438337546984550,264844046499058952] (N [170,255,A,49352,C,61690] [148764065110560900,366280422713205064,440482132987745450,10474] (L [170,255,A,49352,C,B] [148764065110560900,10496051077194024,191590181565175111,11516636182224104]) E) (N [170,255,A,49386,C,B] [148764065110560900,294047141976877386,261569774927128746,330] (L [170,255,A,49376,C,B] [148764065110560900,372683118377705766,261395878174173509,336204]) E)) (N [170,255,A,C,O,B] [148764065110560900,186131072037395561,248282054823] (N [170,255,A,C,57568,B] [148764065110560900,260337113944529225,260335017930331365,7402] (L [170,255,A,Q,C,B] [148764065110560900,118645114363978024,294049272111175047,7579879]) E) (L [192,255,A,43758,C,B] [148764065110560900,334719010168151272,297]))))) (N [234,255,A,I,C,B] [148764065110560900,370785018746051882,191760508319505417,10918014122] (N [204,255,A,43754,C,B] [148764065110560900,332396977938736425,334749899572944102,9975407913] (N [204,255,41130,A,C,B] [148764065110560900,259387137138598152,189514309079048456,360] (N [204,255,34986,A,C,B] [148764065110560900,11619647816212744,371834222313477288,377663752] (N [204,255,J,A,61166,B] [148764065110560900,297419313899674853,304392] (L [192,255,A,C,O,B] [148764065110560900,334719216159857897,297]) E) (N [204,255,M,A,C,H] [148764065110560900,297494078613134568,9740549] (L [204,255,35071,A,C,B] [148764065110560900,297524828364383496,318105723145]) E)) (N [204,255,R,A,C,B] [148764065110560900,443965315122995464,441713583858131112,12682] (N [204,255,G,A,C,B] [148764065110560900,186063935356807424,390146105512] (L [204,255,41215,A,C,B] [148764065110560900,333553628702024936,310550824]) E) (N [204,255,A,43724,C,B] [148764065110560900,294147128646052264,12223587721] (L [204,255,43680,A,C,B] [148764065110560900,297495110578577670,12484675379368]) E))) (N [204,255,A,I,C,H] [148764065110560900,332256240251214953,370431250945807531,300] (N [204,255,A,43758,C,B] [148764065110560900,334679530825622793,9741609] (N [204,255,A,43758,52224,B] [148764065110560900,333553628706249989,8693000] (L [204,255,A,43758,I,B] [148764065110560900,192892037823178025,442911090772682024]) E) (N [204,255,A,43775,C,B] [148764065110560900,333595406922655976,360] (L [204,255,A,43770,C,B] [148764065110560900,332396977938736393,333553630921923814,326564928857385]) E)) (N [204,255,A,49407,C,B] [148764065110560900,189478019823609096,333556928347382024,9740553] (N [204,255,A,I,61166,B] [148764065110560900,335878989527948521,345318408] (L [204,255,A,I,O,B] [148764065110560900,402134598149250281,10565217206707562]) E) (L [204,255,A,C,O,B] [148764065110560900,262659284718099689,334719145460542759,311731497])))) (N [240,255,A,43770,I,C] [148764065110560900,371733105926776105,334719146364507466,297] (N [238,255,A,I,C,B] [148764065110560900,371873871141574890,366278287046286441,10917780741] (N [238,255,M,A,C,B] [148764065110560900,260373397827199206,8065198209602728] (N [238,255,J,A,C,B] [148764065110560900,189511042823364872,186060740640351400,5414149] (L [234,255,A,C,O,B] [148764065110560900,186027719959747815,260342603918251175]) E) (N [238,255,A,43758,C,B] [148764065110560900,258012849444792554,248279967909] (L [238,255,G,A,C,B] [148764065110560900,188386206927822055,441608202540458213]) E)) (N [240,255,M,A,C,H] [148764065110560900,258157881897229543,309599399] (N [240,255,34986,A,C,B] [148764065110560900,371907618005850374,369582322541139112,333032] (L [238,255,A,C,57568,B] [148764065110560900,260337117163758823,258018241708987623,7579879]) E) (N [240,255,A,43758,C,B] [148764065110560900,334646506720304359,260339315112058186,9] (L [240,255,R,A,C,B] [148764065110560900,371907617905416454,261569698621299880,10634]) E))) (N [250,255,M,A,C,H] [148764065110560900,260198575478381799,7979148743847] (N [240,255,A,C,O,B] [148764065110560900,260336013427317991,262588984622033063,7576873] (N [240,255,A,I,C,H] [148764065110560900,402273140707990633,10213811987717] (L [240,255,A,I,C,O] [148764065110560900,332150549897028835,334719148675607723,9]) E) (N [250,255,M,A,C,B] [148764065110560900,118473725681279206,186025521069661415,376610055] (L [250,255,J,A,C,B] [148764065110560900,370780927825027336,189332884191190280,10910671109]) E)) (N [250,255,A,I,C,B] [148764065110560900,370785018746051882,294047141971634473,11448500820813994] (N [250,255,A,43770,C,B] [148764065110560900,186133273177794794,368423608010380455,335079] (L [250,255,G,A,C,B] [148764065110560900,299852466663726310,186060637792805096,364224240167176]) E) (L [250,255,A,I,C,H] [148764065110560900,185889345777310828,11268178667902123])))))) (N [255,35016,A,C,B,D] [190458645547454596,331234652277871877,267090386404778217,238889] (N [255,J,A,C,O,B] [148764065110560900,258085314232549737,248209642791] (N [255,34816,A,C,B,H] [148764065110560900,332431027333144837,9741573] (N [255,32896,A,C,B,H] [148764065110560900,262586714767498504,233] (N [255,32896,A,I,C,H] [148764065110560900,334648470663376233] (N [252,255,A,43774,C,B] [148764065110560900,186031121708131561,314848814313] (L [252,255,G,A,C,B] [148764065110560900,368353173870746855,357727065117861]) E) (N [255,32896,A,C,61166,B] [148764065110560900,258085071397069064,7] (L [255,32896,A,C,O,B] [148764065110560900,8137802689785193,254269820478695]) E)) (N [255,32972,A,C,B,D] [189332745640611972,261390478225872133,261498268117377257,7794336009] (N [255,32938,A,I,C,B] [148764065110560900,396608424856890666,387303206070560,5] (L [255,32896,A,C,B,K] [148764065110560900,297524728503214245,7644392]) E) (N [255,34816,A,C,61166,B] [148764065110560900,330072574888514821,297] (L [255,34816,A,C,Z,B] [148764065110560900,189336182725973253,11587043578880360]) E))) (N [255,J,A,I,C,H] [148764065110560900,333592146040065385,309435680] (N [255,J,G,C,B,H] [148764065110560900,189438334292202664,189151433734758792,10248] (N [255,J,G,C,61166,B] [148764065110560900,299670975203742888,11002808800488] (L [255,34816,A,C,B,K] [148764065110560900,294041575524308229,319211970856]) E) (N [255,J,A,43770,C,B] [148764065110560900,258085314130845960,309566759] (L [255,J,A,43758,C,B] [148764065110560900,258085311983362312,248274720007]) E)) (N [255,J,A,I,B,K] [148764065110560900,330211010173838501,316978662516105,239623] (N [255,J,A,I,61166,B] [148764065110560900,258085312042018025,7940563014885] (L [255,J,A,I,C,Y] [148764065110560900,263787452233422153,316764558633]) E) (N [255,J,A,C,52462,B] [148764065110560900,294049275427692808,7823432869] (L [255,J,A,I,64764,D] [190458645547454596,371873705847067813,8233462279448873]) E)))) (N [255,J,43770,C,B,D] [189332745640611972,261495928262923525,333591008879386889,237832] (N [255,J,A,C,B,K] [148764065110560900,333553525522178213,7827857669] (N [255,J,A,C,B,64240] [148764065110560900,296401129727859976,8215799157464295] (N [255,J,A,C,B,61690] [148764065110560900,260372332708896008,260334846200782087,7642631] (L [255,J,A,C,Z,B] [148764065110560900,297417078472971528,250517396645]) E) (N [255,J,A,C,B,65472] [148764065110560900,298690207607497893,333591014148483337,7] (L [255,J,A,C,B,H] [148764065110560900,188280620491971848,7644389]) E)) (N [255,J,A,C,B,65530] [148764065110560900,366101337449141512,233] (N [255,J,A,C,B,65528] [148764065110560900,258014946392184072,238887] (L [255,J,A,C,B,Y] [148764065110560900,296401096341099784,256503203405031]) E) (N [255,J,43758,C,B,D] [189332745640611972,189443937009833125,7794337000] (L [255,J,A,C,B,65532] [148764065110560900,260264546240992585,9440]) E))) (N [255,34986,A,C,B,H] [148764065110560900,261499469567369479,335552675] (N [255,34986,A,49392,C,B] [148764065110560900,117384145126301960,9300880805667083,11384188572939] (N [255,34986,A,I,C,B] [148764065110560900,396608423783116074,180531288300890400,10400] (L [255,J,C,O,B,D] [402127828033867908,334719004626298021,256427029439657]) E) (N [255,34986,A,C,B,63738] [148764065110560900,189441875529441543,335552776] (L [255,34986,A,C,52462,B] [148764065110560900,193942037035491592,347346085]) E)) (N [255,34986,A,C,B,Y] [148764065110560900,261393673782303909,297422541671374090,10823944] (N [255,34986,A,C,B,K] [148764065110560900,297419275345600677,189511008400974154,355786301704] (L [255,34986,A,C,B,64764] [148764065110560900,298652967090071847,349310200039]) E) (L [255,35016,A,43770,C,B] [148764065110560900,223252854484478217,260337113943547111,9447]))))) (N [255,41200,A,C,B,K] [148764065110560900,298548373828674725,188385143958054218,256505422388492] (N [255,X,A,C,B,K] [148764065110560900,294041575524308229,8015726253352] (N [255,35020,A,C,B,65450] [148764065110560900,260337114951161096,261462945130880263,236776] (N [255,35020,A,43758,C,B] [148764065110560900,332396909185804553,248276819175] (N [255,35020,G,A,C,B] [148764065110560900,294147028849792168,360577527503388936,380869896] (L [255,35016,43770,C,B,D] [190458645547454596,262692196913943813,334654202299360521,7644457]) E) (N [255,35020,A,C,B,D] [189332745640611972,261390478225872133,332429962248462569,243573000] (L [255,35020,A,C,B,H] [148764065110560900,8135534911429897,260337114010656039,8013646889189]) E)) (N [255,35064,A,C,B,D] [189332745640611972,225467131243959557,332395842927535398,325739220345093] (N [255,35020,A,C,B,Y] [148764065110560900,260337180513408265,332535445469766889,238825] (L [255,35020,A,C,B,K] [148764065110560900,369617506913232037,250491447593]) E) (N [255,X,A,C,B,H] [148764065110560900,296401024499029221,8013644733609] (L [255,X,A,C,Z,B] [148764065110560900,297421374510765317,8210340021281096]) E))) (N [255,M,A,C,H,K] [148764065110560900,297528023917532421,259904854297832] (N [255,M,A,Q,C,H] [148764065110560900,262588983317636327,254235462835431] (N [255,M,A,I,C,H] [148764065110560900,260339351689665769,254235462769959] (L [255,41088,A,C,B,K] [148764065110560900,333553525522178213,9975374085]) E) (N [255,M,A,C,B,K] [148764065110560900,333553525522178213,334647639522124040,7] (L [255,M,A,C,Z,B] [148764065110560900,297530329243328776,262730880680992071]) E)) (N [255,41130,A,C,B,K] [148764065110560900,297419275345600677,188385108490004746,247337328904] (N [255,41130,A,49356,C,B] [148764065110560900,260373364575837416,260196376455160039,260337111795997927] (L [255,41130,A,I,C,B] [148764065110560900,260339351756676330,188279519898213671,7335]) E) (L [255,41196,A,C,B,D] [189332745640611972,261462942914090213,260334914920259815,7578885])))) (N [255,G,A,C,B,63736] [148764065110560900,258016042680492261,260338214529900648,246298367466727] (N [255,G,A,49356,C,B] [148764065110560900,297422573782868197,363956225055138053,300623254379501832,240875] (N [255,G,A,43724,C,B] [148764065110560900,294147094283985157,12643568052350218] (N [255,43176,A,C,B,K] [148764065110560900,333553525522178213,261390449305198888,7465] (L [255,41200,A,C,H,D] [258012639958012036,260334843984057509,298617749430837515,7577868]) E) (N [255,G,A,I,C,H] [148764065110560900,366313471451770085,300908951345833221,330763] (L [255,G,A,43770,C,B] [148764065110560900,186025453420716261,260548220208523527,359]) E)) (N [255,G,A,C,60620,B] [148764065110560900,188206987502330117,405616789020811528,7897193736] (N [255,G,A,C,O,B] [148764065110560900,188207053067693285,260329417354746985] (L [255,G,A,Q,C,B] [148764065110560900,294049272110952677,296428441450840329,254378266172427]) E) (N [255,G,A,C,B,61690] [148764065110560900,296293375405105381,296365945358916773,265966647870987527,7889381649259783] (L [255,G,A,C,Z,B] [148764065110560900,188206987502330117,264985850217242888]) E))) (N [255,G,C,Z,B,H] [148764065110560900,294043671672821093,12784308393979050,235122027] (N [255,G,A,C,B,K] [148764065110560900,186060634507613445,264981489849278725] (N [255,G,A,C,B,64716] [148764065110560900,258015977182241029,300908097684480328,240999] (L [255,G,A,C,B,H] [148764065110560900,189403149920018661,261464114436612325,229735]) E) (N [255,G,Q,C,B,H] [148764065110560900,446037967485710565,252448259510894853,12524] (L [255,G,A,C,B,65530] [148764065110560900,185955150110823653,260338213556851941,7498]) E)) (N [255,R,A,C,61632,B] [148764065110560900,441678572529461609,446292055745242508,10748300] (N [255,R,A,C,Z,B] [148764065110560900,291898630686908680,343600802122] (L [255,R,A,I,C,B] [148764065110560900,291656608065769,281715797208352,365141342398560]) E) (L [255,R,A,C,B,64248] [148764065110560900,117383972253868264,10995397697928])))))))
def b2_6_1_p5 : BH := (N [8704,F,A,B,62451,D] [148764065110560900,297589694346370281,331] (N [4369,J,A,B,D,K] [148764065110560900,297419343968512165,333448075580285185,5] (N [255,A,I,C,B,65416] [148764065110560900,190458818457801893,371872707106901257,263822637880616265] (N [255,A,49152,C,B,H] [148764065110560900,188315839254241448,9741608] (N [255,A,43770,I,C,D] [191584545454297220,186060634509710661,263824872303862954,118581513257561419,330] (N [255,A,43754,I,C,B] [148764065110560900,260409752711047402,260409681576699111,252036204700903] (N [255,A,43724,C,B,D] [189332745640611972,186060634571579557,296437414688468200,369656093105989896] (L [255,R,A,C,B,Y] [148764065110560900,261393673782205701,302102063159188746,346366282]) E) (N [255,A,43770,I,C,B] [148764065110560900,262659353400813802,332390310002072807,252455883382168809,7335] (L [255,A,43754,C,B,D] [191584545454297220,185955150112920805,262588913862024425,223290169157230823]) E)) (N [255,A,43770,C,B,D] [189332745640611972,185955150110823653,260337152598188229,299743610717576425,6494410] (N [255,A,43770,C,U,B] [148764065110560900,295167407785484520,265966647837434151,260372298316651815,7827889384] (L [255,A,43770,52224,C,B] [148764065110560900,297563211510849800,296402231389068551,323540163503399]) E) (N [255,A,49152,C,O,B] [148764065110560900,262661551416454315,9080945279273] (L [255,A,49152,I,C,H] [148764065110560900,262692337574259883,9224]) E))) (N [255,A,I,C,O,Y] [148764065110560900,336966480481856741,260442664914361639] (N [255,A,I,52224,C,H] [148764065110560900,262627330224297131,10212703773960] (N [255,A,I,Q,C,H] [148764065110560900,255833584950420579,9] (L [255,A,I,49386,C,B] [148764065110560900,8268716514291019,348973442377]) E) (N [255,A,I,C,O,B] [148764065110560900,262591183650598183,7937341955367] (L [255,A,I,C,60074,B] [148764065110560900,332396943515099431,258087513155150055,236551]) E)) (N [255,A,I,C,B,61690] [148764065110560900,260337117167984967,244552935] (N [255,A,I,C,U,H] [148764065110560900,261568496167720235,338096849439431973,297] (L [255,A,I,C,61098,B] [148764065110560900,296295544368963879,263714745011641639,7]) E) (N [255,A,I,C,B,H] [148764065110560900,258085317353185575,238821] (L [255,A,I,C,B,64170] [148764065110560900,296295542321094951,252455883247951143,7]) E)))) (N [255,A,Q,C,O,B] [148764065110560900,260407553559932199,248276819175] (N [255,A,I,C,H,D] [402127828033867908,191584587364963493,442842919841672552,245706123] (N [255,A,I,C,61690,D] [366099031014903940,185960579047008421,405613527096860842,263824871298246986] (N [255,A,I,C,B,65514] [148764065110560900,188279620941195493,7761796391] (L [255,A,I,C,B,65450] [148764065110560900,296366011998021861,263714882316377383,7]) E) (N [255,A,I,C,64000,H] [148764065110560900,192780856116554917,410156638171147624,396] (L [255,A,I,C,63736,D] [185955045920084100,405509961273218309,334827998149877984,7498]) E)) (N [255,A,49352,C,61690,D] [366099031014903940,185960579047008421,297484210018689194,443969955736922448,7498] (N [255,A,49352,C,B,D] [185955045920084100,190458685310637225,297562216113511656,334757629339674953,7498] (L [255,A,49352,C,B,61690] [148764065110560900,260337117168017735,260653773594041575,236775]) E) (N [255,A,49392,C,B,65450] [148764065110560900,296402127235063045,299852462368762088,11016610058] (L [255,A,49386,C,B,D] [366099031014903940,185960579047008421,333594415966953642,443967650545281256,346369354]) E))) (N [819,G,A,C,B,D] [148764065110560900,186060634638688421,405512369842856101,10565] (N [255,A,Q,C,B,65450] [148764065110560900,260337119250360549,260337182662960360,7] (N [255,A,Q,C,B,D] [185955045920084100,261390379441722537,262697835235154951,244625801] (L [255,A,Q,C,B,64000] [148764065110560900,261460744128861573,266148102723181575,244724105]) E) (N [255,A,Q,C,B,Y] [148764065110560900,260337180513444133,260339315116320999,242459881] (L [255,A,Q,C,B,65480] [148764065110560900,334574006537852069,334827998149836899,7]) E)) (N [4369,J,G,C,B,D] [148764065110560900,366101268732749989,252068585708808,7496] (N [4369,32896,A,C,B,D] [148764065110560900,294041474594675877,280488842408] (L [4112,5397,A,I,C,D] [148764065110560900,264629669617245409,332467204812674277,11563]) E) (L [4369,J,A,C,B,D] [148764065110560900,258012677575711909,186025555359080711,8]))))) (N [V,G,A,C,B,65450] [148764065110560900,185955184635188549,300624354964938920,330] (N [4369,A,C,61456,B,D] [148764065110560900,186025452279928037,334681692097909989,5544058089] (N [4369,G,C,B,H,D] [148764065110560900,188206949921428709,246333789476069,234728] (N [4369,G,A,C,B,D] [148764065110560900,258012677575711909,263712612526827781] (N [4369,X,A,C,B,D] [148764065110560900,294041474594675877,181704594601] (L [4369,39321,A,C,B,D] [148764065110560900,258012675493239973,260337111793900773,188212447479502152,325]) E) (N [4369,G,48059,C,B,D] [148764065110560900,296369276067222757,245538021] (L [4369,G,A,C,B,K] [148764065110560900,258012678652602533,8233428693820453,7]) E)) (N [4369,A,47889,C,B,D] [148764065110560900,258083044172403941,260373395677715687,245603559] (N [4369,A,47872,C,B,D] [148764065110560900,186025518853952741,189405419810233509,260443766673085671] (L [4369,R,A,C,B,D] [148764065110560900,185955084614674597,9364824244103335,165128]) E) (N [4369,A,C,U,B,K] [148764065110560900,185955253186991397,186135336723717] (L [4369,A,C,57344,B,D] [148764065110560900,185955083535750373,5679331122405]) E))) (N [V,J,A,C,B,D] [148764065110560900,185955184467421349,297589591199981576] (N [4369,A,53456,56797,B,D] [148764065110560900,260334914920226021,7793251592] (N [4369,A,C,B,61713,D] [148764065110560900,260264475239879909,254164595974407] (L [4369,A,C,61632,B,D] [148764065110560900,186131005396292901,334655305026802857,10567]) E) (N [V,34816,A,Z,B,D] [191584545454297220,300905826717176997,11081359691] (L [V,34816,A,C,B,D] [148764065110560900,189332784329959589,288523232971333992,330]) E)) (N [V,M,A,C,B,D] [148764065110560900,186060634336698533,300624355032047781,267] (N [V,X,A,C,B,D] [148764065110560900,189332784329949349,9403310138532104,11] (L [V,J,A,Z,B,D] [191584545454297220,360297050024350885,264]) E) (L [V,G,A,C,B,D] [148764065110560900,294041475666323621,405512269919953157,10568])))) (N [V,A,C,B,64240,D] [148764065110560900,191584409123820709,409100797771682821,11014515051] (N [V,A,48059,C,B,D] [148764065110560900,360648787344233797,9018202961322248] (N [V,G,C,B,H,D] [148764065110560900,185954909589607429,12784308393979051,5611528] (N [V,G,A,C,B,Y] [148764065110560900,186131003349308741,409059394387782826,10570] (L [V,G,A,C,B,K] [148764065110560900,294041475666323621,11383819215168]) E) (N [V,A,47923,C,B,D] [148764065110560900,369482263764833445,9007586078954504,10821994] (L [V,R,A,C,B,D] [148764065110560900,185958380023752869,11549545295257861,8200]) E)) (N [V,A,C,57536,B,D] [148764065110560900,186131008617518245,371945348244971525,10568] (N [V,A,I,Z,B,D] [185955045920084100,288582500292564138,11083786571] (L [V,A,I,C,B,D] [148764065110560900,186131008622597285,371910160293036293,330]) E) (N [V,A,C,B,61939,D] [148764065110560900,288236056419308709,9018546905786720,10] (L [V,A,C,U,B,D] [148764065110560900,186131006469969061,369585724259046661,10660107]) E))) (N [8224,F,A,B,H,D] [148764065110560900,261499295588652296] (N [4915,G,A,C,B,D] [148764065110560900,186060634638688421,405720143113658533,346303749] (N [4437,A,I,C,B,D] [148764065110560900,185955150109775077,191690202827363495,7495] (L [V,A,C,B,H,D] [148764065110560900,366093568928022693,405711269439635621,11549555753484640]) E) (N [8224,F,A,B,62194,D] [148764065110560900,260337116092994824,237800] (L [8224,F,A,47802,B,D] [148764065110560900,366099135273805129,7609573]) E)) (N [8704,F,A,48059,B,D] [148764065110560900,288626205980368104,8456] (N [8704,F,A,47923,B,D] [148764065110560900,294147231719894088,11549553986901352] (L [8704,F,G,A,B,K] [148764065110560900,297419177534434312,10507]) E) (L [8704,F,A,B,62194,D] [148764065110560900,299852568668119304,8867029256])))))) (N [12336,F,G,A,B,K] [148764065110560900,263716008504929288,406807556788622501,7495] (N [P,F,A,58082,B,D] [148764065110560900,191655018559151335,8136634355916005] (N [P,F,A,47802,B,D] [148764065110560900,258018241876827367,8170719283483877] (N [P,F,G,A,B,K] [148764065110560900,263715952670285832,261217854905558181,7] (N [P,F,J,B,H,D] [148764065110560900,298690276430617831,277094664] (N [P,F,J,B,62194,D] [148764065110560900,334719073449581799,283744936200] (L [8704,F,A,B,H,D] [148764065110560900,297527857213873384,8456]) E) (N [P,F,M,B,H,D] [148764065110560900,258016042781220069,243539177] (L [P,F,M,C,H,D] [261455210864578692,294041476740063463,283712429320]) E)) (N [P,F,G,B,H,D] [148764065110560900,297668866769953160,188315839250834597,7] (N [P,F,G,48059,B,D] [148764065110560900,189441532965953832,252065431593129] (L [P,F,G,A,B,Y] [148764065110560900,186027720091868424,7691479271]) E) (N [P,F,A,46003,B,D] [148764065110560900,294043740291701991,261498198215073063,7] (L [P,F,A,45232,B,D] [148764065110560900,12639134438105320,263712612491109605,243506183]) E))) (N [P,F,A,I,62194,D] [148764065110560900,186133206572276967,346292456] (N [P,F,A,47923,B,D] [148764065110560900,297560047196841032,297493943322714280,264] (N [P,F,A,47872,C,B] [260373291422847108,185955218830360839,256469986713864] (L [P,F,A,47872,48059,B] [148764065110560900,261390375215930632,236775]) E) (N [P,F,A,I,B,D] [148764065110560900,190464355805207783,363113958511911] (L [P,F,A,48059,B,D] [148764065110560900,260264475343690983,248311422184]) E)) (N [P,F,A,C,B,62208] [296365804558094468,185955218830401762,290553774448904] (N [P,F,A,Q,B,D] [148764065110560900,330077788942146791,262344823317632229,328] (L [P,F,A,I,H,D] [148764065110560900,186133206574406887,343941416]) E) (L [P,F,A,57568,B,D] [148764065110560900,371801204720902376,296365840162529509,231])))) (N [P,F,A,B,64240,D] [148764065110560900,297491811944078567,8171818694548709] (N [P,F,A,B,62194,D] [148764065110560900,260442770072936680,7792237799] (N [P,F,A,61488,B,D] [148764065110560900,371909130909524264,191684708559758629] (N [P,F,A,U,B,K] [148764065110560900,330249597471695240,5781302973733] (L [P,F,A,O,B,D] [148764065110560900,188209080130837735,7792197861]) E) (N [P,F,A,B,62192,D] [148764065110560900,260338214528852200,260337117167850760,237800] (L [P,F,A,61632,B,D] [148764065110560900,371909130808697128,11619646676640037]) E)) (N [P,F,A,B,62448,D] [148764065110560900,260338214528852200,260337117167850760,248311420167] (N [P,F,A,B,62259,D] [148764065110560900,294045977969698184,290554712988936] (L [P,F,A,B,62208,62451] [148764065110560900,260405281688886503,231]) E) (N [P,F,A,B,63736,D] [148764065110560900,297491811944078567,260338213488729317,237832] (L [P,F,A,B,62451,D] [148764065110560900,260405281620729063,242491623]) E))) (N [12288,F,A,47802,B,D] [148764065110560900,335699909796926757,10504] (N [P,F,A,62194,H,D] [148764065110560900,297491845329687816,232] (N [P,F,A,62194,62451,D] [148764065110560900,297491810967852362,231] (L [P,F,A,B,H,D] [148764065110560900,296471461965831399,243540199]) E) (N [P,F,47872,48059,B,D] [148764065110560900,332432127918612744,237797] (L [P,F,A,62451,H,D] [148764065110560900,261216724418008448,7577863]) E)) (N [12336,F,41634,A,B,D] [148764065110560900,441606998945146088,263712612491170985,242720103] (N [12336,F,M,A,H,D] [148764065110560900,258227082343193831,5747416233] (L [12288,F,A,B,H,D] [148764065110560900,297528023821100264,8]) E) (L [12336,F,G,A,B,65450] [148764065110560900,258085314129796456,7579877]))))) (N [12850,F,A,I,H,D] [148764065110560900,188206888921570528,343597389093] (N [12336,F,A,B,62194,D] [148764065110560900,188207020788490471,251500141799] (N [12336,F,A,47802,B,D] [148764065110560900,186025523286414565,7675114] (N [12336,F,R,A,B,D] [148764065110560900,9361319543416072,262521772781513034,340266] (N [12336,F,43554,A,B,D] [148764065110560900,369611837685114120,330215409294021801,5548359] (L [12336,F,G,A,62451,D] [148764065110560900,335881090770480201,376610154]) E) (N [12336,F,A,47802,I,D] [148764065110560900,258157953905040553,11082705189] (L [12336,F,A,47786,B,D] [148764065110560900,369549407055746277,263714914528566569]) E)) (N [12336,F,A,I,H,D] [148764065110560900,190601624106015977,10855785] (N [12336,F,A,I,O,D] [148764065110560900,336968506701751522,373001942350472421] (L [12336,F,A,48042,B,D] [148764065110560900,371907857350893799,262659282606136487,7]) E) (N [12336,F,A,U,H,D] [148764065110560900,334574078609727720,5747414185] (L [12336,F,A,O,B,D] [148764065110560900,406704103981554919,262729653325831463,9678055]) E))) (N [12850,F,M,A,H,D] [148764065110560900,260514127800409319,175281159] (N [12800,F,A,B,H,D] [148764065110560900,294049348444201192,270600] (N [12336,F,A,B,H,D] [148764065110560900,258012748507881703,240939] (L [12336,F,A,B,64170,D] [148764065110560900,258227151131877607,8082301293801]) E) (N [12850,F,M,A,B,D] [148764065110560900,260266676479829224,258012746364625127,7511333] (L [12850,F,J,A,B,D] [148764065110560900,299744778982268135,332462944209310890,10410]) E)) (N [12850,F,A,47802,B,D] [148764065110560900,186136674822236394,8241091079017701] (N [12850,F,G,B,H,D] [148764065110560900,186209312550824968,188447674087937413,7] (L [12850,F,G,A,B,D] [148764065110560900,299849302405032200,186095824418120007,8133507651283114]) E) (L [12850,F,A,I,B,D] [148764065110560900,371795778096831721,262520673236325546,345318409])))) (N [S,F,G,A,Z,B] [148764065110560900,396609246168424704,294044770985219240,10857736] (N [12850,F,A,B,64000,D] [148764065110560900,446289854569131240,330076007540601224,248343931057] (N [12850,F,A,U,H,D] [148764065110560900,438156904502796520,5910048023717] (N [12850,F,A,U,B,D] [148764065110560900,368460993792319720,190599422799025480,5419241] (L [12850,F,A,Q,B,D] [148764065110560900,193655026952150249,10317032517180581,10008896810]) E) (N [12850,F,A,B,62451,D] [148764065110560900,258194165783045351,360544404675668261,231] (L [12850,F,A,B,62194,D] [148764065110560900,258018178458953959,263718112198827173]) E)) (N [12850,F,A,62451,H,D] [148764065110560900,252390941260132583,8311620953680263] (N [12850,F,A,62194,H,D] [148764065110560900,188206949921595623,7931829472] (L [12850,F,A,B,H,D] [148764065110560900,258012919234796775,259910186212517]) E) (N [S,F,G,A,C,62448] [297246513371943044,190458684399426632,408992220998538405,10] (L [S,F,G,A,C,B] [81356305746497668,330070374526288135,405614521277912229,331]) E))) (N [S,F,G,48042,C,B] [362830182945525892,294041472448301320,347447560] (N [S,F,G,A,B,H] [148764065110560900,261498199296188647,297521593079600391,8456] (N [S,F,G,A,B,62451] [148764065110560900,336973074533688551,288617791169602885,2] (L [S,F,G,A,61166,B] [148764065110560900,260372299422867687,11646310807676072]) E) (N [S,F,G,A,B,K] [148764065110560900,300624354763612168,297633576933168293,331] (L [S,F,G,A,B,64764] [148764065110560900,260375596951119079,298655195201836202,336234]) E)) (N [S,F,A,46003,B,D] [148764065110560900,298655023338070248,290554815750408] (N [S,F,43554,A,C,B] [324549586112876676,186095819010774280,334718011519017224] (L [S,F,G,C,B,H] [410262015056154756,5811096496712930,432745076990779557]) E) (L [S,F,A,47802,B,D] [148764065110560900,262694468048890186,407968606878771527,10011025673])))))))
def b2_6_1_p6 : BH := (N [F,41634,A,C,62194,D] [189332745640611972,297419172232729829,252455850030111975,8658151] (N [F,J,G,B,H,D] [148764065110560900,297532528328351973,8171751087545608,232] (N [13090,F,A,I,B,D] [148764065110560900,191730881603542249,371828452024821989] (N [S,F,A,U,B,K] [148764065110560900,186065276394414344,334682827043148965] (N [S,F,A,C,B,62208] [338025200622899332,330070269467236616,297528130255724808] (N [S,F,A,52224,B,H] [148764065110560900,298690345150193927,9079837958405] (N [S,F,A,Q,B,D] [148764065110560900,330064835398381792,370711624974345381,9] (L [S,F,A,I,H,D] [148764065110560900,373987028606759147,11656206614896933]) E) (N [S,F,A,C,U,H] [81394788653469828,294045870491607304,13512244207784] (L [S,F,A,C,U,62448] [298794625743851652,294045870491607238,11313220952328]) E)) (N [S,F,A,O,B,D] [148764065110560900,262729652454661355,337043513945630055,312844552] (N [S,F,A,C,62208,62448] [374053997641863300,297528023950988456,347349256] (L [S,F,A,C,B,64000] [302171225952751748,185955081489948870,297528133543010597]) E) (N [S,F,A,U,B,H] [148764065110560900,334714712980988135,280422946089] (L [S,F,A,61166,U,B] [148764065110560900,294182313115492616,10458838348342437]) E))) (N [S,F,A,B,64000,H] [148764065110560900,441607034378656999,297528133439341861] (N [S,F,A,B,62259,D] [148764065110560900,330074770694873352,297560017165623560,303400] (N [S,F,A,B,62208,62451] [148764065110560900,410150037980685547,369960] (L [S,F,A,B,62194,D] [148764065110560900,261499332094861544,297528161395353863,9079837958408]) E) (N [S,F,A,B,63736,D] [148764065110560900,296367045941108968,297528130222073129,270600] (L [S,F,A,B,62451,D] [148764065110560900,302063646890239210,319178483049]) E)) (N [S,F,A,62448,H,D] [148764065110560900,194020104474992872,297528130224267532,277094664] (N [S,F,A,B,64506,D] [148764065110560900,301927349257216232,290554814669067] (L [S,F,A,B,H,D] [148764065110560900,296367045941108968,297528233200624972,8659208]) E) (N [13090,F,G,A,C,B] [296190982209278084,366099169664834791,7881548733096101] (L [S,F,A,62448,64506,D] [148764065110560900,300905834140217576,283744936200]) E)))) (N [F,32896,A,B,H,D] [148764065110560900,296296676156809445,237800] (N [13104,F,A,B,H,D] [148764065110560900,260340415699590375,264981380195390824,242592939] (N [13104,F,J,A,B,D] [148764065110560900,190569803767094503,11583669912376615,5] (N [13090,F,A,B,H,D] [148764065110560900,260338214528851175,261216652381885704,7577864] (L [13090,F,A,B,62450,D] [148764065110560900,263718044587761895,260373398900940005]) E) (N [13104,F,A,48058,B,D] [148764065110560900,263823768394377450,260447065109533925,5] (L [13104,F,G,A,C,B] [368251874782089348,185955081557908711,263860086400953669]) E)) (N [F,32896,A,C,H,D] [188206845733769348,262343754807153925,8658216] (N [F,32896,A,I,H,D] [148764065110560900,324656278571097253,11903335] (L [13106,F,A,B,H,D] [148764065110560900,260340415699590375,186027723313094024,7949997289479]) E) (N [F,32896,A,61166,B,D] [148764065110560900,252492027643794661,7609575] (L [F,32896,A,O,B,D] [148764065110560900,264908816720831717,260372299389443296]) E))) (N [F,34816,A,B,D,K] [148764065110560900,333553662961030437,319211970824] (N [F,34816,A,Z,B,D] [148764065110560900,189332781209392453,298656263413440872,330] (N [F,34816,G,A,B,K] [148764065110560900,405611116473000005,11808104] (L [F,32896,A,B,D,K] [148764065110560900,297529226541831461,7826809096]) E) (N [F,34816,A,B,H,D] [148764065110560900,188315839292023077,8659208] (L [F,34816,A,61166,B,D] [148764065110560900,190532351616652581,270633]) E)) (N [F,J,G,C,B,65450] [188206845733769348,9296651333309605,346261767] (N [F,J,G,A,B,Y] [148764065110560900,260338240296588517,248041872615] (L [F,J,G,A,B,K] [148764065110560900,298650625293587525,254332939673864]) E) (L [F,J,G,61166,B,D] [148764065110560900,294147128774795493,261290391629963530,7]))))) (N [F,X,A,C,H,D] [330070233995939972,297422470700507301,288519865781788936,9] (N [F,J,A,B,H,D] [148764065110560900,296401129761317093,7793286312] (N [F,J,A,O,B,D] [148764065110560900,258014877737723109,8170718947936551] (N [F,J,A,I,D,Y] [148764065110560900,334714744085849317,5841467189546] (N [F,J,A,I,H,D] [148764065110560900,298650629550810341,352197030185] (L [F,J,A,47802,B,D] [148764065110560900,258083112893981925,7979210549543]) E) (N [F,J,A,C,62448,D] [188206845733769348,369584621422286085,283743920361] (L [F,J,A,C,62194,D] [188206845733769348,369584621422286085,283712430313]) E)) (N [F,J,A,B,62194,D] [148764065110560900,261464115511468261,258121598014562535,255336081759495] (N [F,J,A,61166,B,D] [148764065110560900,186060703227090149,260338213489712293,232] (L [F,J,A,Z,B,D] [148764065110560900,185955184470562117,262616404837277768,264]) E) (N [F,J,A,B,64240,D] [148764065110560900,296401129794871525,297491811976584455,7] (L [F,J,A,B,62448,D] [148764065110560900,261464115511468261,260373397828247783,254270894251239]) E))) (N [F,J,A,B,D,65530] [148764065110560900,9296619190264037,5352] (N [F,J,A,B,D,K] [148764065110560900,334682725037547813,8014652514568] (N [F,J,A,B,D,65472] [148764065110560900,334719144317592869,334647815716480266,7] (L [F,J,A,B,D,65328] [148764065110560900,370747909157856549,188322404081377578,233]) E) (N [F,J,A,B,D,65528] [148764065110560900,261498198289457381,169191] (L [F,J,A,B,D,Y] [148764065110560900,297526995308421349,181667695402247]) E)) (N [F,X,G,C,H,D] [77868654863192196,297422470700507301,9016407933067528,0] (N [F,X,G,A,B,K] [148764065110560900,396610345576472648,7400] (L [F,J,A,B,D,65532] [148764065110560900,370675371383891173,171239]) E) (L [F,X,A,C,64240,D] [582271813128687748,297528027037996197,275154051304])))) (N [F,M,A,Z,B,D] [148764065110560900,297524728503017637,262628255692234055,263] (N [F,M,G,C,H,D] [77868654863192196,261393673681543333,252483062942900488,7348232] (N [F,X,A,B,D,K] [148764065110560900,297422475096134952,7827889416] (N [F,X,A,B,H,D] [148764065110560900,296296643879412008,243440901] (L [F,X,A,Z,B,D] [148764065110560900,297419175386751141,396608420494715911]) E) (N [F,M,G,A,B,K] [148764065110560900,261499334272656456,7946058866922] (L [F,41088,A,B,D,K] [148764065110560900,189441773424252200,9974325512]) E)) (N [F,M,A,C,62194,D] [189332745640611972,260373326890964197,9296619089666279] (N [F,M,A,Q,H,D] [148764065110560900,333448108771155109,8312315664639207] (L [F,M,A,I,H,D] [148764065110560900,262621967760463017,405718939414600935,7]) E) (N [F,M,A,C,64240,D] [258012639958012036,261463049214530725,277060839] (L [F,M,A,C,62448,D] [189332745640611972,260373326890964197,296365910961332455,232]) E))) (N [F,41632,A,C,B,D] [189332745640611972,260373326890964197,252455781308505319,8658151] (N [F,41472,A,C,B,62208] [189332745640611972,297422470700504357,396572135436593224,288239181081321480,7] (N [F,M,A,H,D,K] [148764065110560900,297527855243498754,266001833317892328] (L [F,M,A,B,D,K] [148764065110560900,297528164481144104,333521742766349576,7]) E) (N [F,41506,A,C,B,D] [189332745640611972,189332781242946853,297527099427889416,288522064862912776,9] (L [F,41472,A,C,B,D] [189332745640611972,297422470700504357,396572135436593480,7705179958504]) E)) (N [F,41634,A,C,B,62208] [189332745640611972,297419172232729829,297492910213143783,8171818694443239] (N [F,41634,A,I,B,D] [148764065110560900,294045939278255273,260477846063127785,8117730417895] (L [F,41632,A,C,62448,D] [189332745640611972,260373326890964197,260331616351813863,7610599]) E) (L [F,41634,A,C,B,D] [189332745640611972,297419172232729829,297492910481579239,9078729572583])))))) (N [F,G,A,B,K,Y] [148764065110560900,300943278734485673,263824769226708231,327] (N [F,G,A,C,B,Y] [185955045920084100,258191901190231205,260337117168899303] (N [F,G,A,Q,B,D] [148764065110560900,293865619299013792,440239240899461385,246634478148994] (N [F,G,A,47802,B,D] [148764065110560900,260337251385583914,254235496389863] (N [F,41634,C,B,H,D] [185955045920084100,260264543959356585,262588915897441509,243671273] (N [F,41634,A,B,D,K] [148764065110560900,299850295588070696,446113898215776512,8014652514568] (L [F,41634,A,C,H,D] [258012639958012036,297419172232732837,260372298316652775,8455]) E) (N [F,G,R,A,B,K] [148764065110560900,85999685119248642,266] (L [F,43176,A,B,D,K] [148764065110560900,298689211309138216,261496002421465352,7464]) E)) (N [F,G,A,I,B,K] [148764065110560900,191584821440713893,12394083066881381,7851966816] (N [F,G,A,I,C,Y] [185955045920084100,252599986008792229,342894917] (L [F,G,A,47872,C,B] [189332745640611972,297419175386846501,404487515383539720,7892903944]) E) (N [F,G,A,I,64764,D] [148764065110560900,330251691030254762,360647693407856939,7] (L [F,G,A,I,H,D] [148764065110560900,294258144849466539,405582432506752265,7490]) E))) (N [F,G,A,C,B,65328] [191584545454297220,372859963649987749,371946338245875018,7579882] (N [F,G,A,C,B,62448] [185955045920084100,405511060847765669,80187631290522885,260337113947679975] (N [F,G,A,C,B,62208] [189332745640611972,297422470700504357,295205959448668232,9265833671229672,7602504] (L [F,G,A,52224,B,K] [148764065110560900,298650630557570216,297633580358836552,330]) E) (N [F,G,A,C,B,65314] [189332745640611972,369480064738596005,299497256762220810,236807] (L [F,G,A,C,B,D] [189332745640611972,297422470700504357,404386332362942792,245629191]) E)) (N [F,G,A,C,B,65472] [330070233995939972,372999604680168613,371558320023382441,7] (N [F,G,A,C,B,65440] [185955045920084100,260334950287578277,7944858213605] (L [F,G,A,C,B,65416] [330070233995939972,297528027037996197,263742338800951560]) E) (L [F,G,A,C,B,K] [330070233995939972,335809860821226661,7863513416])))) (N [F,G,A,61632,B,K] [148764065110560900,334785147130090665,446257009881621864,11584] (N [F,G,A,60620,B,D] [148764065110560900,297419175386980517,294254887326525704,11081359595] (N [F,G,A,C,62194,D] [189332745640611972,189332781276501285,261499298844582152,257560874589356] (N [F,G,A,C,62192,D] [189332745640611972,297422470700504389,404386332362942792,245629191] (L [F,G,A,C,B,65532] [185955045920084100,260270184325158053,245596391]) E) (N [F,G,A,O,B,D] [148764065110560900,260337118239490347,7944859262183] (L [F,G,A,C,62448,D] [189332745640611972,366102365017904421,192784185795354888,8174044595887463]) E)) (N [F,G,A,Z,B,K] [148764065110560900,369304142881133893,10825026] (N [F,G,A,Z,B,D] [148764065110560900,297419175387013285,369304218140777739,10] (L [F,G,A,60652,B,D] [148764065110560900,260372333682922792,261463011702840551,7399]) E) (N [F,G,A,U,B,K] [148764065110560900,297563208426886440,441647716448346380,236811] (L [F,G,A,Z,B,Y] [148764065110560900,300972799118447941,368426806894990695]) E))) (N [F,G,A,B,64764,D] [148764065110560900,296401098654324010,260372296168086759,7] (N [F,G,A,B,64240,K] [148764065110560900,300624256244560034,368564380099813736,7] (N [F,G,A,B,63736,D] [148764065110560900,296401130771161384,260341511989992711,248277868775] (L [F,G,A,B,62194,D] [148764065110560900,261464147822452008,260513035804975335,261463014921968999,231]) E) (N [F,G,A,B,64716,D] [148764065110560900,297633680015398184,368565273318664520,335880] (L [F,G,A,B,H,D] [148764065110560900,261464147822354728,260338214528851176]) E)) (N [F,G,A,B,D,K] [148764065110560900,408992120063563048,252673499397] (N [F,G,A,B,65276,D] [148764065110560900,260337117263271242,7758683365] (L [F,G,A,B,64764,K] [148764065110560900,298690379573799081,8241191106978186]) E) (L [F,G,A,B,D,65532] [148764065110560900,188279620941092138,7576807]))))) (N [F,R,A,U,B,K] [148764065110560900,297529226414956840,299920809257087368,12] (N [F,43554,A,C,B,K] [330070233995939972,298689108095833253,10461073879902506] (N [F,G,C,U,H,D] [185955045920084100,294150327317468549,438406493642170632] (N [F,G,I,C,H,D] [185955045920084100,405723369805354156,74099731840] (N [F,G,47802,C,B,D] [191584545454297220,372859963649987749,263859947185378634,7677962] (L [F,G,A,B,K,65532] [148764065110560900,252634036346988713,11862344]) E) (N [F,G,C,O,B,D] [330070233995939972,409028404920358053,258218485093866505,7] (L [F,G,Q,B,H,D] [148764065110560900,9183293321944229,266148205761506309,7554]) E)) (N [F,43552,A,C,B,D] [189332745640611972,297422470700504357,192819370098171112,343941451] (N [F,G,C,B,H,D] [185955045920084100,294255883654960517,261643506634960235,229] (L [F,G,C,B,64170,D] [185955045920084100,296504484794897573,7876278235399]) E) (N [F,43554,A,C,B,D] [189332745640611972,189332781242946853,297528095860302088,325464343356680] (L [F,43554,A,I,B,D] [148764065110560900,330215409294021801,396565566316619013,360575021175046410,329]) E))) (N [F,43648,A,C,B,D] [189332745640611972,369585617854698725,372861169331020042,264] (N [F,43554,A,B,64764,D] [148764065110560900,333522877713392935,191694639629409512,328] (N [F,43554,A,B,64242,D] [148764065110560900,296402230350062887,290551597769096] (L [F,43554,A,61488,B,D] [148764065110560900,338061627486414121,446186502595326252,178525577]) E) (N [F,43554,A,B,D,Y] [148764065110560900,296365947571479847,189336323452313864,169221] (L [F,43554,A,B,D,K] [148764065110560900,441640054017926440,299744745662783744,370781992910066956]) E)) (N [F,R,A,C,B,D] [189332745640611972,297419172168766693,299850298745432392,277152012] (N [F,R,A,52224,B,K] [148764065110560900,333448140986553512,297600835431702792,10] (L [F,R,A,I,B,D] [148764065110560900,333448148499635370,9335960757075976,11347641632768]) E) (L [F,R,A,Z,B,D] [148764065110560900,294044774201368741,297589696431988994])))) (N [F,A,45232,B,D,K] [148764065110560900,298549474418267301,333559160655326282,250493574471] (N [F,R,A,B,D,65532] [148764065110560900,260339414002215146,433562195079488] (N [F,R,A,B,64764,D] [148764065110560900,298652967024896234,299852566656952551,10] (N [F,R,A,B,64248,D] [148764065110560900,297492945985478888,9079838093580] (L [F,R,A,61632,B,D] [148764065110560900,446287689843747114,446292190935003529,10821964]) E) (N [F,R,A,B,D,Y] [148764065110560900,296365948647317736,369585861663400200,267530] (L [F,R,A,B,D,K] [148764065110560900,288661665297375528,11690293586047240]) E)) (N [F,43682,A,C,B,D] [189332745640611972,297419172232729829,260373398900940007,277060775] (N [F,43680,A,B,D,K] [148764065110560900,297249953680626984,261393882157424904,7528] (L [F,43680,A,C,B,D] [189332745640611972,260373326890964197,260266745166765287,264]) E) (N [F,43688,A,B,D,K] [148764065110560900,288661665297375528,297532496021823752,247733575] (L [F,43688,A,C,B,D] [189332745640611972,297419172168766693,260337115017223399,277060839]) E))) (N [F,A,47872,C,B,D] [185955045920084100,330073567999071400,298724398838554856,261534242696307912] (N [F,A,47616,C,B,D] [185955045920084100,261393673681671336,403362792331287784,245629191] (N [F,A,45984,C,B,D] [185955045920084100,260337043007313064,259176029664583911,5781268405513] (L [F,A,45824,C,B,D] [185955045920084100,330073567999071400,335808725979996392,288520929926125832,7433]) E) (N [F,A,47872,C,B,64496] [185955045920084100,260334848279024805,262593344151198951,242459881] (L [F,A,47664,C,B,D] [185955045920084100,191584752721237162,226665674184130792,362849920986312]) E)) (N [F,A,47872,B,64764,D] [148764065110560900,260337184875451689,260337115018271975,242457864] (N [F,A,47872,C,B,Y] [185955045920084100,260334848279024805,262591117011459303,236777] (L [F,A,47872,C,B,K] [185955045920084100,261569770561901861,250493575465]) E) (L [F,A,47872,B,D,K] [148764065110560900,294185508472624293,262695704898838792])))))))
def b2_6_1_p7 : BH := (N [V,G,C,Z,B,H,D] [396709470199222404,11] (N [51,A,I,C,O,B,D] [185955080279822468,400531815443753] (N [51,34816,G,A,C,B,K] [11172455780484] (N [F,A,C,59904,B,D] [185955045920084100,261393673681671336,296509984601283816,241452290] (N [F,A,I,Z,B,D] [148764065110560900,185960579114276005,371804575224791112,329] (N [F,A,49152,B,D,K] [148764065110560900,330073567999071397,330179227519557893,297] (N [F,A,48048,C,B,D] [185955045920084100,260264543959356585,331268808075648231,187234040256744] (L [F,A,48008,B,D,K] [148764065110560900,297423570349495557,333556918784368904,10]) E) (N [F,A,I,C,64240,D] [185955045920084100,298627638523925671,10044644683] (L [F,A,I,C,62448,D] [185955045920084100,80263529735951527,326908524173579]) E)) (N [F,A,Q,B,64000,D] [148764065110560900,261385015022230693,302176899742145760,242528652] (N [F,A,I,B,D,K] [148764065110560900,330070273759155365,370712680832508197,245704009] (L [F,A,I,B,D,65416] [148764065110560900,296297807744378021,333559160621760898,8051228976458]) E) (N [F,A,Q,B,D,Y] [148764065110560900,260264612745878693,335807660894166247,5678275879] (L [F,A,Q,B,D,65480] [148764065110560900,332322211011667109,262661552460759042]) E))) (N [F,A,C,B,62208,62448] [185955045920084100,258017073472705705,260407620126612711,5848550692138247] (N [F,A,C,U,64240,D] [185955045920084100,297492842665907589,6060929245782280] (N [F,A,C,U,62448,D] [185955045920084100,261393673681671336,262660486200565992,174367112] (L [F,A,C,60096,B,D] [185955045920084100,261279324472317096,226705394111948137,200]) E) (N [F,A,C,B,62192,D] [185955045920084100,186025455501153450,260340416773332199,223146237286917353] (L [F,A,C,B,61952,D] [185955045920084100,261393673815761061,369656092972784904,216816599507336]) E)) (N [F,A,C,B,64000,D] [185955045920084100,261393673815761061,299782129057111272,207827212] (N [F,A,C,B,62400,D] [185955045920084100,330070338186679465,334719180923482441,223146238429931849,207820998] (L [F,A,C,B,62208,D] [185955045920084100,330073568133161125,297527063994441960,223149471431927050,201926]) E) (N [51,32896,A,C,B,D,K] [10072944152708] (L [15,J,34959,A,C,B,D] [181595650789508]) E)))) (N [51,41136,A,43707,C,B,D] [366099065374642308,373120] (N [51,J,A,C,B,H,D] [185955080279822468,283769831720] (N [51,J,A,43707,C,B,D] [360469565840429188,264] (N [51,J,G,A,C,B,K] [371869303504507012] (L [51,J,35003,A,C,B,D] [297559908545597572]) E) (N [51,J,A,C,B,61683,D] [441780649737719940,8489] (L [51,J,A,I,B,D,K] [338197859415494788,320]) E)) (N [51,M,G,A,C,B,K] [369617503690821764,12] (N [51,M,41139,A,C,B,D] [291546813567108] (L [51,X,G,A,C,B,K] [435583944102020]) E) (N [51,M,A,C,61166,B,D] [185955080279822468,8651048] (L [51,M,A,43707,C,B,D] [432527159878357124,8]) E))) (N [51,G,A,I,C,B,K] [10455433408024708,10572] (N [51,G,R,A,C,B,K] [357518618529924] (N [51,G,43571,A,C,B,K] [172101764] (L [51,G,43571,A,C,B,D] [357517511233668]) E) (N [51,G,A,43707,C,B,K] [292647432491140] (L [51,G,A,43707,C,B,D] [371728564908855428]) E)) (N [51,A,43707,I,C,B,D] [360469565840429188,11007240208652] (N [51,R,A,I,C,B,D] [294041471336714372,361062880127264] (L [51,R,A,43707,C,B,D] [288411971802501252]) E) (L [51,A,I,49395,C,B,D] [370602665002012804,305449]))))) (N [255,J,A,C,B,H,K] [291895224639295620,7349536] (N [204,255,A,C,61166,B,H] [332465073400451204,311731209] (N [170,255,J,A,I,C,B] [293883275776132,344012887216] (N [51,A,C,61166,B,H,D] [185955080279822468,351843720888325,17] (N [51,A,C,O,B,D,K] [181596758085764,336101760] (L [51,A,I,O,B,D,K] [402127863500902532,10749345803]) E) (N [85,A,I,49365,C,B,D] [366099065374642308] (L [85,J,A,I,C,B,D] [185955080279822468,235117799]) E)) (N [170,255,A,C,O,B,D] [300796874099658884,7] (N [170,255,A,I,C,O,B] [186020088904814724,395] (L [170,255,A,I,49386,C,B] [366093739615195268]) E) (N [204,255,A,C,O,B,D] [185886984747749508,352499115173] (L [204,255,35020,A,43775,C,B] [287148767056004]) E))) (N [255,J,A,I,C,B,65450] [296365907637309572,335079] (N [250,255,J,A,C,B,H] [188271854358761604,267429] (N [234,255,A,C,O,B,D] [408883333876027524,7] (L [234,255,A,I,C,O,B] [188035424999051396,404645]) E) (N [255,J,G,A,C,B,64764] [371869302397210756,10472] (L [255,J,G,A,I,C,B] [288552709290856580,536879104]) E)) (N [255,J,A,I,B,D,K] [446037959867764868,346292553] (N [255,J,A,I,61166,B,D] [258012675425046660,248380555274] (L [255,J,A,I,C,H,D] [294041472444010628,343941317001]) E) (L [255,J,A,C,O,B,D] [185955081387118724,249113575529])))) (N [4369,M,A,C,B,D,K] [294041471336714372,276831497] (N [255,G,A,Q,C,B,D] [9188796012826756,13229231459] (N [255,35020,A,C,B,H,D] [185955081387118724,297566715267753319,232] (N [255,35020,A,43758,C,B,D] [294041472444010628,8833441096] (L [255,35016,A,43770,C,B,D] [185955081387118724,10393931929166024]) E) (N [255,G,A,Q,C,B,H] [294041471336714372,8074781008995] (L [255,M,A,Q,C,H,D] [294041472444010628,8116825496809]) E)) (N [255,A,I,Q,C,H,D] [5811096292298884,113652009] (N [255,R,A,I,C,B,D] [185955081387118724,369660551216113672,10634] (L [255,G,A,C,Z,B,H] [185955080279822468,7893406063010056]) E) (N [4369,J,39321,A,C,B,D] [8133263742865540] (L [255,A,Q,C,O,B,D] [330070269462974596,7519571232]) E))) (N [V,M,A,C,Z,B,D] [11549447477661828] (N [4369,A,C,U,B,61713,D] [176232206468] (N [4369,G,A,I,C,B,D] [294041471336714372,7707352603968] (L [4369,G,A,47889,C,B,D] [260264474131435652]) E) (N [V,X,A,C,Z,B,D] [8973432524932] (L [4369,A,C,B,H,D,K] [185955080279822468,19668099464691717,7]) E)) (N [V,G,A,C,B,61939,D] [12566494626058372,279281672] (N [V,G,A,48059,C,B,D] [369476765095170180,264] (L [V,G,A,47923,C,B,D] [297524724173508740]) E) (L [V,G,A,C,B,H,D] [185955080279822468,352221955104933])))))) (N [S,F,A,C,O,B,D] [186027749079650436,284819825829] (N [12336,12850,F,A,B,H,D] [5811163904479364] (N [P,F,A,I,B,62194,D] [5815561950990468] (N [P,F,G,A,I,B,D] [256534240170116,11338713669797] (N [8704,F,A,C,B,H,D] [294041474490830980,328040] (N [V,A,C,Z,B,H,D] [181596758085764,335544320] (L [V,A,C,Z,B,64240,D] [409094369174491268,331]) E) (N [P,12850,F,A,B,H,D] [186027716766732420,5] (L [P,12336,F,A,B,H,D] [188279516580417668,9381]) E)) (N [P,F,A,I,C,H,D] [333447971398094980,10] (N [P,F,G,C,B,H,D] [185963020768383108,8453] (L [P,F,G,A,B,62451,D] [338026506292957316,8826920199]) E) (N [P,F,A,I,O,B,D] [185957348022554756,9] (L [P,F,A,I,58082,B,D] [11440663438692484]) E))) (N [P,F,A,C,62194,H,D] [297419172231647364,7168] (N [P,F,A,C,O,B,D] [262657014755364996] (N [P,F,A,Q,B,H,D] [185957348022554756,296] (L [P,F,A,I,B,H,D] [186029915789987972,9477]) E) (N [P,F,A,C,B,H,D] [294041474658603140,238600] (L [P,F,A,C,B,64240,D] [185957385704181892,7635205]) E)) (N [P,F,A,B,H,D,65331] [297419411575410820,7168] (N [P,F,A,B,62208,62451,D] [445163915735863428,7399] (L [P,F,A,C,62451,H,D] [252493127120720004,264]) E) (L [P,F,A,B,H,D,K] [188320370309337220,7705179980037])))) (N [12850,F,A,52224,B,H,D] [185958619332874372,7456] (N [12850,F,M,A,C,H,D] [5813367323365508,295] (N [12800,F,A,C,B,H,D] [12566498115719300,10] (N [12800,12850,F,A,B,H,D] [186204738138804356] (L [12336,F,J,G,A,B,D] [504412199310200964,10823973]) E) (N [12850,F,J,A,B,H,D] [186028816278360196,5] (L [12850,S,F,A,B,H,D] [266001828884385924,18254016746]) E)) (N [12850,F,A,I,C,H,D] [11581335529459844] (N [12850,F,G,C,B,H,D] [5811344393769092,384] (L [12850,F,G,A,B,H,D] [260366831792033924,7937104975020]) E) (N [12850,F,A,Q,B,H,D] [5811163904479364] (L [12850,F,A,I,B,H,D] [186029915789987972,5]) E))) (N [S,F,41634,A,B,62451,D] [368423604754452612,271755] (N [12850,F,A,C,B,H,D] [262340355406565508] (N [12850,F,A,C,B,64000,D] [186205876405801092,413434021] (L [12850,F,A,C,U,H,D] [324440777512063108,12]) E) (N [12850,F,A,C,62451,H,D] [368485934494257284,0] (L [12850,F,A,C,62194,H,D] [252201756539359364]) E)) (N [S,F,A,I,C,H,D] [402127768172761220,9544] (N [S,F,G,A,C,B,H] [186027891887313028,360683803242566821] (L [S,F,G,A,C,B,62451] [330213448707346564,370696]) E) (L [S,F,A,Q,B,H,D] [188033397774487684,9710597]))))) (N [F,M,A,C,H,D,K] [298650625187647620,270338] (N [F,J,G,A,C,B,K] [369617503690821764,10] (N [S,F,A,61166,B,H,D] [296367007148937348,290557065699495] (N [S,F,A,C,B,64506,D] [402127865883267204,277096747] (N [S,F,A,C,B,H,D] [185957385871954052,283747069285] (L [S,F,A,C,B,64000,H] [185957351512215684,8992861541]) E) (N [S,F,A,C,62448,64506,D] [405505563456311428,277096459] (L [S,F,A,C,62448,H,D] [185955153562701956,9079839796584]) E)) (N [13106,F,A,C,B,H,D] [258085382846025860,18055168] (N [13104,F,A,C,B,H,D] [185957454423658628,11773291] (L [13090,F,A,C,B,H,D] [185957385704181892,8617984]) E) (N [F,J,G,A,I,B,D] [9017271091597444,14293667946496] (L [F,34816,G,A,C,B,K] [357518618529924]) E))) (N [F,J,A,B,H,D,K] [288556007825739908,7348520] (N [F,J,G,C,B,H,D] [301922771791908996,335872012] (N [F,J,G,A,B,64764,D] [299851290777882756,236871] (L [F,J,G,A,C,B,Y] [368421235039801476,224]) E) (N [F,J,A,C,B,64240,D] [297419172164538500,7651559] (L [F,J,A,I,B,D,65450] [260337041898868868,335104]) E)) (N [F,M,G,A,C,B,K] [369617503690821764,263] (N [F,X,A,C,Z,B,D] [11546148942778500,288] (L [F,X,G,A,C,B,K] [369476766202466436,8]) E) (L [F,M,A,C,Z,B,D] [261569595540902020,0])))) (N [F,G,A,C,B,63736,D] [185955081387118724,440227116147286088,7] (N [F,G,A,Q,C,B,D] [9188796012826756,337718281] (N [F,G,A,47802,C,B,D] [185955081387118724,394974024706341] (N [F,G,R,A,C,B,K] [297419172164538500,10570] (L [F,41634,A,C,B,D,K] [369476766202466436,283879120906]) E) (N [F,G,A,I,C,H,D] [185955081387118724,352189533129000] (L [F,G,A,I,C,B,K] [10455433408024708,10560]) E)) (N [F,G,A,C,U,B,K] [369476766202466436,11018842505] (N [F,G,A,C,O,B,D] [185955081387118724,7704105156681] (L [F,G,A,Q,B,H,D] [294041471336714372,8120944533794]) E) (N [F,G,A,C,B,62194,D] [185955081387118724,252602084035406085,7581931] (L [F,G,A,C,61632,B,K] [334573869090345092,346369420]) E))) (N [F,R,A,I,B,D,K] [185955080279822468,11281136726088] (N [F,G,Q,C,B,H,D] [13903501872730244,2444] (N [F,G,A,C,B,H,D] [185955081387118724,440239207555008773,7] (L [F,G,A,C,B,64240,K] [12566495733354628,7679340]) E) (N [F,R,A,I,C,B,D] [9188796012826756,10815029577] (L [F,43554,A,C,B,64242,D] [185955081387118724,13547410301160]) E)) (N [F,R,A,C,B,64248,D] [258012675425046660,10737813762] (N [F,R,A,C,61632,B,D] [330070269462974596,360653112357130] (L [F,R,A,C,U,B,K] [369476766202466436,279325065]) E) (L [F,A,Q,C,B,64000,D] [446143512984031364,12681])))))))
def b2_6_1 : BH := (N [51,A,I,52224,B,K] [185955045920084100,13827639866627242,10250251183402] (N [255,A,C,B,63488] [261354055794823300,260371162261037224,225505719514013959,6342] (N [240,255,A,49152,C] [117238867718967428,189442873068888360,290554811523336] b2_6_1_p0 b2_6_1_p1) (N [F,G,B,H,D] [405469243870679172,261496137846234507,248210758920] b2_6_1_p2 b2_6_1_p3)) (N [S,F,A,47872,C,B] [324514401740787844,186095818879762696,326838698385672] (N [255,R,A,C,B,H] [148764065110560900,297522598303244520,10995393367303] b2_6_1_p4 b2_6_1_p5) (N [F,A,48008,C,B,D] [189332745640611972,330070269531168933,335808727054885096,297529264092519688,264] b2_6_1_p6 b2_6_1_p7)))
theorem b2_6_1_p0_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p0 = true := by decide +kernel
theorem b2_6_1_p1_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p1 = true := by decide +kernel
theorem b2_6_1_p2_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p2 = true := by decide +kernel
theorem b2_6_1_p3_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p3 = true := by decide +kernel
theorem b2_6_1_p4_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p4 = true := by decide +kernel
theorem b2_6_1_p5_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p5 = true := by decide +kernel
theorem b2_6_1_p6_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p6 = true := by decide +kernel
theorem b2_6_1_p7_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1_p7 = true := by decide +kernel
theorem b2_6_1_ok : bAllH (chkStateB2H E b2_5_1 6 1) b2_6_1 = true := (bAllH_n_split (by decide +kernel) (bAllH_n_split (by decide +kernel) (bAllH_n_split (by decide +kernel) b2_6_1_p0_ok b2_6_1_p1_ok) (bAllH_n_split (by decide +kernel) b2_6_1_p2_ok b2_6_1_p3_ok)) (bAllH_n_split (by decide +kernel) (bAllH_n_split (by decide +kernel) b2_6_1_p4_ok b2_6_1_p5_ok) (bAllH_n_split (by decide +kernel) b2_6_1_p6_ok b2_6_1_p7_ok)))
def b2_7_1_p0 : BH := (N [12336,F,A,B,D] [324404450578010244,370426887222362114,353608148261] (N [255,X,A,C,B] [113861167998439556,117102568141005064,10204847803657] (N [136,255,A,C,B] [295131053000102020,297563212587761763,9744650] (N [51,A,52224,C,B] [11404276475760772,370421389331857573,10450077412009993] (N [15,G,A,C,B] [5774776941547652,404203947682864139,264594182440725664] (N [F,A,47872,B] [72128104654573700,67174464] (N [255,A,49392,C] [108192086045626500,3301759257600] (L [255,A,49356,B] [108192086045626500,105553119418566]) E) (N [3,A,C,B,D] [257976356074295428,11264737322996965,371793265466285287,7557] (L [F,A,B,62208] [72128104654573700,2149646400]) E)) (N [51,G,A,C,B] [5774776941547652,5497563386880,0] (N [17,A,C,B,D] [5774776941547652,11264742753894567,266075457605082343] (L [15,A,C,B,65295] [260228155887980676,216427019689437351,6937031704877248]) E) (L [51,A,I,B,D] [13656076289446020,12807296303235077,396715895712395275,352]))) (N [85,G,A,C,B] [185918762036367492,296295574430291200,7889003688762624] (N [51,A,52479,B,D] [9152476662075524,297251053292754314,11540749099565056] (N [51,A,C,B,65331] [11404276475760772,324272687600150533,10205144458528] (L [51,A,C,U,B] [13656076289446020,330035353518085,334402477354919305]) E) (L [63,A,C,B,D] [366062747131187332,222019097306928485,360652263959930886,338954])) (N [95,A,C,B,D] [257976356074295428,222019097239721189,369553803792588038,7429] (N [85,43775,C,B,D] [296256952906944644,5883727507004583,7795383656] (L [85,A,C,B,65365] [5774776941547652,188279554198213863,8109177405696]) E) (L [119,A,C,B,D] [294005153093259396,5916821309166853,288582503353297160,335882])))) (N [240,255,A,I,C] [118364767625810052,330004430663745536,10490750047528298,329] (N [192,255,A,C,B] [223073458962174084,331236855802697731,9744682] (N [170,255,A,C,B] [288375653559046276,369301079423457603,11272479100283141] (N [170,255,G,C,B] [145277407334532,288419492160413952,373069045812240554] (L [160,255,A,C,B] [223073458962174084,369511988160897219,304520]) E) (N [170,255,43775,C,B] [369440446851715204,405931249417325672,10600] (L [170,255,A,C,61690] [288375653559046276,297424772973729091,10498314]) E)) (N [204,255,A,C,B] [324404450578010244,335629233956362243,318914210092] (N [204,255,A,52224,B] [9152476662075524,333377706879385600,317840433416] (L [204,255,A,I,B] [10278376568918148,337076185895796745,13520704528985093]) E) (L [238,255,A,C,B] [360433247596974212,191828845542047747,13521807061882179,10]))) (N [252,255,A,C,B] [324404450578010244,119665663994527747,6061961273190569,297] (N [240,255,43770,C,B] [223073458962174084,370638955367213251,9732489] (N [240,255,A,C,B] [223073458962174084,190675317053134851,10450180836104362] (L [240,255,A,C,U] [114987067905282180,333554650636818624,333275454408692997]) E) (L [250,255,A,C,B] [360433247596974212,111822878722228227,114078912068364672,343609976844])) (N [255,34986,A,C,B] [288375653559046276,117102395003085059,8904809488384] (N [255,34816,A,C,B] [113861167998439556,327918632683479304,311435272] (L [255,32896,A,C,B] [295131053000102020,9016280167489795,9504]) E) (L [255,35020,A,C,B] [324404450578010244,118223101322428515,324269175387300864,9]))))) (N [255,A,C,57568,B] [252346856540082308,8205964754065769,118469388833889383,7] (N [255,A,49152,C,B] [297382852813787268,288521755500224613,10204850790659] (N [255,G,C,B,H] [113861167998439556,193666987232433547,432779883500962155] (N [255,41200,A,C,B] [331159850019065988,115975500107841763,5883803584175104,238599] (N [255,41130,A,C,B] [288375653559046276,117100402137211107,5883769117580295,7175] (L [255,M,A,C,H] [117238867718967428,296393391263157511,229603]) E) (N [255,G,A,C,B] [113861167998439556,9195495998267400,285060309713000,107] (L [255,43176,A,C,B] [288375653559046276,255861004289941731,262586714667846880]) E)) (N [255,43680,A,C,B] [295131053000102020,117101673447686371,264833017022880775] (N [255,R,A,C,B] [288375653559046276,117102395003240707,8902662004736,3] (L [255,G,C,B,65450] [113861167998439556,369576824988248232,11004050484584]) E) (L [255,A,43770,C,B] [145277407334532,6973206060597475,7986860088368224,234888295]))) (N [255,A,49392,C,D] [366204722643865732,369409799235998981,288582495097848064,330851] (N [255,A,49356,B,D] [438262316681793668,9121760198956293,13625161353797644,11534344] (N [255,A,I,C,Y] [366062747131187332,12736925568175435,11103910341952] (L [255,A,I,C,H] [108231668464226436,105556337593347,103812099]) E) (L [255,A,49392,C,B] [396462044615938180,12500359809699110,118222901499694185,9544713])) (N [255,A,52360,C,B] [297382852813787268,117102704534490368,334712505203234056] (N [255,A,52224,C,B] [297382852813787268,117102704409452645,10459765787601160] (L [255,A,Q,C,B] [108231668464226436,118223101514321184,118539757450005792,9]) E) (L [255,A,52416,C,B] [407721043684364420,118231905123765542,330215340404681002])))) (N [V,A,C,B,D] [366062747131187332,191579088738161669,11259342666137610,328010] (N [255,A,C,61632,B] [409972843498049668,3701168947796329,118539757745909865,9] (N [255,A,C,U,Y] [297382852813787268,297598427995510026,354678745192] (N [255,A,C,U,B] [297382852813787268,117310406910976169,334506634535767296,9] (L [255,A,C,60928,B] [189296461756895364,369582494272722248,373028286407904512,331008]) E) (L [255,A,C,61600,B] [261354055794823300,8169584203077897,262584542550006887])) (N [819,A,C,B,D] [366062747131187332,191588983268021541,330215238408644905,10538] (N [255,A,C,B,64512] [297382852813787268,299777659000529065,10247458345033740,9320] (L [255,A,C,B,64000] [189296461756895364,117311472029406600,436005163324670344,363776]) E) (L [4369,A,56797,B,D] [5774776941547652,261463045998615783,7793286144]))) (N [P,F,A,B,D] [288375653559046276,360293745041604674,11278852827392] (N [8704,F,A,B,D] [288375653559046276,9367849814818818,336136] (N [8224,F,A,B,D] [288375653559046276,297246689638785282,328] (L [4437,A,C,B,D] [113861167998439556,188209082375773351,296119652570079400,7434]) E) (L [P,F,J,B,D] [145277407334532,334709112338129152,352464445736])) (N [12288,F,A,B,D] [288375653559046276,288521927433429250,10504] (N [P,F,48059,B,D] [82335970606846084,324269388021934402,329] (L [P,F,A,62194,D] [288375653559046276,288523121460319490,10504]) E) (L [12336,F,A,I,D] [82335970606846084,5957497908101120,362094743819593])))))) (N [F,A,B,64000,D] [81210070700003460,13805743281275275,81454295557611592,11] (N [F,43554,A,B,D] [288375653559046276,288309543138566210,294143627266097154,8] (N [F,34816,A,B,D] [77832370979475588,324540965984707849,377757704] (N [S,F,A,B,D] [288375653559046276,11338541932216578,11540757513250885] (N [S,F,G,A,B] [9152476662075524,9071040405504,405324346838553867,8] (N [12850,F,A,B,D] [360433247596974212,362891613793746946,357684881983658,328000] (L [12336,F,A,62451,D] [82335970606846084,360621442500725039,9856]) E) (N [S,F,A,U,B] [297382852813787268,298657050563444744,9079570605061] (L [S,F,A,52224,B] [297382852813787268,326697077147172864,325455718908201]) E)) (N [13104,F,A,B,D] [360433247596974212,362891991750868994,398205814745162,10851659] (N [13090,F,A,B,D] [288375653559046276,290763651011576066,288239521481689256,10504] (L [S,F,A,62448,D] [288375653559046276,292544258842882,10748168]) E) (L [F,32896,A,B,D] [77832370979475588,297316750185506057,377757696]))) (N [F,41634,A,B,D] [288375653559046276,79941374810595554,252201827242613762,237800] (N [F,X,A,B,D] [288375653559046276,5921145305211170,374612224] (N [F,J,61166,B,D] [77832370979475588,370747944591491241,345319753] (L [F,J,A,B,D] [77832370979475588,81074973750501385,290546224537609]) E) (L [F,M,A,H,D] [81210070700003460,8162851869138951,237800])) (N [F,G,A,B,Y] [84587770420531332,260475656468507872,237149410] (N [F,G,A,B,K] [72202871445262468,5435983874,69208128] (L [F,43176,A,B,D] [288375653559046276,79949071694168290,261464111214305287]) E) (L [F,G,B,H,D] [84587770420531332,408707587882627147,414644013408])))) (N [F,A,52224,B,D] [333411649832751236,81074869295686725,11550446967851272] (N [F,A,49152,B,D] [333411649832751236,81074869295686725,12275293423880] (N [F,A,45232,B,D] [252346856540082308,79949174540568864,262583477406501095] (N [F,43680,A,B,D] [288375653559046276,254699747107119330,261460849019029760] (L [F,R,A,B,D] [288375653559046276,81067269343674434,297316811387510784,0]) E) (N [F,A,47872,B,D] [81210070700003460,288303218875762944,398850319292899586,360704] (L [F,A,47872,C,B] [5951661948407940,74626122227422501,324575842183446601]) E)) (N [F,A,I,D,Y] [83461870513688708,84800178230724677,11378780121440] (N [F,A,I,64764,D] [366062747131187332,82513203373050025,354363031693385] (L [F,A,I,B,D] [324404450578010244,324581717875631173,336724339013526594,352]) E) (L [F,A,Q,B,D] [180289262502154372,324581339918796969,324578340847559746,9218]))) (N [F,A,60928,B,D] [81210070700003460,81076063364778240,9361517147588872,10] (N [F,A,C,B,62208] [330210835119083652,82263570511828261,326591247073413122,0] (N [F,A,52416,B,D] [335663449646436484,82200771647808581,82200667198163242,10538] (L [F,A,52360,B,D] [189296461756895364,81074869597669545,81074766215383304,10504]) E) (L [F,A,57568,B,D] [252346856540082308,79949174766012704,10381898273753319,7])) (N [F,A,61632,B,D] [324404450578010244,82200976727247136,82580229967972652,11] (N [F,A,61600,B,D] [261354055794823300,254699987623184640,258120327542086727] (L [F,A,61488,B,D] [324404450578010244,324587936887900448,336724349761430914,357]) E) (L [F,A,B,62208,D] [81210070700003460,81489480063910283,81073666703564812,380280777794]))))) (N [17,A,C,61166,B,D] [148764065110560900,260264546106842277,260334846198650085,8135538132622567,7758650602] (N [15,43680,A,C,B,D] [148764065110560900,258083115037334693,260341511922881765,260337114070359271,369549542346169575,236709] (N [10,15,A,C,B,D] [148764065110560900,260434970472065255,188277318732717221,368423600563395815,248207712487] (N [3,A,C,B,D,K] [148764065110560900,191760679950423365,13944361139218757,191766235660484938,11516707854430538] (N [3,A,C,B,64764,D] [148764065110560900,260264546106840293,260337113941384357,191727689301990631,248274818279] (L [F,A,B,64512,D] [333411649832751236,13802444645728553,366208917623283784]) E) (N [3,A,C,B,D,65532] [258083008702189700,260264546106842277,188279519905553639,248212954346] (L [3,A,C,B,D,Y] [148764065110560900,188277252160722149,260337113941318885,368426732668296423,251967720199338]) E)) (N [15,G,A,C,B,D] [148764065110560900,258083118258695333,371840894446605637,263468660499389707,261601647916199271,7] (N [15,M,A,C,B,D] [148764065110560900,258083112956959909,402200506500553957,260337111795997925,7942647848171] (L [15,J,A,C,B,D] [148764065110560900,258082878814133413,300942009669326053,8135463980510439,8168454694929640]) E) (L [15,G,A,C,B,Y] [260264439771697284,186025518919031973,260337113941486823,260477855726797031,7]))) (N [15,A,C,B,H,D] [148764065110560900,186025518921061605,258084143751140583,44164461752392935,260272418851095783,242457953] (N [15,A,C,U,B,D] [148764065110560900,223109950179874021,260376697401153733,335811988010807525,8063075522680107] (N [15,A,C,61166,B,D] [148764065110560900,260264544026465509,186027651370294437,11618790868753639,188279522925452519,7397] (L [15,A,43695,C,B,D] [148764065110560900,260264544026467493,260337113943481573,260470153776700641,8133270389894374]) E) (L [15,A,C,B,61695,D] [148764065110560900,223109847100658917,260300795700026599,295203519738387815,6943594378336426])) (N [15,A,C,B,D,65530] [148764065110560900,186025518921061605,260337111728887015,371906761058396167,7756487911] (N [15,A,C,B,D,Y] [258083008702189700,223109813747553509,368423505000373479,8062967046547687] (L [15,A,C,B,64764,D] [148764065110560900,258085243260736741,260266708624970919,44164331829697767,191586848670522695,7399]) E) (L [15,A,C,B,65295,Y] [258083008702189700,260337078440793317,260442667058666688,224060855941309638,6])))) (N [51,R,A,C,B,D] [148764065110560900,293865659032404133,371828788012689576,369587914415681792,191403270047412490,343943424] (N [48,51,A,C,B,D] [148764065110560900,360615968598130986,366104736007787850,11611265115137194,11585907590473035] (N [17,A,C,B,D,65518] [260264439771697284,260264544026467493,263820366780275943,7576807] (N [17,A,C,B,D,K] [148764065110560900,191590084017039685,13944361139218757,191768373473116490,11246785343818] (L [17,A,C,B,D,65450] [148764065110560900,188209082439802021,188279519903390949,260340341713116391,242457831]) E) (L [34,51,A,C,B,D] [148764065110560900,360651221622925632,191587982709527818,441634659710085290,11283223352650])) (N [51,G,A,C,B,D] [148764065110560900,189438162526797989,288593490202505386,408983326255554924,352118934601898] (N [51,M,A,C,B,D] [148764065110560900,5916472242350245,288557115966136581,5638581520433450,338061524410310668,360] (L [51,J,A,C,B,D] [148764065110560900,189438162526797989,330128677830825,297237861027293449,360960067020064]) E) (L [51,G,A,C,B,K] [181561291051140,438332748811212101,13933355347224576,352256373303296]))) (N [51,A,52224,C,B,K] [366274952875348100,366239981138946213,371899235305826592,363158049924384] (N [51,A,I,B,D,K] [438332546913276036,186201549160460453,432709515875462476,409064896210146636,340288] (N [51,A,I,C,B,D] [148764065110560900,191795509987382597,316978430649669,363951243460896,334779620803291433,346334540] (L [51,A,43707,C,B,D] [148764065110560900,193841883495344293,371547394470641984,425202100224,373810107963670858]) E) (L [51,A,52224,C,B,D] [148764065110560900,189438511392560389,294152620968421545,335799933099974986,11619959198487851])) (N [51,A,C,U,B,D] [148764065110560900,194082674662839557,302023002509455529,369300847802200456,438340386337105257,10] (N [51,A,C,61166,B,D] [148764065110560900,366104736012866885,371734068949488810,11611197124126725,371899167649638730,10813770] (L [51,A,C,52479,B,D] [148764065110560900,371728737983862021,288661670593898760,11619991080479080,369304319880931648]) E) (L [51,A,C,U,B,K] [438332546913276036,438297646043836581,374221407053447497,11691426354340869])))))))
def b2_7_1_p1 : BH := (N [204,255,A,I,B,D] [10565349103767684,191837404407309707,366105766636203178,374198282948488361,373025032134501632] (N [119,A,C,B,D,65416] [294146990093242500,297419275345597701,369585724259049736,297528132368605450,8520] (N [85,A,I,C,B,D] [148764065110560900,180431137184849253,360471768287324327,396500393401752936,408009225292557575,234] (N [51,A,52479,B,D,K] [366204584131170436,441643389060191557,299854424162181376,373033932379136325,330] (N [51,A,C,B,D,K] [366274952875348100,371728737983867045,443967413206528330,371912361866761546] (N [51,A,C,B,64764,D] [148764065110560900,366103470066177349,334579538452616362,11611197426509129,360650029801841996,338217] (N [51,A,C,B,H,D] [148764065110560900,193844318077883781,194082679024693637,445869570139357580,194019834735231360,446279001191756160,394] (L [51,A,C,B,61683,D] [148764065110560900,191760508386678085,13946218787176780,371969594386428236,446278930325121029,330]) E) (N [51,A,C,B,D,65450] [148764065110560900,191587982709527813,371728674465327274,186136744378638664,369728729554004234,338188] (L [51,A,C,B,D,65331] [148764065110560900,366239981138941253,335870370630739273,366104740269040940,10249279186217]) E)) (N [51,A,C,B,D,65532] [148764065110560900,366104569577805125,446219556455000234,371912018201946432,11085883717] (N [51,A,C,B,D,Y] [148764065110560900,366104569577805125,371728743184804010,11621848978959690,371899167654881611,10884426] (L [51,A,C,B,D,65518] [148764065110560900,191590250452260165,446219556455000234,374161957221443904,10824074]) E) (L [51,A,C,B,65331,K] [366274952875348100,442840751988353189,366244448077620544,371899167625487753]))) (N [85,J,A,C,B,D] [148764065110560900,189334982380232869,297491846337305767,261499057215870216,243540192] (N [68,85,A,C,B,D] [148764065110560900,260434970478353632,188209082439736549,260337111795997927,236872] (N [63,A,C,B,D,65472] [366274952875348100,223109812707464517,371910197137222986,407940059306993994,10570] (L [63,A,I,C,B,D] [148764065110560900,336825881506190661,406772406915601733,11658500059212809,372999744272016683,338217]) E) (L [80,85,A,C,B,D] [148764065110560900,260434973699579104,188277252095646949,263714811516525799,242493703])) (N [85,G,A,C,B,65450] [260264439771697284,258083112956959909,260337113944530184,248276819176] (N [85,G,A,C,B,D] [148764065110560900,189334982380232869,297530329244277927,258090809538388199,8136669522042215] (L [85,M,A,C,B,D] [148764065110560900,188209082439802021,261463014924000423,260337045221907687,7577863]) E) (L [85,A,43775,C,B,D] [148764065110560900,260264544026465509,260364601734175976,288484611614540007,248311422183])))) (N [85,A,C,B,D,65450] [260264439771697284,260264544026465509,297526995239279847,7944858213607] (N [85,A,C,61600,B,D] [148764065110560900,188277252095646949,260337113876307173,260372298248461543,260337113978117351] (N [85,A,C,52445,B,D] [148764065110560900,188209082439736581,260337149376995589,288239455958180101,7980326329576] (N [85,A,52360,C,B,D] [148764065110560900,188277253267954949,260373433193503912,261498233588784360,261499332195524871] (L [85,A,52224,C,B,D] [148764065110560900,189336082965504261,297527030709395624,369550539886859528,8867094538]) E) (N [85,A,C,U,B,D] [148764065110560900,189438337448320261,297492945747221765,369584624645709031,7877251308904] (L [85,A,C,61166,B,D] [148764065110560900,258014943170960613,260266676412716199,296365910895336677,260337114782342378,7]) E)) (N [85,A,C,B,64764,D] [148764065110560900,188209082374724837,260337045221842149,366171703039204583,7944891771207] (N [85,A,C,B,H,D] [148764065110560900,186025518919031973,258085243262768359,8135699093167335,8136807194788071,7576808] (L [85,A,C,B,61685,D] [148764065110560900,260264544026467493,260337113943481509,296365670444276903,248277867752]) E) (L [85,A,C,B,D,65365] [148764065110560900,258083147316699301,186027755456142568,297530331391830280,254275217497352]))) (N [85,A,C,B,65365,65450] [260264439771697284,260337111793898725,296365946429480165,255327458270439] (N [85,A,C,B,D,Y] [148764065110560900,258014876598967525,258014943171024039,186027717877275879,260445999957515495,234759] (N [85,A,C,B,D,65518] [148764065110560900,188209148946717925,260337111728886951,260340446838103207,7399] (L [85,A,C,B,D,K] [148764065110560900,191587982541758789,294047038726018216,299498446371694856,302033920351152360,10725770]) E) (L [85,A,C,B,D,65530] [148764065110560900,186025518919031973,260337043076453607,371836392314213607,242490599])) (N [95,A,C,B,D,65440] [258083008702189700,223109812707366117,260337113943481575,260337045224038663,231] (N [95,M,A,C,B,D] [148764065110560900,258083112956959909,188279554263192805,260337045224004776,248210791655] (L [85,43775,C,B,D,65450] [258083008702189700,260337113874273509,297526995241147621,7944858213607]) E) (L [119,J,A,C,B,D] [148764065110560900,294147128741339301,9438491554616581,297528126899233032,9079837959464]))))) (N [170,255,A,C,B,61690] [148764065110560900,368597263431568652,186136572747655429,265967718359081192,251658480000] (N [170,255,M,A,C,B] [148764065110560900,291898596285227270,261390481517412616,369584521665060101,252572769543] (N [160,255,M,A,C,B] [148764065110560900,189406520328594696,294115212842472712,7463] (N [136,255,J,A,C,B] [148764065110560900,297528023920705800,294044911744065704,304392] (N [136,204,255,A,C,B] [148764065110560900,334718827597431049,298654064484557097,304425] (L [136,170,255,A,C,B] [148764065110560900,297524897184612616,189438440626200960,11081621768]) E) (N [160,170,255,A,C,B] [148764065110560900,297660073763940616,297528027138760965,10568] (L [136,255,A,C,B,D] [436011477867040900,294147128744480008,297528130217972997,299779932182324488]) E)) (N [170,240,255,A,C,B] [148764065110560900,371838694510043334,371547253072331014,294147200749218122,354683201800] (N [170,204,255,A,C,B] [148764065110560900,360579695441617184,290625807459658,297422642674477386,363264318120106] (L [160,255,A,C,B,D] [227649626356977796,294147128741271811,297528130221053125,217916182372649]) E) (L [170,255,J,A,C,B] [148764065110560900,5920054340493568,186064039166877957,297422573883626760,352127462580616]))) (N [170,255,A,52224,C,B] [148764065110560900,111754647739572480,189441735842338056,297528130221118728,346302728] (N [170,255,A,43775,C,B] [148764065110560900,294115206400052488,261466347816621317,264841805567361260] (N [170,255,G,C,B,D] [297519192255631492,189441464289206536,297422473924878597,369585792980689160,8] (L [170,255,G,A,C,B] [148764065110560900,186063755975855368,294150327421277448,299779934329776392,347353352]) E) (L [170,255,A,I,C,B] [148764065110560900,364027409236042022,191767306240524617,300802546617167109,11616753043898379])) (N [170,255,A,C,61166,B] [148764065110560900,366174999463405834,191658248374588743,263707120303871143] (N [170,255,A,C,52479,B] [148764065110560900,294150253333195016,297528126996750504,297527846822486280] (L [170,255,A,C,52462,B] [148764065110560900,366280415140648261,369582324859447624,374091591631246597,10823690]) E) (L [170,255,A,C,U,B] [148764065110560900,436011619734261000,297419275348743432,297528130221118728,11115241736])))) (N [192,204,255,A,C,B] [148764065110560900,324576151732224297,334719146528155945,304425] (N [170,255,A,C,B,65450] [148764065110560900,186028815343167752,261460847070811368,263715916431468775] (N [170,255,A,C,B,64764] [148764065110560900,324516702976289097,366277359237827912,260442699208137898,354510249223] (N [170,255,A,C,B,H] [148764065110560900,438234792526744844,194014604706452871,8303761096449285,7500] (L [170,255,A,C,B,61695] [148764065110560900,294115206397955336,296367045841428647,297246379392376071,7]) E) (L [170,255,A,C,B,D] [299779788162338948,186064034075118854,297524828461864200,297600697988546824,279191818])) (N [170,255,A,C,61690,D] [299779788162338948,294147131861901571,297519334128096517,299779932182358280] (N [170,255,A,C,B,Y] [148764065110560900,223185711290198282,191586951816776968,261571796813392040,368532359873888487,7498] (L [170,255,A,C,B,K] [148764065110560900,371972766219701514,189508880302350656,371731869924070570,374161891712704840,10824074]) E) (L [170,255,43775,C,B,D] [117384003253833860,189336082968584459,369585449381142696,9148557500682]))) (N [204,255,M,A,C,B] [148764065110560900,332431062724781318,294150421911739689,324445275488035112,9513] (N [204,240,255,A,C,B] [148764065110560900,324586047327741126,334392591545303334,190634780181954857,10459963664409898] (N [192,255,A,C,B,D] [3595544895295620,330246363157957830,373070146330367301,223146239503672650] (L [192,255,A,I,C,B] [148764065110560900,336825880570498345,334402487149958441,9971204393]) E) (L [204,255,J,A,C,B] [148764065110560900,290590273316096,288412080423609641,190602857836451080,9975406880])) (N [204,255,A,43775,C,B] [148764065110560900,189508945808825608,360618244928973064,355786435880] (N [204,255,A,43758,C,B] [148764065110560900,364028825803465728,335845149522430986,324694899022931340,9] (L [204,255,G,A,C,B] [148764065110560900,436087652471963648,191693435798102021,299783366044361000,10857868]) E) (L [204,255,A,I,C,B] [148764065110560900,334712549425843497,186100428588748073,324586047337239840,10459663788441897])))))) (N [255,34816,J,A,C,B] [148764065110560900,297528126899233029,298654031201706245,9974325413] (N [240,255,A,52224,C,B] [148764065110560900,334719136834784520,294186716427985193,10424753555022085,319212953865] (N [204,255,A,C,B,K] [148764065110560900,366275133438233898,442840751988353189,11621057610197312] (N [204,255,A,C,B,61695] [148764065110560900,189438473946930440,288666068649841928,9369260712570124] (N [204,255,A,C,61166,B] [148764065110560900,366280625627667754,10449941359307082,11082704160] (N [204,255,A,52224,B,D] [288520789093912708,294147134107985162,297528126996750501,9368122813587720] (L [204,255,A,52224,C,B] [148764065110560900,186064074911812872,299781030620075274,334719112137976072,297]) E) (N [204,255,A,C,B,61692] [148764065110560900,438408590546738473,442805540776879401,324586047035286825,304425] (L [204,255,A,C,U,B] [148764065110560900,334715847957581064,294186718578611464,333276689218151720,311731496]) E)) (N [204,255,A,C,B,D] [363956082852368516,294147202894573862,441713683850338469,369620634863675648,10821930] (N [204,255,A,C,B,64764] [148764065110560900,366280625626586409,334719146532316457,9975113033] (L [204,255,A,C,B,H] [148764065110560900,338019883730308396,194090616021624192,180474264133445004,370750932805615904,12]) E) (L [204,255,A,C,B,65450] [148764065110560900,288590271135059208,294152626371792137,374230130096251208,11619959201636362]))) (N [240,255,M,A,C,B] [148764065110560900,252492100619475206,264768179158689001,262626298160129256,250491180264] (N [238,255,A,C,B,D] [363956082852368516,371902468338297162,294217497552622853,299852499941466440,346304842] (N [238,255,A,C,61166,B] [148764065110560900,260446071998881098,191660447392668842,263707120303936679] (L [204,255,A,C,B,Y] [148764065110560900,223256080067927338,371734235547143465,13838772556081445,334744435301558602,330]) E) (L [240,255,J,A,C,B] [148764065110560900,290590273313030,300796979398878505,334683926557795592,319213020325])) (N [240,255,A,I,C,B] [148764065110560900,324582745580768553,331412910734877993,334785112901463205,330074500145390601,9] (N [240,255,A,43770,C,B] [148764065110560900,264949526532659398,334610158348119370,262592283164255466,7635180] (L [240,255,G,A,C,B] [148764065110560900,373071992162987360,294220696232760643,300835497771835653,11118423306]) E) (L [240,255,A,I,C,D] [360403560783024260,360610480670474538,369476903810438474,373034996452337829,360614879789580618,330])))) (N [240,255,A,C,B,Y] [148764065110560900,366139783881395398,262552559105119461,370745745502088423,7] (N [240,255,A,C,B,H] [148764065110560900,410147846344641836,332365124412478759,8243355729494183] (N [240,255,A,C,U,B] [148764065110560900,297458790052138182,295202557831323817,333593348562886953,9741609] (N [240,255,A,C,61166,B] [148764065110560900,367371344316435754,371733038224346406,368425633159748938,251501248745] (L [240,255,A,C,52476,B] [148764065110560900,371763784783596742,222130113592202537,330074809416590630,319213044009]) E) (L [240,255,A,C,U,D] [225292273427026052,187119293513603270,295202559948398760,297528130221121800,266])) (N [240,255,A,C,B,65450] [148764065110560900,295348969010334984,191660550376361222,368423540532420776,263713747441558762] (N [240,255,A,C,B,D] [3595544895295620,294077926018848966,369513050188059909,369622044652088680,6650271946] (L [240,255,A,C,B,64764] [148764065110560900,263787452300496169,259138717139248297,334573943250984169]) E) (L [240,255,A,C,B,K] [148764065110560900,335873634816068906,366275165676673350,334579538621273381,335905555002828105,11082606793]))) (N [252,255,A,C,B,D] [363991267224457348,371902433944971562,366239975904449861,334749968282035529,354646567209] (N [250,255,A,C,B,D] [3668112662728836,371972830644218186,366210117258258755,441713686937408773,369658362895532352,11081752586] (N [250,255,A,C,B,H] [148764065110560900,446282299559087500,438405390674407651,188033398885192876,8053071413472] (L [240,255,43770,C,B,D] [227649626356977796,366239975937874243,371911295572842661,223146102098273578,6]) E) (L [252,255,A,C,B,64764] [148764065110560900,260409752647081257,263642243818235114,10455507568663785])) (N [255,32896,A,I,C,B] [148764065110560900,334718047056342313,10459963654972713,304297] (N [255,32896,M,A,C,B] [148764065110560900,297492911489294600,332427694401950952,7] (L [255,32896,J,A,C,B] [148764065110560900,297528130221121800,297528023920705800,297]) E) (L [255,32896,A,C,B,D] [295167336883818628,294147128741339301,297522632654591237,298689214500053256,8967692296]))))) (N [255,X,A,C,U,B] [148764065110560900,294044774305112229,189441773523869960,298654030024155397,297] (N [255,J,A,C,B,H] [148764065110560900,261534550692465932,183775955469443072,7997065124880551] (N [255,J,A,I,C,B] [148764065110560900,334718046776372521,334709249810933033,324576150658777385,326864493388805] (N [255,34816,A,C,B,D] [297419136697503876,294147128741336325,297528130221124872,293853341163817] (N [255,34816,A,52224,C,B] [148764065110560900,297528023920681125,297419279643713797,326839772127496] (L [255,34816,G,A,C,B] [148764065110560900,297422577101709477,288239559068786949,408995519533523208]) E) (N [255,J,G,A,C,B] [148764065110560900,189441735942903048,9297479090836744,288239455721234696,9016275602776328,0] (L [255,J,M,A,C,B] [148764065110560900,297492911489294600,297492902899351784,186025587675209952,244555943]) E)) (N [255,J,A,C,U,B] [148764065110560900,189336186047862024,291898622093828360,297419278598283528,334683926658556168] (N [255,J,A,C,61166,B] [148764065110560900,294176779048062218,258085340975440192,249839561769187] (L [255,J,A,52224,C,B] [148764065110560900,297524831686137096,297246654975975592,189438337550164232,326839772127493]) E) (L [255,J,A,C,B,63736] [148764065110560900,332432127885053193,261460747216755977,262661483738963207]))) (N [255,J,A,C,B,Y] [148764065110560900,298548510294551818,297624851814065319,8170719113609443,240829834247] (N [255,J,A,C,B,65450] [148764065110560900,261499298839273736,260334846201831685,246539951022304] (N [255,J,A,C,B,65416] [148764065110560900,297422573883629733,186068437490114821,9298887940776200,8397064] (L [255,J,A,C,B,64764] [148764065110560900,334648777688517929,296365840095552744,9975110759]) E) (L [255,J,A,C,B,K] [148764065110560900,298548473785231525,190708102785672360,334709278776500547,10249])) (N [255,X,M,A,C,B] [148764065110560900,296401127480761573,333556961598677253,250425285895] (N [255,35020,A,C,B,D] [335699733530153092,186095922056536229,336647654422648072,117445781129265452,288557317660606730,343875584265] (L [255,34986,A,C,B,D] [297419136697503876,294150324197007525,297530329241228549,189441733795512588,299885483150811400,8598593544]) E) (L [255,X,G,A,C,B] [148764065110560900,297422577101709477,9297479191404805,297624887244368904,363])))) (N [255,M,A,C,B,65450] [148764065110560900,260373397825101032,260266745199336709,254235462836455] (N [255,M,A,C,60652,B] [148764065110560900,260339349473959145,260337111793964263,8135534808636583] (N [255,M,A,I,C,B] [148764065110560900,334718046922059049,260399855959254313,260399855897449769,8011362866409] (N [255,M,G,A,C,B] [148764065110560900,189440602037982472,9297478017094919,297246654002896104,404491643953355784,7] (L [255,X,A,C,B,D] [297419136697503876,294147128741336325,297528027141908744,300905821351748872]) E) (L [255,M,A,52224,C,B] [148764065110560900,189441735943004424,297492670970863880,297422577071300904,311696648])) (N [255,M,A,C,B,64764] [148764065110560900,262588984624127209,260264546176050407,250355096807] (N [255,M,A,C,B,H] [148764065110560900,252493197988830444,258085306613596391,254237610311911] (L [255,M,A,C,U,B] [148764065110560900,189336151654569222,288486846069219559,186064005049352456,262626332586972391]) E) (L [255,M,A,C,B,65440] [148764065110560900,189440602037000357,188279519939138791,260338213455109351,236775]))) (N [255,41200,A,C,B,D] [331196133902782596,294182278753656997,264590025994442021,260438305546676523,336898346256080104,8136703884665127] (N [255,M,A,C,H,D] [186060599036350596,294147097502160104,261499057250473221,252455850055273735,248311447816] (N [255,M,A,C,B,Y] [148764065110560900,189475786409089189,260337118240480487,262589051196120293,231] (L [255,M,A,C,B,K] [148764065110560900,298548473785231525,10493748946674856,432525072631177472,13767304306629896]) E) (L [255,41130,A,C,B,D] [297419136697503876,294115139824885925,261466347783001349,260367935728755075,260373424671726824,254270922563819])) (N [255,G,A,52224,C,B] [148764065110560900,297524728506360069,288520922373300392,300905830003515656,297633683337380104,10854760] (N [255,G,A,I,C,B] [148764065110560900,294048282122235237,298375753931861355,337034513978076171,12397005694675979,12203445289315] (L [255,43176,A,C,B,D] [297419136697503876,294147094381568165,265967716245148933,260267844740325632,288520897645781221,236808]) E) (L [255,G,A,C,Z,B] [148764065110560900,297419347188850789,288239355057837376,363956293447294984,355532371492872])))))))
def b2_7_1_p2 : BH := (N [P,F,A,C,B,D] [371901153874677892,186066240683444489,324581610631763241,335835115064469768,344271112] (N [255,A,C,61600,B,D] [258118193074278532,223109813747586309,261464114400008357,332501394970123527,261323411073409287,7759569159] (N [255,A,I,C,B,65450] [148764065110560900,371912394011815237,260090827670295786,366164004446666979,7997958485289255] (N [255,43680,A,C,B,Y] [148764065110560900,368426732668295333,260341516217851048,260090823338859751,248281013607] (N [255,G,A,C,B,Y] [148764065110560900,191586783334669541,300979393064511656,296506649524579658,255943469907847175] (N [255,G,A,C,B,D] [297419136697503876,294147128741339301,297531428758102277,9300056171618664,8757512] (N [255,G,A,C,B,H] [148764065110560900,294290168234777829,8168456573949099,117101536269566056,255579531190217735] (L [255,G,A,C,B,64240] [148764065110560900,192816242254781669,117488595412294917,296506682845178891,255978654279937031]) E) (N [255,G,A,C,B,K] [148764065110560900,191587882846298213,288582400439656709,302172536161173834,355532371503208] (L [255,G,A,C,B,65450] [148764065110560900,188312437640043749,297528025967403176,261466347818721546,252456909846850796]) E)) (N [255,R,A,C,B,D] [297419136697503876,294147131861901477,297530329241228549,369585718890332428,360578516414378248,275154996488] (N [255,G,C,B,D,65450] [297419136697503876,297419275345597701,297530329313583368,8934140168] (L [255,G,C,B,H,D] [300796836418031748,186063933240776037,409097770994242922,405719802871918987,12224307563]) E) (L [255,43680,A,C,B,D] [295167336883818628,294111947489779877,261466347816621317,261463043949723883,296506649290743143,7759732840]))) (N [255,A,49152,C,B,D] [294146990093242500,186060740805009573,297528130221118728,117208224373154056,8967430408] (N [255,A,49152,52224,C,B] [148764065110560900,297528023920579848,297528130221121797,334682852916732168] (N [255,A,49152,I,C,B] [148764065110560900,334679426641270123,333583350987269289,326736425559328] (L [255,A,43770,C,B,D] [299670936511189124,261390552314129573,288448256828249413,363947523091705066,288490113470562535,117101665092701440,7759470602]) E) (L [255,A,49152,C,U,B] [148764065110560900,294147131965609224,297528130221023496,334683921289847048])) (N [255,A,I,C,U,B] [148764065110560900,330215545659234667,334508005772272997,334674056858051881,330215540428940576,9] (N [255,A,I,C,O,B] [148764065110560900,396935618895200,262661242919092459,332251767244033257,7438343] (L [255,A,I,52224,C,B] [148764065110560900,334785115984274794,334712548355253417,10458564276823328,334578408708416809]) E) (L [255,A,I,C,B,H] [148764065110560900,324656521106824556,262588974964801763,249908279024645])))) (N [255,A,52224,C,B,65450] [148764065110560900,297422577101709573,297528129147379880,297530329313582344,266] (N [255,A,Q,C,B,D] [114143742486777988,337951503313840293,118223106989134949,10565598073336099,334722447953732904,412628684163] (N [255,A,I,C,H,D] [186201336524705924,446038169248699755,3773907645666661,120480099122293763,396742694116141067,396611] (N [255,A,I,C,B,Y] [148764065110560900,186135614101593413,332397046656118058,366101199137643879,7622272295] (L [255,A,I,C,B,65472] [148764065110560900,402134671058709829,336970811021890889,191415468669871459,360614872334247210,331]) E) (N [255,A,49392,C,B,D] [294146990093242500,336825775205685413,297528023956231429,288524327211835747,373028296231004459,288585899864009003,347406601] (L [255,A,I,C,D,Y] [366274952875348100,366280486072522053,371911262322632869,119708583674784074,11078543690]) E)) (N [255,A,52224,C,B,64752] [148764065110560900,297563212621354248,333592110539481385,334719111055845640,9513] (N [255,A,52224,C,U,B] [148764065110560900,294147131965609224,297528130221023496,288520922376446216,291898630712074504,304393] (L [255,A,52224,C,61098,B] [148764065110560900,297524831686140168,297524831582429448,298689283219497224,8520]) E) (L [255,A,52224,C,B,D] [294146990093242500,294147131861901477,297528130221121797,299774467912245512,272648]))) (N [255,A,C,57568,B,D] [258188561818456196,261390513659516197,255834615973193893,332502597564210279,363992500080518378,248370210023] (N [255,A,52416,C,B,D] [366274952875348100,335699944018319525,370784226357056837,288558352011963753,118546226980654377,11082705226] (N [255,A,52360,C,B,D] [294146990093242500,297419278466162853,189441739161081093,9368122813587720,117385278997504264,8934138184] (L [255,A,52224,C,B,Y] [148764065110560900,330175965493895429,299779895776810248,370676442748756235,346334505]) E) (L [255,A,52416,C,B,Y] [148764065110560900,330250766710414661,260407484971521258,368425811163028839,7857151145])) (N [255,A,C,U,B,Y] [148764065110560900,187116268880631045,261426660137670853,265967718359080203,266039184537725195] (N [255,A,C,U,B,D] [294146990093242500,223109813747586309,297528130221121733,441644452235452680,8757256] (L [255,A,C,60928,B,D] [294146990093242500,294147131861898501,297528130221121800,297530329313585416,279191818]) E) (L [255,A,C,U,D,Y] [294146990093242500,223109813747586309,297528130221121800,354613993736]))))) (N [V,A,C,Z,B,D] [366274952875348100,366275160310098085,11610853872773440,371910162440857930,10570] (N [4369,A,C,57568,B,D] [148764065110560900,186027649224842469,260264544026465511,260126007710948583,260337106530049255,7] (N [4112,4369,A,C,B,D] [148764065110560900,360542205745798369,260264546108937447,260337113874273509,7761861866] (N [255,A,C,B,64512,D] [294146990093242500,223109812707398917,297528130221121800,297530329246474537,279191818] (N [255,A,C,B,64000,D] [294146990093242500,223109812707398917,297528130221121800,297532528269730155,280240395] (L [255,A,C,61632,B,D] [402303749894312068,223109813747651877,410153375000369317,334754400766897545,363992500089955626,355747538251]) E) (N [819,A,C,B,64716,D] [330210971484295300,330211144525718693,334755431456220457,334719146498761897,298] (L [819,A,C,U,B,D] [148764065110560900,190599421825946885,334683823609652393,298545178514563464,330074808175076649]) E)) (N [4369,G,A,C,B,D] [148764065110560900,258121529056821413,371829892954887397,188033230300224768,254272809959655] (N [4369,M,A,C,B,D] [148764065110560900,258085245408222373,252455807077291237,260337106427221223,242229479] (L [4369,J,A,C,B,D] [148764065110560900,258121529358811301,289610538463499493,189158922982167818,8173778206106663]) E) (L [4369,A,48059,C,B,D] [148764065110560900,258083112956959909,252455814595581221,254235460506855,254340689534183]))) (N [4369,A,C,B,64764,D] [148764065110560900,260264544028499173,258083115037334693,260337043076521125,260442670348178663,7] (N [4369,A,C,B,61937,D] [148764065110560900,258085243262770405,260337113943413989,371801198278450407,7758453991] (N [4369,A,C,U,B,D] [148764065110560900,186027649259445541,186131072035296256,44199310043381992,8063062639945032] (L [4369,A,C,61166,B,D] [260264439771697284,258083112956959909,263820366780275877,7944858311911]) E) (L [4369,A,C,B,H,D] [148764065110560900,260264544028499173,258083115037334693,44156635240963233,253328826821739751,7576615])) (N [4369,A,56797,61166,B,D] [260264439771697284,260264544026465509,297491914048937191,254235463884007] (N [4369,A,C,B,D,Y] [148764065110560900,260264544028499173,186027649224840421,260337113943413991,260340518778903783,7333] (L [4369,A,C,B,65278,D] [148764065110560900,260264544028499173,260264544026467493,368426906617617639,7399]) E) (L [V,G,A,C,B,D] [148764065110560900,189438162526797989,288241551695577258,9368125766117704,299498457309380768,320])))) (N [8704,F,A,C,B,D] [371901153874677892,366275091595528457,9370321900803397,369658292095757576] (N [8224,F,M,A,B,D] [148764065110560900,262590015347106056,296401127547871496,7] (N [8224,P,F,A,B,D] [148764065110560900,297528129944297736,297528130222203173,8] (N [4437,A,C,61098,B,D] [260264439771697284,258083112956957925,260338213388000485,260338213455143143,231] (L [4437,A,52224,C,B,D] [148764065110560900,189336082965504261,261495931487297704,261499329980932264,283746936104]) E) (L [8224,12336,F,A,B,D] [148764065110560900,335843942292826409,371873839129597225,297])) (N [8704,S,F,A,B,D] [148764065110560900,297528121631277320,297595271297376608,8867029256] (N [8704,P,F,A,B,D] [148764065110560900,297237859151118600,297530398027817216,8659208] (L [8224,F,A,C,B,D] [334711272576782468,330211144492132617,297563351100462341,325775694013737]) E) (L [8704,F,G,A,B,D] [148764065110560900,297519227827749128,300905933020864874,280240389]))) (N [P,F,M,A,B,D] [148764065110560900,252492099545735424,252383282296266984,8171854161550629,7792237824] (N [P,F,J,A,B,D] [148764065110560900,186064039443431688,297528165655549184,297519334128099584,270600] (N [P,S,F,A,B,D] [148764065110560900,290554806280448,288520930957992200,369652794191520008,297528130221123754] (L [P,12336,F,A,B,D] [148764065110560900,326909624099104,371547287432014154,191730820398262568,11050221865]) E) (L [P,F,J,C,B,D] [299806176441405572,330073675544176928,298655026460665001,10424822208439592])) (N [P,F,A,I,B,D] [148764065110560900,372672940343296066,330216636585121090,360288279436993706,11082737960] (N [P,F,A,48059,B,D] [148764065110560900,330172621819971849,288479116268934373,263742328292999402,232] (L [P,F,G,A,B,D] [148764065110560900,290554806280448,186064039435313416,297528121698030848,9016278991773952]) E) (L [P,F,A,52224,B,D] [148764065110560900,297527917620240642,297564416151688456,297528130221121797,270602])))))) (N [S,F,M,A,B,D] [148764065110560900,296402230272336128,297519334128058632,189441738895824169,283744936200] (N [12336,F,G,A,B,D] [148764065110560900,361029951628544,186136679244177771,335705478989425001,373070898123877739] (N [P,F,A,B,D,K] [148764065110560900,299843703926032650,191760680114987328,290551662646602,11540828657090824,10570] (N [P,F,A,B,H,D] [148764065110560900,77982037801404672,9038769389575,263751098655047912] (N [P,F,A,U,B,D] [148764065110560900,434887918849630464,9297785207922952,297528130221122856,273850632] (N [P,F,A,61166,B,D] [148764065110560900,186066240582945034,260440500246746346,261466347821826280] (L [P,F,A,C,62194,D] [371901153874677892,366275165510969610,9370321895625989,369658292095746312]) E) (N [P,F,A,B,62451,D] [148764065110560900,330254054397806889,80228072772905127,263460853324749831] (L [P,F,A,B,62194,D] [148764065110560900,368245423871369216,8174051845807114,296472597983403271,7496]) E)) (N [P,F,A,B,D,65331] [148764065110560900,330181428759628041,297519334192096425,10248876467528] (N [P,F,A,B,D,65314] [148764065110560900,366208015948712200,297530329244379464,369585724259049736,8] (L [P,F,A,B,64764,D] [148764065110560900,254779143871498537,370605002745784554,261525686083430567,257603793037546]) E) (L [P,F,A,B,D,65450] [148764065110560900,366208024504928520,188279624093146439,251499094280]))) (N [12288,F,A,C,B,D] [290773688419225732,330211144492164386,297563351100462341,325775694013737] (N [12288,12336,F,A,B,D] [148764065110560900,330246323532235049,371873839129597225,297] (N [P,F,48059,C,B,D] [335837172483625092,190463083362461001,334719146498761737,319214101801] (L [P,F,A,B,D,Y] [148764065110560900,360580726143551754,263820467715148040,296393398756387144,273849671]) E) (L [12288,S,F,A,B,D] [148764065110560900,297624887244366088,297528130251564296,8456])) (N [12336,F,J,A,B,D] [148764065110560900,324584938160825632,190603820849734949,10460007687824681,9514] (N [12336,S,F,A,B,D] [148764065110560900,360613780302112000,334744470734307624,334578439076260192,353573875049] (L [12288,F,A,U,B,D] [148764065110560900,334683820358115592,297528130221118728,267432]) E) (L [12336,F,M,A,B,D] [148764065110560900,258156784525812992,262516416928063717,263787448070608105,250428489893])))) (N [12336,F,A,B,H,D] [148764065110560900,546308136567545120,252383313534419271,257675733507435] (N [12336,F,A,C,B,D] [326837669810278532,330211149898622242,335845042106442917,334719146489358633,304426] (N [12336,F,A,I,B,D] [148764065110560900,186100360943012137,10459835888997673,334754332011406633,9545] (N [12336,F,A,I,C,D] [10213505382879364,330216646382724393,334714744157148453,335845046440208681] (L [12336,F,A,47802,B,D] [148764065110560900,368532454421861381,260268878732631338,332504796348325227,7]) E) (L [12336,F,A,52224,B,D] [148764065110560900,335843946884532520,190603954127803689,334720280370160937,9513])) (N [12336,F,A,U,B,D] [148764065110560900,334709250851113256,186100358791402792,10459835889128745,10073119424809] (N [12336,F,A,61166,B,D] [148764065110560900,254780277742864682,366174005245552874,8241090010523818,8206009956113737] (L [12336,F,A,C,62451,D] [82271099420807300,330211144530961705,324622331221943589,10214818751785]) E) (L [12336,F,A,B,62451,D] [148764065110560900,258153558008110377,262581225767867685,262661611450574059]))) (N [12336,F,A,B,D,K] [148764065110560900,360651155084478762,366239975943244073,442841683996092585,360650029836282176,338217] (N [12336,F,A,B,D,65331] [148764065110560900,330211149898615081,324622331220763941,319213053225] (N [12336,F,A,B,D,65328] [148764065110560900,366245439136401706,334714612120463689,335840683828259179,10569] (L [12336,F,A,B,64764,D] [148764065110560900,258153555860626729,262588980394173605,257604866779370]) E) (L [12336,F,A,B,D,65450] [148764065110560900,370702899006905672,366277359237834978,332503316966909258,7495])) (N [12850,F,A,B,H,D] [148764065110560900,246533270510592,186019952408560012,7881540046586082,245760236] (N [12850,F,A,C,B,D] [362902750712959108,371909879273957698,335699906571605322,371557219499808069,370784228476233728] (L [12336,F,A,B,D,Y] [148764065110560900,366175110092266794,260339242203649351,322336565075275]) E) (L [S,F,J,A,B,D] [148764065110560900,290554814669056,190602720363746568,297528121622798601,283744936200]))))) (N [13104,F,A,C,B,D] [362902750712959108,371909879273957698,335699906571605322,360298220431381829,191765077095164938,329] (N [S,F,A,U,B,D] [148764065110560900,297519334119710984,186064039443792136,297528130251564288,9179695948040] (N [S,F,A,52224,B,D] [148764065110560900,297528224710402312,297529123466913957,299779930034807048,272648] (N [S,F,A,48042,B,D] [148764065110560900,297528089418932480,297533518324506888,297246380366504192,277094664] (N [S,F,G,A,B,D] [148764065110560900,290772730771677440,186064039535976712,405614689958240514,9403307182533896] (L [S,F,G,A,C,B] [8937965490308,9359043244132616,189329620015950848,335527252873881762,12771935993995624,10]) E) (N [S,F,A,52224,C,B] [324549586112876676,189337354314746122,297564311999780009,334719112137976072,9] (L [S,F,A,I,B,D] [148764065110560900,396643712299796811,190463254988106091,373072001918869801,363158084822272]) E)) (N [S,F,A,C,62448,D] [290774787930853508,366275160242989378,288239526856698021,11619991080479080,328] (N [S,F,A,C,B,D] [290774787930853508,294222785668262210,297564307834836261,10495225302622538,352500130088] (L [S,F,A,C,U,B] [326801385926561924,190282865291829536,190463216504186024,10142179033882889,10214817702184]) E) (L [S,F,A,61166,B,D] [148764065110560900,254743993892702474,371834296364968266,288239526758129925,11619991080479080,328]))) (N [S,F,A,B,D,65450] [148764065110560900,297528089418931464,189441807883769162,9148557435144] (N [S,F,A,B,H,D] [148764065110560900,387271027334400,373881310156130568,12393975719833664,369303977617260808,12] (N [S,F,A,B,62451,D] [148764065110560900,335907642332486976,72352341848925509,396598596831882249,298] (L [S,F,A,B,62448,D] [148764065110560900,371626417932475659,9300327920904546,300897033952174347,354615034186]) E) (L [S,F,A,B,64764,D] [148764065110560900,324622254985256266,335840649467365672,371872846992024901,371873799434709312])) (N [13090,F,A,C,B,D] [290774787930853508,299852285202475330,294217566272099594,9288683167686981,11281075808586] (N [S,F,A,B,D,Y] [148764065110560900,369658251226389770,405687159981517130,293752484929803] (L [S,F,A,B,D,K] [148764065110560900,294223129266620682,441715779827995973,373033520060440832,330]) E) (L [13090,F,A,B,D,65450] [148764065110560900,297492905046809864,186060739901038856,368458724837399786,7])))) (N [F,J,M,A,B,D] [148764065110560900,189440670690450661,296120755069132071,297528129146069255,255336049188104] (N [F,32896,A,C,B,D] [334573833623310468,330175960153625861,298372580921059593,10424478611055912] (N [F,32896,M,A,B,D] [148764065110560900,332429958859463909,188315839257387271,243507432] (N [F,32896,J,A,B,D] [148764065110560900,333451374154228901,297528954854842633,290554814669064] (L [13104,F,A,B,D,Y] [148764065110560900,371804497990884682,366277359170726218,368564349862914213,332967]) E) (L [F,32896,A,I,B,D] [148764065110560900,190603954127938725,324576153880007977,336971015000531977])) (N [F,34816,A,52224,B,D] [148764065110560900,298689245638567077,297524728640577704,9079871512840] (N [F,34816,G,A,B,D] [148764065110560900,405614552315863109,300905833162875147,9182917075304] (L [F,34816,J,A,B,D] [148764065110560900,333451374154228901,298654031201706249,290554814669056]) E) (L [F,34816,A,C,B,D] [334573833623310468,298545209645765893,333583315553756453,334392556111832328,296]))) (N [F,J,A,61166,B,D] [148764065110560900,188347622079241445,288552813545690376,288479116240617703,261457551720424682] (N [F,J,A,52224,B,D] [148764065110560900,334683823478677797,297519334119707912,297528121631188232,298654030127964416,264] (N [F,J,A,I,B,D] [148764065110560900,334719008925590821,334402452488103205,298373690130703657,333266681974498313,9446688] (L [F,J,G,A,B,D] [148764065110560900,189441770202079301,288520922376439816,297519334119710984,297527855074771208,256]) E) (L [F,J,A,C,B,D] [334573833623310468,294182347506721957,324551928116946213,297564449538351392,303392])) (N [F,J,A,B,H,D] [148764065110560900,248806557883621,288484646805872873,296402195685053708,7176] (N [F,J,A,B,63736,D] [148764065110560900,334648775471832293,302032829385318633,261498232347303144,229640] (L [F,J,A,U,B,D] [148764065110560900,333592111511511333,297521533142966537,297521533151381768,294044877384327432]) E) (L [F,J,A,B,64764,D] [148764065110560900,188352018888563941,335844975538644265,333522799390073063,224])))))))
def b2_7_1_p3 : BH := (N [204,255,J,A,C,B,D] [297382852813787268,288557248941432840,294041475666416809,294150499221151909,10180423329032] (N [F,A,47872,C,B,D] [330175787112206468,330211148686436517,290763970016706725,324543122124376328,337033584139634952,298715319312318752,320] (N [F,41634,A,C,B,D] [299670936511189124,330145036355478693,362830350618203365,263742293765498087,296111683258294560,8162783190557703] (N [F,M,A,52224,B,D] [148764065110560900,298689245638567176,297492670970863784,297528027108352264,277093640] (N [F,X,G,A,B,D] [148764065110560900,408992222072277256,297624887247249672,280240389] (N [F,J,A,B,D,Y] [148764065110560900,333515178983628005,299783193139324224,288484604093145440,280421735687] (N [F,J,A,B,D,K] [148764065110560900,294186612278240325,324269489690776873,362830324541169992,10747160841] (L [F,J,A,B,D,65450] [148764065110560900,297527098254564581,261499332094860584,7889278600486919]) E) (N [F,X,M,A,B,D] [148764065110560900,262590015450916104,261464044576350472,7336] (L [F,J,C,61166,B,D] [334573833623310468,330211144525718693,335845046405604649,311765289]) E)) (N [F,M,G,A,B,D] [148764065110560900,264841849624299784,296366771064021256,8170479771951112,7945931889931] (N [F,X,A,U,B,D] [148764065110560900,334683926658557192,297419278566727944,8557832] (L [F,X,A,C,B,D] [298545036604346500,330211144492164261,326801553599243429,297554415448236329,189477739580138793,9]) E) (L [F,M,A,I,B,D] [148764065110560900,332392511107667241,324584938157677737,260399855903745255,264913420958407685]))) (N [F,M,A,B,64764,D] [148764065110560900,330142906020240617,260334846200816935,8135569170472167] (N [F,M,A,U,B,D] [148764065110560900,262626332587042056,296366771064021256,188277253270053032,246062259461] (N [F,M,A,60652,B,D] [148764065110560900,261392642958664869,260337114012720357,261463013850324135,236775] (L [F,M,A,C,H,D] [186060599036350596,257836822380582114,288484646805869829,324514267621564679,249108373735]) E) (L [F,M,A,B,H,D] [148764065110560900,260329415207263456,264840706122816736,254236536578277])) (N [F,M,A,B,D,K] [148764065110560900,333452504807541002,292754634842281,297250775325018376,13767306418461960] (N [F,M,A,B,D,65450] [148764065110560900,261499297734040808,260266743051821287,242457831] (L [F,M,A,B,D,65440] [148764065110560900,261499297734040808,260337111793931495,8135534808636647]) E) (L [F,M,A,B,D,Y] [148764065110560900,406739286205111530,260266745136323815,251967720103143])))) (N [F,G,A,B,64764,D] [148764065110560900,402195105582228810,405640874225379338,188103632572612834,8127600965954791] (N [F,G,A,C,B,Y] [78044576723636356,186022151765333317,8274168977265984,396565436388580576,246531470105952] (N [F,G,A,I,B,D] [148764065110560900,408777601584371051,12676281547467947,12678858360008043,300691519755889675,399501059009547] (N [F,43176,A,B,64764,D] [148764065110560900,188279451188174057,260339312966804713,296365910960282791,7399] (L [F,43176,A,C,B,D] [298545036604346500,330140745582486693,326801553599239397,297495145913492711,262659316793974050,7794073863]) E) (N [F,G,A,C,B,K] [186130967780528260,185849699970126921,10239202328896,11063904970816,327690] (L [F,G,A,52224,B,D] [148764065110560900,369371319492580616,297246654975877387,297524728607121672,405617819812795659,8]) E)) (N [F,G,A,B,64240,D] [148764065110560900,84837298461837579,264841848642969959,261498196067713256,7762616583] (N [F,G,A,U,B,D] [148764065110560900,408985623928775944,297527855342952712,297527855343217672,293750267191648] (L [F,G,A,Z,B,D] [148764065110560900,297415976606247077,398850394191726917,408985514205841672,11268138759102784]) E) (L [F,G,A,B,H,D] [148764065110560900,7964005654137088,260373149961428032,260373397989728608,242288904]))) (N [F,R,A,C,B,D] [299670936511189124,365993621814584485,362830350651757637,297530320379716928,292747194206530,352523133248] (N [F,G,C,B,H,D] [78079761095725188,186201200425866597,408707234990003552,409137073204068704,434785761003702658] (N [F,G,A,B,D,Y] [148764065110560900,81459597667567882,264840714778650986,402194933781601445,8] (L [F,G,A,B,D,K] [148764065110560900,5818964575848714,441753260869724232,360569791188306092,328043]) E) (L [F,43554,A,C,B,D] [299670936511189124,330215405099721893,297554549630211365,299770852622534978,294143627333214496,369647013442388256])) (N [F,43680,A,B,D,Y] [148764065110560900,407865186111954154,260341271471824103,260264544028564711,7333] (N [F,43680,A,C,B,D] [299670936511189124,258188666106782885,260437204994954501,260373401074632937,297491952601144391,237888] (L [F,R,A,B,D,K] [148764065110560900,294293257492433162,13615054984514,362832515389727048,11008011927874]) E) (L [F,A,45232,C,B,D] [258153377446367364,186095891891135653,334641012449514729,82517256045665511,262661241109257449,7827629351]))))) (N [F,A,52416,C,B,D] [330210971484295300,330211144525718693,371873844498311465,334719147572503849,311732521] (N [F,A,I,B,D,65472] [148764065110560900,186135405762319658,398897640073669929,396671200068480073,373025032133453097] (N [F,A,I,C,B,D] [330210971484295300,330211148686468261,82509870777279781,334718837294672233,312779785] (N [F,A,49152,C,B,D] [330175787112206468,298545209645769893,81383935403369765,324268254117011721,300297] (N [F,A,49152,52224,B,D] [148764065110560900,334683820359062792,297528130221118728,294150328394457352] (L [F,A,49152,I,B,D] [148764065110560900,190603954127803689,82482142475625769,406776799661689129,9]) E) (N [F,A,I,52224,B,D] [148764065110560900,190603953993717033,82517326814160169,324586003349408041,324586047361294633,9774377] (L [F,A,49152,U,B,D] [148764065110560900,333588709998105864,297528130221023497,8973537517832]) E)) (N [F,A,I,U,B,D] [148764065110560900,334714611013293353,334472821400183977,334674137381643337,192855817291343136,9] (N [F,A,I,C,D,Y] [330246155856384132,371728703624095909,371899167615821093,82553885644068170,10570] (L [F,A,I,C,64764,D] [330210971484295300,330211148686468261,335880265138480425,320286827817]) E) (L [F,A,I,B,64764,D] [148764065110560900,190599420718585125,334714744157150501,264835218154956007,254780185467201833]))) (N [F,A,52224,U,B,D] [148764065110560900,333588709998105864,297528130221023497,288520922376446216,9188899227443464] (N [F,A,Q,C,B,D] [330210971484295300,330211144525718693,72384460688230697,334719147572503849,311724329] (N [F,A,I,B,D,Y] [148764065110560900,368245317645341930,260411882812550437,404276517736253675,307603785] (L [F,A,I,B,D,K] [148764065110560900,190634607405995333,324623293289244841,362540125424526402,334755430417081344,330050]) E) (L [F,A,52224,C,B,D] [330175787112206468,298545209645769893,333594310637528357,362866644169794824,303401])) (N [F,A,52224,B,D,Y] [148764065110560900,330181463084700968,301011381987353930,190532354742493448,261] (N [F,A,52224,B,64764,D] [148764065110560900,334578408876184873,333593244444431657,333593244444469546,298] (L [F,A,52224,B,64752,D] [148764065110560900,334719146498757928,297563313520547081,298650728402264362,9544]) E) (L [F,A,52360,C,B,D] [330175787112206468,330175960153629861,297563351100434697,334719113179211017,310683912])))) (N [F,A,U,B,D,Y] [148764065110560900,300875074792335592,258085352786701605,259734092655852] (N [F,A,C,61600,B,D] [258118193074278532,258153485929030821,254709813467190533,332219955190963271,369622145580639527,234759] (N [F,A,C,60928,B,D] [366204584131170436,366275164437227685,288593498797779109,81390257668432138,371626420056992074,354614059306] (N [F,A,C,57568,B,D] [258153377446367364,334573942106006693,262588984689202405,82517256045665506,82515365960391975,251565253929] (L [F,A,52416,B,D,Y] [148764065110560900,191660447361111274,260339450470639945,335905451834321255,10073118386407]) E) (L [F,A,C,61488,B,D] [330210971484295300,186095960610612389,326837842855761193,334403655146178857,334719146196771913,330215581231132745])) (N [F,A,C,B,64000,D] [77974207979458692,442660368596473189,441425615125741733,13945492597901568,85647845868249384,380384649516] (N [F,A,C,B,62208,D] [330175787112206468,334573977539482917,362830360147656869,405403139965988936,11624114548647305,74388878743642408,337813803] (L [F,A,C,61632,B,D] [330210971484295300,334574010825483429,334711449913169189,82517259268990242,442805537320772905,320286827817]) E) (L [F,A,C,B,64512,D] [330175787112206468,334573976465741093,333594310665839781,288557250283579657,334746598855969033,9840141577]))) (N [51,R,A,C,B,D,K] [185918762036367492,185955184467580074,13873648469682506,365461095393610] (N [51,M,A,C,B,D,K] [185918762036367492,185958379923313834,369717735573487909,334714820350055818,12] (N [51,J,A,C,B,D,K] [185918762036367492,10314696021415082,180504635824711692,337193] (L [15,J,A,C,B,D,Y] [185918762036367492,188206881201951911,260338217853885669,181669943549093]) E) (L [51,G,A,C,B,D,K] [185918762036367492,371728566117897386,443792932312854922,10602])) (N [85,A,I,C,B,D,65450] [185918762036367492,258012677573678247,299778726335583397,260340515490471271,7402] (N [51,A,I,C,B,D,K] [185918762036367492,185960579114117285,335529167768518665,371874942960347466,10] (L [51,A,43707,C,B,D,K] [185918762036367492,13873815060026538,11272616608606218,365461095065610]) E) (L [170,255,A,I,C,B,D] [331159850019065988,360651918547430408,186060639873340586,407975997277901994,374161790791426314,10824042])))))) (N [12336,F,A,C,B,H,D] [262479955701665924,186095818884029671,406631536143930537,442803372892071200,10601] (N [255,G,A,C,B,D,K] [185918762036367492,185958379923182760,297528202262552837,355752747275] (N [255,J,A,C,B,H,D] [185918762036367492,185955184467514536,261499329880167685,288517523983704320,296402221726466280,7602440] (N [240,255,J,A,C,B,D] [295131053000102020,288557248941432838,185955084609524905,186064108164260101,10179350635784] (N [204,255,A,43758,C,B,D] [299634652627472516,185960579119291721,482207497597490346,372013175385925962,353606304138] (N [204,255,G,A,C,B,D] [288375653559046276,189332955967332618,405684783718503685,11551752909496651] (L [204,255,M,A,C,B,D] [295131053000102020,190558809658530824,186060634507613445,297524831753348392,9941819657]) E) (N [204,255,A,I,C,B,D] [118364767625810052,363992337918043430,366102365152122025,335918747741234341,442805537589242152,312812842] (L [204,255,A,43775,C,B,D] [261354055794823300,189332884193283306,288522031551816037,352531521896]) E)) (N [255,J,A,C,61166,B,D] [185918762036367492,186060634504565928,186060637725693096,288341710638153960,369409695989077160,255335915069769] (N [255,J,A,I,C,B,D] [185918762036367492,294045870491800745,9332836332119205,335528387056510249,333547847407379464,10449768485496128,298] (L [240,255,A,43770,C,B,D] [223073458962174084,366104564076882118,331196169471568037,335842882884054314,223290272340353387,198]) E) (L [255,J,A,C,B,63736,D] [185918762036367492,294041472445191336,297563314589966501,334647642771595532,288520929892640009,7]))) (N [255,M,A,C,B,H,D] [185918762036367492,186025450132444328,258015974028124325,300867311566586088,297668834393035943,254235497438439] (N [255,J,A,C,B,D,Y] [185918762036367492,294041472445191336,297530329343991973,369584621425502472,8867095880] (N [255,J,A,C,B,D,K] [185918762036367492,186060634504565928,189443937923244197,335808726785335560,10] (L [255,J,A,C,B,64764,D] [185918762036367492,185955081388364969,335880230710547625,334719136758571173,7852040455]) E) (L [255,M,A,C,60652,B,D] [185918762036367492,189332781108794536,260338280058492133,262621899103902887,7944858214663])) (N [255,G,A,C,Z,B,D] [185918762036367492,294044770980074664,297633683334144165,373033792824420712,352531259656] (N [255,M,A,C,B,D,K] [185918762036367492,186060634504565928,297530328978038949,404488621269526792,7829987592] (L [255,M,A,C,B,64764,D] [185918762036367492,185955081388266665,260337184812537001,334714608796540069,248276852967]) E) (L [255,G,A,C,B,H,D] [185918762036367492,185955084609524903,297522632559170728,360682982903909639,261217858191892872])))) (N [P,F,M,A,C,B,D] [298508752720629892,297484148647664648,186095823171622056,297528097002234021,9078797795560] (N [4369,G,A,C,61166,B,D] [185918762036367492,258012677573678247,263712612593936709,242457863] (N [255,A,I,C,B,D,65450] [185918762036367492,191584684006872389,373103063999883429,263786319604719883,371945312790849706,10823975] (N [255,A,I,C,B,H,D] [185918762036367492,192710583914763621,402133361261456549,442760391076189416,396751496627492203,257400992148585] (L [255,A,I,C,O,B,D] [185918762036367492,192710686993978725,336832266176211109,118606771021522219,10250859754890603,264596624980159595]) E) (L [4369,J,A,C,61166,B,D] [185918762036367492,258012677573678247,263642243849693511,7431])) (N [8704,F,G,A,C,B,D] [360433247596974212,185955253190230280,405616789020647589,371828730227764488] (N [V,G,A,C,Z,B,D] [185918762036367492,191584581023077546,407752040593236288,11349459807560] (L [4369,A,C,61166,U,B,D] [185918762036367492,186025452279927975,288593566344844453,181668769144039]) E) (L [P,F,J,A,C,B,D] [324404450578010244,186095822201717000,298724399942636713,283779539240]))) (N [P,F,A,C,B,62194,D] [260228155887980676,366103464702649671,5815494507669669,263812422190767369,299782131174113290,10] (N [P,F,A,I,C,B,D] [326656250391695492,186136676804142154,9188800309007529,370747978908247337,10] (N [P,F,A,48059,C,B,D] [260228155887980676,330070275005843751,297530399070136585,360890307445033] (L [P,F,G,A,C,B,D] [299634652627472516,297237859212206088,366103464630198528,299850298678219941,299498343388946440,338176]) E) (L [P,F,A,C,U,B,D] [326656250391695492,297556717517152552,186095822097913000,297528130221023397,190558844086397192,5])) (N [12336,F,G,A,C,B,D] [298508752720629892,299841562547137545,185959479602489664,371911226686608709,371911296481034601,338240] (N [P,F,A,C,B,H,D] [260228155887980676,186095826219796775,324440907374040069,246290613305576,11278592843081] (L [P,F,A,C,B,62451,D] [260228155887980676,186095824418343207,370746532620965033,334674101955494183]) E) (L [12336,F,A,47802,C,B,D] [330033950112223364,185959479606746341,335840510781723817,370745745568213159,11047052298]))))) (N [F,M,A,C,B,H,D] [185918762036367492,185955085683233961,186025454427411625,260264548323532064,262588915897248999,255336217025769] (N [F,34816,G,A,C,B,D] [185918762036367492,185955085683266722,297633685219579141,387303251222699] (N [S,F,A,I,C,B,D] [83461870513688708,186135233963239712,9329533636486309,334720280336630089,10791209] (N [S,F,M,A,C,B,D] [298508752720629892,252492159683664904,185955085683266728,297529230873600293,297528131328414984] (N [S,F,J,A,C,B,D] [288375653559046276,186064864078209288,333588706673038505,297564414140489993,8456] (L [12850,F,A,C,B,H,D] [252346856540082308,185962600866290919,5875967613632677,11516594034311168,327692]) E) (N [S,F,A,48042,C,B,D] [299634652627472516,189332886238013512,299670972113526949,299850298778722634,297528202161815560,8] (L [S,F,G,A,C,B,D] [299634652627472516,297589702670950408,185959479535378784,405616789020808357,288520933214432520,10506]) E)) (N [S,F,A,C,B,62451,D] [263605855608508548,330070274896865580,335835149493380261,288592469050041705,297] (N [S,F,A,C,B,62448,D] [263605855608508548,191584581027440972,298545209516660037,371910198232875274,288592402512684395,347341129] (L [S,F,A,C,U,B,D] [297382852813787268,324549719395442988,185959479535375528,297528130221121829,190558842979132682,9]) E) (L [S,F,A,C,B,H,D] [252346856540082308,254735197757813132,186131000027419808,387308348282025,333277790897975307,343866122252]))) (N [F,J,A,C,B,D,65450] [185918762036367492,294041472445191335,288488014335976613,299738148592950280,10] (N [F,J,A,C,B,H,D] [185918762036367492,330074667510699175,85893033397232805,334716947164042473,352456025314] (N [F,J,A,C,61166,B,D] [185918762036367492,186060638799565991,262697836378039461,344237384] (L [F,J,G,A,C,B,D] [185918762036367492,186060638799533218,297519334158505125,297589702872269056,9007482722854912,8]) E) (L [F,J,A,C,B,D,65416] [185918762036367492,190458681015669929,335808762488198405,297528130255724808,9940803592])) (N [F,X,G,A,C,B,D] [185918762036367492,186095822097683624,299498454957331621,9297848550039816,12393704039126283] (N [F,J,A,C,B,D,Y] [185918762036367492,185959479434843303,298691446843807013,334403542571099370,5815557829208327] (L [F,J,A,C,B,D,K] [185918762036367492,190458681015702697,11587007106295045,326874132948296]) E) (L [F,M,G,A,C,B,D] [185918762036367492,186095822097683624,261217859198424229,297492670939406600,396572136308998152,246565758672040])))) (N [F,G,A,C,B,H,D] [185918762036367492,185849522903356576,180325478780015685,255396004569376,396576329631500360,85647908937924832,245440744] (N [F,G,A,I,C,B,D] [185918762036367492,366095767948268714,337031385088103589,396610715084194153,407584636469774336,398023578724704] (N [F,M,A,C,B,D,K] [185918762036367492,330070269464188073,334719147538653349,178403624101162,256505388770536] (N [F,M,A,C,B,D,65450] [185918762036367492,185955081388266664,261463013884925096,261499297731941607,242457832] (L [F,M,A,C,B,D,65440] [185918762036367492,185955081388266664,294114111183361192,297491810869222629,7942710730984]) E) (L [F,M,A,C,B,D,Y] [185918762036367492,186025450132444329,260337186955764901,404452299871851813,188279588696366375,5])) (N [F,G,A,C,U,B,D] [185918762036367492,77871988866323624,299568823701509285,297531153877836041,297528027234181128,12561095993960704] (N [F,G,A,C,Z,B,D] [185918762036367492,185958379923248298,369655878256694597,299887742306068642,338240] (L [F,G,A,52224,C,B,D] [185918762036367492,185960578946471080,297528132368635141,405614414980718922,11619649999610021]) E) (L [F,G,A,C,B,64240,D] [185918762036367492,185849528271836331,81464099796489386,396610619484504418,252601087707946144,8233425731682570]))) (N [F,43680,A,C,B,D,Y] [185918762036367492,186025450132444330,260337186955765925,186027720091959527,263719315866627301,169191] (N [F,G,A,C,B,D,Y] [185918762036367492,186131003248776362,337001596134429866,258019344508070216,11552820309595304,392876775517514] (N [F,G,A,C,B,D,K] [185918762036367492,191584580922545322,335881295626409285,288594667029014796,10856458] (L [F,G,A,C,B,64764,D] [185918762036367492,186131003248776362,335881399004632234,369725089473897767,9264828919415013,234]) E) (L [F,R,A,C,B,D,K] [185918762036367492,185955086757041322,335881295626409285,360721532384716812,11259351266240842])) (N [F,A,I,C,B,D,Y] [185918762036367492,185959479568932005,398893240017917221,334720245944362315,5547234] (N [F,A,I,C,B,D,K] [185918762036367492,190458681149793445,334744118545687845,370783127889815881,298] (L [F,A,I,C,B,D,65472] [185918762036367492,190458681149793445,408783341741053221,335845046406653226,10496258285568297]) E) (L [F,A,C,U,B,D,Y] [185918762036367492,330070269598278821,330074667510572197,300976098958877928,294043675903960393,324778222463365])))))))
def b2_7_1 : BH := (N [255,G,A,C,U,B] [148764065110560900,186060740808155397,288515433405096200,297624887244357896,300624354956550408,12188655880] (N [51,A,C,61632,B,D] [148764065110560900,194082676910986565,324621231578064197,324646556685182348,432707618472242474,354646567209] b2_7_1_p0 b2_7_1_p1) (N [F,J,A,B,D,65416] [148764065110560900,298655163898667077,297519338423067912,297528130221121800,262408] b2_7_1_p2 b2_7_1_p3))
theorem b2_7_1_p0_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1_p0 = true := by decide +kernel
theorem b2_7_1_p1_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1_p1 = true := by decide +kernel
theorem b2_7_1_p2_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1_p2 = true := by decide +kernel
theorem b2_7_1_p3_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1_p3 = true := by decide +kernel
theorem b2_7_1_ok : bAllH (chkStateB2H E b2_6_1 7 1) b2_7_1 = true := (bAllH_n_split (by decide +kernel) (bAllH_n_split (by decide +kernel) b2_7_1_p0_ok b2_7_1_p1_ok) (bAllH_n_split (by decide +kernel) b2_7_1_p2_ok b2_7_1_p3_ok))
def b2_8_1 : BH := (N [15,A,C,B,D,Y] [258083008702189700,360469631373481189,43917800833785056,12566560322693355] (N [255,A,C,U,B] [108231668464226436,108197441835273376,3483256158784512,3] (N [240,255,A,C,B] [216318059521118340,180249541633638403,202915] (N [85,A,C,B,D] [5774776941547652,176093827072160,5242880,0] (N [51,A,C,B,D] [5774776941547652,176093826913285,5629499534213120,0] (L [15,A,C,B,D] [5774776941547652,36204758646690821,37155831870914560,165]) E) (N [204,255,A,C,B] [145277407334532,3488750398078979,0] (L [170,255,A,C,B] [145277407334532,5497661947907,163845]) E)) (N [255,G,A,C,B] [113861167998439556,3553730032205827,3298635546720,96] (N [255,M,A,C,B] [145277407334532,3377802900504675,5216] (L [255,J,A,C,B] [145277407334532,3377802900504675,165]) E) (N [255,A,52224,C,B] [108231668464226436,108089692980776037,3377802802891776] (L [255,A,I,C,B] [108231668464226436,105556337593344,109023449939971]) E))) (N [F,M,A,B,D] [145277407334532,2251868600336450,5] (N [12336,F,A,B,D] [145277407334532,5566279712770,5] (N [P,F,A,B,D] [145277407334532,5499705622594,0] (L [4369,A,C,B,D] [41803573960511620,41698983857389728,37155830797172901,0]) E) (N [F,J,A,B,D] [77832370979475588,72059795210928130,65536] (L [S,F,A,B,D] [145277407334532,70368813383682,2117]) E)) (N [F,A,52224,B,D] [72202871445262468,72059964861974597,68721575938] (N [F,A,I,B,D] [72202871445262468,75868617574469,70370893824066,0] (L [F,G,A,B,D] [145277407334532,72059793128357954,2219835392]) E) (L [F,A,U,B,D] [72202871445262468,72059793128359936,177234577410])))) (N [255,A,C,U,B,D] [294146990093242500,396498464899601797,13625426459074821,117107175402250344,11534348] (N [255,J,A,C,B,D] [288411937442762884,293865653764623525,288230379641639941,9007474305925219,8796101410824] (N [170,255,A,C,B,D] [363947286759346308,186055066308939008,369582491219334400,288582495018942856,335806784] (N [85,A,C,B,D,65450] [252383140423798916,288412041697563877,11548179221945576,7704105196552] (L [51,A,C,B,D,K] [5986982685708420,360469807634907301,11259009806238016,360710539147482432]) E) (N [240,255,A,C,B,D] [3588947825528964,366269420084068352,360505851000460645,11270372477731211,10748952586] (L [204,255,A,C,B,D] [3729685313884292,5987184514829632,432697825975143589,11259009806172160,10498058]) E)) (N [255,A,I,C,B,D] [401951906173423748,181800770306213,3765111508604261,11811171424,111851225350147179,377957482595] (N [255,G,A,C,B,D] [291789637163290756,402233244920316069,117484191820808453,9010884336680968,11542528] (L [255,M,A,C,B,D] [288411937442762884,293865653764623525,288230379641640293,9007204732764259,12393695076680040]) E) (L [255,A,52224,C,B,D] [294146990093242500,366204786029366437,288345077820162309,363774877308813568,327936]))) (N [F,M,A,C,B,D] [324440734461726852,330211144223721637,324332050176054277,5568727091488,316669021922304] (N [12336,F,A,C,B,D] [2568601034952836,330246360031068226,360604944485875877,324576141757448201,337216] (N [P,F,A,C,B,D] [360360679829540996,186127870970628416,357690250695680,360288313787351040,335872320] (L [4369,A,C,61166,B,D] [253509040330641540,366169504013942949,11618581254209701,7704141667335]) E) (N [F,J,A,C,B,D] [326692534275412100,5951971354738853,2508565283109,324576141757129728,9216] (L [S,F,A,C,B,D] [2603785407041668,365917540926685250,354219917120581,11259009805844800,343607879680]) E)) (N [F,A,52224,C,B,D] [330246155856384132,360469704522107045,82545045519237413,74626362742440256,337218] (N [F,A,I,C,B,D] [329894312135495812,5951965852108965,82263570274091301,10133099238131714,294921] (L [F,G,A,C,B,D] [181561291051140,77692665223776421,74309393923965093,72567769530368,67744,0]) E) (L [F,A,C,U,B,D] [329894312135495812,330211141170266277,324332050482987173,82190695349167170,74389667940672578,5282])))))
theorem b2_8_1_ok : bAllH (chkStateB2H E b2_7_1 8 1) b2_8_1 = true := by decide +kernel
def b2_9_1 : BH := (N [255,A,C,B,D] [5740555715874948,105656301392997,111464197077958755] (N [F,A,B,D] [72128104654573700,68786651200] (L [255,A,C,B] [108192086045626500,103179976800]) E) (L [F,A,C,B,D] [5705371343786116,72130161877718085,72130161874567232]))
theorem b2_9_1_ok : bAllH (chkStateB2H E b2_8_1 9 1) b2_9_1 = true := by decide +kernel

theorem b2_2_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_2_1 = true → ¬ ReachB2 T0 2 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 2 0) (empty_sound_B2 1 1) b2_2_1_ok
theorem b2_3_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_3_1 = true → ¬ ReachB2 T0 3 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_3_0_s) b2_2_1_s b2_3_1_ok
theorem b2_4_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_4_1 = true → ¬ ReachB2 T0 4 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 4 0) b2_3_1_s b2_4_1_ok
theorem b2_5_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_5_1 = true → ¬ ReachB2 T0 5 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 5 0) b2_4_1_s b2_5_1_ok
theorem b2_6_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_6_1 = true → ¬ ReachB2 T0 6 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 6 0) b2_5_1_s b2_6_1_ok
theorem b2_7_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_7_1 = true → ¬ ReachB2 T0 7 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 7 0) b2_6_1_s b2_7_1_ok
theorem b2_8_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_8_1 = true → ¬ ReachB2 T0 8 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 8 0) b2_7_1_s b2_8_1_ok
theorem b2_9_1_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_9_1 = true → ¬ ReachB2 T0 9 1 T := bAllH_sound_B2 (fun _ h => by cases h; exact empty_sound_B2 9 0) b2_8_1_s b2_9_1_ok

def b2_3_2 : BH := (L [X,C,60104,65530] [32771])
theorem b2_3_2_ok : bAllH (chkStateB2H b2_3_1 E 3 2) b2_3_2 = true := by decide +kernel
def b2_4_2 : BH := (N [X,C,Z,H,K] [268468227] (N [J,O,Z,B,D] [32802] (N [J,57536,Z,H,D] [268468290] (N [J,G,O,B,K] [302023779] (L [J,G,I,H,K] [234915938]) E) (L [J,60096,61166,B,D] [32834])) (N [X,Q,Z,H,D] [268468291] (L [X,G,Q,C,65530] [7517243491]) (L [X,C,60104,H,D] [32771]))) (N [G,C,O,B,65480] [66563] (N [G,Q,O,B,K] [7818216515] (N [M,C,60104,H,D] [32770] (L [M,Q,Z,H,D] [268468290]) E) (L [G,C,O,B,65416] [66563])) (N [A,C,57536,64248,D] [34819] (L [R,C,O,B,D] [66563]) (L [A,C,60104,B,D] [32769]))))
theorem b2_4_2_ok : bAllH (chkStateB2H b2_4_1 b2_3_2 4 2) b2_4_2 = true := by decide +kernel
def b2_5_2 : BH := (N [J,G,C,B,H,K] [7705172410467] (N [M,C,Z,H,D] [297519085816643842,240786873608] (N [X,G,C,H,K] [9429825110674691,236] (N [J,G,C,B,65530] [261456410431458562,7496] (N [32896,C,61166,H,D] [261490495191286018,8424] (L [32896,C,O,H,D] [262721948215443746,237927]) E) (N [J,O,B,D,K] [334392272635331875,296233] (L [J,G,61166,B,K] [351879490178307]) E)) (N [X,A,C,H,K] [333688998583340291,296] (N [X,A,C,64240,K] [297660166902648067,11] (L [X,G,C,H,65530] [81312425001094403,224]) E) (N [M,G,C,H,K] [297660201262386434,241896] (L [X,C,Z,H,D] [297519085816643843,68987920392]) E))) (N [A,C,60104,B,D] [261208813820968993,309568775] (N [G,A,C,B,65480] [334744529779721635,237804] (N [G,A,Q,B,K] [334814898257235043,7893032320] (L [G,A,I,H,K] [406872492597085539,332]) E) (N [R,C,O,B,D] [332140543420137571,336135] (L [G,A,C,B,K] [297589798494014723,240875]) E)) (N [J,G,A,I,64764,D] [260442773118846051] (N [J,G,A,I,B,K] [252215195253933155,7] (L [J,G,A,I,C,Y] [257533755327586]) E) (N [J,G,C,O,B,D] [252201588797505634] (L [J,G,I,61166,B,D] [371793511119325282,231]) E)))) (N [G,A,Q,C,B,65480] [13759298174715939] (N [X,A,C,Z,B,K] [8590983267] (N [J,A,57536,Z,B,D] [351852311873571] (N [J,A,C,B,64200,D] [2147516450] (L [J,A,C,60096,B,D] [9253497376669730]) E) (N [X,G,Q,C,H,D] [446278584165730403,0] (L [J,A,O,B,D,K] [9663710243]) E)) (N [G,A,I,C,B,65416] [407940812728436771,7] (N [G,R,A,I,B,K] [119172458677347] (L [M,G,Q,C,H,D] [440649084631517282,7]) E) (N [G,A,Q,C,B,D] [260330277187880995,394] (L [G,A,I,C,H,K] [254462492868085795,234]) E))) (N [G,C,60104,B,H,D] [83940841947139] (N [G,A,C,60104,B,D] [11071352995875] (N [G,A,Q,Z,B,D] [424660597475363] (L [G,A,Q,C,B,K] [7999264920701027]) E) (N [G,Q,Z,B,H,D] [85826786743615555] (L [G,Q,C,O,B,D] [7889005594050627]) E)) (N [R,A,C,57568,B,D] [2259745504296995] (N [R,A,C,57536,B,D] [2251808404733987] (L [R,A,Q,C,B,D] [2252906842556451]) E) (N [R,A,C,O,B,D] [2129955] (L [R,A,C,60104,B,D] [1048611]) E)))))
theorem b2_5_2_ok : bAllH (chkStateB2H b2_5_1 b2_4_2 5 2) b2_5_2 = true := by decide +kernel
def b2_6_2 : BH := (N [A,C,60096,B,D] [72445001532964897,407973080123940200,403468375614139755,363] (N [M,C,U,H,D] [261390375244174501,333592076178660616,243541255] (N [X,A,C,B,K] [298363785926774051,334722410371884297,9449] (N [J,G,C,B,65450] [297519085816909058,296154840197995784,7347426] (N [32896,A,C,H,D] [297519085816907010,297527063995449608,7] (N [32896,A,C,B,D] [297519360996803842,296436314099917062,7432] (L [32768,A,C,B,D] [297519360996803842,297529230840045832]) (L [32896,A,C,63736,D] [297519360996803842,296436314099918088,7432])) (N [32896,C,O,B,D] [334779610771521826,252458153207438633,7709931] (L [32896,A,60652,B,D] [297419172165620901,260337113943481575]) (L [34944,A,C,B,D] [297519360996803842,261463014956605670,243540201]))) (N [X,G,C,H,D] [297519085816909059,288520656214294792] (N [J,A,60652,B,D] [260264475239875749,260337113943482631,236775] (L [J,A,C,B,D] [297519360996803842,296365913144565991,7793286439]) (L [J,A,Z,B,D] [297519085816907011,297520433606172936,277094720])) (N [X,A,C,B,65440] [297419236590130341,260337113943481575,7399] (L [X,A,C,B,D] [297519360996803843,262590014409646345,242491688]) E))) (N [41088,A,C,B,D] [297519360996803842,297563314591113481,283744969992] (N [X,C,U,H,D] [297419172263138469,290555889492264] (N [X,A,C,64240,D] [297519429414290691,9265833838877960,7432] (L [X,A,C,B,Y] [333448033609094309,260337113943481575]) (L [X,A,C,H,D] [297519085816907011,288519864740710664,232])) (N [X,C,B,H,D] [333447969315656869,260373468727778601,232] (L [X,C,B,64170,D] [297419172296692901,261465214015480041,7431]) E)) (N [M,A,C,63736,D] [261490495258330338,260337113943481607,7759731943] (N [M,A,I,64764,D] [260264475239814370,332394707981409511,236777] (L [M,G,C,H,D] [297519085816909058,288519797093966055,248311193824]) (L [M,A,C,B,D] [261490495258330338,260337113942434023,7759731943])) (N [M,C,O,B,D] [262721949289185506,262659282501344551,248276819175] (L [M,A,C,64240,D] [261490494956340450,260337113943481607,7577863]) E)))) (N [G,A,C,B,Y] [369541701641143651,260337113943481575,242457835] (N [G,A,I,C,Y] [409088694648079715,254813160013670763,232682] (N [43168,A,C,B,D] [261490495258330338,260336015504547047,8136668682099943] (N [43008,A,C,B,D] [297519360996803843,296436280779350281,7945967639847] (L [M,C,B,64170,D] [260264475303777445,260338247814847720,236775]) (L [43144,A,C,B,D] [297519360996803843,333556927239037193,297528165654603016])) (N [43176,C,B,H,D] [260264475303777445,296365910962511079,242457865] (L [43176,A,C,B,D] [261490495258330338,260337115017223399,260373397827198183]) E)) (N [G,A,C,B,65440] [297484107603215619,260337113943481575,248276819175] (N [G,A,C,B,D] [297519429414290691,296506649523527946,254270662487271] (L [G,A,I,B,K] [406450245772281187,396716280078773547,376548736]) (L [G,A,C,B,65416] [297519085816907011,296402367753232648,282670932288])) (N [G,A,C,B,K] [298363510746877027,368464359904878890,343255403] (L [G,A,C,B,65472] [406837273494062435,263860091039886634,11247781489002]) E))) (N [43680,A,C,B,D] [261490494956340451,260336015504547047,260373397827198183] (N [G,C,B,H,D] [405711408318120291,410117157862744329,248378531080] (N [G,C,U,H,D] [297519464044298499,302036265333956872,274696] (L [G,C,O,B,D] [406837274602373475,264704378416639275,7949153283307]) (L [G,C,B,64170,D] [297519326706008323,404493018342989064,248311422215])) (N [R,A,C,B,D] [297519085816907011,369585724258001162,297530088726212872,8] (L [43648,A,C,B,D] [297519429414290691,297525931195769098,297528202161824104]) E)) (N [A,C,57536,B,D] [334779611041005601,334720314494983464,370744643909100841,9] (N [A,C,57344,B,D] [261490563946414337,333555826653633800,254270932000040] (L [43688,A,C,B,D] [261490494956340451,260337115017223399,261498198222413031,7]) (L [A,C,57504,B,D] [260364595286540513,260372298315570407,260337079618378983])) (N [A,C,57568,D,Y] [260329512919957729,332398006516292839,248277867754] (L [A,C,57568,B,D] [260470148402807009,260407482687659239,260336015574801639,7]) E))))) (N [M,G,A,C,B,K] [388127876451586,297495110579659017,7892904968] (N [J,G,A,C,B,K] [36284153466115,299498455192314121,235120704] (N [A,C,61632,B,D] [334779611041005601,334720314830527784,223146097769751849,6] (N [A,C,U,B,65440] [260264539664323749,260338247814847719,6494439] (N [A,C,61152,B,D] [260434964030750945,260339312966737127,259212312474626279,231] (L [A,C,60576,B,D] [260364595286540513,260338213455109351,259212312474558695,231]) (L [A,C,U,B,D] [261490563946414337,333555826653633800,6809948790056])) (N [A,C,61568,B,D] [297519360965378305,333556927240084744,223146097668007208] (L [A,C,U,B,65472] [334779611041005601,334719183009129769,6650373417]) (L [A,C,61600,B,D] [260364595286540513,260372298315570407,223146097668005095]))) (N [32896,A,C,61166,B,D] [288478007088350466,296367010466734344,7] (N [32896,A,I,C,H,D] [396353360634086690,409030707159269737] (L [A,C,61664,B,D] [260470148402807011,260407482687659239,223146097769684199,6]) (L [32896,A,C,O,B,D] [396564399218984226,262593311568799081,254269823626471])) (N [32896,A,C,B,D,K] [281785590351106,297562215081582857,7464] (L [32896,A,C,B,H,D] [288478008162092290,261465215054617864,232]) E))) (N [J,A,C,B,D,65528] [252483296003589378,262659282501378279,232] (N [J,A,C,O,B,D] [247632010380578,262581217175610599,249350331623] (N [J,G,C,61166,B,D] [288267003968621827,261501532224364872,7945767428096] (L [J,G,A,C,B,Y] [252448969485192451,260338213455109384,235117575]) (L [J,G,C,B,H,D] [288266695469174018,297668833349738888,288485473628987425,7])) (N [J,A,C,B,H,D] [288478008162092290,333520607922856168,7610601] (L [J,A,C,B,64240,D] [288478007860102403,297491811944079592,8171821143923943]) E)) (N [X,A,C,B,H,D] [288478009235834115,262591113854165288,243506441] (N [X,G,A,C,B,K] [388127876451587,404491645120160072,7] (L [J,A,C,B,D,65530] [253609195943986434,262694493717012711,8]) (L [X,A,C,Z,B,D] [288618503756582147,405617543861313800,12103528457224])) (N [41088,A,C,B,D,K] [432627350891662594,333556928313828648,9740552] (L [X,A,C,B,D,K] [432627349817920771,297529195373012264,7465]) E)))) (N [G,A,C,61632,B,K] [432734071936879971,446256872345052457,407692703585120651] (N [G,A,I,C,B,K] [388127975834979,117490904089338153,119735957641592939,234] (N [M,A,C,H,D,K] [432627452595145986,297241123326533640,259768493252872] (N [M,A,Q,C,H,D] [247699658212578,260337116093062440,259733026242791] (L [M,A,I,C,H,D] [396564466866816226,260407484835142952,258637842062567]) (L [M,A,C,Z,B,D] [288619603268209922,297495110512615688,296368148677926152])) (N [G,R,A,C,B,K] [36284155563267,9361665464541448,3] (L [43176,A,C,B,D,K] [360569756853734658,261499333203239208,333556960526116074,7]) E)) (N [G,A,C,Z,B,D] [288618847689510147,405617785456304392,11347312225608] (N [G,A,C,O,B,D] [396565498428622179,8135534803393609,7944859262055] (L [G,A,Q,C,B,D] [36283952956515,262335821830431016,404622897981915496,246703156691207]) (L [G,A,C,60620,B,D] [288618847689510147,405616789020811528,296509985675123976,338176])) (N [G,A,C,U,B,K] [432733969931570435,301046567564223816,407866286836818312,7] (L [G,A,C,Z,B,Y] [360676441727274339,409064890771546443,11513337715468618]) E))) (N [R,A,C,61632,B,D] [432769290668639331,446288896792502601,47723628309260587,10821960] (N [G,A,C,B,D,K] [360569824533024003,297632583829004616,240968] (N [G,A,C,B,H,D] [288478008933844227,260338214529900616,260338214696398055] (L [G,A,C,B,63736,D] [288478007860102403,260338214529900648,1380135373872359,248277868935]) (L [G,A,C,B,64716,D] [288582599239273731,300908097684480328,288523098918330631,10])) (N [R,A,C,Z,B,D] [288267003968621827,299852497796997384,283803649282] (L [G,Q,C,B,H,D] [432769290668673123,446145581208076296,80374725602581548,236]) E)) (N [J,G,A,C,B,64764,D] [299852523329553507,7347527] (N [R,A,C,B,D,Y] [360569858892760323,261499333167522119,299782197777672455,270666] (L [R,A,C,B,64248,D] [288654101519271171,441783883953086567,9079896449292]) (L [J,G,A,I,C,B,D] [36311680778568802,458530725331200,0])) (N [G,A,Q,C,B,H,D] [298436317994289187,8116828864743] (L [J,A,C,B,H,D,K] [288310915379527714,7524884769]) E))))))
theorem b2_6_2_ok : bAllH (chkStateB2H b2_6_1 b2_5_2 6 2) b2_6_2 = true := by decide +kernel
def b2_7_2 : BH := (N [J,A,C,B,64764,D] [318069473838371,260339384976645417,334718869169085703,7559453993] (N [A,C,U,B,Y] [262516133319578789,332467344468319520,227] (N [G,A,C,B,K] [37154732359388259,74312795566473219,103812096] (N [M,A,C,H,D] [288230411585293378,252456673422319623,237576] (N [J,A,61166,B,D] [261390375146521765,261464113363000584] (L [32896,A,C,B,D] [288230411585225794,298689205641421058,11520]) (L [X,A,C,B,D] [288230411585225827,334682543410454819,369360904])) (N [43176,A,C,B,D] [288230411585225794,117342355055673571,261217824905855207] (L [M,C,B,H,D] [262516274949690533,324691531660565792,7527]) E)) (N [R,A,C,B,D] [288230411585225827,117377539192913923,291892892409071874,0] (N [G,C,B,H,D] [84442528515883107,436123499436026880,414543350112] (L [G,A,C,B,Y] [12384934408782947,254531687179885920,238394720]) E) (N [A,C,57568,B,D] [262334713797017633,118262756719954144,10381898137439527,7] (L [43680,A,C,B,D] [288230411585225827,261457543131529443,261323380163353671]) E))) (N [J,M,A,C,B,D] [288548444519532803,252492099545735424,260399821574381800,261464182083526920,243540201] (N [32896,J,A,C,B,D] [288548444519533826,297528130246287624,297564414104838409,264] (N [A,C,61632,B,D] [118219525721161761,118268259649063200,82580229965778217,11] (L [A,C,61600,B,D] [261208813890175009,117136753733896416,254742627826801959]) E) (N [32896,A,I,C,B,D] [396634835610797346,10459963654974761,406776740603768169,306473] (L [32896,M,A,C,B,D] [288548444519532802,261499297793843464,297527063994442984,7]) E)) (N [J,A,C,U,B,D] [288548412339782914,327927427699581184,297529229726458120,298654030127964424,284818710825] (N [J,A,C,61166,B,D] [36283883750466,254709851040750848,363956189317540096,255329640353001] (L [J,G,A,C,B,D] [288266660305177858,288520930957992193,297273043523469576,288512134864961800,281758452941064]) E) (N [J,A,C,B,H,D] [36319317230658,254748324256817152,334648500686135591,7890378111852771] (L [J,A,C,B,63736,D] [318069473838371,296368149749834016,332467276815245543,252492099588726057]) E)))) (N [M,A,C,B,D,65450] [252483296775341282,260337113944530152,260338248888589575,242457831] (N [M,A,52224,C,B,D] [288548444521628930,298654029045833984,298654029054222600,298655163965776136,264] (N [X,A,C,U,B,D] [288548412339782915,9297745479476488,298689248859791625,8691977] (N [X,M,A,C,B,D] [288548444519532803,260364603916297480,298652963901285608,7400] (L [J,A,C,B,D,Y] [35433514050,297624889394961675,261216723248840930,46489833342992616,271623]) (L [X,G,A,C,B,D] [288618504026066179,297624878654423304,408992221001425160,280240136])) (N [M,A,I,C,B,D] [396634835610797346,327963676181307680,260399855903745255,10530305629758697,8084516019495] (L [M,G,A,C,B,D] [288618504026066178,255869798226075904,297519334093488392,261464243285762272,7945958202727]) E)) (N [M,A,C,B,H,D] [247632782134498,260339312959397088,260339312959397099,254236536578440] (N [M,A,C,U,B,D] [288548413413524738,260364637193872648,288520896572031240,298653995734696167,248311488745] (L [M,A,C,60652,B,D] [247632010382562,260337113945578784,296365910962445543,8135534844288233]) E) (N [M,A,C,B,D,65440] [252483295701599458,260337113969695976,297491810869288167,8135534810733800] (L [M,A,C,B,64764,D] [247632010382562,255833514318208233,262581217175772391,248277867817]) E))) (N [G,A,C,B,64240,D] [396705273844106595,261464148922436875,404456692676534507,261502459899653355,7762616583] (N [G,A,I,C,B,D] [396704895184438627,37552010761183520,396712981533402475,398967735959224672,396716005200855400,12191804768] (N [M,A,C,B,D,Y] [252588848817865954,260337114070359275,264840713570852071,254269822643463] (L [M,A,C,B,D,K] [70867061826,292754634877184,13524105101118728,298655167353725192,13129526537]) E) (N [G,A,C,U,B,D] [288618780781970691,297520433631333640,288520930966471944,297528130224005384,293853081218304] (L [G,A,C,Z,B,D] [36283883818083,299780027736924193,373068772877281352,290618269306120,10494275]) E)) (N [G,A,C,B,D,Y] [396704174332478819,404453401568815371,404279506928642119,405573911350357227,8] (N [G,A,C,B,D,K] [35433581667,441713794407016705,299888843962976588,355532363006209] (L [G,A,C,B,H,D] [36354750710883,288484646805637377,397697069009436898,260373565364338695,242288904]) E) (N [A,C,U,B,D,Y] [396704174703640609,300875009221733608,336972013547790567,259803993875690] (L [43680,A,C,B,D,Y] [252588848817865955,260470154850442475,80193128848661735,260341616143080679,7400]) E)))))
theorem b2_7_2_ok : bAllH (chkStateB2H b2_7_1 b2_6_2 7 2) b2_7_2 = true := by decide +kernel
def b2_8_2 : BH := (N [G,A,C,B,D] [37154732359320675,72057662760550403,1146946] (N [M,A,C,B,D] [35433514050,103081312259,0] (L [J,A,C,B,D] [35433514050,1109427203,1081377]) E) (L [A,C,U,B,D] [72057629540614177,109249676573739008,1177586723]))
theorem b2_8_2_ok : bAllH (chkStateB2H b2_8_1 b2_7_2 8 2) b2_8_2 = true := by decide +kernel
def b2_9_2 : BH := (L [A,C,B,D] [72127962816708641,68821288000])
theorem b2_9_2_ok : bAllH (chkStateB2H b2_9_1 b2_8_2 9 2) b2_9_2 = true := by decide +kernel

theorem b2_3_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_3_2 = true → ¬ ReachB2 T0 3 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_3_1_s) (empty_sound_B2 2 2) b2_3_2_ok
theorem b2_4_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_4_2 = true → ¬ ReachB2 T0 4 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_4_1_s) b2_3_2_s b2_4_2_ok
theorem b2_5_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_5_2 = true → ¬ ReachB2 T0 5 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_5_1_s) b2_4_2_s b2_5_2_ok
theorem b2_6_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_6_2 = true → ¬ ReachB2 T0 6 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_6_1_s) b2_5_2_s b2_6_2_ok
theorem b2_7_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_7_2 = true → ¬ ReachB2 T0 7 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_7_1_s) b2_6_2_s b2_7_2_ok
theorem b2_8_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_8_2 = true → ¬ ReachB2 T0 8 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_8_1_s) b2_7_2_s b2_8_2_ok
theorem b2_9_2_s : ∀ T : List W, T.Nodup → bMemH (T.map BitVec.toNat) b2_9_2 = true → ¬ ReachB2 T0 9 2 T := bAllH_sound_B2 (fun _ h => by cases h; exact b2_9_1_s) b2_8_2_s b2_9_2_ok

end PEqualNP.Outside.L_meta_130730


theorem PEqualNP.Outside.L_meta_130730 :
    (¬ PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (27337 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro ⟨C, hF, hlen, hEv⟩
  obtain ⟨a, n, han, hB2⟩ := PEqualNP.Outside.L_meta_130730.extract_B2 hF hEv
  have hlen' : a + n ≤ 11 := le_trans han hlen
  obtain ⟨a', ha', hU2⟩ := PEqualNP.Outside.L_meta_130730.reachB2_to_u2_init hB2
  have ha9 : 9 ≤ a' := by
    by_contra hlt
    have hle8 : a' ≤ 8 := by omega
    by_cases hle5 : a' ≤ 5
    · exact PEqualNP.Outside.L_meta_130730.cutSub3_sound_U2 (by
        have : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 ∨ a' = 4 ∨ a' = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hU2
    · have hc : a' = 6 ∨ a' = 7 ∨ a' = 8 := by omega
      have hn0 : PEqualNP.Outside.L_meta_130730.allNorm0 PEqualNP.Outside.L_meta_130730.initW := by
        intro w hw
        simp only [PEqualNP.Outside.L_meta_130730.initW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> decide
      rcases hc with rfl | rfl | rfl
      · exact PEqualNP.Outside.L_meta_130730.u2_6_s _ hn0 PEqualNP.Outside.L_meta_130730.initW_nodup (by decide) hU2
      · exact PEqualNP.Outside.L_meta_130730.u2_7_s _ hn0 PEqualNP.Outside.L_meta_130730.initW_nodup (by decide) hU2
      · exact PEqualNP.Outside.L_meta_130730.u2_8_s _ hn0 PEqualNP.Outside.L_meta_130730.initW_nodup (by decide) hU2
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hc : n = 0 ∨ n = 1 := by omega
    rcases hc with rfl | rfl
    · exact PEqualNP.Outside.L_meta_130730.markov0_sound (by decide) hB2
    · exact PEqualNP.Outside.L_meta_130730.markov1_sound (by decide) hB2
  have haeq : a = 9 := by omega
  have hneq : n = 2 := by omega
  subst haeq; subst hneq
  exact PEqualNP.Outside.L_meta_130730.b2_9_2_s _ PEqualNP.Outside.L_meta_130730.initW_nodup (by decide) hB2
