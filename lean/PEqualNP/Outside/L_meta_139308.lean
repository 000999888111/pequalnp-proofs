import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import PEqualNP.Defs
open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Search
namespace PEqualNP.Outside.L_meta_139308_aux
section
namespace PEqualNP.Library.Universal
inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr
structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr
def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1
def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩
def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk
structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr
def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩
def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)
def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Universal
def un (n : ℕ) : List Bool := List.replicate n true
def pairB (a b : List Bool) : List Bool := un a.length ++ false :: (a ++ b)
def unpairB (s : List Bool) : List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b : List Bool) : unpairB (pairB a b) = (a, b) := by
  have h1 : (pairB a b).takeWhile id = un a.length := by
    simp [pairB, un]
  have h2 : (pairB a b).dropWhile id = false :: (a ++ b) := by
    simp [pairB, un]
  simp [unpairB, h1, h2, un]
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Universal
theorem un_succ (n : ℕ) : un (n + 1) = true :: un n := rfl
@[simp] theorem un_zero : un 0 = [] := rfl
@[simp] theorem un_length (n : ℕ) : (un n).length = n := by simp [un]
theorem un_inj {a b : ℕ} (h : un a = un b) : a = b := by
  have := congrArg List.length h
  simpa using this
def encN (n : ℕ) : List Bool := un (n + 1) ++ [false]
def encNs (l : List ℕ) : List Bool := l.flatMap encN
def encL (l : List ℕ) : List Bool := encNs l ++ [false]
def encLL (S : List (List ℕ)) : List Bool := S.flatMap encL
@[simp] theorem encNs_nil : encNs [] = [] := rfl
theorem encNs_cons (a : ℕ) (l : List ℕ) : encNs (a :: l) = encN a ++ encNs l := rfl
theorem encNs_append (l m : List ℕ) : encNs (l ++ m) = encNs l ++ encNs m := by
  simp [encNs]
@[simp] theorem encLL_nil : encLL [] = [] := rfl
theorem encLL_cons (a : List ℕ) (S : List (List ℕ)) :
    encLL (a :: S) = encNs a ++ false :: encLL S := by
  simp [encLL, encL]
theorem encLL_append (S T : List (List ℕ)) : encLL (S ++ T) = encLL S ++ encLL T := by
  simp [encLL]
def instrNs : Instr → List ℕ
  | .push k tbl next => [0, k, 0, next, 0] ++ tbl
  | .pop k tbl w next => [1, k, w, next, 0] ++ tbl
  | .peek k tbl w next => [2, k, w, next, 0] ++ tbl
  | .load tbl next => [3, 0, 0, next, 0] ++ tbl
  | .branch tbl next₁ next₂ => [4, 0, 0, next₁, next₂] ++ tbl
  | .goto tbl => [5, 0, 0, 0, 0] ++ tbl
  | .halt => [6, 0, 0, 0, 0]
def encP (P : List Instr) : List Bool := encLL (P.map instrNs)
def encPc : Option ℕ → List Bool
  | none => []
  | some n => un (n + 1)
def encCfg (P : List Instr) (c : Cfg) : List Bool :=
  pairB (encP P) (pairB (encPc c.pc) (pairB (un c.state) (encLL c.stk)))
def encCode (c : Code) : List Bool :=
  pairB (encP c.prog) (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout])
def hd (s : List Bool) : List Bool := s.takeWhile id
def dropN (s : List Bool) : List Bool := (s.dropWhile id).tail
def sel (f a b : List Bool) : List Bool := if f = [] then a else b
def mulU (u v : List Bool) : List Bool := un (u.length * v.length)
def takeLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => true :: takeLA true r
  | true, false :: r => false :: takeLA false r
  | false, false :: _ => []
def dropLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => dropLA true r
  | true, false :: r => dropLA false r
  | false, false :: r => r
def headLA : Bool → List Bool → List Bool
  | _, [] => []
  | _, true :: r => true :: headLA true r
  | true, false :: r => false :: headLA false r
  | false, false :: _ => [false]
def takeL (s : List Bool) : List Bool := takeLA false s
def dropL (s : List Bool) : List Bool := dropLA false s
def headL (s : List Bool) : List Bool := headLA false s
def move (y : List Bool) : List Bool :=
  pairB (dropL (unpairB y).1) ((unpairB y).2 ++ headL (unpairB y).1)
def popT : List Bool → List Bool
  | true :: r => dropN (true :: r)
  | s => s
def spread (s : List Bool) : List Bool := s.flatMap fun b => if b then [true, false] else [false]
def bump (s : List Bool) : List Bool := s.flatMap fun b => if b then [true] else [true, false]
def blank (s : List Bool) : List Bool := s.map fun _ => false
@[simp] theorem sel_nil (a b : List Bool) : sel [] a b = a := rfl
@[simp] theorem sel_cons (x : Bool) (f a b : List Bool) : sel (x :: f) a b = b := by
  simp [sel]
theorem sel_append_left (f p a b : List Bool) : sel f (p ++ a) (p ++ b) = p ++ sel f a b := by
  unfold sel; split <;> rfl
@[simp] theorem hd_nil : hd [] = [] := rfl
@[simp] theorem dropN_nil : dropN [] = [] := rfl
theorem hd_un (n : ℕ) (r : List Bool) : hd (un n ++ false :: r) = un n := by
  induction n with
  | zero => simp [hd]
  | succ n ih => simpa [hd, un_succ] using ih
theorem dropN_un (n : ℕ) (r : List Bool) : dropN (un n ++ false :: r) = r := by
  induction n with
  | zero => simp [dropN]
  | succ n ih => simpa [dropN, un_succ] using ih
@[simp] theorem hd_encNs_cons (a : ℕ) (l : List ℕ) : hd (encNs (a :: l)) = un (a + 1) := by
  rw [encNs_cons, encN, List.append_assoc]; exact hd_un _ _
@[simp] theorem dropN_encNs_cons (a : ℕ) (l : List ℕ) : dropN (encNs (a :: l)) = encNs l := by
  rw [encNs_cons, encN, List.append_assoc]; exact dropN_un _ _
theorem dropN_iter_encNs (i : ℕ) (l : List ℕ) : dropN^[i] (encNs l) = encNs (l.drop i) := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil => simpa using ih []
    | cons a l => simpa using ih l
theorem lookup_spec (i : ℕ) (l : List ℕ) :
    (hd (dropN^[i] (encNs l))).tail = un (l.getD i 0) := by
  rw [dropN_iter_encNs]
  induction i generalizing l with
  | zero => cases l <;> simp [un_succ]
  | succ i ih =>
    cases l with
    | nil => simp
    | cons a l => simpa using ih l
theorem takeLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    takeLA b (un n ++ true :: false :: r) = un n ++ true :: false :: takeLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [takeLA]
  | succ n ih => cases b <;> simp [un_succ, takeLA, ih]
theorem dropLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    dropLA b (un n ++ true :: false :: r) = dropLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [dropLA]
  | succ n ih => cases b <;> simp [un_succ, dropLA, ih]
theorem headLA_un (n : ℕ) (b : Bool) (r : List Bool) :
    headLA b (un n ++ true :: false :: r) = un n ++ true :: false :: headLA false r := by
  induction n generalizing b with
  | zero => cases b <;> simp [headLA]
  | succ n ih => cases b <;> simp [un_succ, headLA, ih]
theorem encN_eq (a : ℕ) : encN a = un a ++ [true, false] := by
  induction a with
  | zero => rfl
  | succ a ih => rw [encN, un_succ, List.cons_append, ← encN, ih, un_succ]; rfl
theorem takeL_encNs (l : List ℕ) (r : List Bool) : takeL (encNs l ++ false :: r) = encNs l := by
  induction l with
  | nil => simp [takeL, takeLA]
  | cons a l ih =>
    rw [takeL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [takeLA_un, ih]
theorem dropL_encNs (l : List ℕ) (r : List Bool) : dropL (encNs l ++ false :: r) = r := by
  induction l with
  | nil => simp [dropL, dropLA]
  | cons a l ih =>
    rw [dropL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [dropLA_un, ih]
theorem headL_encNs (l : List ℕ) (r : List Bool) :
    headL (encNs l ++ false :: r) = encNs l ++ [false] := by
  induction l with
  | nil => simp [headL, headLA]
  | cons a l ih =>
    rw [headL] at ih ⊢
    rw [encNs_cons, encN_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [headLA_un, ih]
@[simp] theorem takeL_nil : takeL [] = [] := rfl
@[simp] theorem dropL_nil : dropL [] = [] := rfl
@[simp] theorem headL_nil : headL [] = [] := rfl
theorem dropL_iter_nil (k : ℕ) : dropL^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih
theorem dropL_iter_encLL (k : ℕ) (S : List (List ℕ)) :
    dropL^[k] (encLL S) = encLL (S.drop k) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases S with
    | nil => simpa using ih []
    | cons a S => rw [encLL_cons, dropL_encNs]; simpa using ih S
theorem fetch_spec (P : List Instr) (n : ℕ) :
    takeL (dropL^[n] (encP P)) = match P[n]? with
      | none => []
      | some i => encNs (instrNs i) := by
  rw [encP, dropL_iter_encLL]
  induction P generalizing n with
  | nil => simp
  | cons i P ih =>
    cases n with
    | zero => simp [encLL_cons, takeL_encNs]
    | succ n => simpa using ih n
theorem move_pairB (r d : List Bool) : move (pairB r d) = pairB (dropL r) (d ++ headL r) := by
  simp [move, unpairB_pairB]
theorem move_iter_encLL (k : ℕ) (S : List (List ℕ)) (d : List Bool) :
    move^[k] (pairB (encLL S) d) = pairB (encLL (S.drop k)) (d ++ encLL (S.take k)) := by
  induction k generalizing S d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, move_pairB]
    cases S with
    | nil => simpa using ih [] d
    | cons a S =>
      rw [encLL_cons, dropL_encNs, headL_encNs, ih]
      simp [encLL_cons]
theorem hd_drop_encLL (S : List (List ℕ)) (k : ℕ) :
    hd (encLL (S.drop k)) = un (topIndex (S.getD k [])) := by
  induction S generalizing k with
  | nil => simp [topIndex]
  | cons a S ih =>
    cases k with
    | zero =>
      cases a with
      | nil => simp [encLL_cons, hd, topIndex]
      | cons s a =>
        simp only [List.drop_zero, encLL_cons, encNs_cons, encN, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [hd_un]; simp [topIndex]
    | succ k => simpa using ih k
theorem ins_spec (l : List ℕ) (S : List (List ℕ)) (k : ℕ) :
    sel (encLL (S.drop k)) (encLL (S.take k))
        (encLL (S.take k) ++ (encNs l ++ encLL (S.drop k))) =
      encLL (S.set k (l ++ S.getD k [])) := by
  induction S generalizing k with
  | nil => simp
  | cons a S ih =>
    cases k with
    | zero =>
      simp [encLL_cons, encNs_append]
      cases h : encNs a <;> simp
    | succ k =>
      have := ih k
      simp only [List.drop_succ_cons, List.take_succ_cons, List.set_cons_succ, encLL_cons,
        List.getD_cons_succ, List.append_assoc, List.cons_append] at this ⊢
      rw [← this]
      unfold sel; split <;> simp
theorem pop_spec (S : List (List ℕ)) (k : ℕ) :
    encLL (S.take k) ++ popT (encLL (S.drop k)) = encLL (S.set k (S.getD k []).tail) := by
  induction S generalizing k with
  | nil => simp [popT]
  | cons a S ih =>
    cases k with
    | zero =>
      cases a with
      | nil => simp [encLL_cons, popT]
      | cons s a =>
        simp only [List.take_zero, encLL_nil, List.nil_append, List.drop_zero, List.set_cons_zero,
          List.getD_cons_zero, List.tail_cons]
        rw [encLL_cons, encLL_cons, encNs_cons, encN, un_succ]
        simp only [List.cons_append, List.append_assoc, popT]
        rw [← List.cons_append, ← un_succ, dropN_un]
        simp
    | succ k =>
      have := ih k
      simp only [List.drop_succ_cons, List.take_succ_cons, List.set_cons_succ, encLL_cons,
        List.getD_cons_succ, List.append_assoc, List.cons_append] at this ⊢
      rw [this]
theorem bump_append (a b : List Bool) : bump (a ++ b) = bump a ++ bump b := by
  simp [bump]
theorem inX_spec (x : List Bool) :
    bump (spread x) = encNs (x.map fun b => cond b 1 0) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h : spread (b :: x) = (if b then [true, false] else [false]) ++ spread x := by
      simp [spread]
    rw [h, bump_append, ih, List.map_cons, encNs_cons]
    cases b <;> rfl
theorem inW_spec (w : List Bool) :
    bump (bump (bump (spread w))) = encNs (w.map fun b => cond b 3 2) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : spread (b :: w) = (if b then [true, false] else [false]) ++ spread w := by
      simp [spread]
    rw [h, bump_append, bump_append, bump_append, ih, List.map_cons, encNs_cons]
    cases b <;> rfl
theorem blank_un (n : ℕ) : blank (un n) = encLL (List.replicate n []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [un_succ, List.replicate_succ, encLL_cons, ← ih]; rfl
theorem hd_length (s : List Bool) : (hd s).length ≤ s.length :=
  (List.takeWhile_prefix _).length_le
theorem dropN_length (s : List Bool) : (dropN s).length ≤ s.length := by
  have := (List.dropWhile_suffix (l := s) id).length_le
  simp only [dropN, List.length_tail]
  omega
theorem iter_length (g : List Bool → List Bool) (hg : ∀ s, (g s).length ≤ s.length) (k : ℕ)
    (s : List Bool) : (g^[k] s).length ≤ s.length := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (hg s)
theorem takeLA_length (b : Bool) (s : List Bool) : (takeLA b s).length ≤ s.length := by
  induction s generalizing b with
  | nil => simp [takeLA]
  | cons a s ih =>
    cases a <;> cases b <;> simp [takeLA] <;> exact ih _
theorem head_drop_LA (b : Bool) (s : List Bool) : headLA b s ++ dropLA b s = s := by
  induction s generalizing b with
  | nil => simp [headLA, dropLA]
  | cons a s ih =>
    cases a <;> cases b <;> simp [headLA, dropLA] <;> exact ih _
theorem headL_dropL (s : List Bool) : headL s ++ dropL s = s := head_drop_LA false s
theorem headL_dropL_length (s : List Bool) : (headL s).length + (dropL s).length = s.length := by
  have := congrArg List.length (headL_dropL s)
  simpa using this
theorem takeL_length (s : List Bool) : (takeL s).length ≤ s.length := takeLA_length false s
theorem dropL_length (s : List Bool) : (dropL s).length ≤ s.length := by
  have := headL_dropL_length s; omega
theorem popT_length (s : List Bool) : (popT s).length ≤ s.length := by
  unfold popT
  split
  · exact dropN_length _
  · exact le_rfl
theorem sel_length (f a b : List Bool) (B : ℕ) (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (sel f a b).length ≤ B := by
  unfold sel; split <;> assumption
theorem unpairB_length (s : List Bool) :
    2 * (unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB, List.length_take, List.length_drop, List.length_tail]
  omega
theorem pairB_length (a b : List Bool) : (pairB a b).length = 2 * a.length + b.length + 1 := by
  simp [pairB]; omega
theorem move_length (y : List Bool) : (move y).length ≤ y.length + 1 := by
  have h := unpairB_length y
  have h2 := headL_dropL_length (unpairB y).1
  simp only [move, pairB_length, List.length_append]
  omega
theorem move_iter (k : ℕ) (r d : List Bool) :
    ∃ d', move^[k] (pairB r d) = pairB (dropL^[k] r) d' ∧
      (dropL^[k] r).length + d'.length ≤ r.length + d.length := by
  induction k generalizing r d with
  | zero => exact ⟨d, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨d', h1, h2⟩ := ih (dropL r) (d ++ headL r)
    refine ⟨d', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, move_pairB, h1, Function.iterate_succ_apply]
    · have := headL_dropL_length r
      rw [Function.iterate_succ_apply]
      simp only [List.length_append] at h2
      omega
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Universal
def fetch (ps pc : List Bool) : List Bool := takeL (dropL^[pc.tail.length] ps)
def fOp (I : List Bool) : List Bool := hd I
def fK (I : List Bool) : List Bool := (hd (dropN I)).tail
def fW (I : List Bool) : List Bool := (hd (dropN (dropN I))).tail
def fN1 (I : List Bool) : List Bool := hd (dropN (dropN (dropN I)))
def fN2 (I : List Bool) : List Bool := hd (dropN (dropN (dropN (dropN I))))
def fTb (I : List Bool) : List Bool := dropN (dropN (dropN (dropN (dropN I))))
def lookup (tb idx : List Bool) : List Bool := (hd (dropN^[idx.length] tb)).tail
def splitK (kf sk : List Bool) : List Bool := move^[kf.length] (pairB sk [])
def pcSel (pc o n1 n2 valS : List Bool) : List Bool :=
  sel pc pc (sel o [] (sel o.tail n1 (sel o.tail.tail n1 (sel o.tail.tail.tail n1
    (sel o.tail.tail.tail.tail n1 (sel o.tail.tail.tail.tail.tail (sel valS n2 n1)
      (sel o.tail.tail.tail.tail.tail.tail (true :: valS) [])))))))
def stSel (pc o st valS valT : List Bool) : List Bool :=
  sel pc st (sel o st (sel o.tail st (sel o.tail.tail valT (sel o.tail.tail.tail valT
    (sel o.tail.tail.tail.tail valS st)))))
def skSel (pc o sk r d pushed : List Bool) : List Bool :=
  sel pc sk (sel o sk (sel o.tail (sel r d (d ++ (pushed ++ r)))
    (sel o.tail.tail (d ++ popT r) sk)))
def pcOut (ps pc st : List Bool) : List Bool :=
  pcSel pc (fOp (fetch ps pc)) (fN1 (fetch ps pc)) (fN2 (fetch ps pc))
    (lookup (fTb (fetch ps pc)) st)
def stOut (ps pc st sk : List Bool) : List Bool :=
  stSel pc (fOp (fetch ps pc)) st (lookup (fTb (fetch ps pc)) st)
    (lookup (fTb (fetch ps pc))
      (mulU st (fW (fetch ps pc)) ++ hd (unpairB (splitK (fK (fetch ps pc)) sk)).1))
def skOut (ps pc st sk : List Bool) : List Bool :=
  skSel pc (fOp (fetch ps pc)) sk (unpairB (splitK (fK (fetch ps pc)) sk)).1
    (unpairB (splitK (fK (fetch ps pc)) sk)).2
    (true :: lookup (fTb (fetch ps pc)) st ++ [false])
def sstepParts (ps pc st sk : List Bool) : List Bool :=
  pairB ps (pairB (pcOut ps pc st) (pairB (stOut ps pc st sk) (skOut ps pc st sk)))
def sstep (y : List Bool) : List Bool :=
  sstepParts (unpairB y).1 (unpairB (unpairB y).2).1 (unpairB (unpairB (unpairB y).2).2).1
    (unpairB (unpairB (unpairB y).2).2).2
theorem fetch_encP (P : List Instr) (n : ℕ) :
    fetch (encP P) (un (n + 1)) = match P[n]? with
      | none => []
      | some i => encNs (instrNs i) := by
  rw [fetch, un_succ, List.tail_cons, un_length]
  exact fetch_spec P n
theorem lookup_encNs (tbl : List ℕ) (i : List Bool) :
    lookup (encNs tbl) i = un (tbl.getD i.length 0) := lookup_spec _ _
theorem splitK_encLL (k : ℕ) (S : List (List ℕ)) :
    unpairB (splitK (un k) (encLL S)) = (encLL (S.drop k), encLL (S.take k)) := by
  rw [splitK, un_length, move_iter_encLL, unpairB_pairB, List.nil_append]
section fields
variable (a b c d e : ℕ) (tbl : List ℕ)
theorem fOp_enc : fOp (encNs (a :: b :: c :: d :: e :: tbl)) = un (a + 1) := by simp [fOp]
theorem fK_enc : fK (encNs (a :: b :: c :: d :: e :: tbl)) = un b := by simp [fK, un_succ]
theorem fW_enc : fW (encNs (a :: b :: c :: d :: e :: tbl)) = un c := by simp [fW, un_succ]
theorem fN1_enc : fN1 (encNs (a :: b :: c :: d :: e :: tbl)) = un (d + 1) := by simp [fN1]
theorem fN2_enc : fN2 (encNs (a :: b :: c :: d :: e :: tbl)) = un (e + 1) := by simp [fN2]
theorem fTb_enc : fTb (encNs (a :: b :: c :: d :: e :: tbl)) = encNs tbl := by simp [fTb]
end fields
theorem un_one : un 1 = [true] := rfl
theorem un_two : un 2 = [true, true] := rfl
theorem un_three : un 3 = [true, true, true] := rfl
theorem un_four : un 4 = [true, true, true, true] := rfl
theorem un_five : un 5 = [true, true, true, true, true] := rfl
theorem un_six : un 6 = [true, true, true, true, true, true] := rfl
theorem un_seven : un 7 = [true, true, true, true, true, true, true] := rfl
theorem sel_un (n : ℕ) (a b : List Bool) : sel (un n) a b = if n = 0 then a else b := by
  cases n <;> simp [un_succ]
theorem out_spec (P : List Instr) (pc : Option ℕ) (v : ℕ) (S : List (List ℕ)) :
    pcOut (encP P) (encPc pc) (un v) = encPc (step P ⟨pc, v, S⟩).pc ∧
    stOut (encP P) (encPc pc) (un v) (encLL S) = un (step P ⟨pc, v, S⟩).state ∧
    skOut (encP P) (encPc pc) (un v) (encLL S) = encLL (step P ⟨pc, v, S⟩).stk := by
  cases pc with
  | none => simp [pcOut, stOut, skOut, pcSel, stSel, skSel, encPc, step]
  | some n =>
    have hf := fetch_encP P n
    simp only [pcOut, stOut, skOut, encPc, step]
    cases h : P[n]? with
    | none =>
      rw [h] at hf
      simp only [hf]
      simp [pcSel, stSel, skSel, fOp, un_succ]
    | some i =>
      rw [h] at hf
      simp only [hf]
      cases i with
      | push k tbl next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · have := ins_spec [tbl.getD v 0] S k
          simp only [encNs_cons, encN, encNs_nil, List.append_nil,
            un_succ, List.cons_append] at this
          simpa [skSel, un_succ] using this
      | pop k tbl w next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length, hd_drop_encLL,
          List.length_append, mulU]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ, pop_spec]
      | peek k tbl w next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length, hd_drop_encLL,
          List.length_append, mulU]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | load tbl next =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | branch tbl next₁ next₂ =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp only [pcSel, sel_un]
          by_cases hz : tbl[v]?.getD 0 = 0 <;> simp [hz, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | goto tbl =>
        simp only [instrNs, List.cons_append, List.nil_append, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
      | halt =>
        simp only [instrNs, fOp_enc, fK_enc, fW_enc, fN1_enc,
          fN2_enc, fTb_enc, lookup_encNs, splitK_encLL, exec, un_length]
        refine ⟨?_, ?_, ?_⟩
        · simp [pcSel, un_succ]
        · simp [stSel, un_succ]
        · simp [skSel, un_succ]
theorem sstep_encCfg (P : List Instr) (cfg : Cfg) :
    sstep (encCfg P cfg) = encCfg P (step P cfg) := by
  obtain ⟨pc, v, S⟩ := cfg
  obtain ⟨h1, h2, h3⟩ := out_spec P pc v S
  simp only [sstep, encCfg, unpairB_pairB, sstepParts, h1, h2, h3]
theorem sstep_iter (P : List Instr) (cfg : Cfg) (t : ℕ) :
    sstep^[t] (encCfg P cfg) = encCfg P ((step P)^[t] cfg) := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sstep_encCfg, ih]
theorem tail_length_le (s : List Bool) : s.tail.length ≤ s.length := by simp
theorem fetch_length (ps pc : List Bool) : (fetch ps pc).length ≤ ps.length :=
  (takeL_length _).trans (iter_length dropL dropL_length _ _)
theorem lookup_length (tb idx : List Bool) : (lookup tb idx).length ≤ tb.length :=
  (tail_length_le _).trans ((hd_length _).trans (iter_length dropN dropN_length _ _))
theorem fN1_length (I : List Bool) : (fN1 I).length ≤ I.length :=
  (hd_length _).trans ((dropN_length _).trans ((dropN_length _).trans (dropN_length _)))
theorem fN2_length (I : List Bool) : (fN2 I).length ≤ I.length :=
  (hd_length _).trans ((dropN_length _).trans ((dropN_length _).trans
    ((dropN_length _).trans (dropN_length _))))
theorem fTb_length (I : List Bool) : (fTb I).length ≤ I.length :=
  (dropN_length _).trans ((dropN_length _).trans ((dropN_length _).trans
    ((dropN_length _).trans (dropN_length _))))
theorem pcOut_length (ps pc st : List Bool) :
    (pcOut ps pc st).length ≤ pc.length + ps.length + 1 := by
  have h0 := fetch_length ps pc
  have h1 := fN1_length (fetch ps pc)
  have h2 := fN2_length (fetch ps pc)
  have h3 := (lookup_length (fTb (fetch ps pc)) st).trans (fTb_length _)
  unfold pcOut pcSel
  repeat' apply sel_length
  all_goals (try simp only [List.length_cons, List.length_nil]); omega
theorem stOut_length (ps pc st sk : List Bool) :
    (stOut ps pc st sk).length ≤ st.length + ps.length := by
  have h0 := fetch_length ps pc
  have h3 := fun idx => (lookup_length (fTb (fetch ps pc)) idx).trans (fTb_length _)
  have h4 := h3 st
  have h5 := h3 (mulU st (fW (fetch ps pc)) ++ hd (unpairB (splitK (fK (fetch ps pc)) sk)).1)
  unfold stOut stSel
  repeat' apply sel_length
  all_goals omega
theorem skOut_length (ps pc st sk : List Bool) :
    (skOut ps pc st sk).length ≤ sk.length + ps.length + 2 := by
  have h0 := fetch_length ps pc
  have h3 := (lookup_length (fTb (fetch ps pc)) st).trans (fTb_length _)
  obtain ⟨d', e1, e2⟩ := move_iter (fK (fetch ps pc)).length sk []
  have e3 : unpairB (splitK (fK (fetch ps pc)) sk) = (dropL^[(fK (fetch ps pc)).length] sk, d') := by
    rw [splitK, e1, unpairB_pairB]
  have h6 := popT_length (dropL^[(fK (fetch ps pc)).length] sk)
  unfold skOut skSel
  rw [e3]
  repeat' apply sel_length
  all_goals simp only [List.length_cons, List.length_nil, List.length_append] at *; omega
def smeasure (y : List Bool) : ℕ := 5 * (unpairB y).1.length + 7
theorem smeasure_sstep (y : List Bool) : smeasure (sstep y) ≤ smeasure y := by
  simp [smeasure, sstep, sstepParts, unpairB_pairB]
theorem sstep_length (y : List Bool) : (sstep y).length ≤ y.length + smeasure y := by
  have a1 := unpairB_length y
  have a2 := unpairB_length (unpairB y).2
  have a3 := unpairB_length (unpairB (unpairB y).2).2
  have b1 := pcOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1
  have b2 := stOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2
  have b3 := skOut_length (unpairB y).1 (unpairB (unpairB y).2).1
    (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2
  simp only [sstep, sstepParts, pairB_length, smeasure]
  omega
theorem smeasure_le (y : List Bool) : smeasure y ≤ 7 * y.length + 7 := by
  have a1 := unpairB_length y
  simp only [smeasure]
  omega
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Universal
def hNst (h : List Bool) : List Bool := (hd h).tail
def hPc (h : List Bool) : List Bool := hd (dropN h)
def hSt (h : List Bool) : List Bool := (hd (dropN (dropN h))).tail
def hKin (h : List Bool) : List Bool := (hd (dropN (dropN (dropN h)))).tail
def hKout (h : List Bool) : List Bool := (hd (dropN (dropN (dropN (dropN h))))).tail
def insK (kf new sk : List Bool) : List Bool :=
  sel (unpairB (splitK kf sk)).1 (unpairB (splitK kf sk)).2
    ((unpairB (splitK kf sk)).2 ++ (new ++ (unpairB (splitK kf sk)).1))
def inSyms (x w : List Bool) : List Bool := bump (spread x) ++ bump (bump (bump (spread w)))
def initS (cs x w : List Bool) : List Bool :=
  pairB (unpairB cs).1 (pairB (hPc (unpairB cs).2) (pairB (hSt (unpairB cs).2)
    (insK (hKin (unpairB cs).2) (inSyms x w) (blank (hNst (unpairB cs).2)))))
def haltedS (y : List Bool) : Bool := (unpairB (unpairB y).2).1.isEmpty
def stkS (y : List Bool) : List Bool := (unpairB (unpairB (unpairB y).2).2).2
def outOne (kout sk : List Bool) : Bool :=
  decide ((dropL^[kout.length] sk).take 4 = [true, true, false, false])
def V (p : List Bool × List Bool) : Bool :=
  decide (p.2.length ≤ (unpairB (unpairB p.1).2).2.length) &&
    (haltedS (sstep^[(unpairB (unpairB p.1).2).2.length]
      (initS (unpairB p.1).1 (unpairB (unpairB p.1).2).1 p.2)) &&
    outOne (hKout (unpairB (unpairB p.1).1).2)
      (stkS (sstep^[(unpairB (unpairB p.1).2).2.length]
        (initS (unpairB p.1).1 (unpairB (unpairB p.1).2).1 p.2))))
theorem getD_replicate_nil (n k : ℕ) : (List.replicate n ([] : List ℕ)).getD k [] = [] := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => cases k with
    | zero => simp [List.replicate_succ]
    | succ k => simpa [List.replicate_succ] using ih k
theorem insK_spec (k : ℕ) (l : List ℕ) (S : List (List ℕ)) :
    insK (un k) (encNs l) (encLL S) = encLL (S.set k (l ++ S.getD k [])) := by
  rw [insK, splitK_encLL, ins_spec]
theorem inSyms_spec (x w : List Bool) :
    inSyms x w = encNs ((x.map fun b => cond b 1 0) ++ w.map fun b => cond b 3 2) := by
  rw [inSyms, inX_spec, inW_spec, encNs_append]
theorem initS_spec (c : Code) (x w : List Bool) :
    initS (encCode c) x w =
      encCfg c.prog (c.init ((x.map fun b => cond b 1 0) ++ w.map fun b => cond b 3 2)) := by
  have h1 : hNst (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.nstk := by
    simp [hNst, un_succ]
  have h2 : hPc (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un (c.pc₀ + 1) := by
    simp [hPc]
  have h3 : hSt (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.state₀ := by
    simp [hSt, un_succ]
  have h4 : hKin (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]) = un c.kin := by
    simp [hKin, un_succ]
  simp only [initS, encCode, unpairB_pairB, h1, h2, h3, h4, blank_un, inSyms_spec, insK_spec,
    getD_replicate_nil, List.append_nil, encCfg, Code.init, encPc]
theorem haltedS_encCfg (P : List Instr) (cfg : Cfg) :
    haltedS (encCfg P cfg) = true ↔ cfg.pc = none := by
  obtain ⟨pc, v, S⟩ := cfg
  cases pc <;> simp [haltedS, encCfg, unpairB_pairB, encPc, un_succ]
theorem stkS_encCfg (P : List Instr) (cfg : Cfg) : stkS (encCfg P cfg) = encLL cfg.stk := by
  simp [stkS, encCfg, unpairB_pairB]
theorem outOne_spec (k : ℕ) (S : List (List ℕ)) :
    outOne (un k) (encLL S) = true ↔ S.getD k [] = [1] := by
  rw [outOne, un_length, dropL_iter_encLL, decide_eq_true_eq]
  induction S generalizing k with
  | nil => simp
  | cons a S ih =>
    cases k with
    | zero =>
      rcases a with _ | ⟨s, a⟩
      · simp [encLL_cons]
      · rcases s with _ | _ | s
        · simp [encLL_cons, encNs_cons, encN, un_succ]
        · rcases a with _ | ⟨s', a⟩
          · simp [encLL_cons, encNs_cons, encN, un_succ]
          · simp [encLL_cons, encNs_cons, encN, un_succ]
        · simp [encLL_cons, encNs_cons, encN, un_succ]
    | succ k => simpa using ih k
theorem V_spec (c : Code) (x w : List Bool) (t : ℕ) :
    V (pairB (encCode c) (pairB x (un t)), w) = true ↔
      (w.length ≤ t ∧ c.outputsWithin
        (x.map (fun b => cond b 1 0) ++ w.map (fun b => cond b 3 2)) t [1]) := by
  have h5 : hKout (unpairB (encCode c)).2 = un c.kout := by
    simp [hKout, encCode, unpairB_pairB, un_succ]
  simp only [V, unpairB_pairB, un_length, initS_spec, sstep_iter, h5, Bool.and_eq_true,
    decide_eq_true_eq, haltedS_encCfg, stkS_encCfg, outOne_spec, Code.outputsWithin, Code.run]
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Machines
open Turing
theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0
theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]
end pushes
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)
theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega
theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]
theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]
theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l
theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]
inductive TrK : Type
  | inp | tmp | out
  deriving DecidableEq
instance : Fintype TrK :=
  Fintype.ofList [.inp, .tmp, .out] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ Q : Type}
abbrev TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | .inp => Γ₀
  | .tmp => Q × Option Γ₀
  | .out => Γ₁
abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList
def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l
theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]
theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]
def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push .out (fun s => (o s).getD dd) next
      | none => next)
    next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push .tmp (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push .tmp (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop .tmp (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d
def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | .inp => l
  | .tmp => t
  | .out => u
theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .inp l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .tmp t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) .out u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]
theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .inp l := by
  funext k; cases k <;> simp [trSt]
theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .out u := by
  funext k; cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)
theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .tmp = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]
theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]
theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]
theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]
theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]
theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Universal
open PEqualNP.Library.Machines
def halfD (q : Bool) (_ : Bool) : Bool × Option Bool := (!q, if q then some true else none)
def half (u : List Bool) : List Bool := fstRun halfD (fun _ => none) false u
theorem halfD_run (q : Bool) (u : List Bool) :
    fstRun halfD (fun _ => none) q u = un ((u.length + (if q then 1 else 0)) / 2) := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons b l ih =>
    cases q
    · simp [fstRun, halfD, ih]
    · have e : (l.length + 1 + 1) / 2 = l.length / 2 + 1 := by omega
      simp [fstRun, halfD, ih, e, un_succ]
theorem half_eq (u : List Bool) : half u = un (u.length / 2) := by
  simp [half, halfD_run]
def lgStep (s : List Bool) : List Bool :=
  sel (unpairB s).2 s (pairB (true :: (unpairB s).1) (half (unpairB s).2))
def lgU (u : List Bool) : List Bool := (unpairB (lgStep^[u.length] (pairB [] u))).1
theorem size_half {r : ℕ} (hr : r ≠ 0) : Nat.size r = Nat.size (r / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (r / 2)
    omega
  · rw [Nat.succ_le_iff, Nat.lt_size]
    rcases Nat.eq_zero_or_pos (Nat.size (r / 2)) with h | h
    · rw [h]; simp; omega
    · have h1 : Nat.size (r / 2) - 1 < Nat.size (r / 2) := by omega
      rw [Nat.lt_size] at h1
      have h2 : 2 ^ Nat.size (r / 2) = 2 ^ (Nat.size (r / 2) - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      omega
theorem lgStep_zero (c : ℕ) : lgStep (pairB (un c) (un 0)) = pairB (un c) (un 0) := by
  simp [lgStep, unpairB_pairB, sel]
theorem lgStep_pos (c r : ℕ) (hr : r ≠ 0) :
    lgStep (pairB (un c) (un r)) = pairB (un (c + 1)) (un (r / 2)) := by
  have h : un r ≠ [] := by
    intro h
    exact hr (by simpa using congrArg List.length h)
  simp [lgStep, unpairB_pairB, sel, h, half_eq, un_succ]
theorem lgStep_iter (k : ℕ) : ∀ r c : ℕ, r < 2 ^ k →
    lgStep^[k] (pairB (un c) (un r)) = pairB (un (c + Nat.size r)) (un 0) := by
  induction k with
  | zero =>
    intro r c hr
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ k ih =>
    intro r c hr
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      rw [lgStep_zero]
      exact ih 0 c (Nat.pos_of_ne_zero (by positivity))
    · rw [lgStep_pos c r (by omega), ih (r / 2) (c + 1) (by rw [pow_succ] at hr; omega),
        size_half (by omega : r ≠ 0)]
      congr 2
      omega
theorem lgU_un (n : ℕ) : lgU (un n) = un (Nat.size n) := by
  have h := lgStep_iter n n 0 Nat.lt_two_pow_self
  rw [un_zero] at h
  simp [lgU, h, unpairB_pairB]
theorem un_length_eq (u : List Bool) (h : ∀ b ∈ u, b = true) : u = un u.length :=
  List.eq_replicate_iff.2 ⟨rfl, h⟩
theorem lgU_length (n : ℕ) : (lgU (un n)).length = Nat.size n := by
  rw [lgU_un, un_length]
def condC (y mu : List Bool) : Bool := decide (y.length ≤ (lgU (lgU mu)).length)
theorem condC_un (y : List Bool) (m : ℕ) :
    condC y (un m) = decide (y.length ≤ Nat.size (Nat.size m)) := by
  simp [condC, lgU_un]
def succD (carry : Bool) (b : Bool) : Bool × Option Bool :=
  if carry then (b, some (!b)) else (false, some b)
def succFin (carry : Bool) : Option Bool := if carry then some false else none
def succB (s : List Bool) : List Bool := fstRun succD succFin true s
def cand (j : ℕ) : List Bool := succB^[j] []
theorem succD_run_false (s : List Bool) : fstRun succD succFin false s = s := by
  induction s with
  | nil => rfl
  | cons b l ih => simp [fstRun, succD, ih]
theorem succB_nil : succB [] = [false] := rfl
theorem succB_false (r : List Bool) : succB (false :: r) = true :: r := by
  simp [succB, fstRun, succD, succD_run_false]
theorem succB_true (r : List Bool) : succB (true :: r) = false :: succB r := by
  simp [succB, fstRun, succD]
def idx : List Bool → ℕ
  | [] => 0
  | false :: r => 1 + 2 * idx r
  | true :: r => 2 + 2 * idx r
theorem idx_succB (s : List Bool) : idx (succB s) = idx s + 1 := by
  induction s with
  | nil => rfl
  | cons b r ih =>
    cases b
    · rw [succB_false]; simp [idx]; omega
    · rw [succB_true]; simp [idx, ih]; omega
theorem idx_cand (j : ℕ) : idx (cand j) = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cand, Function.iterate_succ_apply', ← cand, idx_succB, ih]
theorem idx_inj : ∀ s t : List Bool, idx s = idx t → s = t
  | [], [], _ => rfl
  | [], false :: _, h => by simp [idx] at h; omega
  | [], true :: _, h => by simp [idx] at h; omega
  | false :: _, [], h => by simp [idx] at h
  | true :: _, [], h => by simp [idx] at h
  | false :: r, false :: r', h => by
    have := idx_inj r r' (by simp [idx] at h; omega)
    rw [this]
  | true :: r, true :: r', h => by
    have := idx_inj r r' (by simp [idx] at h; omega)
    rw [this]
  | false :: _, true :: _, h => by simp [idx] at h; omega
  | true :: _, false :: _, h => by simp [idx] at h; omega
theorem cand_idx (s : List Bool) : cand (idx s) = s := idx_inj _ _ (idx_cand _)
theorem idx_bound (s : List Bool) : idx s + 2 ≤ 2 ^ (s.length + 1) := by
  induction s with
  | nil => simp [idx]
  | cons b r ih =>
    have e : 2 ^ ((b :: r).length + 1) = 2 * 2 ^ (r.length + 1) := by
      rw [List.length_cons, pow_succ, Nat.mul_comm]
    cases b <;> simp only [idx] <;> omega
theorem idx_lt_of_length_le {s : List Bool} {b : ℕ} (h : s.length ≤ b) :
    idx s + 2 ≤ 2 ^ (b + 1) :=
  (idx_bound s).trans (Nat.pow_le_pow_right (by omega) (by omega))
def bflag (b : Bool) : List Bool := if b then [true] else []
theorem bflag_eq_nil (b : Bool) : bflag b = [] ↔ b = false := by
  cases b <;> simp [bflag]
def srchStep (s : List Bool) : List Bool :=
  pairB (unpairB s).1 (pairB (succB (unpairB (unpairB s).2).1)
    ((unpairB (unpairB s).2).2 ++ bflag (V ((unpairB s).1, (unpairB (unpairB s).2).1))))
def srch (F n : List Bool) : List Bool :=
  (unpairB (unpairB (srchStep^[n.length] (pairB F (pairB [] [])))).2).2
theorem srchStep_pair (F c fl : List Bool) :
    srchStep (pairB F (pairB c fl)) = pairB F (pairB (succB c) (fl ++ bflag (V (F, c)))) := by
  simp [srchStep, unpairB_pairB]
theorem srchStep_iter (F : List Bool) (k : ℕ) : ∀ c fl : List Bool, ∃ fl' : List Bool,
    srchStep^[k] (pairB F (pairB c fl)) = pairB F (pairB (succB^[k] c) fl') ∧
      (fl' = [] ↔ fl = [] ∧ ∀ j < k, V (F, succB^[j] c) = false) := by
  induction k with
  | zero => intro c fl; exact ⟨fl, rfl, by simp⟩
  | succ k ih =>
    intro c fl
    obtain ⟨fl', h1, h2⟩ := ih (succB c) (fl ++ bflag (V (F, c)))
    refine ⟨fl', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, srchStep_pair, h1, Function.iterate_succ_apply]
    · rw [h2, List.append_eq_nil_iff, bflag_eq_nil, Nat.forall_lt_succ_left, and_assoc]
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
theorem srch_eq_nil (F n : List Bool) :
    srch F n = [] ↔ ∀ j < n.length, V (F, cand j) = false := by
  obtain ⟨fl', h1, h2⟩ := srchStep_iter F n.length [] []
  rw [srch, h1]
  simpa [unpairB_pairB, cand] using h2
def csOf (z : List Bool) : List Bool := (unpairB z).1
def muOf (z : List Bool) : List Bool := (unpairB (unpairB z).2).2
def y0Of (z : List Bool) : List Bool := pairB (unpairB z).1 (pairB (unpairB (unpairB z).2).1 [])
def RD (p : List Bool × List Bool) : Bool :=
  (!condC (y0Of p.1) (muOf p.1) &&
      V (pairB (csOf p.1) (pairB (p.1 ++ [true]) (unpairB p.2).2), (unpairB p.2).1)) ||
    (condC (y0Of p.1) (muOf p.1) && (!condC (y0Of p.1) (muOf p.1).tail &&
      (srch (pairB (csOf p.1) (pairB (y0Of p.1) (lgU (muOf p.1))))
        (muOf p.1 ++ (muOf p.1 ++ (muOf p.1 ++ muOf p.1)))).isEmpty))
def DLang : Language Bool :=
  {z | ∃ w : List Bool, w.length ≤ 2 ^ (z.length ^ 2) + 2 ∧ RD (z, w) = true}
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.SearchHelpers
open PEqualNP.Search
theorem bits_injective : Function.Injective Nat.bits := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]
theorem digits_append_inj : ∀ (ds ds' : List Bool) (b b' : Bool) (r r' : List Bool),
    (ds.flatMap fun d => [true, d]) ++ (false :: b :: r) =
      (ds'.flatMap fun d => [true, d]) ++ (false :: b' :: r') →
    ds = ds' ∧ b = b' ∧ r = r' := by
  intro ds
  induction ds with
  | nil =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp_all
    | cons d ds' => simp at h
  | cons d ds ih =>
    intro ds' b b' r r' h
    cases ds' with
    | nil => simp at h
    | cons d' ds' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hd, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih ds' b b' r r' h
      exact ⟨by rw [hd, h1], h2, h3⟩
theorem literal_append_inj (l l' : Literal) (r r' : List Bool)
    (h : encodeLiteral l ++ r = encodeLiteral l' ++ r') : l = l' ∧ r = r' := by
  obtain ⟨i, b⟩ := l
  obtain ⟨i', b'⟩ := l'
  simp only [encodeLiteral, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq, true_and] at h
  obtain ⟨hb, h⟩ := h
  obtain ⟨h1, -, h3⟩ := digits_append_inj _ _ true true r r' h
  exact ⟨by rw [bits_injective h1, hb], h3⟩
theorem encodeLiteral_head (l : Literal) (r : List Bool) :
    ∃ t, encodeLiteral l ++ r = true :: t := ⟨_, rfl⟩
theorem clause_append_inj : ∀ (c c' : Clause) (r r' : List Bool),
    encodeClause c ++ r = encodeClause c' ++ r' → c = c' ∧ r = r' := by
  intro c
  induction c with
  | nil =>
    intro c' r r' h
    cases c' with
    | nil => simpa [encodeClause] using h
    | cons l' c' =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l' (c'.flatMap encodeLiteral ++ [false, false] ++ r')
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
  | cons l c ih =>
    intro c' r r' h
    cases c' with
    | nil =>
      exfalso
      obtain ⟨t, ht⟩ := encodeLiteral_head l (c.flatMap encodeLiteral ++ [false, false] ++ r)
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h ht
      rw [ht] at h
      simp at h
    | cons l' c' =>
      simp only [encodeClause, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := literal_append_inj l l' _ _ h
      have := ih c' r r' (by simpa [encodeClause, List.append_assoc] using h2)
      exact ⟨by rw [h1, this.1], this.2⟩
theorem encodeCNF_injective : Function.Injective encodeCNF := by
  intro φ
  induction φ with
  | nil =>
    intro φ' h
    cases φ' with
    | nil => rfl
    | cons c φ' => simp [encodeCNF, encodeClause] at h
  | cons c φ ih =>
    intro φ' h
    cases φ' with
    | nil => simp [encodeCNF, encodeClause] at h
    | cons c' φ' =>
      simp only [encodeCNF, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := clause_append_inj c c' _ _ h
      rw [h1, ih h2]
end PEqualNP.Library.SearchHelpers
end
section
namespace PEqualNP.Library.SearchHelpers.SatV
open PEqualNP.Search PEqualNP.Library.Universal
def headI : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | true :: d :: r => true :: d :: headI r
  | false :: d :: _ => [false, d]
def dropI : List Bool → List Bool
  | [] => []
  | [_] => []
  | true :: _ :: r => dropI r
  | false :: _ :: r => r
def polB : List Bool → Bool
  | _ :: b :: _ => b
  | _ => false
def isEnd : List Bool → Bool
  | false :: false :: _ => true
  | _ => false
def vcode (i : ℕ) : List Bool := (i.bits.flatMap fun d => [true, d]) ++ [false, true]
inductive WS : Type
  | a | b | c | d | abT | abF | cT | cF | dead
  deriving DecidableEq
instance : Fintype WS :=
  ⟨{.a, .b, .c, .d, .abT, .abF, .cT, .cF, .dead}, fun q => by cases q <;> simp⟩
def wfD : WS → Bool → WS
  | .a, true => .abT
  | .a, false => .abF
  | .b, true => .abT
  | .b, false => .abF
  | .abT, _ => .c
  | .abF, false => .a
  | .abF, true => .dead
  | .c, true => .cT
  | .c, false => .cF
  | .d, true => .cT
  | .d, false => .dead
  | .cT, true => .c
  | .cT, false => .d
  | .cF, true => .b
  | .cF, false => .dead
  | .dead, _ => .dead
def wfB (x : List Bool) : Bool := decide (x.foldl wfD .a = .a)
def memStep (s : List Bool) : List Bool :=
  pairB (unpairB s).1 (pairB (dropI (unpairB (unpairB s).2).1)
    ((unpairB (unpairB s).2).2 ++
      bflag (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))))
def memB (c w : List Bool) : Bool :=
  !(unpairB (unpairB (memStep^[w.length] (pairB c (pairB w [])))).2).2.isEmpty
def litB (it w : List Bool) : Bool :=
  (memB it.tail.tail w && polB it) || (!memB it.tail.tail w && !polB it)
def stW (s : List Bool) : List Bool := (unpairB s).1
def stR (s : List Bool) : List Bool := (unpairB (unpairB s).2).1
def stC (s : List Bool) : List Bool := (unpairB (unpairB (unpairB s).2).2).1
def stB (s : List Bool) : List Bool := (unpairB (unpairB (unpairB s).2).2).2
def evStep (s : List Bool) : List Bool :=
  pairB (stW s) (pairB (dropI (stR s))
    (sel (bflag (isEnd (stR s)))
      (pairB (stC s ++ bflag (litB (headI (stR s)) (stW s))) (stB s))
      (pairB [] (stB s ++ bflag (stC s).isEmpty))))
def evalB (x w : List Bool) : Bool :=
  (stB (evStep^[x.length] (pairB w (pairB x (pairB [] []))))).isEmpty
def SV (p : List Bool × List Bool) : Bool := wfB p.1 && evalB p.1 p.2
end PEqualNP.Library.SearchHelpers.SatV
end
section
namespace PEqualNP.Library.SearchHelpers.SatV
open PEqualNP.Search PEqualNP.Library.Universal PEqualNP.Library.Machines
theorem headI_dropI : ∀ s : List Bool, headI s ++ dropI s = s
  | [] => rfl
  | [_] => rfl
  | true :: d :: r => by simp [headI, dropI, headI_dropI r]
  | false :: d :: r => by simp [headI, dropI]
theorem dropI_length (s : List Bool) : (dropI s).length ≤ s.length := by
  have h := congrArg List.length (headI_dropI s)
  simp only [List.length_append] at h
  omega
theorem headI_digits (ds : List Bool) (b : Bool) (r : List Bool) :
    headI ((ds.flatMap fun d => [true, d]) ++ false :: b :: r) =
      (ds.flatMap fun d => [true, d]) ++ [false, b] := by
  induction ds with
  | nil => simp [headI]
  | cons d ds ih => simpa [headI] using ih
theorem dropI_digits (ds : List Bool) (b : Bool) (r : List Bool) :
    dropI ((ds.flatMap fun d => [true, d]) ++ false :: b :: r) = r := by
  induction ds with
  | nil => simp [dropI]
  | cons d ds ih => simpa [dropI] using ih
theorem headI_vcode (i : ℕ) (r : List Bool) : headI (vcode i ++ r) = vcode i := by
  simpa [vcode] using headI_digits i.bits true r
theorem dropI_vcode (i : ℕ) (r : List Bool) : dropI (vcode i ++ r) = r := by
  simpa [vcode] using dropI_digits i.bits true r
theorem encodeLiteral_eq (l : Literal) : encodeLiteral l = true :: l.2 :: vcode l.1 := by
  simp [encodeLiteral, vcode]
theorem headI_lit (l : Literal) (r : List Bool) :
    headI (encodeLiteral l ++ r) = encodeLiteral l := by
  simp [encodeLiteral_eq, headI, headI_vcode]
theorem dropI_lit (l : Literal) (r : List Bool) : dropI (encodeLiteral l ++ r) = r := by
  simp [encodeLiteral_eq, dropI, dropI_vcode]
theorem vcode_ne_nil (i : ℕ) : vcode i ≠ [] := by simp [vcode]
theorem vcode_length_pos (i : ℕ) : 1 ≤ (vcode i).length := by simp [vcode]
theorem vcode_injective : Function.Injective vcode := by
  intro i j h
  have h' : (i.bits.flatMap fun d => [true, d]) ++ (false :: true :: []) =
      (j.bits.flatMap fun d => [true, d]) ++ (false :: true :: []) := h
  exact bits_injective (digits_append_inj _ _ true true [] [] h').1
theorem vcode_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    vcode (Nat.bit b n) = true :: b :: vcode n := by
  simp [vcode, Nat.bits_append_bit n b h]
theorem vcode_zero : vcode 0 = [false, true] := by simp [vcode]
theorem bflag_length (b : Bool) : (bflag b).length ≤ 1 := by cases b <;> simp [bflag]
theorem memStep_length (s : List Bool) : (memStep s).length ≤ s.length + 3 := by
  have h1 := unpairB_length s
  have h2 := unpairB_length (unpairB s).2
  have h3 := dropI_length (unpairB (unpairB s).2).1
  have h4 := bflag_length (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))
  simp only [memStep, pairB_length, List.length_append]
  omega
theorem evStep_length (s : List Bool) : (evStep s).length ≤ s.length + 5 := by
  have h1 := unpairB_length s
  have h2 := unpairB_length (unpairB s).2
  have h3 := unpairB_length (unpairB (unpairB s).2).2
  have h4 := dropI_length (stR s)
  have h5 := bflag_length (litB (headI (stR s)) (stW s))
  have h6 := bflag_length (stC s).isEmpty
  have h7 := sel_length (bflag (isEnd (stR s)))
    (pairB (stC s ++ bflag (litB (headI (stR s)) (stW s))) (stB s))
    (pairB [] (stB s ++ bflag (stC s).isEmpty)) (2 * (stC s).length + (stB s).length + 3)
    (by simp only [pairB_length, List.length_append]; omega)
    (by simp only [pairB_length, List.length_append, List.length_nil]; omega)
  simp only [evStep, pairB_length]
  simp only [stW, stR, stC, stB] at h4 h7 ⊢
  omega
theorem memStep_pair (c r fl : List Bool) :
    memStep (pairB c (pairB r fl)) =
      pairB c (pairB (dropI r) (fl ++ bflag (decide (headI r = c)))) := by
  simp [memStep, unpairB_pairB]
theorem memStep_iter (c : List Bool) (k : ℕ) : ∀ r fl : List Bool, ∃ fl' : List Bool,
    memStep^[k] (pairB c (pairB r fl)) = pairB c (pairB (dropI^[k] r) fl') ∧
      (fl' = [] ↔ fl = [] ∧ ∀ j < k, headI (dropI^[j] r) ≠ c) := by
  induction k with
  | zero => intro r fl; exact ⟨fl, rfl, by simp⟩
  | succ k ih =>
    intro r fl
    obtain ⟨fl', h1, h2⟩ := ih (dropI r) (fl ++ bflag (decide (headI r = c)))
    refine ⟨fl', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, memStep_pair, h1, Function.iterate_succ_apply]
    · rw [h2, List.append_eq_nil_iff, bflag_eq_nil, Nat.forall_lt_succ_left, and_assoc]
      simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
        decide_eq_false_iff_not]
theorem memB_iff (c w : List Bool) :
    memB c w = true ↔ ∃ j < w.length, headI (dropI^[j] w) = c := by
  obtain ⟨fl', h1, h2⟩ := memStep_iter c w.length w []
  rw [memB, h1]
  simp only [unpairB_pairB, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, h2, true_and,
    not_forall, not_not, exists_prop]
def asg (w : List Bool) : Assignment := fun i => memB (vcode i) w
theorem litB_lit (l : Literal) (w : List Bool) :
    litB (encodeLiteral l) w = Literal.eval (asg w) l := by
  obtain ⟨i, b⟩ := l
  simp only [litB, encodeLiteral_eq, List.tail_cons, polB, Literal.eval, asg]
  cases memB (vcode i) w <;> cases b <;> rfl
theorem isEnd_lit (l : Literal) (r : List Bool) : isEnd (encodeLiteral l ++ r) = false := by
  simp [encodeLiteral_eq, isEnd]
theorem evStep_lit (w : List Bool) (l : Literal) (r cl bad : List Bool) :
    evStep (pairB w (pairB (encodeLiteral l ++ r) (pairB cl bad))) =
      pairB w (pairB r (pairB (cl ++ bflag (Literal.eval (asg w) l)) bad)) := by
  simp [evStep, stW, stR, stC, stB, unpairB_pairB, isEnd_lit, headI_lit, dropI_lit, litB_lit,
    bflag]
theorem evStep_end (w r cl bad : List Bool) :
    evStep (pairB w (pairB (false :: false :: r) (pairB cl bad))) =
      pairB w (pairB r (pairB [] (bad ++ bflag cl.isEmpty))) := by
  simp [evStep, stW, stR, stC, stB, unpairB_pairB, isEnd, dropI, bflag]
theorem evStep_nil (w cl bad : List Bool) :
    evStep (pairB w (pairB [] (pairB cl bad))) =
      pairB w (pairB [] (pairB (cl ++ bflag (litB [] w)) bad)) := by
  simp [evStep, stW, stR, stC, stB, unpairB_pairB, isEnd, dropI, headI, bflag]
theorem evStep_nil_iter (w bad : List Bool) (k : ℕ) : ∀ cl : List Bool, ∃ cl' : List Bool,
    evStep^[k] (pairB w (pairB [] (pairB cl bad))) = pairB w (pairB [] (pairB cl' bad)) := by
  induction k with
  | zero => intro cl; exact ⟨cl, rfl⟩
  | succ k ih =>
    intro cl
    obtain ⟨cl', h⟩ := ih (cl ++ bflag (litB [] w))
    exact ⟨cl', by rw [Function.iterate_succ_apply, evStep_nil, h]⟩
theorem evStep_clause (w : List Bool) : ∀ (c : Clause) (r cl bad : List Bool),
    ∃ bad' : List Bool,
      evStep^[c.length + 1] (pairB w (pairB (encodeClause c ++ r) (pairB cl bad))) =
        pairB w (pairB r (pairB [] bad')) ∧
      (bad' = [] ↔ bad = [] ∧ (cl ≠ [] ∨ Clause.eval (asg w) c = true)) := by
  intro c
  induction c with
  | nil =>
    intro r cl bad
    refine ⟨bad ++ bflag cl.isEmpty, ?_, ?_⟩
    · simp [encodeClause, evStep_end]
    · simp [bflag_eq_nil, Clause.eval]
  | cons l c ih =>
    intro r cl bad
    obtain ⟨bad', h1, h2⟩ := ih r (cl ++ bflag (Literal.eval (asg w) l)) bad
    refine ⟨bad', ?_, ?_⟩
    · have e : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
        simp [encodeClause]
      rw [List.length_cons, Function.iterate_succ_apply, e, evStep_lit, h1]
    · rw [h2]
      simp only [ne_eq, List.append_eq_nil_iff, bflag_eq_nil, Clause.eval, List.any_cons,
        Bool.or_eq_true]
      cases Literal.eval (asg w) l <;> simp
def nIt : CNF → ℕ
  | [] => 0
  | c :: φ => nIt φ + (c.length + 1)
theorem evStep_cnf (w : List Bool) : ∀ (φ : CNF) (bad : List Bool), ∃ bad' : List Bool,
    evStep^[nIt φ] (pairB w (pairB (encodeCNF φ) (pairB [] bad))) =
        pairB w (pairB [] (pairB [] bad')) ∧
      (bad' = [] ↔ bad = [] ∧ CNF.eval (asg w) φ = true) := by
  intro φ
  induction φ with
  | nil => intro bad; exact ⟨bad, rfl, by simp [CNF.eval]⟩
  | cons c φ ih =>
    intro bad
    obtain ⟨bad1, h1, h2⟩ := evStep_clause w c (encodeCNF φ) [] bad
    obtain ⟨bad', h3, h4⟩ := ih bad1
    refine ⟨bad', ?_, ?_⟩
    · have e : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by simp [encodeCNF]
      rw [nIt, Function.iterate_add_apply, e, h1, h3]
    · rw [h4, h2]
      simp [CNF.eval, and_assoc]
theorem length_le_flatMap_lit (c : Clause) : c.length ≤ (c.flatMap encodeLiteral).length := by
  induction c with
  | nil => simp
  | cons l c ih => simp [encodeLiteral_eq]; omega
theorem nIt_le (φ : CNF) : nIt φ ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [nIt]
  | cons c φ ih =>
    have := length_le_flatMap_lit c
    simp only [nIt, encodeCNF, encodeClause, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega
theorem evalB_enc (φ : CNF) (w : List Bool) :
    evalB (encodeCNF φ) w = CNF.eval (asg w) φ := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (nIt_le φ)
  obtain ⟨bad', h1, h2⟩ := evStep_cnf w φ []
  obtain ⟨cl', h3⟩ := evStep_nil_iter w bad' e []
  rw [evalB, he, Function.iterate_add_apply, h1, h3]
  simp only [stB, unpairB_pairB]
  rw [Bool.eq_iff_iff, List.isEmpty_iff, h2]
  simp
theorem foldl_dead (s : List Bool) : s.foldl wfD .dead = .dead := by
  induction s with
  | nil => rfl
  | cons x s ih => simpa [wfD] using ih
theorem foldl_vcode (n : ℕ) : ∀ r : List Bool,
    (vcode n ++ r).foldl wfD .c = r.foldl wfD .b ∧
      (n ≠ 0 → (vcode n ++ r).foldl wfD .d = r.foldl wfD .b) := by
  induction n using Nat.binaryRec' with
  | zero => intro r; simp [vcode_zero, wfD]
  | bit b n h ih =>
    intro r
    obtain ⟨ih1, ih2⟩ := ih r
    rw [vcode_bit b n h]
    cases b
    · have hn : n ≠ 0 := fun h0 => by simpa using h h0
      simp [wfD, ih2 hn]
    · simp [wfD, ih1]
theorem foldl_lit (l : Literal) (r : List Bool) :
    (encodeLiteral l ++ r).foldl wfD .a = r.foldl wfD .b ∧
      (encodeLiteral l ++ r).foldl wfD .b = r.foldl wfD .b := by
  simp [encodeLiteral_eq, wfD, (foldl_vcode l.1 r).1]
theorem foldl_clause (c : Clause) (r : List Bool) :
    (encodeClause c ++ r).foldl wfD .a = r.foldl wfD .a ∧
      (encodeClause c ++ r).foldl wfD .b = r.foldl wfD .a := by
  induction c with
  | nil => simp [encodeClause, wfD]
  | cons l c ih =>
    have e : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
      simp [encodeClause]
    rw [e, (foldl_lit l _).1, (foldl_lit l _).2, ih.2]
    exact ⟨rfl, rfl⟩
theorem foldl_cnf (φ : CNF) : (encodeCNF φ).foldl wfD .a = .a := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have e : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by simp [encodeCNF]
    rw [e, (foldl_clause c _).1, ih]
def Good : WS → List Bool → Prop
  | .a, s => ∃ φ : CNF, s = encodeCNF φ
  | .b, s => ∃ (c : Clause) (φ : CNF), s = encodeClause c ++ encodeCNF φ
  | .c, s => ∃ (n : ℕ) (c : Clause) (φ : CNF), s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | .d, s => ∃ (n : ℕ) (c : Clause) (φ : CNF),
      n ≠ 0 ∧ s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | _, _ => True
theorem enc_cons_cons (n : ℕ) (p : Bool) (c : Clause) (φ : CNF) :
    true :: p :: (vcode n ++ (encodeClause c ++ encodeCNF φ)) =
      encodeClause ((n, p) :: c) ++ encodeCNF φ := by
  simp [encodeClause, encodeLiteral_eq]
theorem good_of_accept : ∀ (s : List Bool) (q : WS), s.foldl wfD q = .a → Good q s
  | [], q, h => by
    cases q <;> first | trivial | exact ⟨[], rfl⟩
  | [x], q, h => by
    cases q <;> first | trivial | (cases x <;> simp [wfD] at h)
  | x :: y :: r, q, h => by
    have ih := good_of_accept r
    cases q
    case abT | abF | cT | cF | dead => trivial
    case a =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[] :: φ, by simp [encodeCNF, encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨((n, y) :: c) :: φ, by rw [enc_cons_cons]; simp [encodeCNF]⟩
    case b =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[], φ, by simp [encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨(n, y) :: c, φ, enc_cons_cons _ _ _ _⟩
    case c =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · obtain ⟨c, φ, rfl⟩ := ih _ h
        exact ⟨0, c, φ, by simp [vcode_zero]⟩
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩
    case d =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by simp [hn],
          by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by simp,
          by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩
theorem wfB_iff (x : List Bool) : wfB x = true ↔ ∃ φ : CNF, encodeCNF φ = x := by
  rw [wfB, decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := good_of_accept x .a h
    exact ⟨φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact foldl_cnf φ
theorem wfB_eq_fstRun (x : List Bool) :
    bflag (wfB x) =
      fstRun (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
        (fun q => if q = WS.a then some true else none) WS.a x := by
  have key : ∀ (s : List Bool) (q : WS),
      fstRun (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
        (fun q => if q = WS.a then some true else none) q s =
      bflag (decide (s.foldl wfD q = .a)) := by
    intro s
    induction s with
    | nil => intro q; by_cases hq : q = .a <;> simp [fstRun, bflag, hq]
    | cons a s ih =>
      intro q
      simp only [fstRun, Option.toList_none, List.nil_append, List.foldl_cons]
      exact ih _
  rw [key, wfB]
theorem SV_iff (x w : List Bool) :
    SV (x, w) = true ↔ ∃ φ : CNF, encodeCNF φ = x ∧ CNF.eval (asg w) φ = true := by
  simp only [SV, Bool.and_eq_true, wfB_iff]
  constructor
  · rintro ⟨⟨φ, rfl⟩, h⟩
    exact ⟨φ, rfl, by rw [← evalB_enc]; exact h⟩
  · rintro ⟨φ, rfl, h⟩
    exact ⟨⟨φ, rfl⟩, by rw [evalB_enc]; exact h⟩
theorem dropI_iter_nil (j : ℕ) : dropI^[j] [] = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih
theorem dropI_iter_codes (j : ℕ) : ∀ vs : List ℕ,
    dropI^[j] (vs.flatMap vcode) = (vs.drop j).flatMap vcode := by
  induction j with
  | zero => intro vs; rfl
  | succ j ih =>
    intro vs
    cases vs with
    | nil => simpa using dropI_iter_nil (j + 1)
    | cons v vs =>
      rw [Function.iterate_succ_apply, List.flatMap_cons, dropI_vcode, ih]
      rfl
theorem length_le_flatMap_vcode (vs : List ℕ) : vs.length ≤ (vs.flatMap vcode).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := vcode_length_pos v
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega
theorem asg_codes (vs : List ℕ) (i : ℕ) : asg (vs.flatMap vcode) i = true ↔ i ∈ vs := by
  rw [asg, memB_iff]
  constructor
  · rintro ⟨j, -, h⟩
    rw [dropI_iter_codes] at h
    cases hd : vs.drop j with
    | nil =>
      rw [hd] at h
      exact absurd h.symm (vcode_ne_nil i)
    | cons v t =>
      rw [hd, List.flatMap_cons, headI_vcode] at h
      have hv : v ∈ vs.drop j := by rw [hd]; exact List.mem_cons_self
      rw [← vcode_injective h]
      exact List.mem_of_mem_drop hv
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    refine ⟨j, lt_of_lt_of_le hj (length_le_flatMap_vcode vs), ?_⟩
    rw [dropI_iter_codes, List.drop_eq_getElem_cons hj, List.flatMap_cons, headI_vcode]
def trueVars (σ : Assignment) (φ : CNF) : List ℕ :=
  ((φ.flatMap id).map Prod.fst).filter σ
def wit (σ : Assignment) (φ : CNF) : List Bool := (trueVars σ φ).flatMap vcode
theorem length_filter_flatMap {α : Type} (p : α → Bool) (f : α → List Bool) (l : List α) :
    ((l.filter p).flatMap f).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.flatMap_cons, List.length_append]; omega
    · simp only [List.flatMap_cons, List.length_append]; omega
theorem length_codes_clause (c : Clause) :
    ((c.map Prod.fst).flatMap vcode).length ≤ (c.flatMap encodeLiteral).length := by
  induction c with
  | nil => simp
  | cons l c ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, encodeLiteral_eq,
      List.length_cons]
    omega
theorem length_codes_cnf (φ : CNF) :
    (((φ.flatMap id).map Prod.fst).flatMap vcode).length ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [encodeCNF]
  | cons c φ ih =>
    have := length_codes_clause c
    simp only [List.flatMap_cons, id_eq, List.map_append, List.flatMap_append,
      List.length_append, encodeCNF, encodeClause, List.length_cons, List.length_nil] at ih ⊢
    omega
theorem wit_length (σ : Assignment) (φ : CNF) : (wit σ φ).length ≤ (encodeCNF φ).length :=
  (length_filter_flatMap _ _ _).trans (length_codes_cnf φ)
theorem eval_wit (σ : Assignment) (φ : CNF) :
    CNF.eval (asg (wit σ φ)) φ = CNF.eval σ φ := by
  have key : ∀ c ∈ φ, ∀ l ∈ c, Literal.eval (asg (wit σ φ)) l = Literal.eval σ l := by
    intro c hc l hl
    have hmem : l.1 ∈ (φ.flatMap id).map Prod.fst :=
      List.mem_map.2 ⟨l, List.mem_flatMap.2 ⟨c, hc, hl⟩, rfl⟩
    have : asg (wit σ φ) l.1 = σ l.1 := by
      rw [Bool.eq_iff_iff, wit, asg_codes, trueVars, List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩
    simp [Literal.eval, this]
  rw [Bool.eq_iff_iff]
  simp only [CNF.eval, Clause.eval, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h c hc
    exact ⟨l, hl, by rw [← key c hc l hl]; exact hv⟩
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h c hc
    exact ⟨l, hl, by rw [key c hc l hl]; exact hv⟩
theorem SV_spec (x : List Bool) :
    x ∈ PEqualNP.Search.SAT ↔ ∃ w : List Bool, w.length ≤ x.length ∧ SV (x, w) = true := by
  constructor
  · rintro ⟨φ, rfl, σ, hσ⟩
    exact ⟨wit σ φ, wit_length σ φ, (SV_iff _ _).2 ⟨φ, rfl, by rw [eval_wit]; exact hσ⟩⟩
  · rintro ⟨w, -, h⟩
    obtain ⟨φ, hφ, hv⟩ := (SV_iff _ _).1 h
    exact ⟨φ, hφ, asg w, hv⟩
theorem SAT_in_NP_of (h : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    Computability.encodeBool SV) : PEqualNP.Search.SAT ∈ PEqualNP.Library.NP := by
  refine ⟨{p | SV p = true}, Polynomial.X, ⟨SV, fun _ => Iff.rfl, h⟩, fun x => ?_⟩
  rw [SV_spec]
  simp
end PEqualNP.Library.SearchHelpers.SatV
end
section
namespace PEqualNP.Library.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]
theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]
end update
variable (M1 M2 : FinTM2)
abbrev CK : Type := Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k
abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))
def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))
def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }
variable {M1 M2}
def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []
def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k
theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl
theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl
def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩
def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩
theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))
theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)
def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]
theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _
theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]
theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]
theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]
theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]
theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp
theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp
theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp
theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl
theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl
theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl
theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
variable {Γ₀ Γ₁ : Type}
abbrev FΓ (Γ₀ Γ₁ : Type) : Option Bool → Type
  | some false => Γ₀
  | none => Option Γ₀
  | some true => Γ₁
def fmProg (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push none (fun s => s) (.goto fun _ => false))
        (.goto fun _ => true))
  | true =>
    .pop none (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.branch (fun s => (s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s => (s.bind φ).getD dd) (.goto fun _ => true)
            | none => .goto fun _ => true)
          (.goto fun _ => true))
        .halt)
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := Option Bool
  k₀ := some false
  k₁ := some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main := false
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := fmProg φ d
def fst3 (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some false) l) none t) (some true) u
theorem fst3_fst (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some false) = l := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem fst3_snd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u none = t := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem fst3_thd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some true) = u := by
  unfold fst3
  rw [Function.update_self]
theorem fst3_set_fst (l l' : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) (some false) l' = fst3 l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem fst3_set_snd (l : List Γ₀) (t t' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) none t' = fst3 l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem fst3_set_thd (l : List Γ₀) (t : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (fst3 l t u) (some true) u' = fst3 l t u' :=
  Function.update_idem _ _ _
theorem fst3_start (l : List Γ₀) :
    (fst3 l [] [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some false) l := by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem fst3_end (u : List Γ₁) :
    (fst3 [] [] u : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some true) u := by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem fmA_cons (b : Option Γ₀) (x : Γ₀) (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some false, some x, fst3 l (some x :: t) u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  rw [fst3_set_fst, fst3_snd, fst3_set_snd]
theorem fmA_nil (b : Option Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 [] t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, none, fst3 [] t u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [fst3_set_fst]
theorem fmB_cons (hd : d = none → ∀ x, φ x = none) (b : Option Γ₀) (x : Γ₀)
    (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] (some x :: t) u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, some x, fst3 [] t ((φ x).toList ++ u)⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_cons, List.tail_cons, Option.join_some, Option.isSome_some,
    Bool.cond_true, Option.bind_some]
  rw [fst3_set_snd]
  cases hφ : φ x with
  | none => simp
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]
theorem fmB_nil (b : Option Γ₀) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] [] u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨none, none, fst3 [] [] u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]
theorem fmLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Option Γ₀)) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length + 1]
          (some (⟨some false, b, fst3 l t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, none, fst3 [] (l.reverse.map some ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact fmA_nil φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some false, some x, fst3 l (some x :: t) u⟩ := fmA_cons φ d b x l t u
    rw [e, ih]
    simp
theorem fmLoopB (hd : d = none → ∀ x, φ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length + 1]
          (some (⟨some true, b, fst3 [] (t.map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨none, none, fst3 [] [] ((t.filterMap φ).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact fmB_nil φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some true, b, fst3 [] ((x :: t).map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, some x, fst3 [] (t.map some) ((φ x).toList ++ u)⟩ :=
      fmB_cons φ d hd b x (t.map some) u
    rw [e, ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd : d = none → ∀ x, φ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
        (some (initList (fm φ d) l)) = some (haltList (fm φ d) (l.filterMap φ)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some c)) (initList_eq (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some (⟨some false, none, Function.update (fun _ => []) (some false) l⟩ : FCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some true) (l.filterMap φ)⟩ : FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply, ← fst3_start, fmLoopA, ← fst3_end]
  have := fmLoopB φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this
theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := fm φ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := fm_run φ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (fmProg φ d)))^[(ea a).length + 1 +
            ((ea a).length + 1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance : Fintype TPK :=
  Fintype.ofList [.inp, .t1, .t2, .t3, .out] (fun x => by cases x <;> simp)
inductive TPL : Type
  | a | b | c | e
  deriving DecidableEq
instance : Fintype TPL :=
  Fintype.ofList [.a, .b, .c, .e] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ : Type}
abbrev TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | .inp => Γ₀
  | .t1 => Option Γ₀
  | .t2 => Option Γ₀
  | .t3 => Option Γ₀
  | .out => Γ₁
def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .t1 (fun s => s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t2 (fun s => s) (tpWrite φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t3 (fun s => s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d .e)
        .halt)
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d
def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | .inp => l
  | .t1 => a
  | .t2 => b
  | .t3 => c
  | .out => u
theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .inp l' = st5 l' a b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t1 a' = st5 l a' b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t2 b' = st5 l a b' c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t3 c' = st5 l a b c' u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) .out u' = st5 l a b c u' := by
  funext k; cases k <;> simp [st5]
theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .inp l := by
  funext k; cases k <;> simp [st5]
theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .out u := by
  funext k; cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]
theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]
theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]
theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]
theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]
theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]
theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]
theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]
theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some .a, s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp
theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .b, s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .c, s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c, s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp
theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .e, s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e, s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some .a, none, Function.update (fun _ => []) .inp l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) .out
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .a, none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]
theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
inductive FX
  | I | W | T | O
  deriving DecidableEq
instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.T, FX.O] (fun x => by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)
variable (M : FinTM2)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool
abbrev FstΛ : Type := M.Λ ⊕ FL
abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)
def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false
variable {M}
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)
variable (M)
def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)
def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }
variable {M}
def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.T => t
  | Sum.inr FX.O => o
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i' = fstk S i' w t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w' = fstk S i w' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t' = fstk S i w t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o' = fstk S i w t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end fstk
abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w t o⟩
theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr FX.T) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr FX.O) = o := rfl
end fstk
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))
theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]
theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]
theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]
theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp
theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]
theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]
theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp
theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]
theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp
theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]
theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])
theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])
theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl
theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]
theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]
theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]
theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega
theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open PEqualNP.Library
private theorem filterMap_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]
private theorem filterMap_map_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2
theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp
theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]
theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp
theorem cpt_snd :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp
theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp
theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c
theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap
theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)
theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines
open Turing
def pushList : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _ => a) (pushList l)
def constListProg (l : List Bool) : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Bool :=
  fun _ => .pop () (fun _ o => o.isSome)
    (.branch (fun s => s)
      (.load (fun _ => false) (.goto fun _ => ()))
      (pushList l.reverse))
def constList (l : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constListProg l
abbrev CLCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool
theorem update_unit (S T : List Bool) :
    Function.update (fun _ : Unit => S) () T = fun _ => T := by
  funext k
  simp
theorem pushList_stepAux (l : List Bool) (v : Bool) (S : List Bool) :
    TM2.stepAux (pushList l) v (fun _ : Unit => S) =
      (⟨none, v, fun _ => l.reverse ++ S⟩ : CLCfg) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [pushList, TM2.stepAux]
    rw [update_unit, ih]
    simp
theorem constList_cons (l : List Bool) (x : Bool) (a : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => x :: a⟩ : CLCfg) =
      some ⟨some (), false, fun _ => a⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp
theorem constList_nil (l : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => []⟩ : CLCfg) =
      some ⟨none, false, fun _ => l⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  rw [pushList_stepAux]
  simp
theorem constList_loop (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (⟨some (), false, fun _ => a⟩ : CLCfg)) =
      some ⟨none, false, fun _ => l⟩ := by
  induction a with
  | nil => exact constList_nil l
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (constListProg l))
        (some (⟨some (), false, fun _ => x :: a⟩ : CLCfg)) =
        some ⟨some (), false, fun _ => a⟩ := constList_cons l x a
    rw [e, ih]
theorem constList_run (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (initList (constList l) a)) = some (haltList (constList l) l) := by
  refine (congrArg (fun c => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some c)) (initList_eq (constList l) a)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (constList l) l)).symm)
  show (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some (⟨some (), false, Function.update (fun _ => []) () a⟩ : CLCfg)) =
    some (⟨none, false, Function.update (fun _ => []) () l⟩ : CLCfg)
  rw [update_unit, update_unit]
  exact constList_loop l a
theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) :=
  ⟨{
    tm := constList l
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun a =>
      { steps := a.length + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
          exact (congrArg (fun x => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
            (some (initList (constList l) x))) (hm a)).trans
            ((constList_run l a).trans
              (congrArg (fun x => some (haltList (constList l) x)) (hm l).symm))
        steps_le_m := by simp } }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Machines.Iter
open Turing
inductive IX
  | I | C | T | O
  deriving DecidableEq
instance : Fintype IX :=
  Fintype.ofList [IX.I, IX.C, IX.T, IX.O] (fun x => by cases x <;> simp)
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance : Fintype IL :=
  Fintype.ofList [IL.l1, IL.l2, IL.l3, IL.l4, IL.l5, IL.l6] (fun x => by cases x <;> simp)
variable (M : FinTM2)
abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr IX.I => Bool ⊕ Bool
  | Sum.inr IX.C => Bool
  | Sum.inr IX.T => Bool
  | Sum.inr IX.O => Bool
abbrev ItΛ : Type := M.Λ ⊕ IL
abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)
variable {M}
def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr IL.l4)
variable (M)
def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1)))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr IL.l2))
        (.goto fun _ => Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l4))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l5))
        (.goto fun _ => Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.O) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l6))
        .halt)
def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr IX.I
    k₁ := Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr IL.l1
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }
variable {M}
def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr IX.I => i
  | Sum.inr IX.C => cn
  | Sum.inr IX.T => t
  | Sum.inr IX.O => o
section istk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr IX.I) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr IX.C) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr IX.T) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr IX.O) = o := rfl
theorem istk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x = istk (Function.update S k x) i cn t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i' = istk S i' cn t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t' = istk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o' = istk S i cn t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end istk
abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl), (c.var, b), istk c.stk i cn t o⟩
theorem simI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trI q) ((v, b) : Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← istk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← istk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepI (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (iterProg M e₀ d₀ e₁) (embI b i cn t o c) = some (embI b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem embI_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (l : List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₀ l) i cn t o⟩ : ICfg M) := by
  rw [initList_eq]; rfl
theorem embI_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (m : List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl
theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.I) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])
theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.O) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])
end PEqualNP.Library.Machines.Iter
end
section
namespace PEqualNP.Library.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
variable (v : M.σ) (S : ∀ k, List (M.Γ k))
theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]
theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]
theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]
theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[i.length + 1]
        (some (⟨some (Sum.inr IL.l1), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l3), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l3), (v, none),
        istk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]
theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))
theorem main_loop (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)), z.length + k * cn.length ≤ L →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    simp only [List.length_reverse, List.length_map, List.length_nil] at hL ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hgz : (g z).length ≤ z.length + k := hk z
    have hkk : k * (cn.length + 1) = k * cn.length + k := Nat.mul_succ _ _
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (by omega)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega
theorem iter_run (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : y.length + k * u.length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop e₀ d₀ e₁ g k p hk hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega
theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ := Polynomial.X + Polynomial.C k * Polynomial.X
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hku : k * u.length ≤ k * (y.length + u.length) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨n, hn, hr⟩ := iter_run e₀ d₀ e₁ g k c.time hk hd hrun y u
      (y.length + u.length + k * (y.length + u.length)) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    have hmul : u.length * (Polynomial.eval (y.length + u.length + k * (y.length + u.length))
          c.time + 2 * (y.length + u.length + k * (y.length + u.length)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          (y.length + u.length + k * (y.length + u.length)) c.time +
            2 * (y.length + u.length + k * (y.length + u.length)) + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    generalize k * (y.length + u.length) = B at hmul ⊢
    omega
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end PEqualNP.Library.Machines.Iter
end
section
namespace PEqualNP.Library.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    simp only [List.length_reverse, List.length_map, List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    have hgz : (g z).length ≤ L := hL 1 (by omega)
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (fun j hj => by
      have := hL (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega
theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega
theorem iterate_length_measure (g : List Bool → List Bool) (m : List Bool → ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y) (y : List Bool) :
    ∀ j : ℕ, m (g^[j] y) ≤ m y ∧ (g^[j] y).length ≤ y.length + j * m y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h1 := hm (g^[j] y)
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩
theorem measure_arith (A B L V y u : ℕ) (hLV : L ≤ V) (hAB : A ≤ B) :
    A + 2 * L + 2 * y + u + 5 ≤ B + 2 * V + 3 * (y + u) + 5 := by
  omega
theorem iter_polyTime_measure (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y)
    (ha : ∀ y : List Bool, m y ≤ a * y.length + a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C a)
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hL : ∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length + u.length * (a * y.length + a) := by
      intro j hj
      have h1 := (iterate_length_measure g m hm hg y j).2
      have h2 : j * m y ≤ u.length * (a * y.length + a) := Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n, hn, hr⟩ := iter_run_bdd e₀ d₀ e₁ g c.time hd hrun y u
      (y.length + u.length * (a * y.length + a)) hL
    have hLV : y.length + u.length * (a * y.length + a) ≤
        (y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp := eval_mono c.time hLV
    have hmul : u.length * (Polynomial.eval (y.length + u.length * (a * y.length + a)) c.time +
          2 * (y.length + u.length * (a * y.length + a)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          ((y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a))
            c.time +
            2 * ((y.length + u.length) +
              (y.length + u.length) * (a * (y.length + u.length) + a)) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    exact measure_arith _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end PEqualNP.Library.Machines.Iter
end
section
namespace PEqualNP.Library.Machines.Gen
open Turing PEqualNP.Library.Machines
def gpair {A C : Type} (p : List A × List C) : List (A ⊕ C) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr
inductive FX
  | I | W | TA | TB | O
  deriving DecidableEq
instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.TA, FX.TB, FX.O] (fun x => by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)
variable (M : FinTM2) (A B C : Type)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => A ⊕ C
  | Sum.inr FX.W => C
  | Sum.inr FX.TA => A
  | Sum.inr FX.TB => B
  | Sum.inr FX.O => B ⊕ C
abbrev FstΛ : Type := M.Λ ⊕ FL
abbrev Fstσ : Type := M.σ × Option (A ⊕ B ⊕ C)
variable {A B C}
def getA [Inhabited A] : Option (A ⊕ B ⊕ C) → A
  | some (Sum.inl a) => a
  | _ => default
def getB [Inhabited B] : Option (A ⊕ B ⊕ C) → B
  | some (Sum.inr (Sum.inl b)) => b
  | _ => default
def getC [Inhabited C] : Option (A ⊕ B ⊕ C) → C
  | some (Sum.inr (Sum.inr c)) => c
  | _ => default
def isA : Option (A ⊕ B ⊕ C) → Bool
  | some (Sum.inl _) => true
  | _ => false
def ofI : A ⊕ C → A ⊕ B ⊕ C
  | Sum.inl a => Sum.inl a
  | Sum.inr c => Sum.inr (Sum.inr c)
variable {M}
variable (A B C)
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)
variable (M) {A B}
variable [Inhabited A] [Inhabited B] [Inhabited C]
def firstProg (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FstΛ M → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | Sum.inl l => trF A B C (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o.map ofI))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isA s.2)
          (.push (Sum.inr FX.TA) (fun s => getA s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => getC s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.TA) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (getA s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map fun c => Sum.inr (Sum.inr c)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (getC s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inr (Sum.inl (e₁ y))))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.TB) (fun s => getB s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.TB) (fun s o => (s.1, o.map fun b => Sum.inr (Sum.inl b)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (getB s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)
def firstM [Fintype A] [Fintype B] [Fintype C] (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M A B C
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M A B C
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (A ⊕ C))
    m := firstProg M C e₀ e₁ }
omit [Inhabited A] [Inhabited B] [Inhabited C]
variable {M} {C}
def fstk (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) : ∀ k, List (FstΓ M A B C k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.TA => ta
  | Sum.inr FX.TB => tb
  | Sum.inr FX.O => o
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
  (o : List (B ⊕ C))
@[simp] theorem fstk_M (k : M.K) : fstk S i w ta tb o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w ta tb o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w ta tb o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_TA : fstk S i w ta tb o (Sum.inr FX.TA) = ta := rfl
@[simp] theorem fstk_TB : fstk S i w ta tb o (Sum.inr FX.TB) = tb := rfl
@[simp] theorem fstk_O : fstk S i w ta tb o (Sum.inr FX.O) = o := rfl
theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w ta tb o) (Sum.inl k) x =
      fstk (Function.update S k x) i w ta tb o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem fstk_set_I (i' : List (A ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.I) i' = fstk S i' w ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_W (w' : List C) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.W) w' = fstk S i w' ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_TA (ta' : List A) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TA) ta' = fstk S i w ta' tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_TB (tb' : List B) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TB) tb' = fstk S i w ta tb' o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_O (o' : List (B ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.O) o' = fstk S i w ta tb o' := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end fstk
variable (M A B C) in
abbrev FCfg : Type := TM2.Cfg (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
def embF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg M A B C :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w ta tb o⟩
theorem simF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF A B C q) ((v, b) : Fstσ M A B C) (fstk S i w ta tb o) =
      embF b i w ta tb o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepF [Inhabited A] [Inhabited B] [Inhabited C] (e₀ : A → M.Γ M.k₀)
    (e₁ : M.Γ M.k₁ → B) (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C)
    (ta : List A) (tb : List B) (o : List (B ⊕ C))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M C e₀ e₁) (embF b i w ta tb o c) = some (embF b i w ta tb o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w ta tb o (M.m l) v S)
end PEqualNP.Library.Machines.Gen
end
section
namespace PEqualNP.Library.Machines.Gen
open Turing PEqualNP.Library.Machines
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
variable {M : FinTM2} {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
  (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B)
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List C) (o : List (B ⊕ C))
theorem f1_inl (b : Option (A ⊕ B ⊕ C)) (a : A) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_TA, isA, getA, ofI]
theorem f1_inr (b : Option (A ⊕ B ⊕ C)) (a : C) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
        fstk S i (a :: w) t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isA, getC, ofI]
theorem f1_nil (b : Option (A ⊕ B ⊕ C)) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]
theorem loop1 (tb : List B) : ∀ (i : List (A ⊕ C)) (w : List C) (t : List A)
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) tb o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t tb
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
            fstk S i (a :: w) t tb o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]
theorem f2_cons (b : Option (A ⊕ B ⊕ C)) (a : A) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA, fstk_set_M, getA]
theorem f2_nil (b : Option (A ⊕ B ⊕ C)) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA]
theorem loop2 (tb : List B) : ∀ (t : List A) (S : ∀ k, List (M.Γ k))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] tb o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List A).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b tb
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ :=
      f2_cons e₀ e₁ v S w o b a t tb
    rw [e, ih]; simp
theorem f3_cons (b : Option (A ⊕ B ⊕ C)) (a : C) (w : List C) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
        fstk S [] w ta tb (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, getC]
theorem f3_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] ta tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]
theorem loop3 (ta : List A) (tb : List B) : ∀ (w : List C) (o : List (B ⊕ C))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w ta tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l4), (v, none),
        fstk S [] [] ta tb (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b ta tb
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
          fstk S [] w ta tb (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w ta tb
    rw [e, ih]; simp
theorem f4_cons (b : Option (A ⊕ B ⊕ C)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (ta : List A)
    (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
        fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_M, getB]
theorem f4_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]
theorem loop4 (ta : List A) : ∀ (m : List (M.Γ M.k₁)) (t : List B) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] ta t o⟩ :
          FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b ta t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b),
          fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
          fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ :=
      f4_cons e₀ e₁ v S o b y m ta t
    rw [e, ih]; simp
theorem f5_cons (b : Option (A ⊕ B ⊕ C)) (a : B) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
        fstk S [] [] ta t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_O, getB]
theorem f5_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta [] o⟩ : FCfg M A B C) =
      some ⟨none, (v, none), fstk S [] [] ta [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB]
theorem loop5 (ta : List A) : ∀ (t : List B) (o : List (B ⊕ C)) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta t o⟩ : FCfg M A B C)) =
      some ⟨none, (v, none), fstk S [] [] ta [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b ta
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
          fstk S [] [] ta t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a ta t
    rw [e, ih]; simp
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil :
    (fstk (fun _ => []) [] [] [] [] [] : ∀ k, List (FstΓ M A B C k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _ | _) <;> rfl
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_I (i : List (A ⊕ C)) :
    (fstk (fun _ => []) i [] [] [] [] : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] [] i).symm.trans (by rw [fstk_nil])
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_O (o : List (B ⊕ C)) :
    (fstk (fun _ => []) [] [] [] [] o : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] [] o).symm.trans (by rw [fstk_nil])
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_init (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (l : List (M.Γ M.k₀)) :
    embF b i w ta tb o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w ta tb o⟩ : FCfg M A B C) := by
  rw [initList_eq]; rfl
omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_halt (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (m : List (M.Γ M.k₁)) :
    embF b i w ta tb o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w ta tb o⟩ : FCfg M A B C) := by
  rw [haltList_eq]; rfl
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem gpair_left {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : A → A ⊕ C) : A → Option A) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : C → A ⊕ C) : C → Option A) = fun _ => none := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]
theorem gpair_right {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : A → A ⊕ C) : A → Option C) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : C → A ⊕ C) : C → Option C) = some := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]
theorem gpair_length {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).length = x.length + w.length := by
  simp [gpair]
theorem first_run [Fintype A] [Fintype B] [Fintype C] (x : List A) (w0 : List C)
    (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M C e₀ e₁)))^[n]
          (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
        some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(gpair (x, w0)).length + 1]
      (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] [] (gpair (x, w0)) [] [] none
    rw [gpair_left, gpair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M C e₀ e₁)))^[
      (gpair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M C e₀ e₁) (gpair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C)) =
      some (embF none [] w0.reverse [] [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse ([] : List (B ⊕ C)) [] x.reverse
      (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M C e₀ e₁))
    (embF none [] w0.reverse [] [] []) (stepF e₀ e₁ none [] w0.reverse [] [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] [] []⟩ : FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) ([] : List A)
      ([] : List B) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) ([] : List A) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C)) =
      some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) ([] : List A) (m.reverse.map e₁)
      (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M C e₀ e₁) (gpair (m.map e₁, w0)))).symm)
    simp [gpair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [gpair_length, List.length_reverse, List.length_map]
  omega
theorem first_polyTime {α β A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Inhabited A] [Inhabited B] [Inhabited C]
    (ea : α → List A) (eb : β → List B) (f : α → β)
    (c : Turing.TM2ComputableInPolyTime ea eb f) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : α × List C => gpair (ea p.1, p.2))
      (fun p : β × List C => gpair (eb p.1, p.2))
      (fun p : α × List C => (f p.1, p.2))) := by
  let e₀ : A → c.tm.Γ c.tm.k₀ := fun a => c.inputAlphabet.invFun a
  let e₁ : c.tm.Γ c.tm.k₁ → B := fun y => c.outputAlphabet y
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : α × List C, ∃ n, n ≤ T.eval (gpair (ea p.1, p.2)).length ∧
      (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[n]
          (some (initList (firstM c.tm C e₀ e₁) (gpair (ea p.1, p.2)))) =
        some (haltList (firstM c.tm C e₀ e₁) (gpair (eb (f p.1), p.2))) := by
    rintro ⟨a, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval (ea a).length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm ((ea a).map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (eb (f a)))) :=
      ⟨(c.outputsFun a).steps, (c.outputsFun a).steps_le_m, (c.outputsFun a).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run (C := C) e₀ e₁ (ea a) w _ s h
    have hm : (List.map c.outputAlphabet.invFun (eb (f a))).map e₁ = eb (f a) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (eb (f a))]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ ((ea a).map e₀))
        c.tm.k₁).length ≤ (ea a).length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval (ea a).length c.time ≤
        Polynomial.eval ((ea a).length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval ((ea a).length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, gpair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm C e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm C e₀ e₁) l)))
            (hm _ (gpair (ea p.1, p.2)))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm C e₀ e₁) l))
              (hm _ (gpair (eb (f p.1), p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩
end PEqualNP.Library.Machines.Gen
end
section
namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private theorem fm_elim {A B C : Type} (φl : A → Option C) (φr : B → Option C) (x : List A)
    (w : List B) :
    (x.map Sum.inl ++ w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl ++ w.filterMap φr := by
  have h1 : ∀ x : List A, (x.map Sum.inl).filterMap (Sum.elim φl φr) = x.filterMap φl := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  have h2 : ∀ w : List B, (w.map Sum.inr).filterMap (Sum.elim φl φr) = w.filterMap φr := by
    intro w; induction w with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  rw [List.filterMap_append, h1, h2]
private theorem fm_some {A C : Type} (g : A → C) (l : List A) :
    l.filterMap (fun a => some (g a)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
private theorem fm_none {A C : Type} (l : List A) :
    l.filterMap (fun _ : A => (none : Option C)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem cpt_pairB :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.1 p.2) := by
  have hA : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.1 ++ p.2)) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun b : Bool => some (Sum.inl b)) (fun _ : Bool => none))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun b : Bool => some (Sum.inr b))) ?_
    rintro ⟨x, w⟩
    simp only [encodePair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_some, fm_none]
    simp
  have hU : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun a : List Bool => a.map (fun _ => true) ++ [false]) := by
    refine fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some true))
      (fun _ => some false) () ?_
    intro a
    induction a with
    | nil => rfl
    | cons b l ih =>
      simp only [fstRun, List.map_cons, List.cons_append, Option.toList_some] at ih ⊢
      rw [← ih]; rfl
  refine cpt_congr (cpt_comp (cpt_comp hA (cpt_first hU)) cpt_append) ?_
  rintro ⟨x, w⟩
  simp [pairB, un]
theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine cpt_congr (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']
theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine cpt_congr (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp
theorem cpt_bitFlag {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => if f a then [true] else []) := by
  have h : ComputableInPolyTime Computability.encodeBool (fun x : List Bool => x)
      (fun b : Bool => if b then [true] else []) := by
    refine filterMap_polyTime _ _ _ (fun b : Bool => if b then some true else none) ?_
    intro b
    cases b <;> simp [Computability.encodeBool]
  exact cpt_comp hf h
theorem cpt_pairG {α αΓ : Type} [Fintype αΓ] [Inhabited αΓ] {ea : α → List αΓ}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (fun x : List Bool => x) f)
    (hg : ComputableInPolyTime ea (fun x : List Bool => x) g) :
    ComputableInPolyTime ea encodePair (fun a => (f a, g a)) := by
  obtain ⟨cf⟩ := hf
  obtain ⟨cg⟩ := hg
  have s0 : ComputableInPolyTime ea (fun a : α => Gen.gpair (ea a, ea a)) (fun a : α => a) := by
    refine twoPass_polyTime _ _ _ (fun s => some (Sum.inl s)) (fun s => some (Sum.inr s)) ?_
    intro a
    simp only [Gen.gpair, fm_some]
  have s1 : ComputableInPolyTime (fun a : α => Gen.gpair (ea a, ea a))
      (fun a : α => Gen.gpair (f a, ea a)) (fun a : α => a) := by
    obtain ⟨c⟩ := Gen.first_polyTime (C := αΓ) ea (fun x : List Bool => x) f cf
    exact ⟨⟨c.toTM2ComputableAux, c.time, fun a => c.outputsFun (a, ea a)⟩⟩
  have s2 : ComputableInPolyTime (fun a : α => Gen.gpair (f a, ea a))
      (fun a : α => Gen.gpair (ea a, f a)) (fun a : α => a) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun _ : Bool => none) (fun c : αΓ => some (Sum.inl c)))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun _ : αΓ => none)) ?_
    intro a
    simp only [Gen.gpair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_none, fm_none]
    simp
  have s3 : ComputableInPolyTime (fun a : α => Gen.gpair (ea a, f a))
      (fun a : α => Gen.gpair (g a, f a)) (fun a : α => a) := by
    obtain ⟨c⟩ := Gen.first_polyTime (C := Bool) ea (fun x : List Bool => x) g cg
    exact ⟨⟨c.toTM2ComputableAux, c.time, fun a => c.outputsFun (a, f a)⟩⟩
  have s4 : ComputableInPolyTime (fun a : α => Gen.gpair (g a, f a))
      encodePair (fun a : α => (f a, g a)) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun _ : Bool => none) (fun c : Bool => some (Sum.inl c)))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun _ : Bool => none)) ?_
    intro a
    simp only [Gen.gpair, encodePair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_none, fm_none]
    simp
  exact cpt_comp (cpt_comp (cpt_comp (cpt_comp s0 s1) s2) s3) s4
private def encT (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])
private def encF (v : List Bool) : List Bool := v.flatMap (fun b => [false, b])
private def twD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem twD_run (l : List Bool) :
    fstRun twD (fun _ => none) false l = [] ∧
      fstRun twD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, twD, ih.1, ih.2]
private def e0D : Bool → Bool → Bool × Option Bool × Option Bool
  | false, true => (false, none, none)
  | false, false => (true, none, none)
  | true, b => (true, some false, some b)
private theorem e0D_run_true (l : List Bool) :
    fstRun2 e0D (fun _ => none) true l = encF l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun2, e0D, encF, ih]
private theorem e0D_run_false (l : List Bool) :
    fstRun2 e0D (fun _ => none) false l = encF (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, e0D, ih, e0D_run_true]
private def mkD : Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d, false), t => ((d || !t, true), some (t || !d))
  | (d, true), b => ((d, false), some b)
private def mk (l : List Bool) : List Bool := fstRun mkD (fun _ => none) (false, false) l
private theorem mkD_length (q : Bool × Bool) (l : List Bool) :
    (fstRun mkD (fun _ => none) q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => obtain ⟨d, ph⟩ := q; cases ph <;> simp [fstRun, mkD, ih]
private theorem mkD_done (v : List Bool) :
    fstRun mkD (fun _ => none) (true, false) (encF v) = encF v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, mkD, encF] at ih ⊢; exact ih
private theorem mkD_marked (u r : List Bool) :
    fstRun mkD (fun _ => none) (false, false) (encT u ++ r) =
      encT u ++ fstRun mkD (fun _ => none) (false, false) r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, mkD, encT] at ih ⊢; exact ih
private theorem mk_nil (u : List Bool) : mk (encT u ++ encF []) = encT u ++ encF [] := by
  unfold mk; rw [mkD_marked]; rfl
private theorem mk_cons (u : List Bool) (b : Bool) (v : List Bool) :
    mk (encT u ++ encF (b :: v)) = encT (u ++ [b]) ++ encF v := by
  unfold mk
  rw [mkD_marked]
  have h : fstRun mkD (fun _ => none) (false, false) (encF (b :: v)) =
      true :: b :: encF v := by
    have h' := mkD_done v
    simp [fstRun, mkD, encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
private theorem mk_iter (k : ℕ) : ∀ u t : List Bool,
    mk^[k] (encT u ++ encF t) = encT (u ++ t.take k) ++ encF (t.drop k) := by
  induction k with
  | zero => intro u t; simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => rw [mk_nil, ih]; simp
    | cons b t => rw [mk_cons, ih]; simp
private def dcD : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, t => (some t, none)
  | some t, b => (none, some (if t then Sum.inl b else Sum.inr b))
private theorem dcD_F (v : List Bool) :
    fstRun dcD (fun _ => none) none (encF v) = v.map Sum.inr := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, dcD, encF] at ih ⊢; exact ih
private theorem dcD_T (u r : List Bool) :
    fstRun dcD (fun _ => none) none (encT u ++ r) =
      u.map Sum.inl ++ fstRun dcD (fun _ => none) none r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, dcD, encT] at ih ⊢; exact ih
private def rawDec (l : List (Bool ⊕ Bool)) : List Bool × List Bool :=
  (l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?)
private theorem rawDec_tagged (u v : List Bool) :
    rawDec (u.map Sum.inl ++ v.map Sum.inr) = (u, v) := by
  have h1 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  have h2 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h3 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h4 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  simp only [rawDec, List.filterMap_append, h1, h2, h3, h4, List.append_nil, List.nil_append]
theorem cpt_unpairB :
    ComputableInPolyTime (fun x : List Bool => x) encodePair unpairB := by
  have hTw : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _ => none) true (fun s => (twD_run s).2.symm)
  have hE0 : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _ => none) false (fun s => (e0D_run_false s).symm)
  have hMk : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) mk :=
    fst_polyTime _ _ _ mkD (fun _ => none) (false, false) (fun _ => rfl)
  obtain ⟨cMk⟩ := hMk
  have hIt := Iter.iter_polyTime mk cMk 0 (fun y => by simp [mk, mkD_length])
  have hDc : ComputableInPolyTime (fun x : List Bool => x) (fun l : List (Bool ⊕ Bool) => l)
      (fun l : List Bool => fstRun dcD (fun _ => none) none l) :=
    fst_polyTime _ _ _ dcD (fun _ => none) none (fun _ => rfl)
  have hRaw : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) encodePair rawDec := by
    refine twoPass_polyTime _ _ _
      (fun s : Bool ⊕ Bool => (Sum.getLeft? s).map Sum.inl)
      (fun s : Bool ⊕ Bool => (Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec, encodePair, List.map_filterMap]
  refine cpt_congr (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h := mk_iter (s.takeWhile id).length [] (s.dropWhile id).tail
  have e : encT [] ++ encF (s.dropWhile id).tail = encF (s.dropWhile id).tail := rfl
  rw [e] at h
  simp only [h, List.nil_append]
  rw [dcD_T, dcD_F, rawDec_tagged]
  rfl
theorem cpt_iterB (g : List Bool → List Bool)
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y, m (g y) ≤ m y) (hgl : ∀ y, (g y).length ≤ y.length + m y)
    (ha : ∀ y, m y ≤ a * y.length + a) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => g^[(unpairB s).2.length] (unpairB s).1) := by
  obtain ⟨c⟩ := hg
  exact cpt_comp cpt_unpairB (Iter.iter_polyTime_measure g c m a hm hgl ha)
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Machines
open Turing
inductive MulK
  | I | A | B | C | O
  deriving DecidableEq
instance : Fintype MulK :=
  Fintype.ofList [.I, .A, .B, .C, .O] (fun x => by cases x <;> simp)
inductive MulL
  | split | outer | copy | back | clean
  deriving DecidableEq
instance : Fintype MulL :=
  Fintype.ofList [.split, .outer, .copy, .back, .clean] (fun x => by cases x <;> simp)
abbrev MulΓ : MulK → Type
  | .I => Bool ⊕ Bool
  | .A => Bool
  | .B => Bool
  | .C => Bool
  | .O => Bool
def mulProg : MulL → TM2.Stmt MulΓ MulL (Option Bool)
  | .split =>
    .pop .I (fun _ o => o.map Sum.isLeft)
      (.branch (fun s => s.isSome)
        (.branch (fun s => s == some true)
          (.push .A (fun _ => true) (.goto fun _ => .split))
          (.push .B (fun _ => true) (.goto fun _ => .split)))
        (.goto fun _ => .outer))
  | .outer =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .copy)
        (.goto fun _ => .clean))
  | .copy =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .C (fun _ => true) (.push .O (fun _ => true) (.goto fun _ => .copy)))
        (.goto fun _ => .back))
  | .back =>
    .pop .C (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .clean =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .clean)
        .halt)
def mulTM : FinTM2 where
  K := MulK
  k₀ := .I
  k₁ := .O
  Γ := MulΓ
  Λ := MulL
  main := .split
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg
def mstk (i : List (Bool ⊕ Bool)) (a b c o : List Bool) : ∀ k, List (MulΓ k)
  | .I => i
  | .A => a
  | .B => b
  | .C => c
  | .O => o
@[simp] theorem mstk_I (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .I = i := rfl
@[simp] theorem mstk_A (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .A = a := rfl
@[simp] theorem mstk_B (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .B = b := rfl
@[simp] theorem mstk_C (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .C = c := rfl
@[simp] theorem mstk_O (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .O = o := rfl
@[simp] theorem mstk_set_I (i i' : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    Function.update (mstk i a b c o) .I i' = mstk i' a b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_A (i : List (Bool ⊕ Bool)) (a a' b c o : List Bool) :
    Function.update (mstk i a b c o) .A a' = mstk i a' b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_B (i : List (Bool ⊕ Bool)) (a b b' c o : List Bool) :
    Function.update (mstk i a b c o) .B b' = mstk i a b' c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_C (i : List (Bool ⊕ Bool)) (a b c c' o : List Bool) :
    Function.update (mstk i a b c o) .C c' = mstk i a b c' o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_O (i : List (Bool ⊕ Bool)) (a b c o o' : List Bool) :
    Function.update (mstk i a b c o) .O o' = mstk i a b c o' := by
  funext k; cases k <;> simp [mstk]
theorem mstk_start (i : List (Bool ⊕ Bool)) :
    mstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .I i := by
  funext k; cases k <;> simp [mstk]
theorem mstk_end (o : List Bool) :
    mstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .O o := by
  funext k; cases k <;> simp [mstk]
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)
theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_inr (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inr y :: i) a b c o⟩) =
      some ⟨some .split, some false, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_nil (s : Option Bool) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk [] a b c o⟩) =
      some ⟨some .outer, none, mstk [] a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i (y :: a) b c o⟩) =
      some ⟨some .copy, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i [] b c o⟩) =
      some ⟨some .clean, none, mstk i [] b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .copy, some y, mstk i a b (true :: c) (true :: o)⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a [] c o⟩) =
      some ⟨some .back, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b (y :: c) o⟩) =
      some ⟨some .back, some y, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a b o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b [] o⟩) =
      some ⟨some .outer, none, mstk i a b [] o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .clean, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a [] c o⟩) =
      some ⟨none, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
abbrev rep (n : ℕ) : List Bool := List.replicate n true
theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl
theorem splitLoopW (a : List Bool) :
    ∀ (w : List Bool) (b : ℕ) (s : Option Bool),
      mulStep^[w.length + 1] (some ⟨some .split, s, mstk (w.map Sum.inr) a (rep b) [] []⟩) =
        some ⟨some .outer, none, mstk [] a (rep (w.length + b)) [] []⟩ := by
  intro w
  induction w with
  | nil => intro b s; simpa using split_nil s a (rep b) [] []
  | cons y w ih =>
    intro b s
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, split_inr, rep_succ, ih]
    rw [show w.length + (b + 1) = w.length + 1 + b from by omega]
theorem splitLoopX (w : List Bool) :
    ∀ (x : List Bool) (a : ℕ) (s : Option Bool),
      mulStep^[x.length + (w.length + 1)]
          (some ⟨some .split, s, mstk (x.map Sum.inl ++ w.map Sum.inr) (rep a) [] [] []⟩) =
        some ⟨some .outer, none, mstk [] (rep (x.length + a)) (rep w.length) [] []⟩ := by
  intro x
  induction x with
  | nil =>
    intro a s
    simpa using splitLoopW (rep a) w 0 s
  | cons y x ih =>
    intro a s
    rw [List.length_cons, show x.length + 1 + (w.length + 1) = (x.length + (w.length + 1)) + 1
      from by omega, Function.iterate_succ_apply, List.map_cons, List.cons_append, split_inl,
      rep_succ, ih]
    rw [show x.length + (a + 1) = x.length + 1 + a from by omega]
theorem copyLoop (a : List Bool) :
    ∀ (b c o : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .copy, s, mstk [] a (rep b) (rep c) (rep o)⟩) =
        some ⟨some .back, none, mstk [] a [] (rep (b + c)) (rep (b + o))⟩ := by
  intro b
  induction b with
  | zero => intro c o s; simpa using copy_nil s [] a (rep c) (rep o)
  | succ b ih =>
    intro c o s
    rw [Function.iterate_succ_apply, ← rep_succ b, copy_cons, rep_succ, rep_succ, ih]
    rw [show b + (c + 1) = b + 1 + c from by omega, show b + (o + 1) = b + 1 + o from by omega]
theorem backLoop (a o : List Bool) :
    ∀ (c b : ℕ) (s : Option Bool),
      mulStep^[c + 1] (some ⟨some .back, s, mstk [] a (rep b) (rep c) o⟩) =
        some ⟨some .outer, none, mstk [] a (rep (c + b)) [] o⟩ := by
  intro c
  induction c with
  | zero => intro b s; simpa using back_nil s [] a (rep b) o
  | succ c ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← rep_succ c, back_cons, rep_succ, ih]
    rw [show c + (b + 1) = c + 1 + b from by omega]
theorem outerLoop (b : ℕ) :
    ∀ (a o : ℕ) (s : Option Bool),
      mulStep^[a * (2 * b + 3) + 1] (some ⟨some .outer, s, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .clean, none, mstk [] [] (rep b) [] (rep (a * b + o))⟩ := by
  intro a
  induction a with
  | zero => intro o s; simpa using outer_nil s [] (rep b) [] (rep o)
  | succ a ih =>
    intro o s
    rw [show (a + 1) * (2 * b + 3) + 1 = (a * (2 * b + 3) + 1) + ((b + 1) + ((b + 1) + 1))
      from by ring, Function.iterate_add_apply mulStep (a * (2 * b + 3) + 1),
      Function.iterate_add_apply mulStep (b + 1) ((b + 1) + 1),
      Function.iterate_succ_apply mulStep (b + 1), ← rep_succ a, outer_cons]
    have h1 : mulStep^[b + 1]
        (some ⟨some .copy, some true, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩ :=
      copyLoop (rep a) b 0 o (some true)
    rw [h1]
    have h2 : mulStep^[b + 1]
        (some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩) =
        some ⟨some .outer, none, mstk [] (rep a) (rep b) [] (rep (b + o))⟩ :=
      backLoop (rep a) (rep (b + o)) b 0 none
    rw [h2, ih]
    rw [show a * b + (b + o) = (a + 1) * b + o from by ring]
theorem cleanLoop (o : List Bool) :
    ∀ (b : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .clean, s, mstk [] [] (rep b) [] o⟩) =
        some ⟨none, none, mstk [] [] [] [] o⟩ := by
  intro b
  induction b with
  | zero => intro s; simpa using clean_nil s [] [] [] o
  | succ b ih =>
    intro s
    rw [Function.iterate_succ_apply, ← rep_succ b, clean_cons, ih]
def mulSteps (x w : ℕ) : ℕ := (w + 1) + ((x * (2 * w + 3) + 1) + (x + (w + 1)))
theorem mul_run (x w : List Bool) :
    (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
        (some (initList mulTM (x.map Sum.inl ++ w.map Sum.inr))) =
      some (haltList mulTM (rep (x.length * w.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
    (some c)) (initList_eq mulTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq mulTM _)).symm)
  show mulStep^[mulSteps x.length w.length]
    (some (⟨some .split, none, Function.update (fun _ => []) .I
      (x.map Sum.inl ++ w.map Sum.inr)⟩ : MulCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (rep (x.length * w.length))⟩ : MulCfg)
  rw [← mstk_start, ← mstk_end, mulSteps, Function.iterate_add_apply mulStep (w.length + 1),
    Function.iterate_add_apply mulStep (x.length * (2 * w.length + 3) + 1)]
  have h1 : mulStep^[x.length + (w.length + 1)]
      (some ⟨some .split, none, mstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] []⟩) =
      some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩ :=
    splitLoopX w x 0 none
  rw [h1]
  have h2 : mulStep^[x.length * (2 * w.length + 3) + 1]
      (some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩) =
      some ⟨some .clean, none, mstk [] [] (rep w.length) [] (rep (x.length * w.length))⟩ :=
    outerLoop w.length x.length 0 none
  rw [h2, cleanLoop]
theorem mul_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, encodePair, List.length_append,
            List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } }⟩
end PEqualNP.Library.Machines
end
section
namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]
theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)
private def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)
private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]
private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]
theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)
private def tlD : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, b => (true, some b)
private theorem tlD_true (l : List Bool) : fstRun tlD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tlD, ih]
private theorem tlD_false (l : List Bool) : fstRun tlD (fun _ => none) false l = l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [fstRun, tlD, tlD_true]
theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)
private def tkD : Option Bool → Bool → Option Bool × Option Bool
  | none, _ => (none, none)
  | some _, true => (some true, some true)
  | some true, false => (some false, some false)
  | some false, false => (none, none)
private theorem tkD_none (l : List Bool) : fstRun tkD (fun _ => none) none l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tkD, ih]
private theorem tkD_some (b : Bool) (l : List Bool) :
    fstRun tkD (fun _ => none) (some b) l = takeLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, tkD, takeLA, ih, tkD_none]
theorem cpt_takeL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) takeL :=
  fst_polyTime _ _ _ tkD (fun _ => none) (some false) (fun s => (tkD_some false s).symm)
private def drD : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (none, some b)
  | some _, true => (some true, none)
  | some true, false => (some false, none)
  | some false, false => (none, none)
private theorem drD_none (l : List Bool) : fstRun drD (fun _ => none) none l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, drD, ih]
private theorem drD_some (b : Bool) (l : List Bool) :
    fstRun drD (fun _ => none) (some b) l = dropLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, drD, dropLA, ih, drD_none]
theorem cpt_dropL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropL :=
  fst_polyTime _ _ _ drD (fun _ => none) (some false) (fun s => (drD_some false s).symm)
private def hlD : Option Bool → Bool → Option Bool × Option Bool
  | none, _ => (none, none)
  | some _, true => (some true, some true)
  | some true, false => (some false, some false)
  | some false, false => (none, some false)
private theorem hlD_none (l : List Bool) : fstRun hlD (fun _ => none) none l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, hlD, ih]
private theorem hlD_some (b : Bool) (l : List Bool) :
    fstRun hlD (fun _ => none) (some b) l = headLA b l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih => cases a <;> cases b <;> simp [fstRun, hlD, headLA, ih, hlD_none]
theorem cpt_headL :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) headL :=
  fst_polyTime _ _ _ hlD (fun _ => none) (some false) (fun s => (hlD_some false s).symm)
private def ppD : Option Bool → Bool → Option Bool × Option Bool
  | none, true => (some false, none)
  | none, false => (some true, some false)
  | some false, true => (some false, none)
  | some false, false => (some true, none)
  | some true, b => (some true, some b)
private theorem ppD_true (l : List Bool) : fstRun ppD (fun _ => none) (some true) l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ppD, ih]
private theorem ppD_false (l : List Bool) :
    fstRun ppD (fun _ => none) (some false) l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, ppD, ih, ppD_true]
private theorem ppD_none (l : List Bool) : fstRun ppD (fun _ => none) none l = popT l := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [fstRun, ppD, popT, dropN, ppD_true, ppD_false]
theorem cpt_popT :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) popT :=
  fst_polyTime _ _ _ ppD (fun _ => none) none (fun s => (ppD_none s).symm)
private theorem blank_run (l : List Bool) :
    fstRun (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) () l = blank l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, blank] at ih ⊢; exact ih
theorem cpt_blank :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) blank :=
  fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) ()
    (fun s => (blank_run s).symm)
private def spD : Unit → Bool → Unit × Option Bool × Option Bool
  | _, true => ((), some true, some false)
  | _, false => ((), some false, none)
private theorem spD_run (l : List Bool) : fstRun2 spD (fun _ => none) () l = spread l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, spD, spread] at ih ⊢ <;> exact ih
theorem cpt_spread :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) spread :=
  fst2_polyTime _ _ _ spD (fun _ => none) () (fun s => (spD_run s).symm)
private def buD : Unit → Bool → Unit × Option Bool × Option Bool
  | _, true => ((), some true, none)
  | _, false => ((), some true, some false)
private theorem buD_run (l : List Bool) : fstRun2 buD (fun _ => none) () l = bump l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, buD, bump] at ih ⊢ <;> exact ih
theorem cpt_bump :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) bump :=
  fst2_polyTime _ _ _ buD (fun _ => none) () (fun s => (buD_run s).symm)
theorem cpt_const (l : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun _ : List Bool => l) :=
  constList_polyTime l
theorem cpt_mulU :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => mulU p.1 p.2) :=
  cptc mul_polyTime (fun _ => rfl)
theorem cpt_unpairB1 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).1) :=
  cptc (cpt_comp cpt_unpairB cpt_fst) (fun _ => rfl)
theorem cpt_unpairB2 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).2) :=
  cptc (cpt_comp cpt_unpairB cpt_snd) (fun _ => rfl)
theorem cpt_app2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => u s ++ v s) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_append) (fun _ => rfl)
theorem cpt_pairB2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_pairB) (fun _ => rfl)
theorem cpt_mulU2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => mulU (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_mulU) (fun _ => rfl)
theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]
theorem cpt_iterLen {g cnt arg : List Bool → List Bool}
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (hgl : ∀ s, (g s).length ≤ s.length)
    (hcnt : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) cnt)
    (harg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) arg) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 0 (fun y => by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)
theorem cpt_move :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) move :=
  cptc (cpt_pairB2 (cpt_comp cpt_unpairB1 cpt_dropL)
    (cpt_app2 cpt_unpairB2 (cpt_comp cpt_unpairB1 cpt_headL))) (fun _ => rfl)
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.Library.Universal
open PEqualNP.Library PEqualNP.Library.Machines
private theorem cptE {f f' : List Bool → List Bool} (h : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) (e : ∀ a, f a = f' a) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f' := by
  obtain rfl : f = f' := funext e
  exact h
theorem cpt_hd1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => hd (f y)) :=
  cpt_comp hf cpt_hd
theorem cpt_dropN1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => dropN (f y)) :=
  cpt_comp hf cpt_dropN
theorem cpt_tail1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (f y).tail) :=
  cpt_comp hf cpt_tail
theorem cpt_takeL1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => takeL (f y)) :=
  cpt_comp hf cpt_takeL
theorem cpt_popT1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => popT (f y)) :=
  cpt_comp hf cpt_popT
theorem cpt_unpairB1_1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (unpairB (f y)).1) :=
  cptE (cpt_comp hf cpt_unpairB1) (fun _ => rfl)
theorem cpt_unpairB2_1 {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (unpairB (f y)).2) :=
  cptE (cpt_comp hf cpt_unpairB2) (fun _ => rfl)
theorem cpt_cons1 (b : Bool) {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => b :: f y) :=
  cptE (cpt_app2 (cpt_const [b]) hf) (fun _ => rfl)
theorem cpt_iterGrow {g cnt arg : List Bool → List Bool} (hg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) g) (k : ℕ)
    (hgl : ∀ s, (g s).length ≤ s.length + k) (hcnt : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) cnt) (harg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) arg) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact cptE (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)
theorem cpt_fetch {ps pc : List Bool → List Bool} (hps : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) ps) (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fetch (ps y) (pc y)) := by
  unfold fetch
  exact cpt_takeL1 (cpt_iterLen cpt_dropL dropL_length (cpt_tail1 hpc) hps)
theorem cpt_fOp {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fOp (I y)) := by
  unfold fOp
  exact cpt_hd1 hI
theorem cpt_fK {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fK (I y)) := by
  unfold fK
  exact cpt_tail1 (cpt_hd1 (cpt_dropN1 hI))
theorem cpt_fW {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fW (I y)) := by
  unfold fW
  exact cpt_tail1 (cpt_hd1 (cpt_dropN1 (cpt_dropN1 hI)))
theorem cpt_fN1 {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fN1 (I y)) := by
  unfold fN1
  exact cpt_hd1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI)))
theorem cpt_fN2 {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fN2 (I y)) := by
  unfold fN2
  exact cpt_hd1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI))))
theorem cpt_fTb {I : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => fTb (I y)) := by
  unfold fTb
  exact cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 (cpt_dropN1 hI))))
theorem cpt_lookup {tb idx : List Bool → List Bool} (htb : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) tb) (hidx : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) idx) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => lookup (tb y) (idx y)) := by
  unfold lookup
  exact cpt_tail1 (cpt_hd1 (cpt_iterLen cpt_dropN dropN_length hidx htb))
theorem cpt_splitK {kf sk : List Bool → List Bool} (hkf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) kf) (hsk : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) sk) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => splitK (kf y) (sk y)) := by
  unfold splitK
  exact cpt_iterGrow cpt_move 1 move_length hkf (cpt_pairB2 hsk (cpt_const []))
theorem cpt_pcSel {pc o n1 n2 valS : List Bool → List Bool} (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc) (ho : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) o)
    (hn1 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) n1) (hn2 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) n2) (hv : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) valS) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => pcSel (pc y) (o y) (n1 y) (n2 y) (valS y)) := by
  unfold pcSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  have h3 := cpt_tail1 h2
  have h4 := cpt_tail1 h3
  have h5 := cpt_tail1 h4
  have h6 := cpt_tail1 h5
  exact cpt_sel hpc hpc (cpt_sel ho (cpt_const []) (cpt_sel h1 hn1 (cpt_sel h2 hn1
    (cpt_sel h3 hn1 (cpt_sel h4 hn1 (cpt_sel h5 (cpt_sel hv hn2 hn1)
      (cpt_sel h6 (cpt_cons1 true hv) (cpt_const []))))))))
theorem cpt_stSel {pc o st valS valT : List Bool → List Bool} (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc) (ho : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) o)
    (hst : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) st) (hvS : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) valS) (hvT : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) valT) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => stSel (pc y) (o y) (st y) (valS y) (valT y)) := by
  unfold stSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  have h3 := cpt_tail1 h2
  have h4 := cpt_tail1 h3
  exact cpt_sel hpc hst (cpt_sel ho hst (cpt_sel h1 hst (cpt_sel h2 hvT (cpt_sel h3 hvT
    (cpt_sel h4 hvS hst)))))
theorem cpt_skSel {pc o sk r d pushed : List Bool → List Bool} (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc) (ho : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) o)
    (hsk : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) sk) (hr : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) r) (hd' : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) d) (hp : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pushed) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => skSel (pc y) (o y) (sk y) (r y) (d y) (pushed y)) := by
  unfold skSel
  have h1 := cpt_tail1 ho
  have h2 := cpt_tail1 h1
  exact cpt_sel hpc hsk (cpt_sel ho hsk (cpt_sel h1
    (cpt_sel hr hd' (cpt_app2 hd' (cpt_app2 hp hr)))
    (cpt_sel h2 (cpt_app2 hd' (cpt_popT1 hr)) hsk)))
theorem cpt_pcOut {ps pc st : List Bool → List Bool} (hps : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) ps) (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc)
    (hst : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) st) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => pcOut (ps y) (pc y) (st y)) := by
  unfold pcOut
  have hI := cpt_fetch hps hpc
  exact cpt_pcSel hpc (cpt_fOp hI) (cpt_fN1 hI) (cpt_fN2 hI) (cpt_lookup (cpt_fTb hI) hst)
theorem cpt_stOut {ps pc st sk : List Bool → List Bool} (hps : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) ps) (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc)
    (hst : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) st) (hsk : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) sk) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => stOut (ps y) (pc y) (st y) (sk y)) := by
  unfold stOut
  have hI := cpt_fetch hps hpc
  have hT := cpt_fTb hI
  exact cpt_stSel hpc (cpt_fOp hI) hst (cpt_lookup hT hst)
    (cpt_lookup hT (cpt_app2 (cpt_mulU2 hst (cpt_fW hI))
      (cpt_hd1 (cpt_unpairB1_1 (cpt_splitK (cpt_fK hI) hsk)))))
theorem cpt_skOut {ps pc st sk : List Bool → List Bool} (hps : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) ps) (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc)
    (hst : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) st) (hsk : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) sk) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => skOut (ps y) (pc y) (st y) (sk y)) := by
  unfold skOut
  have hI := cpt_fetch hps hpc
  have hS := cpt_splitK (cpt_fK hI) hsk
  exact cpt_skSel hpc (cpt_fOp hI) hsk (cpt_unpairB1_1 hS) (cpt_unpairB2_1 hS)
    (cpt_app2 (cpt_cons1 true (cpt_lookup (cpt_fTb hI) hst)) (cpt_const [false]))
theorem cpt_sstepParts {ps pc st sk : List Bool → List Bool} (hps : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) ps) (hpc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) pc)
    (hst : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) st) (hsk : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) sk) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => sstepParts (ps y) (pc y) (st y) (sk y)) := by
  unfold sstepParts
  exact cpt_pairB2 hps (cpt_pairB2 (cpt_pcOut hps hpc hst)
    (cpt_pairB2 (cpt_stOut hps hpc hst hsk) (cpt_skOut hps hpc hst hsk)))
theorem cpt_sstep : PEqualNP.Library.ComputableInPolyTime
    (fun x : List Bool => x) (fun x : List Bool => x) sstep := by
  have h2 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (unpairB y).2) := cpt_unpairB2
  have h22 := cpt_unpairB2_1 h2
  have h : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => sstepParts (unpairB y).1 (unpairB (unpairB y).2).1
      (unpairB (unpairB (unpairB y).2).2).1 (unpairB (unpairB (unpairB y).2).2).2) :=
    cpt_sstepParts cpt_unpairB1 (cpt_unpairB1_1 h2) (cpt_unpairB1_1 h22) (cpt_unpairB2_1 h22)
  exact h
end PEqualNP.Library.Universal
end
section
namespace PEqualNP.MetaComplexity.Helpers.Machines
open Turing PEqualNP.Library.Machines
namespace StrEq
abbrev SΓ (A : Type) : Bool × Bool → Type
  | (false, false) => A ⊕ A
  | (false, true) => Option A
  | (true, false) => Option A
  | (true, true) => Bool
inductive SL : Type
  | split
  | cmp
  deriving DecidableEq
instance : Fintype SL :=
  Fintype.ofList [SL.split, SL.cmp] (fun x => by cases x <;> simp)
abbrev Sσ (A : Type) : Type := Option A × Option A × Bool
variable {A : Type}
def eqProg [DecidableEq A] : SL → TM2.Stmt (SΓ A) SL (Sσ A)
  | .split =>
    .pop (false, false)
      (fun _ (o : Option (A ⊕ A)) => (o.bind Sum.getLeft?, o.bind Sum.getRight?, true))
      (.branch (fun s => s.1.isSome)
        (.push (false, true) (fun s => s.1) (.goto fun _ => .split))
        (.branch (fun s => s.2.1.isSome)
          (.push (true, false) (fun s => s.2.1) (.goto fun _ => .split))
          (.goto fun _ => .cmp)))
  | .cmp =>
    .pop (false, true) (fun s (o : Option (Option A)) => (o.join, s.2.1, s.2.2))
      (.pop (true, false) (fun s (o : Option (Option A)) => (s.1, o.join, s.2.2))
        (.branch (fun s => s.1.isSome || s.2.1.isSome)
          (.load (fun s => (none, none, s.2.2 && decide (s.1 = s.2.1))) (.goto fun _ => .cmp))
          (.push (true, true) (fun s => s.2.2) (.load (fun _ => (none, none, false)) .halt))))
def eqM (A : Type) [Fintype A] [DecidableEq A] : FinTM2 where
  K := Bool × Bool
  k₀ := (false, false)
  k₁ := (true, true)
  Γ := SΓ A
  Λ := SL
  main := .split
  σ := Sσ A
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype (A ⊕ A))
  m := eqProg
def lst (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) : ∀ k, List (SΓ A k)
  | (false, false) => l
  | (false, true) => u
  | (true, false) => v
  | (true, true) => o
theorem lst_in (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (false, false) = l := rfl
theorem lst_a (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (false, true) = u := rfl
theorem lst_b (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (true, false) = v := rfl
theorem lst_out (l : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    lst l u v o (true, true) = o := rfl
theorem lst_set_in (l l' : List (A ⊕ A)) (u v : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (false, false) l' = lst l' u v o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_a (l : List (A ⊕ A)) (u u' v : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (false, true) u' = lst l u' v o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_b (l : List (A ⊕ A)) (u v v' : List (Option A)) (o : List Bool) :
    Function.update (lst l u v o) (true, false) v' = lst l u v' o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_out (l : List (A ⊕ A)) (u v : List (Option A)) (o o' : List Bool) :
    Function.update (lst l u v o) (true, true) o' = lst l u v o' := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_start (l : List (A ⊕ A)) :
    lst l [] [] [] = Function.update (fun _ => [] : ∀ k, List (SΓ A k)) (false, false) l := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_end (o : List Bool) :
    lst ([] : List (A ⊕ A)) [] [] o =
      Function.update (fun _ => [] : ∀ k, List (SΓ A k)) (true, true) o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
abbrev SCfg (A : Type) : Type := TM2.Cfg (SΓ A) SL (Sσ A)
variable [DecidableEq A]
abbrev eqStep : Option (SCfg A) → Option (SCfg A) := flip bind (TM2.step eqProg)
theorem split_inl (s : Sσ A) (a : A) (l : List (A ⊕ A)) (u v : List (Option A))
    (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst (Sum.inl a :: l) u v o⟩ : SCfg A) =
      some ⟨some .split, (some a, none, true), lst l (some a :: u) v o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.bind_some, Sum.getLeft?_inl,
    Sum.getRight?_inl, Option.isSome_some, Bool.cond_true]
  rw [lst_set_in, lst_a, lst_set_a]
theorem split_inr (s : Sσ A) (a : A) (l : List (A ⊕ A)) (u v : List (Option A))
    (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst (Sum.inr a :: l) u v o⟩ : SCfg A) =
      some ⟨some .split, (none, some a, true), lst l u (some a :: v) o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.bind_some, Sum.getLeft?_inr,
    Sum.getRight?_inr, Option.isSome_some, Option.isSome_none, Bool.cond_true, Bool.cond_false]
  rw [lst_set_in, lst_b, lst_set_b]
theorem split_nil (s : Sσ A) (u v : List (Option A)) (o : List Bool) :
    TM2.step eqProg (⟨some .split, s, lst [] u v o⟩ : SCfg A) =
      some ⟨some .cmp, (none, none, true), lst [] u v o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_nil, List.tail_nil, Option.bind_none, Option.isSome_none, Bool.cond_false]
  rw [lst_set_in]
theorem cmp_step (s : Sσ A) (x y : List A) (o : List Bool) (h : x ≠ [] ∨ y ≠ []) :
    TM2.step eqProg (⟨some .cmp, s, lst [] (x.map some) (y.map some) o⟩ : SCfg A) =
      some ⟨some .cmp, (none, none, s.2.2 && decide (x.head? = y.head?)),
        lst [] (x.tail.map some) (y.tail.map some) o⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_a, lst_set_a, lst_b, lst_set_b]
  rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> simp at h ⊢
theorem cmp_nil (s : Sσ A) (o : List Bool) :
    TM2.step eqProg (⟨some .cmp, s, lst [] [] [] o⟩ : SCfg A) =
      some ⟨none, (none, none, false), lst [] [] [] (s.2.2 :: o)⟩ := by
  simp only [TM2.step, eqProg, TM2.stepAux]
  rw [lst_a, lst_set_a, lst_b, lst_set_b]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none, Bool.or_self,
    Bool.cond_false]
  rw [lst_out, lst_set_out]
theorem splitLoop :
    ∀ (l : List (A ⊕ A)) (u v : List (Option A)) (s : Sσ A),
      eqStep^[l.length + 1] (some (⟨some .split, s, lst l u v []⟩ : SCfg A)) =
        some ⟨some .cmp, (none, none, true),
          lst [] ((l.filterMap Sum.getLeft?).reverse.map some ++ u)
            ((l.filterMap Sum.getRight?).reverse.map some ++ v) []⟩ := by
  intro l
  induction l with
  | nil => intro u v s; exact split_nil s u v []
  | cons x l ih =>
    intro u v s
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : eqStep (some (⟨some .split, s, lst (Sum.inl a :: l) u v []⟩ : SCfg A)) =
          some ⟨some .split, (some a, none, true), lst l (some a :: u) v []⟩ :=
        split_inl s a l u v []
      rw [e, ih]
      simp [List.filterMap_cons]
    | inr a =>
      have e : eqStep (some (⟨some .split, s, lst (Sum.inr a :: l) u v []⟩ : SCfg A)) =
          some ⟨some .split, (none, some a, true), lst l u (some a :: v) []⟩ :=
        split_inr s a l u v []
      rw [e, ih]
      simp [List.filterMap_cons]
theorem flag_step (f : Bool) (x y : List A) :
    (f && decide (x.head? = y.head?) && decide (x.tail = y.tail)) = (f && decide (x = y)) := by
  rw [Bool.eq_iff_iff]
  rcases x with _ | ⟨a, x⟩ <;> rcases y with _ | ⟨b, y⟩ <;> simp [and_assoc]
  intro _ _
  exact decide_eq_true_iff
theorem cmpLoop :
    ∀ (n : ℕ) (x y : List A) (s : Sσ A), max x.length y.length = n →
      eqStep^[n + 1] (some (⟨some .cmp, s, lst [] (x.map some) (y.map some) []⟩ : SCfg A)) =
        some ⟨none, (none, none, false), lst [] [] [] [s.2.2 && decide (x = y)]⟩ := by
  intro n
  induction n with
  | zero =>
    intro x y s h
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx hy
    rw [show (s.2.2 && decide (([] : List A) = [])) = s.2.2 by simp]
    exact cmp_nil s []
  | succ n ih =>
    intro x y s h
    rw [Function.iterate_succ_apply]
    have hne : x ≠ [] ∨ y ≠ [] := by
      by_contra hc
      simp only [not_or, not_not] at hc
      rw [hc.1, hc.2] at h
      simp at h
    have e : eqStep (some (⟨some .cmp, s, lst [] (x.map some) (y.map some) []⟩ : SCfg A)) =
        some ⟨some .cmp, (none, none, s.2.2 && decide (x.head? = y.head?)),
          lst [] (x.tail.map some) (y.tail.map some) []⟩ := cmp_step s x y [] hne
    rw [e, ih x.tail y.tail _ (by simp only [List.length_tail]; omega)]
    exact congrArg (fun b => some (⟨none, (none, none, false), lst [] [] [] [b]⟩ : SCfg A))
      (flag_step s.2.2 x y)
theorem eq_run [Fintype A] (p : List A × List A) :
    ∃ n, n ≤ 2 * (Gen.gpair (p.1, p.2)).length + 2 ∧
      eqStep^[n] (some (initList (eqM A) (Gen.gpair (p.1, p.2)))) =
        some (haltList (eqM A) [decide (p.1 = p.2)]) := by
  have hs := splitLoop (Gen.gpair (p.1, p.2)) [] [] (none, none, false)
  rw [Gen.gpair_left, Gen.gpair_right, List.append_nil, List.append_nil] at hs
  have hc := cmpLoop (max p.1.reverse.length p.2.reverse.length) p.1.reverse p.2.reverse
    (none, none, true) rfl
  have hd : (true && decide (p.1.reverse = p.2.reverse)) = decide (p.1 = p.2) := by simp
  rw [hd] at hc
  refine ⟨(max p.1.reverse.length p.2.reverse.length + 1) +
    ((Gen.gpair (p.1, p.2)).length + 1), ?_, ?_⟩
  · rw [Gen.gpair_length, List.length_reverse, List.length_reverse]
    omega
  · refine (congrArg (fun c => eqStep^[_] (some c)) (initList_eq (eqM A) _)).trans
      (Eq.trans ?_ (congrArg some (haltList_eq (eqM A) [decide (p.1 = p.2)])).symm)
    show eqStep^[_]
      (some (⟨some .split, (none, none, false),
        Function.update (fun _ => []) (false, false) (Gen.gpair (p.1, p.2))⟩ : SCfg A)) =
      some (⟨none, (none, none, false),
        Function.update (fun _ => []) (true, true) [decide (p.1 = p.2)]⟩ : SCfg A)
    rw [← lst_start, ← lst_end, Function.iterate_add_apply, hs, hc]
end StrEq
open StrEq in
theorem strEq_polyTime {A : Type} [Fintype A] [DecidableEq A] :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : List A × List A => PEqualNP.Library.Machines.Gen.gpair (p.1, p.2))
      Computability.encodeBool (fun p : List A × List A => decide (p.1 = p.2))) :=
  ⟨{
    tm := eqM A
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun p =>
      { steps := Classical.choose (eq_run p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have hout : [decide (p.1 = p.2)] =
              List.map (Equiv.refl Bool).invFun
                (Computability.encodeBool (decide (p.1 = p.2))) := by
            rw [hm]
            rfl
          exact (congrArg (fun x => eqStep^[Classical.choose (eq_run p)]
            (some (initList (eqM A) x))) (hm _ (Gen.gpair (p.1, p.2)))).trans
            ((Classical.choose_spec (eq_run p)).2.trans
              (congrArg (fun x => some (haltList (eqM A) x)) hout))
        steps_le_m := by
          have h := (Classical.choose_spec (eq_run p)).1
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          exact h } }⟩
end PEqualNP.MetaComplexity.Helpers.Machines
end
section
namespace PEqualNP.Library.SearchHelpers.SatV
open PEqualNP.Search PEqualNP.Library PEqualNP.Library.Universal PEqualNP.Library.Machines
private theorem cptl {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private inductive IS : Type
  | b | t | f | e
  deriving DecidableEq
private instance : Fintype IS :=
  ⟨{.b, .t, .f, .e}, fun q => by cases q <;> simp⟩
private def hiD : IS → Bool → IS × Option Bool
  | .b, true => (.t, some true)
  | .b, false => (.f, some false)
  | .t, d => (.b, some d)
  | .f, d => (.e, some d)
  | .e, _ => (.e, none)
private theorem hiD_e (l : List Bool) : fstRun hiD (fun _ => none) IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, hiD, ih]
private theorem hiD_run : ∀ s : List Bool, fstRun hiD (fun _ => none) IS.b s = headI s
  | [] => rfl
  | [a] => by cases a <;> rfl
  | true :: d :: r => by simp [fstRun, hiD, headI, hiD_run r]
  | false :: d :: r => by simp [fstRun, hiD, headI, hiD_e]
private theorem cpt_headI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) headI :=
  fst_polyTime _ _ _ hiD (fun _ => none) IS.b (fun s => (hiD_run s).symm)
private def diD : IS → Bool → IS × Option Bool
  | .b, true => (.t, none)
  | .b, false => (.f, none)
  | .t, _ => (.b, none)
  | .f, _ => (.e, none)
  | .e, a => (.e, some a)
private theorem diD_e (l : List Bool) : fstRun diD (fun _ => none) IS.e l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, diD, ih]
private theorem diD_run : ∀ s : List Bool, fstRun diD (fun _ => none) IS.b s = dropI s
  | [] => rfl
  | [a] => by cases a <;> rfl
  | true :: d :: r => by simp [fstRun, diD, dropI, diD_run r]
  | false :: d :: r => by simp [fstRun, diD, dropI, diD_e]
private theorem cpt_dropI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) dropI :=
  fst_polyTime _ _ _ diD (fun _ => none) IS.b (fun s => (diD_run s).symm)
private def poD : IS → Bool → IS × Option Bool
  | .b, _ => (.t, none)
  | .t, true => (.e, some true)
  | _, _ => (.e, none)
private theorem poD_e (l : List Bool) : fstRun poD (fun _ => none) IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, poD, ih]
private theorem poD_run (s : List Bool) :
    fstRun poD (fun _ => none) IS.b s = bflag (polB s) := by
  rcases s with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · cases b <;> simp [fstRun, poD, poD_e, polB, bflag]
private theorem cpt_polF : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (polB s)) :=
  fst_polyTime _ _ _ poD (fun _ => none) IS.b (fun s => (poD_run s).symm)
private def ieD : IS → Bool → IS × Option Bool
  | .b, false => (.f, none)
  | .f, false => (.t, none)
  | .t, _ => (.t, none)
  | _, _ => (.e, none)
private def ieF : IS → Option Bool
  | .t => some true
  | _ => none
private theorem ieD_e (l : List Bool) : fstRun ieD ieF IS.e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, ieD, ih]
private theorem ieD_t (l : List Bool) : fstRun ieD ieF IS.t l = [true] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun, ieD, ih]
private theorem ieD_run (s : List Bool) : fstRun ieD ieF IS.b s = bflag (isEnd s) := by
  rcases s with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> simp [fstRun, ieD, ieD_e, ieD_t, isEnd, bflag]
private theorem cpt_isEndF : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (isEnd s)) :=
  fst_polyTime _ _ _ ieD ieF IS.b (fun s => (ieD_run s).symm)
private theorem cpt_wfF : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (wfB s)) :=
  fst_polyTime _ _ _ (fun (q : WS) (a : Bool) => (wfD q a, (none : Option Bool)))
    (fun q => if q = WS.a then some true else none) WS.a (fun s => wfB_eq_fstRun s)
private theorem flag_ne (F : List Bool) : sel F [] [true] = bflag (!F.isEmpty) := by
  cases F <;> simp [sel, bflag]
private theorem flag_em (F : List Bool) : sel F [true] [] = bflag F.isEmpty := by
  cases F <;> simp [sel, bflag]
private theorem flag_lit (m p : Bool) :
    sel (bflag m) (sel (bflag p) [true] []) (bflag p) = bflag ((m && p) || (!m && !p)) := by
  cases m <;> cases p <;> simp [sel, bflag]
private theorem flag_fin (a : Bool) (B : List Bool) :
    (!(sel (bflag a) [] (sel B [true] [])).isEmpty) = (a && B.isEmpty) := by
  cases a <;> cases B <;> simp [sel, bflag]
private theorem cpt_eqF {u v : List Bool → List Bool} (hu : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) u) (hv : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) v) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (decide (u s = v s))) := by
  have s : ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
    PEqualNP.MetaComplexity.Helpers.Machines.strEq_polyTime (A := Bool)
  exact cptl (cpt_bitFlag (cpt_comp (cpt_pair hu hv) s)) (fun _ => rfl)
private theorem cpt_memStep : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) memStep := by
  have hc : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB s).1) := cpt_unpairB1
  have h2 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB s).2) := cpt_unpairB2
  have hr : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB (unpairB s).2).1) := cpt_unpairB1_1 h2
  have hfl : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB (unpairB s).2).2) := cpt_unpairB2_1 h2
  have hd : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => dropI (unpairB (unpairB s).2).1) := cpt_comp hr cpt_dropI
  have hh : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => headI (unpairB (unpairB s).2).1) := cpt_comp hr cpt_headI
  have he : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (decide (headI (unpairB (unpairB s).2).1 = (unpairB s).1))) :=
    cpt_eqF hh hc
  exact cptl (cpt_pairB2 hc (cpt_pairB2 hd (cpt_app2 hfl he))) (fun _ => rfl)
private theorem cpt_memB {C W : List Bool → List Bool} (hC : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) C) (hW : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) W) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (memB (C s) (W s))) := by
  have hit : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => memStep^[(W s).length] (pairB (C s) (pairB (W s) []))) :=
    cpt_iterGrow cpt_memStep 3 memStep_length hW (cpt_pairB2 hC (cpt_pairB2 hW (cpt_const [])))
  have hF : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s =>
      (unpairB (unpairB (memStep^[(W s).length] (pairB (C s) (pairB (W s) [])))).2).2) :=
    cpt_unpairB2_1 (cpt_unpairB2_1 hit)
  exact cptl (cpt_sel hF (cpt_const []) (cpt_const [true])) (fun s => flag_ne _)
private theorem cpt_litB {I W : List Bool → List Bool} (hI : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) I) (hW : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) W) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (litB (I s) (W s))) := by
  have hM : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (memB (I s).tail.tail (W s))) :=
    cpt_memB (cpt_tail1 (cpt_tail1 hI)) hW
  have hP : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (polB (I s))) :=
    cptl (cpt_comp hI cpt_polF) (fun _ => rfl)
  exact cptl (cpt_sel hM (cpt_sel hP (cpt_const [true]) (cpt_const [])) hP)
    (fun s => flag_lit _ _)
private theorem cpt_evStep : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) evStep := by
  have hW : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => stW s) := cpt_unpairB1
  have h2 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB s).2) := cpt_unpairB2
  have hR : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => stR s) := cpt_unpairB1_1 h2
  have h3 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB (unpairB s).2).2) := cpt_unpairB2_1 h2
  have hC : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => stC s) := cpt_unpairB1_1 h3
  have hB : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => stB s) := cpt_unpairB2_1 h3
  have hD : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => dropI (stR s)) := cpt_comp hR cpt_dropI
  have hH : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => headI (stR s)) := cpt_comp hR cpt_headI
  have hEnd : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (isEnd (stR s))) :=
    cptl (cpt_comp hR cpt_isEndF) (fun _ => rfl)
  have hL : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (litB (headI (stR s)) (stW s))) := cpt_litB hH hW
  have hE : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (stC s).isEmpty) :=
    cptl (cpt_sel hC (cpt_const [true]) (cpt_const [])) (fun s => flag_em _)
  exact cptl (cpt_pairB2 hW (cpt_pairB2 hD (cpt_sel hEnd
    (cpt_pairB2 (cpt_app2 hC hL) hB) (cpt_pairB2 (cpt_const []) (cpt_app2 hB hE)))))
    (fun _ => rfl)
private theorem neS_true (l : List Bool) :
    fstRun (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool))) (fun q => some q) true l =
      [true] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, ih]
private theorem cpt_neS :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun l : List Bool => !l.isEmpty) :=
  fst_polyTime _ _ _ (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool)))
    (fun q => some q) false (fun l => by
      cases l with
      | nil => rfl
      | cons b l => simp [fstRun, neS_true, Computability.encodeBool])
private theorem cpt_SVS :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun s : List Bool => SV ((unpairB s).1, (unpairB s).2)) := by
  have hx : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB s).1) := cpt_unpairB1
  have hw : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (unpairB s).2) := cpt_unpairB2
  have hit : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => evStep^[((unpairB s).1).length]
      (pairB (unpairB s).2 (pairB (unpairB s).1 (pairB [] [])))) :=
    cpt_iterGrow cpt_evStep 5 evStep_length hx
      (cpt_pairB2 hw (cpt_pairB2 hx (cpt_pairB2 (cpt_const []) (cpt_const []))))
  have hB : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => stB (evStep^[((unpairB s).1).length]
      (pairB (unpairB s).2 (pairB (unpairB s).1 (pairB [] []))))) :=
    cpt_unpairB2_1 (cpt_unpairB2_1 (cpt_unpairB2_1 hit))
  have hwf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => bflag (wfB (unpairB s).1)) :=
    cptl (cpt_comp hx cpt_wfF) (fun _ => rfl)
  have all := cpt_sel hwf (cpt_const []) (cpt_sel hB (cpt_const [true]) (cpt_const []))
  exact cptl (cpt_comp all cpt_neS) (fun s => flag_fin _ _)
theorem cpt_SV : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    Computability.encodeBool SV :=
  cptl (cpt_comp cpt_pairB cpt_SVS) (fun p => by
    obtain ⟨x, w⟩ := p
    simp only [unpairB_pairB])
end PEqualNP.Library.SearchHelpers.SatV
end
section
theorem PEqualNP.Library.L029 : PEqualNP.Search.SAT ∈ PEqualNP.Library.NP :=
  PEqualNP.Library.SearchHelpers.SatV.SAT_in_NP_of PEqualNP.Library.SearchHelpers.SatV.cpt_SV
end
section
theorem PEqualNP.Library.L003 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P ↔
    ∃ p : Polynomial ℕ, L ∈ PEqualNP.Library.DTIME (fun n : ℕ => Polynomial.eval n p) := by
  intro L
  constructor
  · rintro ⟨f, hf, ⟨c⟩⟩
    exact ⟨c.time, f, hf, c.toTM2ComputableInTime, fun n => le_rfl⟩
  · rintro ⟨p, f, hf, c, hc⟩
    refine ⟨f, hf, ⟨⟨c.toTM2ComputableAux, p, fun a => ?_⟩⟩⟩
    exact ⟨(c.outputsFun a).toEvalsTo, (c.outputsFun a).steps_le_m.trans (hc _)⟩
end
section
namespace PEqualNP.Library.Helpers.Tableau
open PEqualNP.CircuitLowerBounds
inductive Ex (α : Type) where
  | var : α → Ex α
  | const : Bool → Ex α
  | not : Ex α → Ex α
  | and : Ex α → Ex α → Ex α
  | or : Ex α → Ex α → Ex α
namespace Ex
variable {α β : Type}
def eval (ρ : α → Bool) : Ex α → Bool
  | var a => ρ a
  | const b => b
  | not e => !(eval ρ e)
  | and e f => eval ρ e && eval ρ f
  | or e f => eval ρ e || eval ρ f
def size : Ex α → ℕ
  | var _ => 1
  | const _ => 1
  | not e => size e + 1
  | and e f => size e + size f + 1
  | or e f => size e + size f + 1
def bind (σ : α → Ex β) : Ex α → Ex β
  | var a => σ a
  | const b => const b
  | not e => not (bind σ e)
  | and e f => and (bind σ e) (bind σ f)
  | or e f => or (bind σ e) (bind σ f)
theorem eval_bind (ρ : β → Bool) (σ : α → Ex β) (e : Ex α) :
    eval ρ (bind σ e) = eval (fun a => eval ρ (σ a)) e := by
  induction e with
  | var a => rfl
  | const b => rfl
  | not e ih => simp [bind, eval, ih]
  | and e f ih1 ih2 => simp [bind, eval, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, eval, ih1, ih2]
theorem size_bind (σ : α → Ex β) (hσ : ∀ a, size (σ a) = 1) (e : Ex α) :
    size (bind σ e) = size e := by
  induction e with
  | var a => exact hσ a
  | const b => rfl
  | not e ih => simp [bind, size, ih]
  | and e f ih1 ih2 => simp [bind, size, ih1, ih2]
  | or e f ih1 ih2 => simp [bind, size, ih1, ih2]
end Ex
open Ex
def run (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W
theorem run_wires (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl
theorem run_append (gs gs' : List Gate) (W : List Bool) :
    run (gs ++ gs') W = run gs' (run gs W) := by
  simp [run, List.foldl_append]
theorem run_nil (W : List Bool) : run [] W = W := rfl
theorem run_single (g : Gate) (W : List Bool) :
    run [g] W = W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)] := rfl
theorem run_prefix (gs : List Gate) : ∀ W : List Bool, ∃ t, run gs W = W ++ t := by
  induction gs with
  | nil => intro W; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro W
    obtain ⟨t, ht⟩ := ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => W.getD i false)] ++ t, ?_⟩
    change run gs _ = _
    rw [ht, List.append_assoc]
theorem length_run (gs : List Gate) : ∀ W : List Bool, (run gs W).length = W.length + gs.length := by
  induction gs with
  | nil => intro W; simp [run]
  | cons g gs ih =>
    intro W
    change (run gs _).length = _
    rw [ih]; simp; omega
theorem getD_run (gs : List Gate) (W : List Bool) (i : ℕ) (h : i < W.length) :
    (run gs W).getD i false = W.getD i false := by
  obtain ⟨t, ht⟩ := run_prefix gs W
  rw [ht, List.getD_append _ _ _ _ h]
def Rep {α : Type} (W : List Bool) (w : α → ℕ) (ρ : α → Bool) : Prop :=
  ∀ a, w a < W.length ∧ W.getD (w a) false = ρ a
theorem rep_run {α : Type} {W : List Bool} {w : α → ℕ} {ρ : α → Bool} (h : Rep W w ρ)
    (gs : List Gate) : Rep (run gs W) w ρ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [length_run]; have := (h a).1; omega
  · rw [getD_run _ _ _ (h a).1]; exact (h a).2
def Basic (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
section compile
variable {α : Type} (w : α → ℕ)
def compile : Ex α → ℕ → List Gate × ℕ
  | .var a, _ => ([], w a)
  | .const b, N => ([⟨if b then GateOp.and else GateOp.or, []⟩], N)
  | .not e, N =>
    let p := compile e N
    (p.1 ++ [⟨GateOp.not, [p.2]⟩], N + p.1.length)
  | .and e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.and, [p.2, q.2]⟩], N + p.1.length + q.1.length)
  | .or e f, N =>
    let p := compile e N
    let q := compile f (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨GateOp.or, [p.2, q.2]⟩], N + p.1.length + q.1.length)
theorem compile_basic : ∀ (e : Ex α) (N : ℕ), ∀ g ∈ (compile w e N).1, Basic g
  | .var a, N => by simp [compile]
  | .const b, N => by
    intro g hg
    simp only [compile, List.mem_singleton] at hg
    subst hg
    cases b <;> simp [Basic]
  | .not e, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact compile_basic e N g hg
    · subst hg; simp [Basic]
  | .and e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]
  | .or e f, N => by
    intro g hg
    simp only [compile, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact compile_basic e N g hg
    · exact compile_basic f _ g hg
    · subst hg; simp [Basic]
theorem compile_length : ∀ (e : Ex α) (N : ℕ), (compile w e N).1.length ≤ size e
  | .var a, N => by simp [compile, size]
  | .const b, N => by simp [compile, size]
  | .not e, N => by
    have := compile_length e N
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .and e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega
  | .or e f, N => by
    have := compile_length e N
    have := compile_length f (N + (compile w e N).1.length)
    simp only [compile, size, List.length_append, List.length_singleton]; omega
theorem getD_snoc_len (W : List Bool) (b : Bool) : (W ++ [b]).getD W.length false = b := by
  simp
theorem compile_spec : ∀ (e : Ex α) (W : List Bool) (ρ : α → Bool), Rep W w ρ →
    (compile w e W.length).2 < W.length + (compile w e W.length).1.length ∧
    (run (compile w e W.length).1 W).getD (compile w e W.length).2 false = eval ρ e
  | .var a, W, ρ, h => by
    simp only [compile, List.length_nil, Nat.add_zero, run_nil, eval]
    exact h a
  | .const b, W, ρ, h => by
    simp only [compile, List.length_singleton, run_single, eval]
    refine ⟨by omega, ?_⟩
    rw [getD_snoc_len]
    cases b <;> simp [GateOp.eval]
  | .not e, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    have hl := length_run (compile w e W.length).1 W
    rw [← hl, getD_snoc_len]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    exact congrArg _ h2
  | .and e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
      Bool.and_true]
    exact congrArg₂ _ e2 h4
  | .or e f, W, ρ, h => by
    obtain ⟨h1, h2⟩ := compile_spec e W ρ h
    set p := compile w e W.length
    have hl := length_run p.1 W
    have h' := rep_run h p.1
    obtain ⟨h3, h4⟩ := compile_spec f (run p.1 W) ρ h'
    rw [hl] at h3 h4
    simp only [compile, List.length_append, List.length_singleton, run_append, run_single,
      eval]
    refine ⟨by omega, ?_⟩
    set q := compile w f (W.length + p.1.length)
    have hl2 := length_run q.1 (run p.1 W)
    rw [hl] at hl2
    have e1 : W.length + p.1.length + q.1.length = (run q.1 (run p.1 W)).length := by
      rw [hl2]
    rw [e1, getD_snoc_len]
    have e2 : (run q.1 (run p.1 W)).getD p.2 false = eval ρ e := by
      rw [getD_run _ _ _ (by rw [hl]; omega), h2]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    exact congrArg₂ _ e2 h4
end compile
def Sim {α β : Type} (F : (α → Bool) → (β → Bool)) (s : ℕ) : Prop :=
  ∀ (N : ℕ) (w : α → ℕ), ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
    gs.length ≤ s ∧ ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
      Rep (run gs W) w' (F ρ)
theorem sim_mono {α β : Type} {F : (α → Bool) → (β → Bool)} {s t : ℕ} (h : Sim F s)
    (hst : s ≤ t) : Sim F t := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := h N w
  exact ⟨gs, w', h1, h2.trans hst, h3⟩
theorem sim_id {α : Type} : Sim (fun ρ : α → Bool => ρ) 0 := by
  intro N w
  exact ⟨[], w, by simp, by simp, fun W ρ _ h => h⟩
theorem sim_comp {α β γ : Type} {F : (α → Bool) → (β → Bool)} {G : (β → Bool) → (γ → Bool)}
    {s t : ℕ} (hF : Sim F s) (hG : Sim G t) : Sim (fun ρ => G (F ρ)) (s + t) := by
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := hF N w
  obtain ⟨gs', w'', h1', h2', h3'⟩ := hG (N + gs.length) w'
  refine ⟨gs ++ gs', w'', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h1 g hg
    · exact h1' g hg
  · rw [List.length_append]; omega
  · intro W ρ hW hR
    rw [run_append]
    exact h3' _ _ (by rw [length_run, hW]) (h3 W ρ hW hR)
theorem sim_iter {α : Type} {F : (α → Bool) → (α → Bool)} {s : ℕ} (hF : Sim F s) :
    ∀ k : ℕ, Sim (F^[k]) (k * s) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact sim_id
  | succ k ih =>
    have := sim_comp hF ih
    refine sim_mono ?_ (by rw [Nat.succ_mul, Nat.add_comm])
    rw [Function.iterate_succ]; exact this
theorem sim_layer_list {α β : Type} (e : β → Ex α) (l : List β) (N : ℕ) (w : α → ℕ) :
    ∃ (gs : List Gate) (w' : β → ℕ), (∀ g ∈ gs, Basic g) ∧
      gs.length ≤ (l.map fun b => size (e b)).sum ∧
      ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        ∀ b ∈ l, w' b < (run gs W).length ∧ (run gs W).getD (w' b) false = eval ρ (e b) := by
  classical
  induction l generalizing N with
  | nil => exact ⟨[], fun _ => 0, by simp, by simp, fun W ρ _ _ b hb => by simp at hb⟩
  | cons b l ih =>
    have c0 := compile_basic w (e b) N
    have cL := compile_length w (e b) N
    have cS : ∀ (W : List Bool) (ρ : α → Bool), W.length = N → Rep W w ρ →
        (compile w (e b) N).2 < N + (compile w (e b) N).1.length ∧
        (run (compile w (e b) N).1 W).getD (compile w (e b) N).2 false = eval ρ (e b) := by
      intro W ρ hW hR; subst hW; exact compile_spec w (e b) W ρ hR
    generalize compile w (e b) N = p at c0 cL cS
    obtain ⟨gs, w', h1, h2, h3⟩ := ih (N + p.1.length)
    refine ⟨p.1 ++ gs, fun b' => if b' = b then p.2 else w' b', ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact c0 g hg
      · exact h1 g hg
    · simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · intro W ρ hW hR b' hb'
      rw [run_append]
      have hl := length_run p.1 W
      have hR' := rep_run hR p.1
      by_cases hbb : b' = b
      · subst hbb
        simp only [ite_true]
        obtain ⟨c1, c2⟩ := cS W ρ hW hR
        refine ⟨?_, ?_⟩
        · rw [length_run, hl]; omega
        · rw [getD_run _ _ _ (by rw [hl]; omega)]; exact c2
      · simp only [hbb, ite_false]
        have hb'' : b' ∈ l := by
          rcases List.mem_cons.1 hb' with h | h
          · exact absurd h hbb
          · exact h
        exact h3 (run p.1 W) ρ (by rw [hl, hW]) hR' b' hb''
theorem sim_layer {α β : Type} [Fintype β] (e : β → Ex α) :
    Sim (fun ρ b => eval ρ (e b)) (∑ b, size (e b)) := by
  classical
  intro N w
  obtain ⟨gs, w', h1, h2, h3⟩ := sim_layer_list e Finset.univ.toList N w
  refine ⟨gs, w', h1, ?_, ?_⟩
  · refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_map_toList]
  · intro W ρ hW hR b
    exact h3 W ρ hW hR b (Finset.mem_toList.2 (Finset.mem_univ b))
theorem exists_ex_fin : ∀ (k : ℕ) (f : (Fin k → Bool) → Bool),
    ∃ E : Ex (Fin k), size E + 6 ≤ 7 * 2 ^ k ∧ ∀ ρ, eval ρ E = f ρ
  | 0, f => ⟨Ex.const (f fun i => i.elim0), by simp [size], fun ρ => by
      simp only [eval]; congr 1; funext i; exact i.elim0⟩
  | k + 1, f => by
    obtain ⟨E1, s1, e1⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ true))
    obtain ⟨E0, s0, e0⟩ := exists_ex_fin k (fun τ => f (Fin.snoc τ false))
    let σ : Fin k → Ex (Fin (k + 1)) := fun i => Ex.var i.castSucc
    have hσ : ∀ i, size (σ i) = 1 := fun i => rfl
    refine ⟨Ex.or (Ex.and (Ex.var (Fin.last k)) (bind σ E1))
      (Ex.and (Ex.not (Ex.var (Fin.last k))) (bind σ E0)),
      ?_, ?_⟩
    · simp only [size, size_bind σ hσ]; rw [pow_succ]; omega
    · intro ρ
      simp only [eval, eval_bind, σ, e1, e0]
      have h := Fin.snoc_init_self ρ
      cases hl : ρ (Fin.last k)
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
        conv_rhs => rw [← h, hl]
        rfl
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        conv_rhs => rw [← h, hl]
        rfl
theorem exists_ex {V : Type} [Fintype V] (f : (V → Bool) → Bool) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ ρ, eval ρ E = f ρ := by
  let e := Fintype.equivFin V
  obtain ⟨E, s, h⟩ := exists_ex_fin (Fintype.card V) (fun τ => f (fun v => τ (e v)))
  let σ : Fin (Fintype.card V) → Ex V := fun i => Ex.var (e.symm i)
  refine ⟨bind σ E, by rw [size_bind σ (fun _ => rfl)]; exact s, fun ρ => ?_⟩
  rw [eval_bind, h]
  simp [σ, eval]
theorem exists_ex_det {X V : Type} [Fintype V] (enc : X → V → Bool) (P : X → Prop)
    (f : X → Bool) (hdet : ∀ x y, P x → P y → enc x = enc y → f x = f y) :
    ∃ E : Ex V, size E + 6 ≤ 7 * 2 ^ Fintype.card V ∧ ∀ x, P x → eval (enc x) E = f x := by
  classical
  let F : (V → Bool) → Bool := fun b => if h : ∃ x, P x ∧ enc x = b then f h.choose else false
  obtain ⟨E, s, h⟩ := exists_ex F
  refine ⟨E, s, fun x hx => ?_⟩
  rw [h]
  have hex : ∃ y, P y ∧ enc y = enc x := ⟨x, hx, rfl⟩
  simp only [F, hex]
  exact hdet _ _ hex.choose_spec.1 hx hex.choose_spec.2
end PEqualNP.Library.Helpers.Tableau
end
section
open Turing
namespace PEqualNP.Library.Helpers.Enum
section tr
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
  {K' : Type} [DecidableEq K'] {G Λ' σ' : Type}
  (eK : K ≃ K') (eΛ : Λ → Λ') (eσ : σ ≃ σ') (π : (Σ k, Γ k) → G) (ι : ∀ k, G → Option (Γ k))
def tr : TM2.Stmt Γ Λ σ → TM2.Stmt (fun _ : K' => G) Λ' σ'
  | .push k f q => .push (eK k) (fun v => π ⟨k, f (eσ.symm v)⟩) (tr q)
  | .peek k f q => .peek (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .pop k f q => .pop (eK k) (fun v o => eσ (f (eσ.symm v) (o.bind (ι k)))) (tr q)
  | .load a q => .load (fun v => eσ (a (eσ.symm v))) (tr q)
  | .branch f q₁ q₂ => .branch (fun v => f (eσ.symm v)) (tr q₁) (tr q₂)
  | .goto f => .goto (fun v => eΛ (f (eσ.symm v)))
  | .halt => .halt
def mapS (S : ∀ k, List (Γ k)) : K' → List G :=
  fun k' => (S (eK.symm k')).map (fun s => π ⟨eK.symm k', s⟩)
def mapC (c : TM2.Cfg Γ Λ σ) : TM2.Cfg (fun _ : K' => G) Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, mapS eK π c.stk⟩
def pushSet : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSet q
  | .peek _ _ q => pushSet q
  | .pop _ _ q => pushSet q
  | .load _ q => pushSet q
  | .branch _ q₁ q₂ => pushSet q₁ ∪ pushSet q₂
  | .goto _ => ∅
  | .halt => ∅
theorem pushSet_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSet q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty
def Good (T : Set (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ s ∈ S k, (⟨k, s⟩ : Σ k, Γ k) ∈ T
theorem mapS_apply (S : ∀ k, List (Γ k)) (k : K) :
    mapS eK π S (eK k) = (S k).map (fun s => π ⟨k, s⟩) := by
  unfold mapS
  rw [Equiv.symm_apply_apply]
theorem mapS_update (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    mapS eK π (Function.update S k l) =
      Function.update (mapS eK π S) (eK k) (l.map (fun s => π ⟨k, s⟩)) := by
  funext k'
  obtain ⟨j, rfl⟩ := eK.surjective k'
  rw [mapS_apply]
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (eK.injective.ne h), mapS_apply]
theorem mapS_empty : mapS eK π (fun _ => ([] : List (Γ _))) = fun _ => [] := rfl
variable {π ι} (T : Set (Σ k, Γ k))
theorem good_update {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, (⟨k, s⟩ : Σ k, Γ k) ∈ T) : Good T (Function.update S k l) := by
  intro j s hs
  by_cases h : j = k
  · subst h; rw [Function.update_self] at hs; exact hl s hs
  · rw [Function.update_of_ne h] at hs; exact hS j s hs
theorem head_bind (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) :
    ((mapS eK π S (eK k)).head?).bind (ι k) = (S k).head? := by
  rw [mapS_apply]
  have hk := hS k
  cases h : S k with
  | nil => rfl
  | cons s r =>
    rw [h] at hk
    simp only [List.map_cons, List.head?_cons, Option.bind_some]
    exact hι k s (hk s (by simp))
theorem stepAux_tr (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) (v : σ) (S : ∀ k, List (Γ k)) (hS : Good T S) :
    TM2.stepAux (tr eK eΛ eσ π ι q) (eσ v) (mapS eK π S) = mapC eK eΛ eσ π (TM2.stepAux q v S) ∧
      Good T (TM2.stepAux q v S).stk := by
  induction q generalizing v S with
  | push k f q ih =>
    have hq' : pushSet q ⊆ T := fun x hx => hq (Or.inr hx)
    have hf : (⟨k, f v⟩ : Σ k, Γ k) ∈ T := hq (Or.inl ⟨v, rfl⟩)
    have hS' : Good T (Function.update S k (f v :: S k)) := by
      refine good_update T hS k _ (fun s hs => ?_)
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hf
      · exact hS k s hs
    have e : Function.update (mapS eK π S) (eK k) (π ⟨k, f (eσ.symm (eσ v))⟩ :: mapS eK π S (eK k))
        = mapS eK π (Function.update S k (f v :: S k)) := by
      rw [mapS_update, mapS_apply, Equiv.symm_apply_apply, List.map_cons]
    simp only [tr, TM2.stepAux]
    rw [e]
    exact ih hq' v _ hS'
  | peek k f q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k]
    exact ih hq _ S hS
  | pop k f q ih =>
    have hS' : Good T (Function.update S k (S k).tail) :=
      good_update T hS k _ (fun s hs => hS k s (List.mem_of_mem_tail hs))
    have e : Function.update (mapS eK π S) (eK k) (mapS eK π S (eK k)).tail
        = mapS eK π (Function.update S k (S k).tail) := by
      rw [mapS_update, mapS_apply, List.map_tail]
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply, head_bind eK T hι hS k, e]
    exact ih hq _ _ hS'
  | load a q ih =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr, TM2.stepAux]
    rw [Equiv.symm_apply_apply]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f =>
    simp only [tr, TM2.stepAux, Equiv.symm_apply_apply]
    exact ⟨rfl, hS⟩
  | halt =>
    simp only [tr, TM2.stepAux]
    exact ⟨rfl, hS⟩
theorem mapC_inj (hι : ∀ k s, (⟨k, s⟩ : Σ k, Γ k) ∈ T → ι k (π ⟨k, s⟩) = some s)
    (heΛ : Function.Injective eΛ) {c c' : TM2.Cfg Γ Λ σ} (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : mapC eK eΛ eσ π c = mapC eK eΛ eσ π c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  simp only [mapC, TM2.Cfg.mk.injEq] at h
  obtain ⟨hl, hv, hS⟩ := h
  have hl' : l = l' := Option.map_injective heΛ hl
  have hv' : v = v' := eσ.injective hv
  subst hl' hv'
  have hS' : S = S' := by
    funext k
    have e := congrFun hS (eK k)
    rw [mapS_apply, mapS_apply] at e
    have e2 := congrArg (List.map (ι k)) e
    rw [List.map_map, List.map_map] at e2
    have r1 : (S k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc k s hs))
    have r2 : (S' k).map (ι k ∘ fun s => π ⟨k, s⟩) = (S' k).map some :=
      List.map_congr_left (fun s hs => hι k s (hc' k s hs))
    rw [r1, r2] at e2
    exact List.map_injective_iff.mpr (Option.some_injective _) e2
  rw [hS']
end tr
end PEqualNP.Library.Helpers.Enum
end
section
open Turing
namespace PEqualNP.Library.Helpers.Tableau
section stmt
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pops : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pops q
  | .peek _ _ q => pops q + 1
  | .pop _ _ q => pops q + 1
  | .load _ q => pops q
  | .branch _ q₁ q₂ => max (pops q₁) (pops q₂)
  | .goto _ => 0
  | .halt => 0
theorem update_append (P R : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    Function.update (fun k => P k ++ R k) k (l ++ R k) =
      fun k' => Function.update P k l k' ++ R k' := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update_of_ne h]
theorem head_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).head? = P.head? := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp
theorem tail_append_of (P R : List α) (h : 1 ≤ P.length ∨ R = []) :
    (P ++ R).tail = P.tail ++ R := by
  rcases h with h | h
  · cases P with
    | nil => simp at h
    | cons a P => rfl
  · subst h; simp
theorem stepAux_split (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (P R : ∀ k, List (Γ k)),
    (∀ k, pops q ≤ (P k).length ∨ R k = []) →
    TM2.stepAux q v (fun k => P k ++ R k) =
      ⟨(TM2.stepAux q v P).l, (TM2.stepAux q v P).var,
        fun k => (TM2.stepAux q v P).stk k ++ R k⟩ := by
  induction q with
  | push k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : Function.update (fun k => P k ++ R k) k (f v :: (P k ++ R k)) =
        fun k' => Function.update P k (f v :: P k) k' ++ R k' := by
      rw [← update_append]; rfl
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_cons]; simp only [pops] at h; omega
      · rw [Function.update_of_ne hk]; exact h
    · right; exact h
  | peek k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have e : (P k ++ R k).head? = (P k).head? := by
      apply head_append_of
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [e]
    apply ih
    intro k'
    rcases h k' with h | h
    · left; simp only [pops] at h; omega
    · right; exact h
  | pop k f q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    have h1 : 1 ≤ (P k).length ∨ R k = [] := by
      rcases h k with h | h
      · left; simp only [pops] at h; omega
      · right; exact h
    rw [head_append_of _ _ h1, tail_append_of _ _ h1, update_append]
    apply ih
    intro k'
    rcases h k' with h | h
    · left
      by_cases hk : k' = k
      · subst hk; simp only [Function.update_self, List.length_tail]; simp only [pops] at h
        omega
      · rw [Function.update_of_ne hk]; simp only [pops] at h; omega
    · right; exact h
  | load a q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    exact ih _ P R (fun k => by simpa [pops] using h k)
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v P R h
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
    · exact ih₁ v P R (fun k => by
        rcases h k with h | h
        · left; simp only [pops] at h; omega
        · right; exact h)
  | goto f => intro v P R h; rfl
  | halt => intro v P R h; rfl
theorem stepAux_take (q : TM2.Stmt Γ Λ σ) (d : ℕ) (hd : pops q ≤ d) (v : σ)
    (S : ∀ k, List (Γ k)) :
    TM2.stepAux q v S =
      ⟨(TM2.stepAux q v (fun k => (S k).take d)).l,
        (TM2.stepAux q v (fun k => (S k).take d)).var,
        fun k => (TM2.stepAux q v (fun k => (S k).take d)).stk k ++ (S k).drop d⟩ := by
  have e : S = fun k => (S k).take d ++ (S k).drop d := by
    funext k; simp
  conv_lhs => rw [e]
  apply stepAux_split
  intro k
  by_cases h : d ≤ (S k).length
  · left; rw [List.length_take]; omega
  · right; rw [List.drop_eq_nil_iff]; omega
open PEqualNP.Library.Helpers.Enum in
theorem good_stepAux (T : Set (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) (hq : pushSet q ⊆ T) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)), Good T S → Good T (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih (fun x hx => hq (Or.inr hx))
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      rcases List.mem_cons.1 hs with hs | hs
      · subst hs; exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS k' s hs
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | peek k f q ih => intro v S hS; exact ih hq _ S hS
  | pop k f q ih =>
    intro v S hS
    simp only [TM2.stepAux]
    apply ih hq
    intro k' s hs
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at hs
      exact hS k' s (List.mem_of_mem_tail hs)
    · rw [Function.update_of_ne hk] at hs; exact hS k' s hs
  | load a q ih => intro v S hS; exact ih hq _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto f => intro v S hS; exact hS
  | halt => intro v S hS; exact hS
end stmt
section run
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def stepT (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (M l) c.var c.stk
theorem stepT_of_step (M : Λ → TM2.Stmt Γ Λ σ) (c c' : TM2.Cfg Γ Λ σ)
    (h : TM2.step M c = some c') : stepT M c = c' := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l => simpa [TM2.step, stepT] using h
theorem stepT_none (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (h : c.l = none) :
    stepT M c = c := by
  simp [stepT, h]
theorem iterate_stepT (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (s : ℕ) (a b : TM2.Cfg Γ Λ σ), (flip bind (TM2.step M))^[s] (some a) = some b →
      b.l = none → ∀ m, s ≤ m → (stepT M)^[m] a = b := by
  intro s
  induction s with
  | zero =>
    intro a b hab hb m _
    have : a = b := Option.some.inj hab
    subst this
    exact Function.iterate_fixed (stepT_none M a hb) m
  | succ s ih =>
    intro a b hab hb m hm
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step M a with
    | none =>
      have e : flip bind (TM2.step M) (some a) = none := hfa
      rw [e, PEqualNP.Library.Machines.iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e] at hab
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply, stepT_of_step M a c hfa]
      exact ih c b hab hb m' (by omega)
theorem iterate_stepT_mem (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ (j : ℕ) (a : TM2.Cfg Γ Λ σ), ∃ s ≤ j,
      (flip bind (TM2.step M))^[s] (some a) = some ((stepT M)^[j] a) := by
  intro j
  induction j with
  | zero => intro a; exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    intro a
    cases hfa : TM2.step M a with
    | none =>
      have hl : a.l = none := by
        obtain ⟨l, v, S⟩ := a
        cases l with
        | none => rfl
        | some l => simp [TM2.step] at hfa
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Function.iterate_fixed (stepT_none M a hl)]; rfl
    | some c =>
      obtain ⟨s, hs, h⟩ := ih c
      refine ⟨s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepT_of_step M a c hfa]
      have e : flip bind (TM2.step M) (some a) = some c := hfa
      rw [e]; exact h
end run
end PEqualNP.Library.Helpers.Tableau
end
section
open Turing
namespace PEqualNP.Library.Helpers.Tableau
open PEqualNP.Library.Helpers.Enum
open Classical
section enc
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
noncomputable def symBit {T : Set (Σ k, Γ k)} (k : K) (o : Option (Γ k)) (g : T) : Bool :=
  decide (o.map (Sigma.mk k) = some g.1)
theorem symBit_inj {T : Set (Σ k, Γ k)} (k : K) (o o' : Option (Γ k))
    (ho : ∀ s, o = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (ho' : ∀ s, o' = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T)
    (h : ∀ g : T, symBit k o g = symBit k o' g) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' =>
      have := h ⟨⟨k, s'⟩, ho' s' rfl⟩
      simp [symBit] at this
  | some s =>
    have := h ⟨⟨k, s⟩, ho s rfl⟩
    simp only [symBit, Option.map_some, decide_true] at this
    cases o' with
    | none => simp at this
    | some s' =>
      simp only [Option.map_some, Option.some.injEq] at this
      have := (Sigma.mk.inj (decide_eq_true_iff.1 this.symm)).2
      rw [eq_of_heq this]
abbrev Idx (Λ σ : Type) (T : Set (Σ k, Γ k)) (H : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin H × T) ⊕ (K × Fin H)
abbrev Wix (Λ σ : Type) (T : Set (Σ k, Γ k)) (d : ℕ) : Type :=
  Option Λ ⊕ σ ⊕ (K × Fin d × T)
variable (T : Set (Σ k, Γ k)) (H d : ℕ)
noncomputable def enc (c : TM2.Cfg Γ Λ σ) : Idx Λ σ T H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (.inl (k, i, g))) => symBit k ((c.stk k).reverse[i.1]?) g
  | .inr (.inr (.inr (k, i))) => decide (i.1 < (c.stk k).length)
noncomputable def wenc (c : TM2.Cfg Γ Λ σ) : Wix Λ σ T d → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (k, r, g)) => symBit k ((c.stk k)[r.1]?) g
theorem good_getElem? {S : ∀ k, List (Γ k)} (hS : Good T S) (k : K) (l : List (Γ k))
    (hl : ∀ s ∈ l, s ∈ S k) (j : ℕ) : ∀ s, l[j]? = some s → (⟨k, s⟩ : Σ k, Γ k) ∈ T := by
  intro s hs
  exact hS k s (hl s (List.mem_of_getElem? hs))
theorem window_det (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk) (hc' : Good T c'.stk)
    (h : wenc T d c = wenc T d c') :
    c.l = c'.l ∧ c.var = c'.var ∧ ∀ k, (c.stk k).take d = (c'.stk k).take d := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h (.inl c.l)
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · have := congrFun h (.inr (.inl c.var))
    simp only [wenc, decide_true] at this
    exact (decide_eq_true_iff.1 this.symm).symm
  · intro k
    apply List.ext_getElem?
    intro r
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hr
    · apply symBit_inj (T := T) k
      · exact good_getElem? T hc k _ (fun s hs => hs) r
      · exact good_getElem? T hc' k _ (fun s hs => hs) r
      · intro g
        exact congrFun h (.inr (.inr (k, ⟨r, hr⟩, g)))
    · rfl
variable (M : Λ → TM2.Stmt Γ Λ σ)
def newTop (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) : List (Γ k) :=
  (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).stk k
theorem stepT_some (hd : ∀ l, pops (M l) ≤ d) (c : TM2.Cfg Γ Λ σ) (l : Λ) (hl : c.l = some l) :
    stepT M c = ⟨(TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).l,
      (TM2.stepAux (M l) c.var (fun k => (c.stk k).take d)).var,
      fun k => newTop d M l c k ++ (c.stk k).drop d⟩ := by
  simp only [stepT, hl]
  exact stepAux_take (M l) d (hd l) c.var c.stk
theorem newTop_length (p : ℕ) (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p)
    (l : Λ) (c : TM2.Cfg Γ Λ σ) (k : K) :
    (newTop d M l c k).length ≤ min (c.stk k).length d + p := by
  have h1 := PEqualNP.Library.Machines.stepAux_length (M l) c.var
    (fun k => (c.stk k).take d) k
  have h2 := hp l
  simp only [List.length_take] at h1
  unfold newTop
  omega
theorem stepT_det_l (hd : ∀ l, pops (M l) ≤ d) (c c' : TM2.Cfg Γ Λ σ) (hc : Good T c.stk)
    (hc' : Good T c'.stk) (h : wenc T d c = wenc T d c') :
    (stepT M c).l = (stepT M c').l ∧ (stepT M c).var = (stepT M c').var := by
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' h
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    exact ⟨by rw [hl, hl'], h2⟩
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
    simp only [e, h2]
    exact ⟨trivial, trivial⟩
def newCell {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ) : Option α :=
  if i < h - d then o else r.reverse[i - (h - d)]?
theorem newCell_true {α : Type} (r S : List α) (i : ℕ) :
    (r ++ S.drop d).reverse[i]? = newCell d r S.length S.reverse[i]? i := by
  unfold newCell
  rw [List.reverse_append, List.getElem?_append, List.length_reverse, List.length_drop]
  split_ifs with h
  · have e : S.reverse = (S.drop d).reverse ++ (S.take d).reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    rw [e, List.getElem?_append_left (by rw [List.length_reverse, List.length_drop]; exact h)]
  · rfl
variable (p : ℕ)
def rad : ℕ := d + p + 1
def clampH (h i : ℕ) : ℕ := min (2 * rad d p) (h + rad d p - i) + i - rad d p
theorem newCell_clamp {α : Type} (r : List α) (h : ℕ) (o : Option α) (i : ℕ)
    (hr : r.length ≤ d + p) : newCell d r h o i = newCell d r (clampH d p h i) o i := by
  unfold newCell clampH rad
  rcases Nat.lt_or_ge h (i + (d + p + 1)) with h1 | h1
  · rcases Nat.lt_or_ge i (h + (d + p + 1)) with h2 | h2
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) = h := by omega
      rw [e]
    · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
          i - (d + p + 1) := by omega
      rw [e, if_neg (show ¬ _ by omega), if_neg (show ¬ _ by omega), List.getElem?_eq_none, List.getElem?_eq_none]
      · rw [List.length_reverse]; omega
      · rw [List.length_reverse]; omega
  · have e : min (2 * (d + p + 1)) (h + (d + p + 1) - i) + i - (d + p + 1) =
        i + (d + p + 1) := by omega
    rw [e, if_pos (by omega), if_pos (by omega)]
theorem newMark_clamp (rl h i : ℕ) (hr : rl ≤ d + p) :
    i < rl + (h - d) ↔ i < rl + (clampH d p h i - d) := by
  unfold clampH rad; omega
theorem oldMark_clamp (h i : ℕ) : i < h ↔ rad d p < min (2 * rad d p) (h + rad d p - i) := by
  unfold rad; omega
noncomputable def locenc (c : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Bool
  | .inl w => wenc T d c w
  | .inr (.inl δ) => decide (δ.1 + i < (c.stk k).length + rad d p)
  | .inr (.inr g) => symBit k ((c.stk k).reverse[i]?) g
theorem cnt_det (R h h' i : ℕ)
    (H : ∀ δ : Fin (2 * R), decide (δ.1 + i < h + R) = decide (δ.1 + i < h' + R)) :
    min (2 * R) (h + R - i) = min (2 * R) (h' + R - i) := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hb : min (2 * R) (h + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega
  · have hb : min (2 * R) (h' + R - i) < 2 * R := by omega
    have := H ⟨_, hb⟩
    simp only [decide_eq_decide] at this
    omega
theorem locenc_det (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p) (c c' : TM2.Cfg Γ Λ σ) (k : K) (i : ℕ)
    (hc : Good T c.stk) (hc' : Good T c'.stk) (h : locenc T d p c k i = locenc T d p c' k i) :
    ((stepT M c).stk k).reverse[i]? = ((stepT M c').stk k).reverse[i]? ∧
      (i < ((stepT M c).stk k).length ↔ i < ((stepT M c').stk k).length) := by
  have hw : wenc T d c = wenc T d c' := funext fun w => congrFun h (.inl w)
  obtain ⟨h1, h2, h3⟩ := window_det T d c c' hc hc' hw
  have ho : (c.stk k).reverse[i]? = (c'.stk k).reverse[i]? := by
    apply symBit_inj (T := T) k
    · exact good_getElem? T hc k _ (fun s hs => List.mem_reverse.1 hs) i
    · exact good_getElem? T hc' k _ (fun s hs => List.mem_reverse.1 hs) i
    · intro g; exact congrFun h (.inr (.inr g))
  have hn := cnt_det (rad d p) (c.stk k).length (c'.stk k).length i
    (fun δ => congrFun h (.inr (.inl δ)))
  have hcl : clampH d p (c.stk k).length i = clampH d p (c'.stk k).length i := by
    unfold clampH; rw [hn]
  cases hl : c.l with
  | none =>
    have hl' : c'.l = none := by rw [← h1, hl]
    rw [stepT_none M c hl, stepT_none M c' hl']
    refine ⟨ho, ?_⟩
    rw [oldMark_clamp d p (c.stk k).length i, oldMark_clamp d p (c'.stk k).length i, hn]
  | some l =>
    have hl' : c'.l = some l := by rw [← h1, hl]
    rw [stepT_some d M hd c l hl, stepT_some d M hd c' l hl']
    have hr : newTop d M l c k = newTop d M l c' k := by
      unfold newTop
      have e : (fun k => (c.stk k).take d) = (fun k => (c'.stk k).take d) := funext h3
      rw [e, h2]
    have hlen := newTop_length d M p hp l c k
    have hlen' : (newTop d M l c k).length ≤ d + p := by omega
    simp only
    refine ⟨?_, ?_⟩
    · rw [newCell_true, newCell_true, newCell_clamp d p _ _ _ _ hlen', ho, hcl, hr,
        ← newCell_clamp d p _ _ _ _ (hr ▸ hlen')]
    · rw [List.length_append, List.length_append, List.length_drop, List.length_drop,
        newMark_clamp d p _ _ _ hlen', hcl, hr, ← newMark_clamp d p _ _ _ (hr ▸ hlen')]
end enc
end PEqualNP.Library.Helpers.Tableau
end
section
open Turing
namespace PEqualNP.Library.Helpers.Tableau
open PEqualNP.Library.Helpers.Enum
open Classical
def orL {α : Type} : List (Ex α) → Ex α
  | [] => .const false
  | e :: l => .or e (orL l)
theorem eval_orL {α : Type} (ρ : α → Bool) (l : List (Ex α)) :
    Ex.eval ρ (orL l) = l.any (Ex.eval ρ) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.eval, ih]
theorem size_orL {α : Type} (l : List (Ex α)) :
    Ex.size (orL l) = (l.map Ex.size).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [orL, Ex.size, ih]; omega
section step
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)
def Bounded (c : TM2.Cfg Γ Λ σ) : Prop := ∀ k, (c.stk k).length ≤ H
def Ubit (k : K) (m : ℕ) : Ex (Idx Λ σ T H) :=
  if h : m < H then .var (.inr (.inr (.inr (k, ⟨m, h⟩)))) else .const false
theorem eval_Ubit (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (m : ℕ) :
    Ex.eval (enc T H c) (Ubit (Λ := Λ) (σ := σ) T H k m) = decide (m < (c.stk k).length) := by
  unfold Ubit
  split_ifs with h
  · rfl
  · have := hc k
    simp only [Ex.eval]
    symm; rw [decide_eq_false_iff_not]; omega
theorem size_Ubit (k : K) (m : ℕ) : Ex.size (Ubit (Λ := Λ) (σ := σ) T H k m) = 1 := by
  unfold Ubit; split_ifs <;> rfl
noncomputable def eA : Idx Λ σ T H ⊕ Wix Λ σ T d → Ex (Idx Λ σ T H)
  | .inl j => .var j
  | .inr (.inl l) => .var (.inl l)
  | .inr (.inr (.inl s)) => .var (.inr (.inl s))
  | .inr (.inr (.inr (k, r, g))) =>
    orL ((List.finRange H).map fun i =>
      .and (.and (Ubit T H k (i.1 + r.1)) (.not (Ubit T H k (i.1 + r.1 + 1))))
        (.var (.inr (.inr (.inl (k, i, g))))))
theorem size_eA (b : Idx Λ σ T H ⊕ Wix Λ σ T d) : Ex.size (eA T H d b) ≤ 7 * H + 1 := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp [eA, Ex.size]
  · simp only [eA, size_orL, List.length_map, List.length_finRange, List.map_map]
    have : ∀ x ∈ List.map (Ex.size ∘ fun i : Fin H =>
        Ex.and (Ex.and (Ubit (Λ := Λ) (σ := σ) T H k (i.1 + r.1))
          (Ex.not (Ubit T H k (i.1 + r.1 + 1))))
          (Ex.var (Sum.inr (Sum.inr (Sum.inl (k, i, g)))))) (List.finRange H), x = 6 := by
      intro x hx
      simp only [List.mem_map, Function.comp] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [Ex.size, size_Ubit]
    rw [List.sum_eq_card_nsmul _ 6 this]
    simp; omega
theorem eval_eA (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (b : Idx Λ σ T H ⊕ Wix Λ σ T d) :
    Ex.eval (enc T H c) (eA T H d b) = Sum.elim (enc T H c) (wenc T d c) b := by
  rcases b with j | l | s | ⟨k, r, g⟩
  · rfl
  · rfl
  · rfl
  · simp only [eA, eval_orL, Sum.elim_inr, wenc]
    rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true]
    simp only [List.mem_finRange, true_and, Function.comp, Ex.eval, eval_Ubit T H c hc,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, enc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩
      have hi : i.1 < (c.stk k).length := by omega
      rw [List.getElem?_reverse hi] at h3
      have e : (c.stk k).length - 1 - i.1 = r.1 := by omega
      rw [e] at h3; exact h3
    · intro h
      have hr : r.1 < (c.stk k).length := by
        by_contra hr
        rw [List.getElem?_eq_none (by omega)] at h
        simp [symBit] at h
      have hH := hc k
      refine ⟨⟨(c.stk k).length - 1 - r.1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, ?_⟩
      rw [List.getElem?_reverse (by simp; omega)]
      have e : (c.stk k).length - 1 - ((c.stk k).length - 1 - r.1) = r.1 := by omega
      simp only [e]; exact h
noncomputable def tau (k : K) (i : Fin H) :
    Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d)
  | .inl w => .var (.inr w)
  | .inr (.inl δ) =>
    if δ.1 + i.1 < rad d p then .const true
    else if h : δ.1 + i.1 - rad d p < H then .var (.inl (.inr (.inr (.inr (k, ⟨_, h⟩)))))
    else .const false
  | .inr (.inr g) => .var (.inl (.inr (.inr (.inl (k, i, g)))))
theorem size_tau (k : K) (i : Fin H) (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.size (tau T H d p k i v) = 1 := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau]; split_ifs <;> rfl
  · rfl
theorem eval_tau (c : TM2.Cfg Γ Λ σ) (hc : Bounded H c) (k : K) (i : Fin H)
    (v : Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) :
    Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v) = locenc T d p c k i.1 v := by
  rcases v with w | δ | g
  · rfl
  · simp only [tau, locenc]
    have hH := hc k
    split_ifs with h1 h2
    · simp only [Ex.eval]; symm; rw [decide_eq_true_iff]; omega
    · simp only [Ex.eval, Sum.elim_inl, enc, decide_eq_decide]; omega
    · simp only [Ex.eval]; symm; rw [decide_eq_false_iff_not]; omega
  · rfl
noncomputable def CB : ℕ :=
  7 * 2 ^ (Fintype.card (Wix Λ σ T d) + 2 * rad d p + Fintype.card T)
theorem exists_eB (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p) :
    ∃ eB : Idx Λ σ T H → Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      (∀ j, Ex.size (eB j) ≤ CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → ∀ j,
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (eB j) = enc T H (stepT M c) j := by
  have hW : 7 * 2 ^ Fintype.card (Wix Λ σ T d) ≤ CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL : 7 * 2 ^ Fintype.card (Wix Λ σ T d ⊕ Fin (2 * rad d p) ⊕ T) ≤
      CB (Λ := Λ) (σ := σ) T d p := by
    unfold CB
    simp [Fintype.card_sum, Nat.add_assoc]
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Idx Λ σ T H ⊕ Wix Λ σ T d),
      Ex.size E ≤ CB (Λ := Λ) (σ := σ) T d p ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c →
        Ex.eval (Sum.elim (enc T H c) (wenc T d c)) E = enc T H (stepT M c) j := by
    intro j
    rcases j with l' | s' | ⟨k, i, g⟩ | ⟨k, i⟩
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).l = l'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).1])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (wenc T d) (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide ((stepT M c).var = s'))
        (fun x y hx hy h => by rw [(stepT_det_l T d M hd x y hx hy h).2])
      refine ⟨Ex.bind (fun w => .var (.inr w)) E, ?_, fun c hc _ => ?_⟩
      · rw [Ex.size_bind _ (fun _ => rfl)]; omega
      · rw [Ex.eval_bind]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => symBit k (((stepT M c).stk k).reverse[i.1]?) g)
        (fun x y hx hy h => by rw [(locenc_det T d M p hd hp x y k i.1 hx hy h).1])
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
    · obtain ⟨E, hs, he⟩ := exists_ex_det (fun c => locenc T d p c k i.1)
        (fun c : TM2.Cfg Γ Λ σ => Good T c.stk)
        (fun c => decide (i.1 < ((stepT M c).stk k).length))
        (fun x y hx hy h => by
          simp only [decide_eq_decide]; exact (locenc_det T d M p hd hp x y k i.1 hx hy h).2)
      refine ⟨Ex.bind (tau T H d p k i) E, ?_, fun c hc hb => ?_⟩
      · rw [Ex.size_bind _ (size_tau T H d p k i)]; omega
      · rw [Ex.eval_bind]
        have e : (fun v => Ex.eval (Sum.elim (enc T H c) (wenc T d c)) (tau T H d p k i v)) =
            locenc T d p c k i.1 := funext (eval_tau T H d p c hb k i)
        rw [e]; exact he c hc
  choose eB h1 h2 using key
  exact ⟨eB, h1, fun c hc hb j => h2 j c hc hb⟩
theorem sim_step (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p) :
    ∃ F : (Idx Λ σ T H → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
        Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p) ∧
      ∀ c : TM2.Cfg Γ Λ σ, Good T c.stk → Bounded H c → F (enc T H c) = enc T H (stepT M c) := by
  obtain ⟨eB, hs, he⟩ := exists_eB T H d p M hd hp
  have hA := sim_layer (eA (Λ := Λ) (σ := σ) T H d)
  have hB := sim_layer eB
  refine ⟨_, sim_mono (sim_comp hA hB) ?_, fun c hc hb => ?_⟩
  · apply add_le_add
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun b _ => size_eA T H d b)).trans ?_
      simp
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hs j)).trans ?_
      simp
  · funext j
    have e : (fun b => Ex.eval (enc T H c) (eA T H d b)) = Sum.elim (enc T H c) (wenc T d c) :=
      funext (eval_eA T H d c hb)
    simp only [e]
    exact he c hc hb j
end step
end PEqualNP.Library.Helpers.Tableau
end
section
open Turing
namespace PEqualNP.Library.Helpers.Tableau
open PEqualNP.Library.Helpers.Enum
open Classical
section run
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type} [Fintype Λ]
  [Fintype σ] (T : Set (Σ k, Γ k)) [Fintype T] (H d p : ℕ)
  (k₀ : K) (main : Λ) (s0 : σ) (ι : Bool → Γ k₀)
def initCfg {n : ℕ} (ρ : Fin n → Bool) : TM2.Cfg Γ Λ σ :=
  ⟨some main, s0, Function.update (fun _ => []) k₀ ((List.ofFn ρ).map ι)⟩
theorem init_det {n : ℕ} (ρ ρ' : Fin n → Bool) (k : K) (i : ℕ)
    (h : ∀ hi : i < n, ρ ⟨n - 1 - i, by omega⟩ = ρ' ⟨n - 1 - i, by omega⟩) :
    ((initCfg k₀ main s0 ι ρ).stk k).reverse[i]? =
      ((initCfg k₀ main s0 ι ρ').stk k).reverse[i]? := by
  by_cases hk : k = k₀
  · subst hk
    simp only [initCfg, Function.update_self]
    by_cases hi : i < n
    · rw [List.getElem?_reverse (by simpa using hi), List.getElem?_reverse (by simpa using hi)]
      simp only [List.length_map, List.length_ofFn, List.getElem?_map, List.getElem?_ofFn]
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [Option.map_some]
      rw [h hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp [initCfg, Function.update_of_ne hk]
theorem init_len {n : ℕ} (ρ : Fin n → Bool) (k : K) :
    ((initCfg k₀ main s0 ι ρ).stk k).length = if k = k₀ then n else 0 := by
  by_cases hk : k = k₀
  · subst hk; simp [initCfg]
  · simp [initCfg, hk]
theorem sim_init (n : ℕ) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14) ∧
      ∀ ρ, F ρ = enc T H (initCfg k₀ main s0 ι ρ) := by
  have key : ∀ j : Idx Λ σ T H, ∃ E : Ex (Fin n), Ex.size E ≤ 14 ∧
      ∀ ρ, Ex.eval ρ E = enc T H (initCfg k₀ main s0 ι ρ) j := by
    intro j
    rcases j with l | s | ⟨k, i, g⟩ | ⟨k, i⟩
    · exact ⟨.const (decide (some main = l)), by simp [Ex.size], fun ρ => rfl⟩
    · exact ⟨.const (decide (s0 = s)), by simp [Ex.size], fun ρ => rfl⟩
    · let v : Unit → Ex (Fin n) := fun _ =>
        if hi : i.1 < n then .var ⟨n - 1 - i.1, by omega⟩ else .const false
      have hv : ∀ u, Ex.size (v u) = 1 := by intro u; simp only [v]; split_ifs <;> rfl
      obtain ⟨E, hs, he⟩ := exists_ex_det (V := Unit)
        (fun ρ (_ : Unit) => Ex.eval ρ (v ())) (fun _ => True)
        (fun ρ => enc T H (initCfg k₀ main s0 ι ρ) (.inr (.inr (.inl (k, i, g)))))
        (fun x y _ _ hxy => by
          simp only [enc]
          rw [init_det k₀ main s0 ι x y k i.1]
          intro hi
          have := congrFun hxy ()
          simpa [v, hi, Ex.eval] using this)
      refine ⟨Ex.bind v E, ?_, fun ρ => ?_⟩
      · rw [Ex.size_bind v hv]; simp at hs; omega
      · rw [Ex.eval_bind]; exact he ρ trivial
    · refine ⟨.const (decide (i.1 < if k = k₀ then n else 0)), by simp [Ex.size], fun ρ => ?_⟩
      simp only [Ex.eval, enc, init_len]
  choose eI h1 h2 using key
  refine ⟨_, sim_mono (sim_layer eI) ?_, fun ρ => funext fun j => h2 j ρ⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h1 j)).trans ?_
  simp
theorem stepT_len (M : Λ → TM2.Stmt Γ Λ σ)
    (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p) (c : TM2.Cfg Γ Λ σ) (k : K) :
    ((stepT M c).stk k).length ≤ (c.stk k).length + p := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; omega
  | some l =>
    simp only [stepT, hl]
    exact (PEqualNP.Library.Machines.stepAux_length _ _ _ _).trans (by have := hp l; omega)
theorem stepT_good (M : Λ → TM2.Stmt Γ Λ σ) (hT : ∀ l, pushSet (M l) ⊆ T) (c : TM2.Cfg Γ Λ σ)
    (hc : Good T c.stk) : Good T (stepT M c).stk := by
  cases hl : c.l with
  | none => rw [stepT_none M c hl]; exact hc
  | some l =>
    simp only [stepT, hl]
    exact good_stepAux T (M l) (hT l) c.var c.stk hc
theorem run_bits (M : Λ → TM2.Stmt Γ Λ σ) (hd : ∀ l, pops (M l) ≤ d)
    (hp : ∀ l, PEqualNP.Library.Machines.pushes (M l) ≤ p) (hT : ∀ l, pushSet (M l) ⊆ T)
    (hι : ∀ b, (⟨k₀, ι b⟩ : Σ k, Γ k) ∈ T) (n tt : ℕ) (hH : n + p * tt ≤ H) :
    ∃ F : (Fin n → Bool) → (Idx Λ σ T H → Bool),
      Sim F (Fintype.card (Idx (K := K) Λ σ T H) * 14 +
        tt * (Fintype.card (Idx (K := K) Λ σ T H ⊕ Wix (K := K) Λ σ T d) * (7 * H + 1) +
          Fintype.card (Idx (K := K) Λ σ T H) * CB (Λ := Λ) (σ := σ) T d p)) ∧
      ∀ ρ, F ρ = enc T H ((stepT M)^[tt] (initCfg k₀ main s0 ι ρ)) := by
  obtain ⟨FI, hI, eI⟩ := sim_init T H k₀ main s0 ι n
  obtain ⟨stepFunction, hS, eS⟩ := sim_step T H d p M hd hp
  refine ⟨fun ρ => stepFunction^[tt] (FI ρ), sim_comp hI (sim_iter hS tt), fun ρ => ?_⟩
  have hgood : ∀ j, Good T ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk := by
    intro j
    induction j with
    | zero =>
      intro k s hs
      by_cases hk : k = k₀
      · subst hk
        simp only [Function.iterate_zero, id, initCfg, Function.update_self, List.mem_map] at hs
        obtain ⟨b, _, rfl⟩ := hs
        exact hι b
      · simp [initCfg, Function.update_of_ne hk] at hs
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact stepT_good T M hT _ ih
  have hlen : ∀ j k, (((stepT M)^[j] (initCfg k₀ main s0 ι ρ)).stk k).length ≤ n + p * j := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [Function.iterate_zero, id, init_len]
      split_ifs <;> omega
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply']
      have := stepT_len p M hp ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) k
      have := ih k
      rw [Nat.mul_succ]; omega
  have main' : ∀ j, j ≤ tt →
      stepFunction^[j] (FI ρ) = enc T H ((stepT M)^[j] (initCfg k₀ main s0 ι ρ)) := by
    intro j
    induction j with
    | zero => intro _; simp [eI]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply eS _ (hgood j)
      intro k
      have := hlen j k
      have : p * j ≤ p * tt := Nat.mul_le_mul_left _ (by omega)
      omega
  exact main' tt le_rfl
end run
end PEqualNP.Library.Helpers.Tableau
end
section
open Turing
namespace PEqualNP.Library.Helpers.Tableau
open PEqualNP.Library.Helpers.Enum
open PEqualNP.CircuitLowerBounds
open Classical
theorem arith (A W0 CB P X Y tt : ℕ) (hY : Y ≤ P * X) (ht : tt ≤ X) (hX : 1 ≤ X) :
    14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by
  have hX2 : X ≤ X ^ 3 := by nlinarith [pow_le_pow_right₀ hX (show 1 ≤ 3 by norm_num), pow_one X]
  have h1 : 14 * A * Y + tt * ((A * Y + W0) * (7 * Y) + A * Y * CB) ≤
      14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X)) := by
    have : W0 ≤ W0 * X := Nat.le_mul_of_pos_right _ hX
    have : CB ≤ CB * X := Nat.le_mul_of_pos_right _ hX
    gcongr
  refine h1.trans ?_
  have e : 14 * A * (P * X) + X * ((A * (P * X) + W0 * X) * (7 * (P * X)) + A * (P * X) * (CB * X))
      = 14 * A * P * X + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e]
  have e2 : (14 * A * P + (A * P + W0) * 7 * P + A * P * CB) * X ^ 3 =
      14 * A * P * X ^ 3 + ((A * P + W0) * 7 * P + A * P * CB) * X ^ 3 := by ring
  rw [e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hX2) _
theorem dtime_size (t : ℕ → ℕ) (L : Language Bool) (hL : L ∈ PEqualNP.Library.DTIME t) :
    ∃ c : ℕ, L ∈ SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) := by
  obtain ⟨f, hf, cm, hcm⟩ := hL
  let tm := cm.tm
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  let ι : Bool → tm.Γ tm.k₀ := cm.inputAlphabet.invFun
  let ι' : Bool → tm.Γ tm.k₁ := cm.outputAlphabet.invFun
  let T : Set (Σ k, tm.Γ k) := ((⋃ l, pushSet (tm.m l)) ∪
    Set.range (fun b => (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k))) ∪ {⟨tm.k₁, ι' true⟩}
  have hTfin : T.Finite :=
    ((Set.finite_iUnion fun l => pushSet_finite (tm.m l)).union (Set.finite_range _)).union
      (Set.finite_singleton _)
  letI : Fintype T := hTfin.fintype
  have hT : ∀ l, pushSet (tm.m l) ⊆ T := fun l x hx =>
    Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩))
  have hι : ∀ b, (⟨tm.k₀, ι b⟩ : Σ k, tm.Γ k) ∈ T := fun b => Or.inl (Or.inr ⟨b, rfl⟩)
  have hgT : (⟨tm.k₁, ι' true⟩ : Σ k, tm.Γ k) ∈ T := Or.inr rfl
  let d : ℕ := Finset.univ.sup fun l => pops (tm.m l)
  let p : ℕ := PEqualNP.Library.Machines.maxPush tm
  have hd : ∀ l, pops (tm.m l) ≤ d := fun l =>
    Finset.le_sup (f := fun l => pops (tm.m l)) (Finset.mem_univ l)
  have hp : ∀ l, PEqualNP.Library.Machines.pushes (tm.m l) ≤ p := fun l =>
    Finset.le_sup (f := fun l => PEqualNP.Library.Machines.pushes (tm.m l)) (Finset.mem_univ l)
  let A : ℕ := Fintype.card (Option tm.Λ) + Fintype.card tm.σ +
    Fintype.card tm.K * Fintype.card T + Fintype.card tm.K
  let W0 : ℕ := Fintype.card (Wix (K := tm.K) tm.Λ tm.σ T d)
  let C0 : ℕ := CB (Λ := tm.Λ) (σ := tm.σ) T d p
  let P : ℕ := p + 2
  refine ⟨14 * A * P + (A * P + W0) * 7 * P + A * P * C0, fun n => ?_⟩
  let H : ℕ := n + p * t n + 1
  obtain ⟨F, hF, eF⟩ := run_bits T H d p tm.k₀ tm.main tm.initialState ι tm.m hd hp hT hι n
    (t n) (by omega)
  obtain ⟨gs, w', hbasic, hlen, hsem⟩ := hF n (fun i : Fin n => i.1)
  let gT : T := ⟨⟨tm.k₁, ι' true⟩, hgT⟩
  let oIdx : Idx (K := tm.K) tm.Λ tm.σ T H := .inr (.inr (.inl (tm.k₁, ⟨0, by omega⟩, gT)))
  refine ⟨⟨gs, w' oIdx⟩, hbasic, ?_, ?_⟩
  ·
    change gs.length ≤ _
    refine hlen.trans ?_
    have hcI : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) ≤ A * (H + 1) := by
      simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, A]
      nlinarith
    have hcIW : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) ≤
        A * (H + 1) + W0 := by
      rw [Fintype.card_sum]; omega
    have h7 : 7 * H + 1 ≤ 7 * (H + 1) := by omega
    have step1 : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 +
        t n * (Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H ⊕ Wix (K := tm.K) tm.Λ tm.σ T d) *
          (7 * H + 1) + Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * C0) ≤
        14 * A * (H + 1) + t n * ((A * (H + 1) + W0) * (7 * (H + 1)) + A * (H + 1) * C0) := by
      have : Fintype.card (Idx (K := tm.K) tm.Λ tm.σ T H) * 14 ≤ 14 * A * (H + 1) := by
        nlinarith
      gcongr
    refine step1.trans (arith A W0 C0 P (t n + n + 1) (H + 1) (t n) ?_ (by omega) (by omega))
    simp only [H, P]
    nlinarith
  ·
    intro x hx
    subst hx
    let ρ : Fin x.length → Bool := fun i => x[i.1]
    have hrep : Rep x (fun i : Fin x.length => i.1) ρ := by
      intro i
      refine ⟨i.2, ?_⟩
      simp [ρ, List.getD_eq_getElem?_getD]
    have hout := (hsem x ρ rfl hrep oIdx).2
    rw [eF] at hout
    have hrun := cm.outputsFun x
    obtain ⟨⟨s, hs⟩, hsm⟩ := hrun
    have hinit : initList tm (List.map cm.inputAlphabet.invFun x) =
        initCfg tm.k₀ tm.main tm.initialState ι ρ := by
      rw [PEqualNP.Library.Machines.initList_eq]
      simp only [initCfg, ρ, List.ofFn_getElem]
      rfl
    have hfinal : (stepT tm.m)^[t x.length] (initCfg tm.k₀ tm.main tm.initialState ι ρ) =
        haltList tm [ι' (f x)] := by
      rw [← hinit]
      exact iterate_stepT tm.m s _ _ hs rfl _ (hsm.trans (hcm _))
    rw [hfinal] at hout
    change Circuit.eval _ x = true ↔ x ∈ L
    unfold Circuit.eval
    rw [run_wires]
    change (run gs x).getD (w' oIdx) false = true ↔ x ∈ L
    rw [hout]
    refine Iff.trans ?_ (hf x).symm
    simp only [oIdx, enc, PEqualNP.Library.Machines.haltList_eq, Function.update_self,
      List.reverse_singleton, symBit, gT, decide_eq_true_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and]
    constructor
    · intro h; exact cm.outputAlphabet.symm.injective h
    · intro h; rw [h]
end PEqualNP.Library.Helpers.Tableau
end
section
theorem PEqualNP.Library.L073 :
    ∀ (t : ℕ → ℕ) (L : Language Bool), L ∈ PEqualNP.Library.DTIME t → ∃ c : ℕ,
      L ∈ PEqualNP.CircuitLowerBounds.SIZE (fun n : ℕ => c * (t n + n + 1) ^ 3) :=
  fun t L hL => PEqualNP.Library.Helpers.Tableau.dtime_size t L hL
end
section
theorem PEqualNP.CircuitLowerBounds.L006 :
    PEqualNP.Library.P ⊆ PEqualNP.CircuitLowerBounds.PPoly := by
  intro L hL
  obtain ⟨p, hp⟩ := (PEqualNP.Library.L003 L).mp hL
  obtain ⟨c, hc⟩ := PEqualNP.Library.L073 _ L hp
  refine ⟨Polynomial.C c * (p + Polynomial.X + 1) ^ 3, ?_⟩
  have e : (fun n : ℕ => Polynomial.eval n (Polynomial.C c * (p + Polynomial.X + 1) ^ 3)) =
      fun n : ℕ => c * (Polynomial.eval n p + n + 1) ^ 3 := by
    funext n
    simp
  rw [e]
  exact hc
end
section
namespace CliqueCov
open Finset
variable {X : Type} [Fintype X]
def bit (g : X → Bool) (x : X) : ℚ := if g x then 1 else 0
def corr (μ : X → ℚ) (f h : X → ℚ) : ℚ :=
  (∑ x, μ x * (f x * h x)) - (∑ x, μ x * f x) * (∑ x, μ x * h x)
theorem boolean_corr (μ : X → ℚ) (f g : X → Bool) :
    corr μ (bit f) (bit g) =
    (∑ x, μ x * bit (fun y => f y && g y) x) -
    (∑ x, μ x * bit f x) * (∑ x, μ x * bit g x) := by
  unfold corr
  congr 1
  apply sum_congr rfl
  intro x _
  cases hf : f x <;> cases hg : g x <;> simp [bit, hf, hg]
theorem corr_sum_diff {m : ℕ} (μ f : X → ℚ) (a b : Fin m → X → ℚ) :
    corr μ f (fun x => ∑ i, (a i x - b i x)) =
      ∑ i, (corr μ f (a i) - corr μ f (b i)) := by
  unfold corr
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm (s := (univ : Finset X)), Finset.sum_comm (s := (univ : Finset X))]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  ring
theorem layer_identity {m : ℕ} (f : X → Bool) (layer : X → Fin m)
    (g : Fin m → X → Bool) (onLayer : ∀ x, g (layer x) x = f x) (x : X) :
    bit f x = ∑ i : Fin m,
      (bit (fun y => g i y && decide (i ≤ layer y)) x -
       bit (fun y => g i y && decide (i < layer y)) x) := by
  classical
  symm
  rw [Finset.sum_eq_single (layer x)]
  · simp [bit, onLayer]
  · intro i _ h
    rcases lt_or_gt_of_ne h with lt | gt
    · simp [bit, lt, le_of_lt lt]
    · simp [bit, not_lt_of_ge (le_of_lt gt), not_le_of_gt gt]
  · simp
theorem obstruction {n : ℕ} (μ : X → ℚ) (f : X → Bool)
    (a b : Fin (n+1) → X → Bool)
    (repr : ∀ x, bit f x = ∑ i, (bit (a i) x - bit (b i) x))
    (positive : 0 < corr μ (bit f) (bit f))
    (smallA : ∀ i, (4 * n + 3 : ℚ) * |corr μ (bit f) (bit (a i))| < corr μ (bit f) (bit f))
    (smallB : ∀ i, (4 * n + 3 : ℚ) * |corr μ (bit f) (bit (b i))| < corr μ (bit f) (bit f)) : False := by
  let v := corr μ (bit f) (bit f)
  let K := (4 * n + 3 : ℚ)
  have hK : 0 < K := by dsimp [K]; positivity
  have eqv : v = ∑ i, (corr μ (bit f) (bit (a i)) - corr μ (bit f) (bit (b i))) := by
    change corr μ (bit f) (bit f) = _
    conv_lhs => arg 3; rw [show bit f = _ from funext repr]
    exact corr_sum_diff μ (bit f) _ _
  have bound (i : Fin (n+1)) :
      K * (corr μ (bit f) (bit (a i)) - corr μ (bit f) (bit (b i))) ≤ 2 * v := by
    have ha := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK.le) (smallA i).le
    have hb := le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) hK.le) (smallB i).le
    dsimp [K,v] at *; linarith
  have sumBound := Finset.sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun i _ => bound i)
  rw [← Finset.mul_sum, ← eqv] at sumBound
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at sumBound
  change 0 < v at positive
  dsimp [K] at sumBound
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℚ) ≤ n) positive.le]
end CliqueCov
end
section
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds
def ones {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i
def weight {n : ℕ} (x : Fin n → Bool) : Fin (n+1) :=
  ⟨(ones x).card, Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ (ones x)))⟩
def negativePin {n : ℕ} (k : ℕ) (i : Fin n) (x : Fin n → Bool) : Bool :=
  decide (k ≤ ((ones x).erase i).card)
theorem negativePin_correct {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    negativePin (weight x).val i x = !(x i) := by
  have eq : i ∈ ones x ↔ x i = true := by simp [ones]
  cases hx : x i with
  | false =>
    have no : i ∉ ones x := by simp [eq, hx]
    simp [negativePin,weight,Finset.erase_eq_of_notMem no]
  | true =>
    have yes := eq.mpr hx
    have hp : 0 < (ones x).card := card_pos.mpr ⟨i,yes⟩
    have hn : ¬ (ones x).card ≤ ((ones x).erase i).card := by
      rw [card_erase_of_mem yes]; omega
    change decide ((ones x).card ≤ ((ones x).erase i).card) = false
    exact decide_eq_false hn
theorem ones_subset {n : ℕ} {x y : Fin n → Bool} (le : x ≤ y) : ones x ⊆ ones y := by
  intro i hi
  have hx : x i = true := by simpa [ones] using hi
  have h := le i
  simp [ones]
  cases hy : y i with
  | true => rfl
  | false => rw [hx,hy] at h; exact False.elim ((by decide : ¬ true ≤ false) h)
theorem negativePin_mono {n : ℕ} (k : ℕ) (i : Fin n) :
    Monotone (negativePin k i) := by
  intro x y le
  have h := card_le_card (Finset.erase_subset_erase i (ones_subset le))
  unfold negativePin
  by_cases hx : k ≤ ((ones x).erase i).card
  · simp [hx, hx.trans h]
  · simp [hx]
def posGate (op : GateOp) (a b : List Bool) : Bool :=
  match op with
  | .and => a.all id
  | .or => a.any id
  | .not => b.headD true
  | _ => false
def negGate (op : GateOp) (a b : List Bool) : Bool :=
  match op with
  | .and => b.any id
  | .or => b.all id
  | .not => a.headD false
  | _ => false
theorem rails_correct (op : GateOp) (a : List Bool)
    (basis : op = .and ∨ op = .or ∨ op = .not) :
    posGate op a (a.map Bool.not) = op.eval a ∧
    negGate op a (a.map Bool.not) = !(op.eval a) := by
  rcases basis with rfl | rfl | rfl
  · induction a with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨_,ih⟩ := ih
      cases x <;> simp_all [posGate,negGate,GateOp.eval]
  · induction a with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨_,ih⟩ := ih
      cases x <;> simp_all [posGate,negGate,GateOp.eval]
  · cases a <;> simp [posGate,negGate,GateOp.eval]
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Bits (n : ℕ) := Fin n → Bool
def wires {n : ℕ} (G : List Gate) (x : Bits n) := (Circuit.mk G 0).wires (List.ofFn x)
def Good (G : List Gate) := Monotone2 (Circuit.mk G 0)
def Holds {n : ℕ} (G : List Gate) (f : Bits n → Bool) : Prop :=
  ∃ i < n+G.length, ∀ x, (wires G x).getD i false = f x
theorem wires_length {n : ℕ} (G : List Gate) (x : Bits n) :
    (wires G x).length = n+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [wires,Circuit.wires]
  | append_singleton G g ih =>
    simp only [wires,Circuit.wires] at ih ⊢
    simp only [List.getD_eq_getElem?_getD] at ih
    simp [List.foldl_append,ih,Nat.add_assoc]
theorem wires_snoc {n : ℕ} (G : List Gate) (g : Gate) (x : Bits n) :
    wires (G++[g]) x = wires G x ++ [g.op.eval (g.inputs.map fun i => (wires G x).getD i false)] := by
  simp [wires,Circuit.wires,List.foldl_append]
theorem keep_one {n : ℕ} {G : List Gate} {f : Bits n → Bool} (h : Holds G f) (g : Gate) : Holds (G++[g]) f := by
  obtain ⟨i,hi,ok⟩ := h
  refine ⟨i,by simp; omega,fun x => ?_⟩
  rw [wires_snoc,List.getD_append]
  · exact ok x
  · rwa [wires_length]
theorem keep {n : ℕ} {G H : List Gate} {f : Bits n → Bool} (h : Holds G f)
    (pref : G <+: H) : Holds H f := by
  obtain ⟨S,rfl⟩ := pref
  induction S using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton S g ih => simpa [List.append_assoc] using keep_one ih g
theorem new_wire {n : ℕ} (G : List Gate) (g : Gate) :
    Holds (G++[g]) (fun x : Bits n => g.op.eval (g.inputs.map fun i => (wires G x).getD i false)) := by
  refine ⟨n+G.length,by simp,fun x => ?_⟩
  rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
  simp [wires_length]
theorem good_snoc {G : List Gate} (good : Good G) (g : Gate)
    (basis : g.op = .and ∨ g.op = .or) (two : g.inputs.length ≤ 2) : Good (G++[g]) := by
  intro h hh
  rcases List.mem_append.mp hh with old | new
  · exact good h old
  · have eq : h = g := by simpa using new
    subst h
    exact ⟨by simpa using basis,two⟩
theorem combine {n : ℕ} {G : List Gate} {f h : Bits n → Bool} (good : Good G)
    (a : Holds G f) (b : Holds G h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+1 ∧
      Holds H (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨i,_,hi⟩ := a
  obtain ⟨j,_,hj⟩ := b
  let g : Gate := ⟨if op then .or else .and,[i,j]⟩
  refine ⟨G++[g],⟨[g],rfl⟩,good_snoc good g (by cases op <;> simp [g]) (by simp [g]), by simp, ?_⟩
  have eq : (fun x : Bits n => g.op.eval (g.inputs.map fun i => (wires G x).getD i false)) =
      (fun x => if op then f x || h x else f x && h x) := by
    funext x
    simp only [List.getD_eq_getElem?_getD] at hi hj
    cases op <;> simp [g,GateOp.eval,hi,hj]
  rw [← eq]; exact new_wire G g
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hits {n : ℕ} (L : List (Fin n)) (x : Bits n) : ℕ :=
  (L.filter (fun i => x i)).length
def above {n : ℕ} (L : List (Fin n)) (k : ℕ) : Bits n → Bool :=
  fun x => decide (k ≤ hits L x)
theorem above_cons {n : ℕ} (L : List (Fin n)) (a : Fin n) (k : ℕ) (x : Bits n) :
    above (a::L) (k+1) x = (above L (k+1) x || (x a && above L k x)) := by
  cases hx : x a
  · simp [above,hits,List.filter_cons,hx]
  · have absorb (b : ℕ) : decide (k ≤ b) = (decide (k < b) || decide (k ≤ b)) := by
      by_cases h : k ≤ b
      · simp [h]
      · have h' : ¬ k < b := by omega
        simp [h,h']
    simp [above,hits,hx]
    exact absorb (hits L x)
theorem raw_hold {n : ℕ} (G : List Gate) (a : Fin n) : Holds G (fun x => x a) := by
  apply keep (G := ([] : List Gate)) (H := G) _ List.nil_prefix
  refine ⟨a.val,by simpa using a.isLt,?_⟩
  intro x
  simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,a.isLt]
def initG : List Gate := [⟨.and,[]⟩,⟨.or,[]⟩]
theorem initGood : Good initG := by
  intro g h
  simp only [initG,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp
theorem init_true {n : ℕ} : Holds initG (fun _ : Bits n => true) := by
  apply keep_one (G := [⟨.and,[]⟩])
  exact new_wire [] ⟨.and,[]⟩
theorem init_false {n : ℕ} : Holds initG (fun _ : Bits n => false) :=
  new_wire [⟨.and,[]⟩] ⟨.or,[]⟩
theorem addRow {n bound : ℕ} (L : List (Fin n)) (a : Fin n) {G : List Gate} (good : Good G)
    (old : ∀ k ≤ bound, Holds G (above L k)) (m : ℕ) (hm : m ≤ bound) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length + 2*m ∧ ∀ k ≤ m, Holds H (above (a::L) k) := by
  induction m with
  | zero =>
    refine ⟨G,List.prefix_refl _,good,by simp,?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    have eq : above (a::L) 0 = above L 0 := by funext x; simp [above]
    rw [eq]; exact old 0 (Nat.zero_le _)
  | succ m ih =>
    obtain ⟨H,pH,Hgood,Hlen,Hout⟩ := ih (by omega)
    obtain ⟨J,pJ,Jgood,Jlen,Jout⟩ := combine Hgood (raw_hold H a)
      (keep (old m (by omega)) pH) false
    obtain ⟨K,pK,Kgood,Klen,Kout⟩ := combine Jgood
      (keep (old (m+1) hm) (pH.trans pJ)) Jout true
    refine ⟨K, pH.trans (pJ.trans pK),Kgood,by omega,?_⟩
    intro k hk
    by_cases small : k ≤ m
    · exact keep (Hout k small) (pJ.trans pK)
    · have eq : k = m+1 := by omega
      subst k
      have eqFun : above (a::L) (m+1) =
          (fun x => above L (m+1) x || (x a && above L m x)) := funext (above_cons L a m)
      rw [eqFun]
      exact Kout
theorem all_thresholds {n : ℕ} (L : List (Fin n)) (bound : ℕ) :
    ∃ G, Good G ∧ G.length ≤ 2+2*bound*L.length ∧ ∀ k ≤ bound, Holds G (above L k) := by
  induction L with
  | nil =>
    refine ⟨initG,initGood,by simp [initG],?_⟩
    intro k _
    cases k with
    | zero =>
      rw [show above ([] : List (Fin n)) 0 = (fun _ => true) by funext x; simp [above]]
      exact init_true
    | succ k =>
      rw [show above ([] : List (Fin n)) (k+1) = (fun _ => false) by funext x; simp [above,hits]]
      exact init_false
  | cons a L ih =>
    obtain ⟨G,good,len,out⟩ := ih
    obtain ⟨H,_,Hgood,Hlen,Hout⟩ := addRow L a good out bound (le_refl _)
    refine ⟨H,Hgood,?_,Hout⟩
    simp only [List.length_cons,Nat.mul_succ]
    omega
end CliqueCov
end
section
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem extendThresholds {n : ℕ} (L : List (Fin n)) (b : ℕ) (G : List Gate)
    (ok : Good G) (init : initG <+: G) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2*b*L.length ∧ ∀ k ≤ b, Holds H (above L k) := by
  induction L with
  | nil =>
    refine ⟨G, List.prefix_refl _, ok,by simp,?_⟩
    intro k _
    cases k with
    | zero =>
      rw [show above ([] : List (Fin n)) 0 = (fun _ => true) by funext x; simp [above]]
      exact keep init_true init
    | succ k =>
      rw [show above ([] : List (Fin n)) (k+1) = (fun _ => false) by funext x; simp [above,hits]]
      exact keep init_false init
  | cons a L ih =>
    obtain ⟨P,pP,gP,len,old⟩ := ih
    obtain ⟨H,pH,gH,cost,out⟩ := addRow L a gP old b (le_refl _)
    refine ⟨H,pP.trans pH,gH,?_,out⟩
    simp only [List.length_cons,Nat.mul_succ]; omega
def bank {n : ℕ} (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)
theorem bank_bits {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    hits (bank S) x = (S ∩ ones x).card := by
  unfold hits bank
  rw [← List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
  congr 1
  ext i
  simp [ones, List.mem_finRange, and_comm]
theorem bank_length {n : ℕ} (S : Finset (Fin n)) : (bank S).length ≤ n := by
  unfold bank
  exact (List.length_filter_le _ _).trans (by simp)
theorem prep_neg {n : ℕ} (k : ℕ) (L : List (Fin n)) (hk : k ≤ n) :
    ∃ G, initG <+: G ∧ Good G ∧ G.length ≤ 2+2*n*n*L.length ∧
      ∀ i ∈ L, Holds G (negativePin k i) := by
  induction L with
  | nil => exact ⟨initG,List.prefix_refl _,initGood,by simp [initG],by simp⟩
  | cons a L ih =>
    obtain ⟨G,pG,gG,len,pre⟩ := ih
    let S := (univ : Finset (Fin n)).erase a
    obtain ⟨H,pH,gH,clen,allT⟩ := extendThresholds (bank S) n G gG pG
    refine ⟨H,pG.trans pH,gH,?_,?_⟩
    · have le := Nat.mul_le_mul_left (2*n) (bank_length S)
      simp only [List.length_cons,Nat.mul_succ]; omega
    · intro i hi
      rcases List.mem_cons.mp hi with same | old
      · subst i
        have eq : above (bank S) k = negativePin k a := by
          funext x
          unfold above negativePin
          rw [bank_bits]
          have hs : S ∩ ones x = (ones x).erase a := by ext i; simp [S, and_comm]
          rw [hs]
        rw [← eq]; exact allT k hk
      · exact keep (pre i old) pH
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def localWire {n : ℕ} (G : List Gate) (k : Fin (n+1)) (f : Bits n → Bool) : Prop :=
  ∃ g, Holds G g ∧ ∀ x, weight x = k → g x = f x
def pairWire {n : ℕ} (G : List Gate) (k : Fin (n+1)) (f : Bits n → Bool) :=
  localWire G k f ∧ localWire G k (fun x => !(f x))
theorem local_keep {n : ℕ} {G H : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : localWire G k f) (p : G <+: H) : localWire H k f := by
  obtain ⟨f',v,eq⟩ := h; exact ⟨f', keep v p, eq⟩
theorem pair_keep {n : ℕ} {G H : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : pairWire G k f) (p : G <+: H) : pairWire H k f :=
  ⟨local_keep h.1 p,local_keep h.2 p⟩
theorem pair_not {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : pairWire G k f) : pairWire G k (fun x => !(f x)) := by
  refine ⟨h.2,?_⟩
  simpa only [Bool.not_not] using h.1
theorem local_combine {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f h : Bits n → Bool}
    (ok : Good G) (a : localWire G k f) (b : localWire G k h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+1 ∧
      localWire H k (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨u,ru,hu⟩ := a
  obtain ⟨v,rv,hv⟩ := b
  obtain ⟨H,pH,hH,len,wire⟩ := combine ok ru rv op
  exact ⟨H,pH,hH,len,_,wire,fun x eq => by rw [hu x eq,hv x eq]⟩
theorem pair_combine {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f h : Bits n → Bool}
    (ok : Good G) (a : pairWire G k f) (b : pairWire G k h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+2 ∧
      pairWire H k (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨I,pI,gI,nI,rI⟩ := local_combine ok a.1 b.1 op
  obtain ⟨J,pJ,gJ,nJ,rJ⟩ := local_combine gI (local_keep a.2 pI) (local_keep b.2 pI) (!op)
  refine ⟨J,pI.trans pJ,gJ,by omega,local_keep rI pJ,?_⟩
  cases op <;> simpa only [Bool.false_eq_true,if_false,Bool.not_false,Bool.not_true,if_true,
    Bool.not_and,Bool.not_or] using rJ
theorem local_constant {n : ℕ} {G : List Gate} (k : Fin (n+1)) (p : initG <+: G) (b : Bool) :
    localWire G k (fun _ => b) := by
  refine ⟨_,?_,fun _ _ => rfl⟩
  cases b
  · exact keep init_false p
  · exact keep init_true p
theorem pair_constant {n : ℕ} {G : List Gate} (k : Fin (n+1)) (p : initG <+: G) (b : Bool) :
    pairWire G k (fun _ => b) := ⟨local_constant k p b,local_constant k p (!b)⟩
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem eval_pair {n : ℕ} {G : List Gate} (k : Fin (n+1)) (ok : Good G) (init : initG <+: G)
    (f : ℕ → Bits n → Bool) (w : ∀ i, pairWire G k (f i))
    (op : GateOp) (L : List ℕ)
    (basis : op = .and ∨ op = .or ∨ op = .not) (bound : L.length ≤ 2) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧
      pairWire H k (fun x => op.eval (L.map fun i => f i x)) := by
  have stay (g : Bits n → Bool) (hg : pairWire G k g) :
      ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧ pairWire H k g :=
    ⟨G,List.prefix_refl _,ok,by omega,hg⟩
  have two (i j : ℕ) (b : Bool) :
      ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧
        pairWire H k (fun x => if b then f i x || f j x else f i x && f j x) := by
    obtain ⟨H,h,g,sz,w⟩ := pair_combine ok (w i) (w j) b
    exact ⟨H,h,g,sz.le,w⟩
  rcases basis with rfl | rfl | rfl
  · cases L with
    | nil => exact stay _ (pair_constant k init true)
    | cons i tail =>
      cases tail with
      | nil => simpa [GateOp.eval] using stay _ (w i)
      | cons j tail =>
        cases tail with
        | nil => simpa [GateOp.eval] using two i j false
        | cons a tl => simp at bound
  · cases L with
    | nil => exact stay _ (pair_constant k init false)
    | cons i tail =>
      cases tail with
      | nil => simpa [GateOp.eval] using stay _ (w i)
      | cons j tail =>
        cases tail with
        | nil => simpa [GateOp.eval] using two i j true
        | cons a tl => simp at bound
  · cases L with
    | nil => exact stay _ (pair_constant k init true)
    | cons i tail => exact stay _ (pair_not (w i))
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem run_pairs {n : ℕ} (k : Fin (n+1)) (G₀ : List Gate) (ok : Good G₀)
    (hinit : initG <+: G₀) (pins : ∀ i : Fin n, Holds G₀ (negativePin k i))
    (S : List Gate) (basis : FanInTwo (Circuit.mk S 0)) :
    ∃ H, G₀ <+: H ∧ Good H ∧ H.length ≤ G₀.length + 2*S.length ∧
      ∀ i : ℕ, pairWire H k (fun x => (wires S x).getD i false) := by
  induction S using List.reverseRecOn with
  | nil =>
    refine ⟨G₀,List.prefix_refl _,ok,by simp,?_⟩
    intro i
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      have eq : (fun x : Bits n => (wires [] x).getD i false) = fun x => x j := by
        funext x; simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,j,hi]
      rw [eq]
      refine ⟨⟨_,raw_hold G₀ j,fun _ _ => rfl⟩,_,pins j,?_⟩
      intro x h
      rw [← h]; exact negativePin_correct j x
    · have eq : (fun x : Bits n => (wires [] x).getD i false) = fun _ => false := by
        funext x; apply List.getD_eq_default; simp [wires_length]; omega
      rw [eq]; exact pair_constant k hinit false
  | append_singleton S g ih =>
    have pre : FanInTwo (Circuit.mk S 0) := fun h hh => basis h (List.mem_append_left _ hh)
    obtain ⟨G,pG,gG,len,pairs⟩ := ih pre
    have gOk := basis g (by simp)
    let v : ℕ → Bits n → Bool := fun i x => (wires S x).getD i false
    obtain ⟨H,pH,gH,nH,last⟩ := eval_pair k gG (hinit.trans pG) v pairs g.op g.inputs
      (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using gOk.1) gOk.2
    refine ⟨H,pG.trans pH,gH,by simp; omega,?_⟩
    intro i
    by_cases old : i < n + S.length
    · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = v i := by
        funext x; rw [wires_snoc,List.getD_append]; rwa [wires_length]
      rw [eq]; exact pair_keep (pairs i) pH
    · by_cases here : i = n+S.length
      · subst i
        have eq : (fun x : Bits n => (wires (S++[g]) x).getD (n+S.length) false) =
            (fun x => g.op.eval (g.inputs.map (fun j => v j x))) := by
          funext x
          rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
          simp [wires_length,v]
        rw [eq]; exact last
      · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = fun _ => false := by
          funext x; apply List.getD_eq_default; rw [wires_length]; simp; omega
        rw [eq]; exact pair_constant k (hinit.trans (pG.trans pH)) false
end CliqueCov
end
section
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def mean {X : Type} [Fintype X] (μ : X → ℚ) (f : X → Bool) : ℚ :=
  ∑ x, μ x * (if f x = true then 1 else 0)
def signed {X : Type} [Fintype X] (μ : X → ℚ) (f g : X → Bool) : ℚ :=
  mean μ (fun x => f x && g x) - mean μ f * mean μ g
theorem corr_signed {X : Type} [Fintype X] (μ : X → ℚ) (f g : X → Bool) :
    corr μ (bit f) (bit g) = signed μ f g := boolean_corr μ f g
def computes {n : ℕ} (C : Circuit) : (Fin n → Bool) → Bool := fun x => C.eval (List.ofFn x)
theorem circuit_obstruction {n s : ℕ} (f : (Fin n → Bool) → Bool)
    (μ : (Fin n → Bool) → ℚ) (g : Fin (n+1) → (Fin n → Bool) → Bool)
    (onLayer : ∀ x, g (weight x) x = f x)
    (A B : Fin (n+1) → Circuit)
    (realizeA : ∀ i x, computes (A i) x = (g i x && decide (i ≤ weight x)))
    (realizeB : ∀ i x, computes (B i) x = (g i x && decide (i < weight x)))
    (costA : ∀ i, Monotone2 (A i) ∧ (A i).size ≤ s)
    (costB : ∀ i, Monotone2 (B i) ∧ (B i).size ≤ s)
    (pos : 0 < signed μ f f)
    (small : ∀ C, Monotone2 C → C.size ≤ s →
      ((4*n+3 : ℕ) : ℚ) * |signed μ f (computes C)| < signed μ f f) : False := by
  apply obstruction μ f (fun i => computes (A i)) (fun i => computes (B i))
  · intro x
    rw [layer_identity f weight g onLayer x]
    apply Finset.sum_congr rfl
    intro i _
    simp only [bit,realizeA,realizeB]
  · simpa only [corr_signed] using pos
  · intro i
    simpa only [corr_signed,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      small (A i) (costA i).1 (costA i).2
  · intro i
    simpa only [corr_signed,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      small (B i) (costB i).1 (costB i).2
end CliqueCov
end
section
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def budget (n s : ℕ) := 2+2*n*n*n+2*s+2*(n+1)*n+1
theorem realize {n : ℕ} {G : List Gate} {f : Bits n → Bool} (g : Good G) (h : Holds G f) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = G.length ∧ computes C = f := by
  obtain ⟨i,_,hi⟩ := h
  exact ⟨⟨G,i⟩,g,rfl,funext hi⟩
theorem compileLayer {n : ℕ} (C : Circuit) (basis : FanInTwo C) (i : Fin (n+1)) :
    ∃ (h : Bits n → Bool) (A B : Circuit),
      (∀ x, weight x = i → h x = computes C x) ∧
      (∀ x, computes A x = (h x && decide (i ≤ weight x))) ∧
      (∀ x, computes B x = (h x && decide (i < weight x))) ∧
      (Monotone2 A ∧ A.size ≤ budget n C.size) ∧
      (Monotone2 B ∧ B.size ≤ budget n C.size) := by
  obtain ⟨G,pG,gG,nG,pins⟩ := prep_neg i.val (List.finRange n) (by omega)
  obtain ⟨H,pH,gH,nH,allW⟩ := run_pairs i G gG pG (fun j => pins j (List.mem_finRange _))
    C.gates basis
  obtain ⟨h,hw,on⟩ := (allW C.output).1
  let full := bank (univ : Finset (Fin n))
  obtain ⟨J,pJ,gJ,nJ,allT⟩ := extendThresholds full (n+1) H gH (pG.trans pH)
  have hwJ := keep hw pJ
  obtain ⟨U,_,gU,nU,wu⟩ := combine gJ hwJ (allT i.val (by omega)) false
  obtain ⟨V,_,gV,nV,wv⟩ := combine gJ hwJ (allT (i.val+1) (by omega)) false
  obtain ⟨A,mA,sA,vA⟩ := realize gU wu
  obtain ⟨B,mB,sB,vB⟩ := realize gV wv
  refine ⟨h,A,B,on,?_,?_,⟨mA,?_⟩,⟨mB,?_⟩⟩
  · intro x
    rw [congrFun vA x]
    simp [above, full, bank_bits, weight, Fin.le_def]
  · intro x
    rw [congrFun vB x]
    simp [above, full, bank_bits, weight, Fin.lt_def]
  · have le := Nat.mul_le_mul_left (2*(n+1)) (bank_length (univ : Finset (Fin n)))
    change A.size ≤ 2+2*n*n*n+2*C.gates.length+2*(n+1)*n+1
    dsimp [full] at nJ; rw [List.length_finRange] at nG; omega
  · have le := Nat.mul_le_mul_left (2*(n+1)) (bank_length (univ : Finset (Fin n)))
    change B.size ≤ 2+2*n*n*n+2*C.gates.length+2*(n+1)*n+1
    dsimp [full] at nJ; rw [List.length_finRange] at nG; omega
theorem excludes {n s : ℕ} (f : Bits n → Bool) (μ : Bits n → ℚ)
    (pos : 0 < signed μ f f)
    (small : ∀ M, Monotone2 M → M.size ≤ s →
      ((4*n+3 : ℕ) : ℚ) * |signed μ f (computes M)| < signed μ f f)
    (C : Circuit) (basis : FanInTwo C) (eq : computes C = f) (size : budget n C.size ≤ s) : False := by
  classical
  choose h A B on a b ga gb using compileLayer (n := n) C basis
  exact circuit_obstruction f μ h (fun x => (on _ x rfl).trans (congrFun eq x))
    A B a b (fun i => ⟨(ga i).1,(ga i).2.trans size⟩) (fun i => ⟨(gb i).1,(gb i).2.trans size⟩) pos small
end CliqueCov
end
section
namespace CliqueCov
theorem budget_growth (v n c s : ℕ) (hv : 2 ≤ v) (hn : n ≤ v^2) (hs : s ≤ v^c) :
    budget n s ≤ v^(c+10) := by
  let u := v^(c+6)
  have mono (j : ℕ) (hj : j ≤ c+6) : v^j ≤ u := Nat.pow_le_pow_right (by omega) hj
  have n1 := hn.trans (mono 2 (by omega))
  have n2 : n^2 ≤ u := calc
    n^2 ≤ (v^2)^2 := Nat.pow_le_pow_left hn _
    _ = v^4 := by ring
    _ ≤ u := mono 4 (by omega)
  have n3 : n^3 ≤ u := calc
    n^3 ≤ (v^2)^3 := Nat.pow_le_pow_left hn _
    _ = v^6 := by ring
    _ ≤ u := mono 6 (by omega)
  have su := hs.trans (mono c (by omega))
  have hu : 1 ≤ u := by simpa using mono 0 (by omega)
  have h16 : 16 ≤ v^4 := by simpa using Nat.pow_le_pow_left hv 4
  calc
    budget n s = 3 + 2*n^3 + 2*s + 2*n^2 + 2*n := by unfold budget; ring
    _ ≤ 16*u := by omega
    _ ≤ v^4*u := Nat.mul_le_mul_right _ h16
    _ = v^(c+10) := by dsimp [u]; rw [← pow_add]; congr 1 <;> omega
end CliqueCov
end
section
namespace CliqueCov
theorem firstClaim : (∀ k : ℕ → ℕ,
  let clique := fun (v : ℕ) (x : Fin (v * (v - 1) / 2) → Bool) =>
    ∃ S : Finset (Fin v), S.card = k v ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true
  (∀ c v₀ : ℕ, ∃ v : ℕ, v₀ ≤ v ∧
    let N := v * (v - 1) / 2
    ∃ (f : (Fin N → Bool) → Bool) (μ : (Fin N → Bool) → ℚ),
      (∀ x : Fin N → Bool, (f x = true ↔ clique v x)) ∧
      (∀ x, 0 ≤ μ x) ∧ Finset.univ.sum μ = 1 ∧
      let mean := fun (g : (Fin N → Bool) → Bool) =>
        Finset.univ.sum (fun x => μ x * (if g x = true then (1 : ℚ) else 0))
      let cov := fun (g : (Fin N → Bool) → Bool) =>
        mean (fun x => f x && g x) - mean f * mean g
      0 < cov f ∧ ∀ M : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 M → M.size ≤ v ^ c →
        ((4 * N + 3 : ℕ) : ℚ) * abs (cov (fun x => M.eval (List.ofFn x))) < cov f) →
  (∀ c v₀ : ℕ, ∃ v : ℕ, v₀ ≤ v ∧ ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin (v * (v - 1) / 2) → Bool,
      (C.eval (List.ofFn x) = true ↔ clique v x)) → v ^ c < C.size)) := by
  intro k clique hyp c v₀
  obtain ⟨v,hv,f,μ,rep,_,_,pos,small⟩ := hyp (c+10) (max 2 v₀)
  refine ⟨v,(le_max_right 2 v₀).trans hv,?_⟩
  intro C basis cl
  by_contra! hs
  have heq : computes C = f := by
    funext x
    exact Bool.eq_iff_iff.mpr ((cl x).trans (rep x).symm)
  have hn : v*(v-1)/2 ≤ v^2 := by
    rw [pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left v (Nat.sub_le _ _))
  exact excludes f μ pos small C basis heq
    (budget_growth v _ c _ ((le_max_left 2 v₀).trans hv) hn hs)
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.Search
abbrev GraphBits (v : ℕ) := Bits (v*(v-1)/2)
def edgeVal {v : ℕ} (x : GraphBits v) (i j : Fin v) : Bool :=
  (List.ofFn x).getD (j.val*(j.val-1)/2+i.val) false
def hasClique {v : ℕ} (k : ℕ) (x : GraphBits v) : Prop :=
  ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → edgeVal x i j = true
def permit {v k : ℕ} (x : GraphBits v) (a b : Fin k) (i j : Fin v) : Bool :=
  if a=b then true else if i=j then false else if i.val<j.val then edgeVal x i j else true
theorem slots_iff {v k : ℕ} (x : GraphBits v) :
    (∃ e : Fin k → Fin v, ∀ a b, permit x a b (e a) (e b) = true) ↔ hasClique k x := by
  classical
  constructor
  · rintro ⟨e,h⟩
    have inj : Function.Injective e := by
      intro a b eq
      by_contra ab
      simpa [permit,ab,eq] using h a b
    refine ⟨Finset.univ.image e,by simp [Finset.card_image_of_injective _ inj],?_⟩
    intro i hi j hj ij
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
    have ne : e a ≠ e b := fun eq => by simp [eq] at ij
    have ab : a ≠ b := fun eq => ne (congrArg e eq)
    simpa [permit,ab,ne,ij] using h a b
  · rintro ⟨S,sz,cl⟩
    let equiv : S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using sz)
    let e (a : Fin k) : Fin v := (equiv.symm a).val
    refine ⟨e,fun a b => ?_⟩
    by_cases ab : a=b
    · simp [permit,ab]
    have ne : e a ≠ e b := fun h => ab (equiv.symm.injective (Subtype.ext h))
    by_cases ij : (e a).val < (e b).val
    · simpa [permit,ab,ne,ij] using cl _ (equiv.symm a).property _ (equiv.symm b).property ij
    · simp [permit,ab,ne,ij]
def varID {k v : ℕ} (a : Fin k) (i : Fin v) : ℕ :=
  (finProdFinEquiv (a,i)).val+1
theorem varID_inj {k v : ℕ} {a b : Fin k} {i j : Fin v} :
    varID a i = varID b j ↔ a=b ∧ i=j := by
  simp only [varID,Nat.add_right_cancel_iff,Fin.val_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
def rowClause {k : ℕ} (v : ℕ) (a : Fin k) : Clause :=
  (List.finRange v).map (fun i => (varID a i,true))
def pairClause {k v : ℕ} (x : GraphBits v) (a b : Fin k) (i j : Fin v) : Clause :=
  [(varID a i,false), (varID b j,false), (0,permit x a b i j)]
def cliqueFormula {v : ℕ} (k : ℕ) (x : GraphBits v) : CNF :=
  [[(0,true)]] ++ (List.finRange k).map (rowClause v) ++
  (List.finRange k).flatMap fun a => (List.finRange k).flatMap fun b =>
    (List.finRange v).flatMap fun i => (List.finRange v).map fun j => pairClause x a b i j
theorem formula_iff {v k : ℕ} (x : GraphBits v) (σ : Assignment) :
    CNF.eval σ (cliqueFormula k x) = true ↔
    σ 0 = true ∧ (∀ a : Fin k, ∃ i : Fin v, σ (varID a i) = true) ∧
    ∀ (a b : Fin k) (i j : Fin v), σ (varID a i) = true → σ (varID b j) = true →
      permit x a b i j = true := by
  simp [cliqueFormula, CNF.eval, Clause.eval, Literal.eval, rowClause, pairClause,
    List.all_eq_true, List.any_eq_true]
  grind
theorem formula_sat {v k : ℕ} (x : GraphBits v) :
    Satisfiable (cliqueFormula k x) ↔ hasClique k x := by
  classical
  rw [← slots_iff]
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨_,rows,links⟩ := (formula_iff x σ).mp hσ
    choose e h using rows
    exact ⟨e,fun a b => links _ _ _ _ (h a) (h b)⟩
  · rintro ⟨e,h⟩
    let σ (m : ℕ) := decide (m=0 ∨ ∃ a, varID a (e a)=m)
    have mark (a : Fin k) (i : Fin v) : σ (varID a i) = true ↔ e a=i := by
      simp [σ,varID_inj,show varID a i ≠ 0 by simp [varID]]
    refine ⟨σ,(formula_iff x σ).mpr ⟨by simp [σ],fun a => ⟨e a,(mark a _).mpr rfl⟩,?_⟩⟩
    intro a b i j hi hj
    rw [← (mark a i).mp hi, ← (mark b j).mp hj]
    exact h a b
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.Search
abbrev Pin (n : ℕ) := Bool ⊕ Fin n
def readPin {n : ℕ} (x : Bits n) : Pin n → Bool := Sum.elim id x
theorem read_const {n : ℕ} (x : Bits n) (b : Bool) : readPin x (.inl b) = b := rfl
def permitPin {k v : ℕ} (a b : Fin k) (i j : Fin v) : Pin (v*(v-1)/2) :=
  if a=b then .inl true else if i=j then .inl false else if i.val<j.val then
    let m := j.val*(j.val-1)/2+i.val
    if hm : m < v*(v-1)/2 then .inr ⟨m,hm⟩ else .inl false
  else .inl true
theorem read_permit {k v : ℕ} (x : GraphBits v) (a b : Fin k) (i j : Fin v) :
    readPin x (permitPin a b i j) = permit x a b i j := by
  unfold permitPin permit edgeVal
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> rename_i h <;> simp [readPin,List.getD_eq_getElem?_getD,h]
def pairText {k v : ℕ} (a b : Fin k) (i j : Fin v) : List (Pin (v*(v-1)/2)) :=
  (encodeLiteral (varID a i,false) ++ encodeLiteral (varID b j,false)).map Sum.inl ++
    [.inl true,permitPin a b i j,.inl false,.inl true,.inl false,.inl false]
theorem read_pair {k v : ℕ} (x : GraphBits v) (a b : Fin k) (i j : Fin v) :
    (pairText a b i j).map (readPin x) = encodeClause (pairClause x a b i j) := by
  simp [pairText,pairClause,encodeClause,encodeLiteral,List.map_map,Function.comp_def,read_permit,
    read_const]
def introCNF (v k : ℕ) : CNF := [[(0,true)]] ++ (List.finRange k).map (rowClause v)
def template (v k : ℕ) : List (Pin (v*(v-1)/2)) :=
  (encodeCNF (introCNF v k)).map Sum.inl ++
    (List.finRange k).flatMap fun a => (List.finRange k).flatMap fun b =>
      (List.finRange v).flatMap fun i => (List.finRange v).flatMap fun j => pairText a b i j
theorem read_template {v k : ℕ} (x : GraphBits v) :
    (template v k).map (readPin x) = encodeCNF (cliqueFormula k x) := by
  simp [template,cliqueFormula,introCNF,encodeCNF,List.map_flatMap,List.flatMap_assoc,
    List.map_map,Function.comp_def,List.flatMap_map,read_pair,read_const]
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.Search
theorem flatBound {α β : Type} (L : List α) (g : α → List β) (b : ℕ) (bound : ∀ a, (g a).length ≤ b) :
    (L.flatMap g).length ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have := bound a; omega
theorem finFlat {β : Type} (n b : ℕ) (g : Fin n → List β) (bound : ∀ a, (g a).length ≤ b) :
    ((List.finRange n).flatMap g).length ≤ n*b := by simpa using flatBound (List.finRange n) g b bound
theorem literalLen (m : ℕ) (b : Bool) : (encodeLiteral (m,b)).length ≤ 4+2*m := by
  have h : m.bits.length ≤ m := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 Nat.lt_two_pow_self
  have hl := flatBound m.bits (fun d => [true,d]) 2 (by simp)
  simp only [encodeLiteral,List.length_append,List.length_cons,List.length_nil]
  omega
theorem varBound {v k : ℕ} (hk : k ≤ v) (a : Fin k) (i : Fin v) : varID a i ≤ v*v :=
  (finProdFinEquiv (a,i)).isLt.trans_le (Nat.mul_le_mul_right v hk)
theorem rowLen {v k : ℕ} (hk : k ≤ v) (a : Fin k) :
    (encodeClause (rowClause v a)).length ≤ v*(4+2*(v*v))+2 := by
  have h := finFlat v (4+2*(v*v)) (fun i => encodeLiteral (varID a i,true)) (fun i =>
    (literalLen _ _).trans (by have := varBound hk a i; omega))
  simpa [rowClause,encodeClause,List.flatMap_map,Function.comp_def] using Nat.add_le_add_right h 2
theorem pairLen {v k : ℕ} (hk : k ≤ v) (a b : Fin k) (i j : Fin v) :
    (pairText a b i j).length ≤ 2*(4+2*(v*v))+6 := by
  have hi := literalLen (varID a i) false
  have hj := literalLen (varID b j) false
  have := varBound hk a i
  have := varBound hk b j
  simp only [pairText,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega
def inputBound (v : ℕ) := 6+v*(v*(4+2*(v*v))+2)+v*(v*(v*(v*(2*(4+2*(v*v))+6))))
theorem templateLen {v k : ℕ} (hk : k ≤ v) : (template v k).length ≤ inputBound v := by
  let A := 4+2*(v*v)
  let B := 2*A+6
  have row := finFlat k (v*A+2) (fun a => encodeClause (rowClause v a)) (rowLen hk)
  have pair := finFlat k (k*(v*(v*B))) _ (fun a => finFlat k (v*(v*B)) _ (fun b =>
    finFlat v (v*B) _ (fun i => finFlat v B _ (fun j => pairLen hk a b i j))))
  have ro := row.trans (Nat.mul_le_mul_right _ hk)
  have pa := pair.trans (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hk))
  have first : (encodeClause [(0,true)]).length = 6 := rfl
  unfold template
  simp only [List.length_append,List.length_map,introCNF,encodeCNF,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,first,List.flatMap_map,Function.comp_def]
  exact Nat.add_le_add (Nat.add_le_add_left ro _) pa
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def inputVector {n : ℕ} (L : List (Pin n)) (x : Bits n) : Bits L.length :=
  fun i => readPin x L[i]
theorem asList {n : ℕ} (L : List (Pin n)) (x : Bits n) :
    List.ofFn (inputVector L x) = L.map (readPin x) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [inputVector]
theorem compilePins {n : ℕ} (L : List (Pin n)) (S : List Gate) (basis : FanInTwo (Circuit.mk S 0)) :
    ∃ G, initG <+: G ∧ FanInTwo (Circuit.mk G 0) ∧ G.length = 2+S.length ∧
      ∀ i : ℕ, Holds G (fun x => (wires S (inputVector L x)).getD i false) := by
  classical
  induction S using List.reverseRecOn with
  | nil =>
    refine ⟨initG,List.prefix_refl _,?_,rfl,?_⟩
    · intro g h
      obtain ⟨o,two⟩ := initGood g h
      exact ⟨by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o ⊢; tauto,two⟩
    intro i
    by_cases hi : i < L.length
    · let j : Fin L.length := ⟨i,hi⟩
      have eq : (fun x : Bits n => (wires [] (inputVector L x)).getD i false) =
          fun x => readPin x L[j] := by
        funext x; simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,hi,inputVector,j]
      rw [eq]
      cases hpin : L[j] with
      | inl b => cases b <;> first | exact init_false | exact init_true
      | inr b => exact raw_hold initG b
    · have eq : (fun x : Bits n => (wires [] (inputVector L x)).getD i false) = fun _ => false := by
        funext x; apply List.getD_eq_default; simp [wires_length]; omega
      rw [eq]; exact init_false
  | append_singleton S g ih =>
    obtain ⟨G,pG,bG,len,ws⟩ := ih (fun h hh => basis h (List.mem_append_left _ hh))
    choose index bound ok using ws
    let g' : Gate := ⟨g.op,g.inputs.map index⟩
    have hg := basis g (by simp)
    refine ⟨G++[g'],pG.trans ⟨[g'],rfl⟩,?_,by simp [len,Nat.add_assoc],?_⟩
    · intro h hh
      rcases List.mem_append.mp hh with old | new
      · exact bG h old
      · have eq : h = g' := by simpa using new
        simpa [eq,g'] using hg
    intro i
    by_cases old : i < L.length+S.length
    · have eq : (fun x : Bits n => (wires (S++[g]) (inputVector L x)).getD i false) =
          fun x => (wires S (inputVector L x)).getD i false := by
        funext x; rw [wires_snoc,List.getD_append]; rwa [wires_length]
      rw [eq]; exact keep_one ⟨index i,bound i,ok i⟩ g'
    · by_cases here : i=L.length+S.length
      · subst i
        have eq : (fun x : Bits n => (wires (S++[g]) (inputVector L x)).getD (L.length+S.length) false) =
            fun x => g'.op.eval (g'.inputs.map fun j => (wires G x).getD j false) := by
          funext x
          rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
          simp only [wires_length,Nat.sub_self,List.getD_cons_zero]
          congr 1
          simp [g',List.map_map, Function.comp_def]
          intro a _
          exact (ok a x).symm
        rw [eq]; exact new_wire G g'
      · have eq : (fun x : Bits n => (wires (S++[g]) (inputVector L x)).getD i false) = fun _ => false := by
          funext x; apply List.getD_eq_default; simp [wires_length]; omega
        rw [eq]; exact keep init_false (pG.trans ⟨[g'],rfl⟩)
theorem project {n : ℕ} (L : List (Pin n)) (C : Circuit) (basis : FanInTwo C) :
    ∃ D : Circuit, FanInTwo D ∧ D.size = 2+C.size ∧
      ∀ x : Bits n, computes D x = C.eval (L.map (readPin x)) := by
  obtain ⟨G,_,b,len,ws⟩ := compilePins L C.gates basis
  obtain ⟨i,_,ok⟩ := ws C.output
  refine ⟨⟨G,i⟩,b,len,fun x => ?_⟩
  simpa only [computes,wires,Circuit.eval,asList,Circuit.wires] using ok x
end CliqueCov
end
section
namespace CliqueCov
open PEqualNP.Search PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def boundPoly : Polynomial ℕ :=
  let x := Polynomial.X
  6+x*(x*(4+2*(x*x))+2)+x*(x*(x*(x*(2*(4+2*(x*x))+6))))
theorem eval_boundPoly (v : ℕ) : boundPoly.eval v = inputBound v := by simp [boundPoly,inputBound]
theorem natPoly_bound (p : Polynomial ℕ) (n v : ℕ) (hn : n ≤ v) (hv : 1 ≤ v) :
    p.eval n ≤ p.eval 1 * v^p.natDegree := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow,mul_one]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hn i).trans (Nat.pow_le_pow_right (by omega)
    (by simpa [Nat.lt_succ_iff] using hi))
theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
theorem small_cliques (collapse : PEqualNP.Library.P = PEqualNP.Library.NP) :
    ∃ c v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℕ, ∃ C : Circuit, FanInTwo C ∧ C.size ≤ v^c ∧
      ∀ x : GraphBits v, computes C x = true ↔ hasClique k x := by
  have hP : SAT ∈ PEqualNP.Library.P := collapse ▸ PEqualNP.Library.L029
  obtain ⟨p,sz⟩ := PEqualNP.CircuitLowerBounds.L006 hP
  let q := p.comp boundPoly + 2
  refine ⟨q.natDegree+1,max 2 (q.eval 1),?_⟩
  intro v hv k
  have v2 : 2 ≤ v := (le_max_left _ _).trans hv
  have coeff : q.eval 1 ≤ v := (le_max_right _ _).trans hv
  have big : q.eval v ≤ v^(q.natDegree+1) := calc
    q.eval v ≤ q.eval 1 * v^q.natDegree := natPoly_bound q v v le_rfl (by omega)
    _ ≤ v * v^q.natDegree := Nat.mul_le_mul_right _ coeff
    _ = v^(q.natDegree+1) := by rw [pow_succ,Nat.mul_comm]
  by_cases hk : k ≤ v
  · obtain ⟨C,b,szC,dec⟩ := sz (template v k).length
    obtain ⟨D,bD,cost,eval⟩ := project (template v k) C b
    refine ⟨D,bD,?_,?_⟩
    · apply le_trans _ big
      rw [cost]
      have small := szC.trans (eval_mono_nat p (templateLen hk))
      simpa [q,Polynomial.eval_comp,eval_boundPoly,Nat.add_comm] using Nat.add_le_add_left small 2
    · intro x
      rw [eval,dec _ (by simp),read_template,← formula_sat]
      constructor
      · rintro ⟨φ,hφ,h⟩
        rwa [PEqualNP.Library.SearchHelpers.encodeCNF_injective hφ] at h
      · exact fun h => ⟨_,rfl,h⟩
  · let D : Circuit := ⟨[],v*(v-1)/2⟩
    refine ⟨D,by intro g h; simp [D] at h,Nat.zero_le _,?_⟩
    intro x
    have hfalse : computes D x = false := by
      apply List.getD_eq_default
      simp [D,Circuit.wires]
    rw [hfalse]
    constructor
    · simp
    · rintro ⟨S,hS,_⟩
      have le := Finset.card_le_univ S
      simp [hS] at le
      omega
end CliqueCov
end
end PEqualNP.Outside.L_meta_139308_aux
theorem PEqualNP.Outside.L_meta_139308 : (∀ k : ℕ → ℕ,
  let clique := fun (v : ℕ) (x : Fin (v * (v - 1) / 2) → Bool) =>
    ∃ S : Finset (Fin v), S.card = k v ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true
  (∀ c v₀ : ℕ, ∃ v : ℕ, v₀ ≤ v ∧
    let N := v * (v - 1) / 2
    ∃ (f : (Fin N → Bool) → Bool) (μ : (Fin N → Bool) → ℚ),
      (∀ x : Fin N → Bool, (f x = true ↔ clique v x)) ∧
      (∀ x, 0 ≤ μ x) ∧ Finset.univ.sum μ = 1 ∧
      let mean := fun (g : (Fin N → Bool) → Bool) =>
        Finset.univ.sum (fun x => μ x * (if g x = true then (1 : ℚ) else 0))
      let cov := fun (g : (Fin N → Bool) → Bool) =>
        mean (fun x => f x && g x) - mean f * mean g
      0 < cov f ∧ ∀ M : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 M → M.size ≤ v ^ c →
        ((4 * N + 3 : ℕ) : ℚ) * abs (cov (fun x => M.eval (List.ofFn x))) < cov f) →
  (∀ c v₀ : ℕ, ∃ v : ℕ, v₀ ≤ v ∧ ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin (v * (v - 1) / 2) → Bool,
      (C.eval (List.ofFn x) = true ↔ clique v x)) → v ^ c < C.size) ∧
    PEqualNP.Library.P ≠ PEqualNP.Library.NP) := by
  intro k clique hyp
  have low := PEqualNP.Outside.L_meta_139308_aux.CliqueCov.firstClaim k hyp
  refine ⟨low,?_⟩
  intro collapse
  obtain ⟨c,v₀,upper⟩ := PEqualNP.Outside.L_meta_139308_aux.CliqueCov.small_cliques collapse
  obtain ⟨v,hv,no⟩ := low c v₀
  obtain ⟨C,b,sz,dec⟩ := upper v hv (k v)
  exact (Nat.not_lt_of_ge sz) (no C b dec)
