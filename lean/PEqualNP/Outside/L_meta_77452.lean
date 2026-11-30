import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_77452

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines.Iter
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines.Iter
end

section
namespace Pack.Library.Machines.Iter
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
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
end Pack.Library.Machines.Iter
end

section
namespace Pack.Library.Machines.Iter
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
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
end Pack.Library.Machines.Iter
end

section
namespace Pack.Library.Machines.Gen
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
end Pack.Library.Machines.Gen
end

section
namespace Pack.Library.Machines.Gen
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
end Pack.Library.Machines.Gen
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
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
end Pack.Library.Machines
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
end Pack.Library.Universal
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
open Turing PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
theorem output_length_poly (f : List Bool → List Bool)
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨c⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (maxPush c.tm) * c.time, fun x => ?_⟩
  obtain ⟨⟨steps, hev⟩, hle⟩ := c.outputsFun x
  have hev' : (flip bind (TM2.step c.tm.m))^[steps]
      (some (⟨some c.tm.main, c.tm.initialState, Function.update (fun _ => []) c.tm.k₀
        (List.map c.inputAlphabet.invFun x)⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)) =
      some (⟨none, c.tm.initialState, Function.update (fun _ => []) c.tm.k₁
        (List.map c.outputAlphabet.invFun (f x))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) := by
    rw [← initList_eq, ← haltList_eq]; exact hev
  have key := run_length c.tm c.tm.k₁ steps _ _ hev'
  simp only [Function.update_self, List.length_map] at key
  have hin : ((Function.update (fun _ => ([] : List _)) c.tm.k₀
      (List.map c.inputAlphabet.invFun x) : ∀ k, List (c.tm.Γ k)) c.tm.k₁).length ≤ x.length := by
    by_cases hk : c.tm.k₁ = c.tm.k₀
    · rw [hk]; simp
    · rw [Function.update_of_ne hk]; simp
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  calc (f x).length ≤ x.length + maxPush c.tm * steps := key.trans (by omega)
    _ ≤ x.length + maxPush c.tm * c.time.eval x.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
end Pack.Library.Machines
end

section
namespace Pack.Library.Machines
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library
private theorem cpt_mul {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate ((f x).length * (g x).length) true) :=
  cpt_comp (cpt_pair hf hg) mul_polyTime
private theorem pow_polyTime
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (n : ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (x.length ^ n) true) := by
  induction n with
  | zero => simpa using hconst [true]
  | succ n ih =>
    have h := cpt_mul cpt_id ih
    have e : (fun x : List Bool =>
        List.replicate (x.length * (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool => List.replicate (x.length ^ (n + 1)) true) := by
      funext x
      rw [List.length_replicate, pow_succ, Nat.mul_comm]
    rw [← e]
    exact h
theorem clock_polyTime
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (p : Polynomial ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := cpt_comp (cpt_pair hp hq) cpt_append
    have e : (fun x : List Bool => List.replicate (p.eval x.length) true ++
        List.replicate (q.eval x.length) true) =
        (fun x : List Bool => List.replicate ((p + q).eval x.length) true) := by
      funext x
      rw [Polynomial.eval_add, List.replicate_add]
    rw [← e]
    exact h
  | monomial n a =>
    have h := cpt_mul (hconst (List.replicate a true)) (pow_polyTime hconst n)
    have e : (fun x : List Bool => List.replicate ((List.replicate a true).length *
        (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool =>
          List.replicate ((Polynomial.monomial n a).eval x.length) true) := by
      funext x
      rw [List.length_replicate, List.length_replicate, Polynomial.eval_monomial]
    rw [← e]
    exact h
end Pack.Library.Machines
end

section
theorem Pack.Library.L055 : ∀ p : Polynomial ℕ,
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (p.eval x.length) true) :=
  fun p => PEqualNP.Outside.L_meta_77452.Pack.Library.Machines.clock_polyTime
    (fun l => PEqualNP.Outside.L_meta_77452.Pack.Library.Machines.constList_polyTime l) p
end

section
namespace Pack.Library.SearchHelpers.Tab.StepW
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.Outside.L_meta_77452.Pack.Library.Universal
theorem cptE {f f' : List Bool → List Bool} (h : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) (e : ∀ a, f a = f' a) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f' := by
  obtain rfl : f = f' := funext e
  exact h
theorem cpt_iterMeasure {g cnt arg : List Bool → List Bool} (hg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) g)
    (m : List Bool → ℕ) (a : ℕ) (hm : ∀ y, m (g y) ≤ m y)
    (hgl : ∀ y, (g y).length ≤ y.length + m y) (ha : ∀ y, m y ≤ a * y.length + a)
    (hcnt : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) cnt) (harg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) arg) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  exact cptE (cpt_comp (cpt_pair harg hcnt) (Iter.iter_polyTime_measure g c m a hm hgl ha))
    (fun _ => rfl)
def tk (p w : List Bool) : List Bool := (unpairB (mulU p [true] ++ false :: w)).1
theorem tk_eq (p w : List Bool) : tk p w = w.take p.length := by
  have h1 : (mulU p [true] ++ false :: w).takeWhile id = un p.length := by
    simp [mulU, un]
  have h2 : (mulU p [true] ++ false :: w).dropWhile id = false :: w := by
    simp [mulU, un]
  simp [tk, unpairB, h1, h2, un]
theorem tk_length (p w : List Bool) : (tk p w).length ≤ p.length := by
  rw [tk_eq, List.length_take]
  exact Nat.min_le_left _ _
theorem cpt_tk {p w : List Bool → List Bool} (hp : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) p) (hw : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) w) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => tk (p s) (w s)) :=
  cpt_unpairB1_1 (cpt_app2 (cpt_mulU2 hp (cpt_const [true])) (cpt_cons1 false hw))
def lstep (f : List Bool → List Bool) (y : List Bool) : List Bool :=
  pairB (unpairB y).1 (pairB (unpairB (unpairB y).2).1.tail
    (pairB (unpairB (unpairB (unpairB y).2).2).1
      (tk (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1)) ++ (unpairB (unpairB (unpairB y).2).2).2)))
theorem cpt_lstep {f : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (lstep f) := by
  have h1 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (unpairB y).1) := cpt_unpairB1
  have h2 : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun y => (unpairB y).2) := cpt_unpairB2
  have hr := cpt_tail1 (cpt_unpairB1_1 h2)
  have h3 := cpt_unpairB2_1 h2
  have harg := cpt_unpairB1_1 h3
  have hacc := cpt_unpairB2_1 h3
  exact cpt_pairB2 h1 (cpt_pairB2 hr (cpt_pairB2 harg
    (cpt_app2 (cpt_tk h1 (cpt_comp (cpt_pairB2 hr harg) hf)) hacc)))
theorem lstep_pairB (f : List Bool → List Bool) (pad r arg acc : List Bool) :
    lstep f (pairB pad (pairB r (pairB arg acc))) =
      pairB pad (pairB r.tail (pairB arg (tk pad (f (pairB r.tail arg)) ++ acc))) := by
  simp only [lstep, unpairB_pairB]
theorem lstep_measure (f : List Bool → List Bool) (y : List Bool) :
    (unpairB (lstep f y)).1.length + 3 ≤ (unpairB y).1.length + 3 := by
  simp only [lstep, unpairB_pairB]
  exact le_rfl
theorem lstep_length (f : List Bool → List Bool) (y : List Bool) :
    (lstep f y).length ≤ y.length + ((unpairB y).1.length + 3) := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).2
  have h3 := unpairB_length (unpairB (unpairB y).2).2
  have h4 := tk_length (unpairB y).1 (f (pairB (unpairB (unpairB y).2).1.tail
        (unpairB (unpairB (unpairB y).2).2).1))
  have h5 : (unpairB (unpairB y).2).1.tail.length ≤ (unpairB (unpairB y).2).1.length := by
    simp
  simp only [lstep, pairB_length, List.length_append]
  omega
theorem lstep_iter (f : List Bool → List Bool) (pad arg : List Bool) (n : ℕ)
    (hpad : ∀ i < n, (f (pairB (un i) arg)).length ≤ pad.length) (acc : List Bool) :
    (lstep f)^[n] (pairB pad (pairB (un n) (pairB arg acc))) =
      pairB pad (pairB [] (pairB arg
        ((List.range n).flatMap (fun i => f (pairB (un i) arg)) ++ acc))) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, lstep_pairB, un_succ, List.tail_cons, tk_eq,
      List.take_of_length_le (hpad n (by omega)), ih (fun i hi => hpad i (by omega)),
      List.range_succ, List.flatMap_append]
    simp
theorem cpt_flatMapRange {f cnt arg : List Bool → List Bool} (hf : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) (hcnt : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) cnt)
    (harg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) arg) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => (List.range (cnt s).length).flatMap fun i => f (pairB (un i) (arg s))) := by
  obtain ⟨P, hP⟩ := output_length_poly f hf
  have hpad : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => List.replicate (P.eval (pairB (cnt s) (arg s)).length) true) :=
    cpt_comp (cpt_pairB2 hcnt harg) (PEqualNP.Outside.L_meta_77452.Pack.Library.L055 P)
  have hun : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => mulU (cnt s) [true]) := cpt_mulU2 hcnt (cpt_const [true])
  have hinit := cpt_pairB2 hpad (cpt_pairB2 hun (cpt_pairB2 harg (cpt_const [])))
  have hit := cpt_iterMeasure (cpt_lstep hf) (fun y => (unpairB y).1.length + 3) 3
    (lstep_measure f) (lstep_length f)
    (fun y => by have := unpairB_length y; omega) hcnt hinit
  have hout := cpt_unpairB2_1 (cpt_unpairB2_1 (cpt_unpairB2_1 hit))
  refine cptE hout (fun s => ?_)
  have e : mulU (cnt s) [true] = un (cnt s).length := by simp [mulU]
  have hb : ∀ i < (cnt s).length, (f (pairB (un i) (arg s))).length ≤
      (List.replicate (P.eval (pairB (cnt s) (arg s)).length) true).length := by
    intro i hi
    rw [List.length_replicate]
    refine (hP _).trans (eval_mono P ?_)
    rw [pairB_length, pairB_length, un_length]
    omega
  show (unpairB (unpairB (unpairB ((lstep f)^[(cnt s).length]
    (pairB _ (pairB (mulU (cnt s) [true]) (pairB (arg s) []))))).2).2).2 = _
  rw [e, lstep_iter f _ (arg s) (cnt s).length hb, unpairB_pairB, unpairB_pairB, unpairB_pairB]
  simp
end Pack.Library.SearchHelpers.Tab.StepW
end

section
namespace Pack.MetaComplexity.Helpers.Machines
open PEqualNP.MetaComplexity PEqualNP
open Turing PEqualNP.Outside.L_meta_77452.Pack.Library.Machines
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
open PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.Helpers.Machines.StrEq in
theorem strEq_polyTime {A : Type} [Fintype A] [DecidableEq A] :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : List A × List A => PEqualNP.Outside.L_meta_77452.Pack.Library.Machines.Gen.gpair (p.1, p.2))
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
end Pack.MetaComplexity.Helpers.Machines
end

section
namespace Pack.Library.Universal
open PEqualNP.Library PEqualNP
def bflag (b : Bool) : List Bool := if b then [true] else []
end Pack.Library.Universal
namespace Pack.Library.SearchHelpers.TwoSat
open PEqualNP.Library PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.Outside.L_meta_77452.Pack.Library.Universal
theorem cpt_eqF {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => bflag (decide (u s = v s))) := by
  have h : ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
    PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.Helpers.Machines.strEq_polyTime (A := Bool)
  exact cpt_bitFlag (cpt_comp (cpt_pair hu hv) h)
end Pack.Library.SearchHelpers.TwoSat
namespace Pack.MetaComplexity.LgpEncode
open PEqualNP.MetaComplexity PEqualNP
open PEqualNP.CircuitLowerBounds
def PF {α : Type} (e : α → List Bool) : Prop :=
  ∀ a b s t, e a ++ s = e b ++ t → a = b ∧ s = t
theorem bits_pf (l₁ l₂ : List Bool) (s t : List Bool)
    (h : (l₁.flatMap (fun b => [true, b]) ++ [false]) ++ s =
      (l₂.flatMap (fun b => [true, b]) ++ [false]) ++ t) : l₁ = l₂ ∧ s = t := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using h
    | cons b l => simp at h
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hst⟩ := ih l' (by simpa using h)
      exact ⟨by rw [hab, hl], hst⟩
theorem foldr_bits (n : ℕ) : (Nat.bits n).foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]
theorem encodeNat_pf : PF encodeNat := by
  intro a b s t h
  obtain ⟨hb, hst⟩ := bits_pf _ _ s t h
  exact ⟨(Function.LeftInverse.injective foldr_bits) hb, hst⟩
end Pack.MetaComplexity.LgpEncode
end

section
namespace Pack.Library.Machines.LenCmp
open PEqualNP.Library PEqualNP
open Turing
abbrev LΓ : Bool × Bool → Type
  | (false, false) => Bool ⊕ Bool
  | (false, true) => Unit
  | (true, false) => Unit
  | (true, true) => Bool
inductive LL : Type
  | split
  | cmp
  | eraseA
  | eraseB
  deriving DecidableEq
instance : Fintype LL :=
  Fintype.ofList [LL.split, LL.cmp, LL.eraseA, LL.eraseB] (fun x => by cases x <;> simp)
def lenProg : LL → TM2.Stmt LΓ LL (Bool × Bool)
  | .split =>
    .pop (false, false) (fun _ o => (o.isSome, (o.map Sum.isRight).getD false))
      (.branch (fun s => s.1)
        (.branch (fun s => s.2)
          (.push (true, false) (fun _ => ()) (.goto fun _ => .split))
          (.push (false, true) (fun _ => ()) (.goto fun _ => .split)))
        (.goto fun _ => .cmp))
  | .cmp =>
    .pop (false, true) (fun s o => (o.isSome, s.2))
      (.pop (true, false) (fun s o => (s.1, o.isSome))
        (.branch (fun s => s.2)
          (.branch (fun s => s.1)
            (.goto fun _ => .cmp)
            (.load (fun _ => (false, false)) (.goto fun _ => .eraseB)))
          (.load (fun _ => (false, false)) (.goto fun _ => .eraseA))))
  | .eraseA =>
    .pop (false, true) (fun s o => (o.isSome, s.2))
      (.branch (fun s => s.1)
        (.goto fun _ => .eraseA)
        (.push (true, true) (fun _ => true) (.load (fun _ => (false, false)) .halt)))
  | .eraseB =>
    .pop (true, false) (fun s o => (o.isSome, s.2))
      (.branch (fun s => s.1)
        (.goto fun _ => .eraseB)
        (.push (true, true) (fun _ => false) (.load (fun _ => (false, false)) .halt)))
def lenM : FinTM2 where
  K := Bool × Bool
  k₀ := (false, false)
  k₁ := (true, true)
  Γ := LΓ
  Λ := LL
  main := .split
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := lenProg
def lst (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) : ∀ k, List (LΓ k)
  | (false, false) => l
  | (false, true) => List.replicate a ()
  | (true, false) => List.replicate b ()
  | (true, true) => o
theorem lst_in (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (false, false) = l := rfl
theorem lst_a (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (false, true) = List.replicate a () := rfl
theorem lst_b (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (true, false) = List.replicate b () := rfl
theorem lst_out (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    lst l a b o (true, true) = o := rfl
theorem lst_set_in (l l' : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (false, false) l' = lst l' a b o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_a (l : List (Bool ⊕ Bool)) (a a' b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (false, true) (List.replicate a' ()) = lst l a' b o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_b (l : List (Bool ⊕ Bool)) (a b b' : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (true, false) (List.replicate b' ()) = lst l a b' o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_set_b0 (l : List (Bool ⊕ Bool)) (a b : ℕ) (o : List Bool) :
    Function.update (lst l a b o) (true, false) [] = lst l a 0 o :=
  lst_set_b l a b 0 o
theorem lst_set_out (l : List (Bool ⊕ Bool)) (a b : ℕ) (o o' : List Bool) :
    Function.update (lst l a b o) (true, true) o' = lst l a b o' := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_start (l : List (Bool ⊕ Bool)) :
    lst l 0 0 [] = Function.update (fun _ => [] : ∀ k, List (LΓ k)) (false, false) l := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
theorem lst_end (o : List Bool) :
    lst [] 0 0 o = Function.update (fun _ => [] : ∀ k, List (LΓ k)) (true, true) o := by
  funext ⟨x, y⟩
  cases x <;> cases y <;> simp [lst]
abbrev LCfg : Type := TM2.Cfg LΓ LL (Bool × Bool)
abbrev lenStep : Option LCfg → Option LCfg := flip bind (TM2.step lenProg)
theorem split_inl (s : Bool × Bool) (x : Bool) (l : List (Bool ⊕ Bool)) (a b : ℕ)
    (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst (Sum.inl x :: l) a b o⟩ : LCfg) =
      some ⟨some .split, (true, false), lst l (a + 1) b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.map_some,
    Sum.isRight_inl, Option.getD_some, Bool.cond_true, Bool.cond_false]
  rw [lst_set_in, lst_a, ← List.replicate_succ, lst_set_a]
theorem split_inr (s : Bool × Bool) (x : Bool) (l : List (Bool ⊕ Bool)) (a b : ℕ)
    (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst (Sum.inr x :: l) a b o⟩ : LCfg) =
      some ⟨some .split, (true, true), lst l a (b + 1) o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.map_some,
    Sum.isRight_inr, Option.getD_some, Bool.cond_true]
  rw [lst_set_in, lst_b, ← List.replicate_succ, lst_set_b]
theorem split_nil (s : Bool × Bool) (a b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .split, s, lst [] a b o⟩ : LCfg) =
      some ⟨some .cmp, (false, false), lst [] a b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_in]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Option.map_none,
    Option.getD_none, Bool.cond_false]
  rw [lst_set_in]
theorem cmp_ss (s : Bool × Bool) (a b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] (a + 1) (b + 1) o⟩ : LCfg) =
      some ⟨some .cmp, (true, true), lst [] a b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
  rw [lst_set_a, lst_b]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_b]
theorem cmp_b0 (s : Bool × Bool) (a : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] a 0 o⟩ : LCfg) =
      some ⟨some .eraseA, (false, false), lst [] (a - 1) 0 o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a, lst_b]
  simp only [List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false]
  rw [lst_set_b0]
theorem cmp_a0 (s : Bool × Bool) (b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .cmp, s, lst [] 0 (b + 1) o⟩ : LCfg) =
      some ⟨some .eraseB, (false, false), lst [] 0 b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a, lst_b]
  simp only [List.replicate_zero, List.replicate_succ, List.head?_nil, List.head?_cons,
    List.tail_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true]
  rw [lst_set_b]
theorem eraseA_s (s : Bool × Bool) (a : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseA, s, lst [] (a + 1) 0 o⟩ : LCfg) =
      some ⟨some .eraseA, (true, s.2), lst [] a 0 o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_a]
theorem eraseA_0 (s : Bool × Bool) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseA, s, lst [] 0 0 o⟩ : LCfg) =
      some ⟨none, (false, false), lst [] 0 0 (true :: o)⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_a, List.tail_replicate, lst_set_a]
  simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false]
  rw [lst_out, lst_set_out]
theorem eraseB_s (s : Bool × Bool) (b : ℕ) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseB, s, lst [] 0 (b + 1) o⟩ : LCfg) =
      some ⟨some .eraseB, (true, s.2), lst [] 0 b o⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_b]
  simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true]
  rw [lst_set_b]
theorem eraseB_0 (s : Bool × Bool) (o : List Bool) :
    TM2.step lenProg (⟨some .eraseB, s, lst [] 0 0 o⟩ : LCfg) =
      some ⟨none, (false, false), lst [] 0 0 (false :: o)⟩ := by
  simp only [TM2.step, lenProg, TM2.stepAux]
  rw [lst_b, List.tail_replicate, lst_set_b]
  simp only [List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false]
  rw [lst_out, lst_set_out]
theorem splitLoop :
    ∀ (l : List (Bool ⊕ Bool)) (a b : ℕ) (s : Bool × Bool),
      lenStep^[l.length + 1] (some (⟨some .split, s, lst l a b []⟩ : LCfg)) =
        some ⟨some .cmp, (false, false),
          lst [] (a + l.countP Sum.isLeft) (b + l.countP Sum.isRight) []⟩ := by
  intro l
  induction l with
  | nil => intro a b s; exact split_nil s a b []
  | cons x l ih =>
    intro a b s
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl x =>
      have e : lenStep (some (⟨some .split, s, lst (Sum.inl x :: l) a b []⟩ : LCfg)) =
          some ⟨some .split, (true, false), lst l (a + 1) b []⟩ := split_inl s x l a b []
      have h1 : a + 1 + l.countP Sum.isLeft =
          a + (Sum.inl x :: l : List (Bool ⊕ Bool)).countP Sum.isLeft := by
        rw [List.countP_cons_of_pos (by rfl)]; omega
      have h2 : l.countP Sum.isRight =
          (Sum.inl x :: l : List (Bool ⊕ Bool)).countP Sum.isRight := by
        rw [List.countP_cons_of_neg (by simp)]
      rw [e, ih, h1, h2]
    | inr x =>
      have e : lenStep (some (⟨some .split, s, lst (Sum.inr x :: l) a b []⟩ : LCfg)) =
          some ⟨some .split, (true, true), lst l a (b + 1) []⟩ := split_inr s x l a b []
      have h1 : b + 1 + l.countP Sum.isRight =
          b + (Sum.inr x :: l : List (Bool ⊕ Bool)).countP Sum.isRight := by
        rw [List.countP_cons_of_pos (by rfl)]; omega
      have h2 : l.countP Sum.isLeft =
          (Sum.inr x :: l : List (Bool ⊕ Bool)).countP Sum.isLeft := by
        rw [List.countP_cons_of_neg (by simp)]
      rw [e, ih, h1, h2]
theorem cmpLoopT :
    ∀ (b c : ℕ) (s : Bool × Bool),
      lenStep^[b + 1] (some (⟨some .cmp, s, lst [] (b + c) b []⟩ : LCfg)) =
        some ⟨some .eraseA, (false, false), lst [] (c - 1) 0 []⟩ := by
  intro b
  induction b with
  | zero =>
    intro c s
    rw [Nat.zero_add c]
    exact cmp_b0 s c []
  | succ b ih =>
    intro c s
    rw [Function.iterate_succ_apply]
    have hbc : b + 1 + c = b + c + 1 := by omega
    have e : lenStep (some (⟨some .cmp, s, lst [] (b + 1 + c) (b + 1) []⟩ : LCfg)) =
        some ⟨some .cmp, (true, true), lst [] (b + c) b []⟩ := by
      rw [hbc]; exact cmp_ss s (b + c) b []
    rw [e, ih]
theorem cmpLoopF :
    ∀ (a d : ℕ) (s : Bool × Bool),
      lenStep^[a + 1] (some (⟨some .cmp, s, lst [] a (a + 1 + d) []⟩ : LCfg)) =
        some ⟨some .eraseB, (false, false), lst [] 0 d []⟩ := by
  intro a
  induction a with
  | zero =>
    intro d s
    have h : 0 + 1 + d = d + 1 := by omega
    rw [h]
    exact cmp_a0 s d []
  | succ a ih =>
    intro d s
    rw [Function.iterate_succ_apply]
    have had : a + 1 + 1 + d = a + 1 + d + 1 := by omega
    have e : lenStep (some (⟨some .cmp, s, lst [] (a + 1) (a + 1 + 1 + d) []⟩ : LCfg)) =
        some ⟨some .cmp, (true, true), lst [] a (a + 1 + d) []⟩ := by
      rw [had]; exact cmp_ss s a (a + 1 + d) []
    rw [e, ih]
theorem eraseALoop :
    ∀ (n : ℕ) (s : Bool × Bool),
      lenStep^[n + 1] (some (⟨some .eraseA, s, lst [] n 0 []⟩ : LCfg)) =
        some ⟨none, (false, false), lst [] 0 0 [true]⟩ := by
  intro n
  induction n with
  | zero => intro s; exact eraseA_0 s []
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have e : lenStep (some (⟨some .eraseA, s, lst [] (n + 1) 0 []⟩ : LCfg)) =
        some ⟨some .eraseA, (true, s.2), lst [] n 0 []⟩ := eraseA_s s n []
    rw [e, ih]
theorem eraseBLoop :
    ∀ (n : ℕ) (s : Bool × Bool),
      lenStep^[n + 1] (some (⟨some .eraseB, s, lst [] 0 n []⟩ : LCfg)) =
        some ⟨none, (false, false), lst [] 0 0 [false]⟩ := by
  intro n
  induction n with
  | zero => intro s; exact eraseB_0 s []
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have e : lenStep (some (⟨some .eraseB, s, lst [] 0 (n + 1) []⟩ : LCfg)) =
        some ⟨some .eraseB, (true, s.2), lst [] 0 n []⟩ := eraseB_s s n []
    rw [e, ih]
theorem len_run (l : List (Bool ⊕ Bool)) (a b : ℕ) (ha : l.countP Sum.isLeft = a)
    (hb : l.countP Sum.isRight = b) (hab : a + b ≤ l.length) :
    ∃ n, n ≤ 2 * l.length + 3 ∧
      lenStep^[n] (some (initList lenM l)) = some (haltList lenM [decide (b ≤ a)]) := by
  have hs := splitLoop l 0 0 (false, false)
  rw [Nat.zero_add, Nat.zero_add, ha, hb] at hs
  have key : ∀ n : ℕ,
      lenStep^[n] (some (⟨some .split, (false, false), lst l 0 0 []⟩ : LCfg)) =
        some (⟨none, (false, false), lst [] 0 0 [decide (b ≤ a)]⟩ : LCfg) →
      lenStep^[n] (some (initList lenM l)) = some (haltList lenM [decide (b ≤ a)]) := by
    intro n h
    refine (congrArg (fun c => lenStep^[n] (some c)) (initList_eq lenM l)).trans
      (Eq.trans ?_ (congrArg some (haltList_eq lenM [decide (b ≤ a)])).symm)
    show lenStep^[n]
      (some (⟨some .split, (false, false), Function.update (fun _ => []) (false, false) l⟩ :
        LCfg)) =
      some (⟨none, (false, false),
        Function.update (fun _ => []) (true, true) [decide (b ≤ a)]⟩ : LCfg)
    rw [← lst_start, ← lst_end]
    exact h
  by_cases h : b ≤ a
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨(c - 1 + 1) + ((b + 1) + (l.length + 1)), by omega, key _ ?_⟩
    have hd : decide (b ≤ b + c) = true := by simp
    rw [Function.iterate_add_apply _ (c - 1 + 1) _, Function.iterate_add_apply _ (b + 1) _, hs,
      cmpLoopT, eraseALoop, hd]
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
    refine ⟨(d + 1) + ((a + 1) + (l.length + 1)), by omega, key _ ?_⟩
    have hd : decide (a + 1 + d ≤ a) = false := decide_eq_false h
    rw [Function.iterate_add_apply _ (d + 1) _, Function.iterate_add_apply _ (a + 1) _, hs,
      cmpLoopF, eraseBLoop, hd]
theorem countP_isLeft_encodePair (p : List Bool × List Bool) :
    (PEqualNP.Library.encodePair p).countP Sum.isLeft = p.1.length := by
  have h1 : ∀ l : List Bool, (l.map Sum.inl : List (Bool ⊕ Bool)).countP Sum.isLeft =
      l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_pos (by rfl), ih, List.length_cons]
  have h2 : ∀ l : List Bool, (l.map Sum.inr : List (Bool ⊕ Bool)).countP Sum.isLeft = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_neg (by simp), ih]
  unfold PEqualNP.Library.encodePair
  rw [List.countP_append, h1, h2, Nat.add_zero]
theorem countP_isRight_encodePair (p : List Bool × List Bool) :
    (PEqualNP.Library.encodePair p).countP Sum.isRight = p.2.length := by
  have h1 : ∀ l : List Bool, (l.map Sum.inr : List (Bool ⊕ Bool)).countP Sum.isRight =
      l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_pos (by rfl), ih, List.length_cons]
  have h2 : ∀ l : List Bool, (l.map Sum.inl : List (Bool ⊕ Bool)).countP Sum.isRight = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.countP_cons_of_neg (by simp), ih]
  unfold PEqualNP.Library.encodePair
  rw [List.countP_append, h1, h2, Nat.zero_add]
theorem lenLE_run (p : List Bool × List Bool) :
    ∃ n, n ≤ 2 * (PEqualNP.Library.encodePair p).length + 3 ∧
      lenStep^[n] (some (initList lenM (PEqualNP.Library.encodePair p))) =
        some (haltList lenM [decide (p.2.length ≤ p.1.length)]) :=
  len_run (PEqualNP.Library.encodePair p) p.1.length p.2.length
    (countP_isLeft_encodePair p) (countP_isRight_encodePair p)
    (by simp [PEqualNP.Library.encodePair])
theorem lenLE_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      Computability.encodeBool
      (fun p : List Bool × List Bool => decide (p.2.length ≤ p.1.length))) :=
  ⟨{
    tm := lenM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := Classical.choose (lenLE_run p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have hout : [decide (p.2.length ≤ p.1.length)] =
              List.map (Equiv.refl Bool).invFun
                (Computability.encodeBool (decide (p.2.length ≤ p.1.length))) := by
            rw [hm]
            rfl
          exact (congrArg (fun x => lenStep^[Classical.choose (lenLE_run p)]
            (some (initList lenM x))) (hm _ (PEqualNP.Library.encodePair p))).trans
            ((Classical.choose_spec (lenLE_run p)).2.trans
              (congrArg (fun x => some (haltList lenM x)) hout))
        steps_le_m := by
          have h := (Classical.choose_spec (lenLE_run p)).1
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          exact h } }⟩
end Pack.Library.Machines.LenCmp
end

section
namespace Pack.MetaComplexity.MachineOwn
open PEqualNP.MetaComplexity PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.Outside.L_meta_77452.Pack.Library.Universal
  PEqualNP.CircuitLowerBounds
theorem own_cptE {f f' : List Bool → List Bool} (h : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f) (e : ∀ a, f a = f' a) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) f' := by
  obtain rfl : f = f' := funext e
  exact h
theorem own_lift {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {F : List Bool → List Bool} {f : α → β} (hF : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) F) (h : ∀ a, F (ea a) = eb (f a)) :
    ComputableInPolyTime ea eb f := by
  obtain ⟨c⟩ := hF
  have h1 : ComputableInPolyTime ea (fun x : List Bool => x) (fun a => F (ea a)) :=
    ⟨⟨c.toTM2ComputableAux, c.time, fun a => c.outputsFun (ea a)⟩⟩
  have e : (fun a => F (ea a)) = (fun a => eb (f a)) := funext h
  rw [e] at h1
  obtain ⟨c1⟩ := h1
  exact ⟨⟨c1.toTM2ComputableAux, c1.time, fun a => c1.outputsFun a⟩⟩
def SP {α : Type} (D : α → Prop) (ea : α → List Bool) (F : α → List Bool) : Prop :=
  ∃ G : List Bool → List Bool, (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) G ∧ ∀ a, D a → G (ea a) = F a
def ext {α : Type} (ea : α → List Bool) : α × ℕ → List Bool := fun q => pairB (un q.2) (ea q.1)
def flatS (S : List (List ℕ)) : List Bool := S.flatMap (fun t => true :: encL t)
@[simp] theorem flatS_nil : flatS [] = [] := rfl
theorem flatS_append (S T : List (List ℕ)) : flatS (S ++ T) = flatS S ++ flatS T := by
  simp [flatS]
theorem flatS_flatMap {β : Type} (L : List β) (B : β → List (List ℕ)) :
    flatS (L.flatMap B) = L.flatMap (fun b => flatS (B b)) := by
  simp [flatS, List.flatMap_assoc]
theorem flatS_single (t : List ℕ) : flatS [t] = true :: (encNs t ++ [false]) := by
  simp [flatS, encL]
theorem flatS_map {β : Type} (L : List β) (g : β → List ℕ) :
    flatS (L.map g) = L.flatMap (fun b => flatS [g b]) := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.map_cons, List.flatMap_cons, flatS] at ih ⊢; rw [ih]; simp
theorem encNs_flatMap {β : Type} (L : List β) (B : β → List ℕ) :
    encNs (L.flatMap B) = L.flatMap (fun b => encNs (B b)) := by
  simp [encNs, List.flatMap_assoc]
theorem encNs_map {β : Type} (L : List β) (g : β → ℕ) :
    encNs (L.map g) = L.flatMap (fun b => encN (g b)) := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.map_cons, List.flatMap_cons, encNs] at ih ⊢; rw [ih]
theorem encodeList_unary (t : List ℕ) :
    encodeList (fun a : ℕ => List.replicate a true ++ [false]) t = encL t := by
  induction t with
  | nil => rfl
  | cons a l ih =>
    simp only [encodeList, List.flatMap_cons, List.cons_append] at ih ⊢
    simp only [encL, encNs, List.flatMap_cons, encN, un, List.replicate_succ, List.cons_append,
      List.append_assoc] at ih ⊢
    rw [← ih]
theorem encodeList_LL (S : List (List ℕ)) :
    encodeList (encodeList (fun a : ℕ => List.replicate a true ++ [false])) S = flatS S ++ [false] := by
  rw [encodeList]
  simp only [encodeList_unary]
  rfl
section
variable {α : Type} {D : α → Prop} {ea : α → List Bool}
theorem SP.congr {F F' : α → List Bool} (h : SP D ea F) (e : ∀ a, D a → F a = F' a) :
    SP D ea F' := by
  obtain ⟨G, hG, eG⟩ := h
  exact ⟨G, hG, fun a ha => (eG a ha).trans (e a ha)⟩
theorem SP.mono {F : α → List Bool} {D' : α → Prop} (h : SP D ea F) (e : ∀ a, D' a → D a) :
    SP D' ea F := by
  obtain ⟨G, hG, eG⟩ := h
  exact ⟨G, hG, fun a ha => eG a (e a ha)⟩
theorem sp_const (l : List Bool) : SP D ea (fun _ => l) := ⟨fun _ => l, cpt_const l, fun _ _ => rfl⟩
theorem sp_id : SP D ea ea := ⟨fun x => x, cpt_id, fun _ _ => rfl⟩
theorem SP.app {F₁ F₂ : α → List Bool} (h₁ : SP D ea F₁) (h₂ : SP D ea F₂) :
    SP D ea (fun a => F₁ a ++ F₂ a) := by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁
  obtain ⟨G₂, hG₂, e₂⟩ := h₂
  exact ⟨fun s => G₁ s ++ G₂ s, cpt_app2 hG₁ hG₂, fun a ha => by simp only [e₁ a ha, e₂ a ha]⟩
theorem SP.post {F : α → List Bool} {H : List Bool → List Bool} (hH : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) H) (h : SP D ea F) :
    SP D ea (fun a => H (F a)) := by
  obtain ⟨G, hG, e⟩ := h
  exact ⟨fun s => H (G s), cpt_comp hG hH, fun a ha => by simp only [e a ha]⟩
theorem SP.mulU {F₁ F₂ : α → List Bool} (h₁ : SP D ea F₁) (h₂ : SP D ea F₂) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.mulU (F₁ a) (F₂ a)) := by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁
  obtain ⟨G₂, hG₂, e₂⟩ := h₂
  exact ⟨fun s => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.mulU (G₁ s) (G₂ s), cpt_mulU2 hG₁ hG₂, fun a ha => by simp only [e₁ a ha, e₂ a ha]⟩
theorem SP.sel {F T E : α → List Bool} (hF : SP D ea F) (hT : SP D ea T) (hE : SP D ea E) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel (F a) (T a) (E a)) := by
  obtain ⟨G₁, hG₁, e₁⟩ := hF
  obtain ⟨G₂, hG₂, e₂⟩ := hT
  obtain ⟨G₃, hG₃, e₃⟩ := hE
  exact ⟨fun s => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel (G₁ s) (G₂ s) (G₃ s), cpt_sel hG₁ hG₂ hG₃,
    fun a ha => by simp only [e₁ a ha, e₂ a ha, e₃ a ha]⟩
theorem SP.eqF {F₁ F₂ : α → List Bool} (h₁ : SP D ea F₁) (h₂ : SP D ea F₂) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (F₁ a = F₂ a))) := by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁
  obtain ⟨G₂, hG₂, e₂⟩ := h₂
  exact ⟨fun s => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (G₁ s = G₂ s)),
    PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.TwoSat.cpt_eqF hG₁ hG₂, fun a ha => by simp only [e₁ a ha, e₂ a ha]⟩
theorem cpt_leS {a b : List Bool → List Bool} (ha : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) a) (hb : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) b) :
    (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) (fun s => if decide ((a s).length ≤ (b s).length) then [true] else []) :=
  cpt_bitFlag (cpt_comp (cpt_pair hb ha) LenCmp.lenLE_polyTime)
theorem SP.leF {F₁ F₂ : α → List Bool} (h₁ : SP D ea F₁) (h₂ : SP D ea F₂) :
    SP D ea (fun a => if decide ((F₁ a).length ≤ (F₂ a).length) then [true] else []) := by
  obtain ⟨G₁, hG₁, e₁⟩ := h₁
  obtain ⟨G₂, hG₂, e₂⟩ := h₂
  exact ⟨fun s => if decide ((G₁ s).length ≤ (G₂ s).length) then [true] else [],
    cpt_leS hG₁ hG₂, fun a ha => by simp only [e₁ a ha, e₂ a ha]⟩
theorem SP.up {F : α → List Bool} (h : SP D ea F) {D' : α × ℕ → Prop}
    (hD : ∀ q, D' q → D q.1) : SP D' (ext ea) (fun q => F q.1) := by
  obtain ⟨G, hG, e⟩ := h
  exact ⟨fun s => G (unpairB s).2, cpt_comp cpt_unpairB2 hG,
    fun q hq => by simp only [ext, unpairB_pairB]; exact e q.1 (hD q hq)⟩
theorem sp_idx {D' : α × ℕ → Prop} : SP D' (ext ea) (fun q => un q.2) :=
  ⟨fun s => (unpairB s).1, cpt_unpairB1, fun q _ => by simp only [ext, unpairB_pairB]⟩
theorem SP.loop {N : α → ℕ} {B : α → ℕ → List Bool} (hN : SP D ea (fun a => un (N a)))
    (hB : SP (fun q => D q.1 ∧ q.2 < N q.1) (ext ea) (fun q => B q.1 q.2)) :
    SP D ea (fun a => (List.range (N a)).flatMap (B a)) := by
  obtain ⟨GN, hGN, eN⟩ := hN
  obtain ⟨GB, hGB, eB⟩ := hB
  refine ⟨fun s => (List.range (GN s).length).flatMap fun i => GB (pairB (un i) s),
    PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.Tab.StepW.cpt_flatMapRange (arg := fun x => x) hGB hGN cpt_id,
    fun a ha => ?_⟩
  simp only [eN a ha, un_length]
  apply List.flatMap_congr
  intro i hi
  exact eB (a, i) ⟨ha, List.mem_range.mp hi⟩
theorem sp_num (c : ℕ) : SP D ea (fun _ => un c) := sp_const _
theorem SP.add {A B : α → ℕ} (h₁ : SP D ea (fun a => un (A a))) (h₂ : SP D ea (fun a => un (B a))) :
    SP D ea (fun a => un (A a + B a)) :=
  (h₁.app h₂).congr (fun a _ => by simp only [un, List.replicate_add])
theorem SP.mul {A B : α → ℕ} (h₁ : SP D ea (fun a => un (A a))) (h₂ : SP D ea (fun a => un (B a))) :
    SP D ea (fun a => un (A a * B a)) :=
  (h₁.mulU h₂).congr (fun a _ => by simp [PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.mulU])
theorem SP.encN {A : α → ℕ} (h : SP D ea (fun a => un (A a))) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.encN (A a)) :=
  ((sp_const [true]).app (h.app (sp_const [false]))).congr (fun a _ => by
    simp [PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.encN, un_succ])
theorem SP.ite {P : α → Prop} [DecidablePred P] {T E : α → List Bool}
    (hP : SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (P a))))
    (hT : SP D ea T) (hE : SP D ea E) : SP D ea (fun a => if P a then T a else E a) :=
  (hP.sel hE hT).congr (fun a _ => by
    by_cases h : P a <;> simp [h, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel])
theorem SP.eqN {A B : α → ℕ} (h₁ : SP D ea (fun a => un (A a))) (h₂ : SP D ea (fun a => un (B a))) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (A a = B a))) :=
  (h₁.eqF h₂).congr (fun a _ => by
    have : (un (A a) = un (B a)) ↔ A a = B a := ⟨un_inj, fun h => by rw [h]⟩
    simp only [this])
theorem SP.ltN {A B : α → ℕ} (h₁ : SP D ea (fun a => un (A a))) (h₂ : SP D ea (fun a => un (B a))) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (A a < B a))) :=
  ((h₁.add (sp_num 1)).leF h₂).congr (fun a _ => by
    simp only [un_length, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag]
    by_cases h : A a < B a
    · simp [h, Nat.succ_le_of_lt h]
    · simp [h])
theorem SP.andF {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h₁ : SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (P a))))
    (h₂ : SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (Q a)))) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (P a ∧ Q a))) :=
  (h₁.sel (sp_const []) h₂).congr (fun a _ => by
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp [hp, hq, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel])
theorem SP.notF {P : α → Prop} [DecidablePred P]
    (h₁ : SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (P a)))) :
    SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (¬ P a))) :=
  (h₁.sel (sp_const [true]) (sp_const [])).congr (fun a _ => by
    by_cases hp : P a <;> simp [hp, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel])
theorem SP.iter {g : List Bool → List Bool} (hg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) g) (hgl : ∀ s, (g s).length ≤ s.length)
    {Q : α → ℕ} {X : α → List Bool} (hQ : SP D ea (fun a => un (Q a))) (hX : SP D ea X) :
    SP D ea (fun a => g^[Q a] (X a)) := by
  obtain ⟨GQ, hGQ, eQ⟩ := hQ
  obtain ⟨GX, hGX, eX⟩ := hX
  exact ⟨fun s => g^[(GQ s).length] (GX s), cpt_iterLen hg hgl hGQ hGX,
    fun a ha => by simp only [eQ a ha, eX a ha, un_length]⟩
theorem SP.iterGrow {g : List Bool → List Bool} (hg : (ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)) g) (k : ℕ)
    (hgl : ∀ s, (g s).length ≤ s.length + k)
    {Q : α → ℕ} {X : α → List Bool} (hQ : SP D ea (fun a => un (Q a))) (hX : SP D ea X) :
    SP D ea (fun a => g^[Q a] (X a)) := by
  obtain ⟨GQ, hGQ, eQ⟩ := hQ
  obtain ⟨GX, hGX, eX⟩ := hX
  exact ⟨fun s => g^[(GQ s).length] (GX s), PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.cpt_iterGrow hg k hgl hGQ hGX,
    fun a ha => by simp only [eQ a ha, eX a ha, un_length]⟩
theorem SP.iteD {P : α → Prop} [DecidablePred P] {T E : α → List Bool}
    (hP : SP D ea (fun a => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag (decide (P a))))
    (hT : SP (fun a => D a ∧ P a) ea T) (hE : SP (fun a => D a ∧ ¬ P a) ea E) :
    SP D ea (fun a => if P a then T a else E a) := by
  obtain ⟨G₁, hG₁, e₁⟩ := hP
  obtain ⟨G₂, hG₂, e₂⟩ := hT
  obtain ⟨G₃, hG₃, e₃⟩ := hE
  refine ⟨fun s => PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel (G₁ s) (G₃ s) (G₂ s), cpt_sel hG₁ hG₃ hG₂,
    fun a ha => ?_⟩
  simp only [e₁ a ha]
  by_cases h : P a
  · simp [h, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel, e₂ a ⟨ha, h⟩]
  · simp [h, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.bflag, PEqualNP.Outside.L_meta_77452.Pack.Library.Universal.sel, e₃ a ⟨ha, h⟩]
theorem cpt_of_SP {β : Type} {e : β → List Bool} {f : α → β}
    (h : SP (fun _ => True) ea (fun a => e (f a))) : ComputableInPolyTime ea e f := by
  obtain ⟨G, hG, eG⟩ := h
  exact own_lift hG (fun a => eG a trivial)
end
end Pack.MetaComplexity.MachineOwn
end

section
namespace Pack.MetaComplexity.Helpers.MachinePrint
open PEqualNP.MetaComplexity PEqualNP
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.CircuitLowerBounds
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: incBits l
theorem bits_succ (m : ℕ) : Nat.bits (m + 1) = incBits (Nat.bits m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [incBits]
      · have h1 : 2 * k = Nat.bit false k := by simp [Nat.bit]
        have h2 : 2 * k + 1 = Nat.bit true k := by simp [Nat.bit]
        rw [h2, h1, Nat.bits_append_bit _ _ (by intro h; first | rfl | omega),
          Nat.bits_append_bit _ _ (by intro h; first | rfl | omega)]
        rfl
    · have h1 : 2 * k + 1 = Nat.bit true k := by simp [Nat.bit]
      have h2 : 2 * k + 1 + 1 = Nat.bit false (k + 1) := by simp [Nat.bit]; ring
      rw [h2, h1, Nat.bits_append_bit _ _ (by intro h; first | rfl | omega),
        Nat.bits_append_bit _ _ (by intro h; first | rfl | omega), ih (k) (by omega)]
      rfl
inductive IncQ : Type
  | carry | carryBit | copy | done
  deriving DecidableEq
instance : Fintype IncQ :=
  Fintype.ofList [.carry, .carryBit, .copy, .done] (fun x => by cases x <;> simp)
def δinc : IncQ → Bool → IncQ × Option Bool × Option Bool
  | .carry, true => (.carryBit, some true, none)
  | .carry, false => (.done, some true, some true)
  | .carryBit, true => (.carry, some false, none)
  | .carryBit, false => (.copy, some true, none)
  | .copy, b => (.copy, some b, none)
  | .done, b => (.done, some b, none)
def finInc : IncQ → Option Bool
  | .done => some false
  | _ => none
def incT (w : List Bool) : List Bool := fstRun2 δinc finInc .carry w
theorem copy_run (l : List Bool) : fstRun2 δinc finInc .copy l = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun2, δinc, ih]
theorem inc_run (l : List Bool) :
    fstRun2 δinc finInc .carry (l.flatMap (fun b => [true, b]) ++ [false]) =
      (incBits l).flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    · simp [fstRun2, δinc, incBits, copy_run]
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      simp only [fstRun2, δinc, incBits, List.flatMap_cons, Option.toList_some,
        Option.toList_none, List.append_nil, List.cons_append, List.nil_append]
      rw [ih]
theorem incT_encodeNat (m : ℕ) : incT (encodeNat m) = encodeNat (m + 1) := by
  unfold incT encodeNat
  rw [inc_run, bits_succ]
theorem incT_iter (m : ℕ) : incT^[m] [false] = encodeNat m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, incT_encodeNat]
theorem incRun_length : ∀ (q : IncQ) (l : List Bool),
    (fstRun2 δinc finInc q l).length ≤ l.length + 2
  | .copy, l => by rw [copy_run]; omega
  | .done, [] => by simp [fstRun2, finInc]
  | .done, a :: l => by
    have := incRun_length .done l
    have e : fstRun2 δinc finInc .done (a :: l) = a :: fstRun2 δinc finInc .done l := by
      simp [fstRun2, δinc]
    rw [e]; simp only [List.length_cons]
    have h2 : ∀ l : List Bool, (fstRun2 δinc finInc .done l).length = l.length + 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun2, δinc, ih]
    rw [h2]; omega
  | .carry, [] => by simp [fstRun2, finInc]
  | .carryBit, [] => by simp [fstRun2, finInc]
  | .carry, true :: l => by
    have := incRun_length .carryBit l
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons]
    omega
  | .carry, false :: l => by
    have h2 : ∀ l : List Bool, (fstRun2 δinc finInc .done l).length = l.length + 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [fstRun2, δinc, ih]
    simp only [fstRun2, δinc, Option.toList_some, List.cons_append, List.nil_append,
      List.length_cons, h2]
    omega
  | .carryBit, true :: l => by
    have := incRun_length .carry l
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons]
    omega
  | .carryBit, false :: l => by
    simp only [fstRun2, δinc, Option.toList_some, Option.toList_none, List.append_nil,
      List.cons_append, List.nil_append, List.length_cons, copy_run]
    omega
def δstart : Bool → Bool → Bool × Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)
  | false, b => (true, some (Sum.inl false), some (Sum.inr b))
  | true, b => (true, some (Sum.inr b), none)
def finStart : Bool → Option (Bool ⊕ Bool)
  | false => some (Sum.inl false)
  | true => none
theorem start_run_true (l : List Bool) : fstRun2 δstart finStart true l = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fstRun2, δstart, ih]
theorem cpt_start : ComputableInPolyTime (fun x : List Bool => x) encodePair
    (fun x : List Bool => ([false], x)) := by
  refine fst2_polyTime _ _ _ δstart finStart false ?_
  intro x
  cases x with
  | nil => rfl
  | cons a l => simp [fstRun2, δstart, start_run_true, encodePair]
theorem cpt_encodeNat_length : ComputableInPolyTime (fun x : List Bool => x)
    (fun x : List Bool => x) (fun x : List Bool => encodeNat x.length) := by
  obtain ⟨c⟩ := fst2_polyTime (fun l : List Bool => l) (fun l : List Bool => l) incT δinc finInc
    .carry (fun _ => rfl)
  have hit := Iter.iter_polyTime incT c 2 (fun y => incRun_length .carry y)
  have h := cpt_comp cpt_start hit
  have e : (fun x : List Bool => incT^[([false], x).2.length] ([false], x).1) =
      (fun x : List Bool => encodeNat x.length) := by
    funext x; exact incT_iter x.length
  rw [e] at h
  exact h
theorem cpt_encodeNat_length_comp (f : List Bool → List Bool)
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => encodeNat (f s).length) :=
  cpt_comp (g := fun x : List Bool => encodeNat x.length) hf cpt_encodeNat_length
end Pack.MetaComplexity.Helpers.MachinePrint
end

section
namespace Pack.Pnp77452.EncodingLoops
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.Outside.L_meta_77452.Pack.Library.Universal
open PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.MachineOwn PEqualNP.CircuitLowerBounds
abbrev Bits := List Bool
abbrev Input := Nat × Bits
abbrev Output := Nat × Bits × List Nat
abbrev CPT (f : Bits → Bits) :=
  ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) f
def binaryInput (p : Input) : Bits := encodeNat p.1 ++ p.2
def unaryInput (p : Input) : Bits := pairB (un p.1) p.2
def output (p : Output) : Bits := encodeNat p.1 ++ p.2.1 ++ p.2.2.flatMap encodeNat
def bounded (f : Input → Output) (p : Input) : Output :=
  if p.1 ≤ (binaryInput p).length then f p else (0, [], [])
section Generic
variable {α β : Type} {D : α → Prop} {E : β → Prop} {ea : α → Bits}
theorem sp_recode {G : α → β} {eb : β → Bits} {F : β → Bits}
    (hG : SP D ea (fun a => eb (G a))) (hF : SP E eb F)
    (he : ∀ a, D a → E (G a)) : SP D ea (fun a => F (G a)) := by
  obtain ⟨g, hg, eg⟩ := hG
  obtain ⟨f, hf, ef⟩ := hF
  exact ⟨fun s => f (g s), cpt_comp hg hf, fun a ha => by
    dsimp only
    rw [eg a ha, ef _ (he a ha)]⟩
theorem sp_pair {F G : α → Bits} (hF : SP D ea F) (hG : SP D ea G) :
    SP D ea (fun a => pairB (F a) (G a)) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨g, hg, eg⟩ := hG
  exact ⟨fun s => pairB (f s) (g s), cpt_pairB2 hf hg,
    fun a ha => by dsimp only; rw [ef a ha, eg a ha]⟩
theorem sp_len {F : α → Bits} (hF : SP D ea F) : SP D ea (fun a => un (F a).length) :=
  (hF.mulU (sp_const [true])).congr (fun a _ => by simp [mulU])
theorem sp_binary {N : α → Nat} (hN : SP D ea (fun a => un (N a))) :
    SP D ea (fun a => encodeNat (N a)) :=
  (hN.post PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.Helpers.MachinePrint.cpt_encodeNat_length).congr
    (fun a _ => by simp only [un_length])
theorem sp_take {N : α → Nat} {F : α → Bits}
    (hN : SP D ea (fun a => un (N a))) (hF : SP D ea F) :
    SP D ea (fun a => (F a).take (N a)) := by
  obtain ⟨n, hn, en⟩ := hN
  obtain ⟨f, hf, ef⟩ := hF
  apply SP.congr (show SP D ea (fun a =>
      PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.Tab.StepW.tk (un (N a)) (F a)) from ?_) ?_
  · exact ⟨fun s => PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.Tab.StepW.tk (n s) (f s),
      PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.Tab.StepW.cpt_tk hn hf,
      fun a ha => by dsimp only; rw [en a ha, ef a ha]⟩
  · intro a _
    rw [PEqualNP.Outside.L_meta_77452.Pack.Library.SearchHelpers.Tab.StepW.tk_eq, un_length]
theorem tail_iter_eq (k : Nat) (xs : Bits) :
    (fun x : Bits => x.tail)^[k] xs = xs.drop k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, List.drop_tail]
theorem sp_drop {N : α → Nat} {F : α → Bits}
    (hN : SP D ea (fun a => un (N a))) (hF : SP D ea F) :
    SP D ea (fun a => (F a).drop (N a)) :=
  (SP.iter cpt_tail (fun x => by cases x <;> simp) hN hF).congr
    (fun a _ => tail_iter_eq (N a) (F a))
def firstStep : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (some b, none)
  | some c, _ => (some c, none)
def firstEnd (s : Option Bool) : Option Bool := some (s.getD false)
theorem firstRun_some (b : Bool) (xs : Bits) :
    fstRun firstStep firstEnd (some b) xs = [b] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [fstRun, firstStep] using ih
theorem cpt_first : CPT (fun xs : Bits => [xs.headD false]) := by
  refine fst_polyTime _ _ _ firstStep firstEnd none ?_
  intro xs
  cases xs with
  | nil => rfl
  | cons b xs => simpa [fstRun, firstStep] using (firstRun_some b xs).symm
theorem headD_drop_eq (xs : Bits) (i : Nat) :
    (xs.drop i).headD false = xs.getD i false := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih xs
theorem sp_at {N : α → Nat} {F : α → Bits}
    (hN : SP D ea (fun a => un (N a))) (hF : SP D ea F) :
    SP D ea (fun a => [(F a).getD (N a) false]) :=
  ((sp_drop hN hF).post cpt_first).congr
    (fun a _ => congrArg (fun b => [b]) (headD_drop_eq (F a) (N a)))
theorem sp_flag_bit {F : α → Bool} (h : SP D ea (fun a => [F a])) :
    SP D ea (fun a => bflag (F a)) := by
  have hC : CPT (fun s => bflag (s.headD false)) := by
    have hB : ComputableInPolyTime (fun x : Bits => x) Computability.encodeBool
        (fun s => s.headD false) := own_lift cpt_first (fun _ => rfl)
    exact cpt_bitFlag hB
  exact (h.post hC).congr (fun a _ => rfl)
theorem sp_flag_true {F : α → Bool} (h : SP D ea (fun a => [F a])) :
    SP D ea (fun a => bflag (decide (F a = true))) :=
  (sp_flag_bit h).congr (fun a _ => by cases F a <;> rfl)
theorem sp_bit_flag {F : α → Prop} [DecidablePred F]
    (h : SP D ea (fun a => bflag (decide (F a)))) :
    SP D ea (fun a => [decide (F a)]) :=
  (h.ite (sp_const [true]) (sp_const [false])).congr
    (fun a _ => by by_cases hf : F a <;> simp [hf])
open Classical in
theorem sp_exists_lt {N : α → Nat} {P : α → Nat → Prop}
    (hN : SP D ea (fun a => un (N a)))
    (hP : SP (fun t : α × Nat => D t.1 ∧ t.2 < N t.1) (ext ea)
      (fun t => bflag (decide (P t.1 t.2)))) :
    SP D ea (fun a => bflag (decide (∃ i < N a, P a i))) := by
  classical
  have h := SP.loop (B := fun a i => bflag (decide (P a i))) hN hP
  have g := h.sel (sp_const []) (sp_const [true])
  apply g.congr
  intro a _
  by_cases hE : ∃ i < N a, P a i
  · obtain ⟨i, hi, hp⟩ := hE
    have hn : (List.range (N a)).flatMap (fun j => bflag (decide (P a j))) ≠ [] := by
      intro hh
      have hz := (List.flatMap_eq_nil_iff.mp hh) i (List.mem_range.mpr hi)
      simp [bflag, hp] at hz
    simp [sel, hn, bflag, show ∃ i < N a, P a i from ⟨i, hi, hp⟩]
  · have hn : (List.range (N a)).flatMap (fun j => bflag (decide (P a j))) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      have hp : ¬ P a i := fun hp => hE ⟨i, List.mem_range.mp hi, hp⟩
      simp [bflag, hp]
    simp [sel, hn, bflag, hE]
end Generic
theorem flatMap_single {α β : Type} {xs : List α} {k : α} {F : α → List β}
    (nd : xs.Nodup) (hk : k ∈ xs) (hz : ∀ i ∈ xs, i ≠ k → F i = []) :
    xs.flatMap F = F k := by
  induction xs with
  | nil => simp at hk
  | cons a xs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hk with h | h
    · subst a
      have hx : xs.flatMap F = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro i hi
        apply hz i (List.mem_cons_of_mem _ hi)
        intro eq
        exact (List.nodup_cons.mp nd).1 (eq ▸ hi)
      simp [hx]
    · have hne : a ≠ k := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ h)
      rw [hz a (by simp) hne, List.nil_append]
      exact ih (List.nodup_cons.mp nd).2 h
        (fun i hi hp => hz i (List.mem_cons_of_mem _ hi) hp)
abbrev headerMatches (s : Bits) (i : Nat) : Prop :=
  s.take (encodeNat i).length = encodeNat i
private abbrev HeaderCtx := Bits × Nat
private abbrev headerDomain (t : HeaderCtx) := True ∧ t.2 < t.1.length + 1
private abbrev headerInput : HeaderCtx → Bits := ext (fun s : Bits => s)
private def headerCode (t : HeaderCtx) : Bits := encodeNat t.2
private def headerSize (t : HeaderCtx) : ℕ := (headerCode t).length
private def headerDecoded (t : HeaderCtx) : Input := (t.2, t.1.drop (headerSize t))
def tryHeader (f : Input → Output) (s : Bits) (i : Nat) : Bits :=
  if headerMatches s i then output (f (i, s.drop (encodeNat i).length)) else []
theorem match_binary_input (p : Input) (i : Nat) :
    headerMatches (binaryInput p) i ↔ i = p.1 := by
  constructor
  · intro h
    have e : encodeNat i ++ (binaryInput p).drop (encodeNat i).length =
        encodeNat p.1 ++ p.2 := by
      calc
        _ = (binaryInput p).take (encodeNat i).length ++
            (binaryInput p).drop (encodeNat i).length :=
          congrArg (fun l => l ++ (binaryInput p).drop (encodeNat i).length) h.symm
        _ = binaryInput p := List.take_append_drop _ _
    exact (PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.LgpEncode.encodeNat_pf _ _ _ _ e).1
  · intro h
    subst i
    simp [headerMatches, binaryInput]
theorem try_header_binary (f : Input → Output) (p : Input) (i : Nat) :
    tryHeader f (binaryInput p) i = if i = p.1 then output (f p) else [] := by
  by_cases h : i = p.1
  · rcases p with ⟨n,x⟩
    subst i
    simp [tryHeader, binaryInput]
  · simp [tryHeader, match_binary_input, h]
private theorem header_index_machine : SP headerDomain headerInput (fun t => un t.2) := sp_idx
private theorem header_source_machine : SP headerDomain headerInput Prod.fst := by
  exact (sp_id (D := fun _ : Bits => True) (ea := fun s : Bits => s)).up
    (fun _ _ => trivial)
private theorem header_code_machine : SP headerDomain headerInput headerCode :=
  sp_binary (N := Prod.snd) header_index_machine
private theorem header_size_machine : SP headerDomain headerInput (fun t => un (headerSize t)) :=
  sp_len header_code_machine
private theorem header_flag_machine :
    SP headerDomain headerInput (fun t => bflag (decide (headerMatches t.1 t.2))) := by
  exact (sp_take (N := headerSize) (F := Prod.fst) header_size_machine header_source_machine).eqF
    header_code_machine
private theorem header_decoded_machine :
    SP headerDomain headerInput (fun t => unaryInput (headerDecoded t)) := by
  exact sp_pair header_index_machine
    (sp_drop (N := headerSize) (F := Prod.fst) header_size_machine header_source_machine)
theorem sp_tryHeader {f : Input → Output}
    (hf : SP (fun _ => True) unaryInput (fun p => output (f p))) :
    SP headerDomain headerInput (fun t => tryHeader f t.1 t.2) := by
  have hout : SP headerDomain headerInput (fun t => output (f (headerDecoded t))) :=
    @sp_recode HeaderCtx Input headerDomain (fun _ => True) headerInput headerDecoded
      unaryInput (fun p => output (f p)) header_decoded_machine hf (fun _ _ => trivial)
  refine (header_flag_machine.sel (sp_const []) hout).congr ?_
  intro t _
  by_cases h : headerMatches t.1 t.2 <;>
    simp [sel, bflag, h, tryHeader, headerDecoded, headerSize, headerCode]
theorem cpt_bounded {f : Input → Output}
    (hf : SP (fun _ => True) unaryInput (fun p => output (f p))) :
    ComputableInPolyTime binaryInput output (bounded f) := by
  have hN : SP (fun _ : Bits => True) (fun s => s) (fun s => un (s.length + 1)) :=
    (sp_len sp_id).add (sp_num 1)
  have hbody := SP.loop hN (sp_tryHeader hf)
  obtain ⟨reader, hr, er⟩ := hbody
  refine own_lift (cpt_sel hr (cpt_const [false]) hr) (fun p => ?_)
  rw [er _ trivial]
  dsimp only
  by_cases hg : p.1 ≤ (binaryInput p).length
  · have hw : p.1 ∈ List.range ((binaryInput p).length + 1) := List.mem_range.mpr (by omega)
    have h : (List.range ((binaryInput p).length + 1)).flatMap
        (tryHeader f (binaryInput p)) = output (f p) := by
      rw [flatMap_single List.nodup_range hw]
      · simp [try_header_binary]
      · intro i _ hi
        simp [try_header_binary, hi]
    rw [h]
    have ne : output (f p) ≠ [] := by simp [output, encodeNat]
    simp [sel, ne, bounded, hg]
  · have h : (List.range ((binaryInput p).length + 1)).flatMap
        (tryHeader f (binaryInput p)) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      have hn : i ≠ p.1 := by
        intro e
        exact hg (by simpa [e, Nat.lt_succ_iff] using List.mem_range.mp hi)
      simp [try_header_binary, hn]
    simp [h, sel, bounded, hg, output, encodeNat]
theorem valid_header_bound (p : Input) (h : p.2.length = Nat.choose p.1 2) :
    p.1 ≤ (binaryInput p).length := by
  have header_nonempty : 1 ≤ (encodeNat p.1).length := by simp [encodeNat]
  have hn : p.1 ≤ p.2.length + 1 := by
    rcases p with ⟨n,x⟩
    change x.length = n.choose 2 at h
    change n ≤ x.length + 1
    rw [h]
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.choose_two_right]
        change n + 2 ≤ (n + 2) * (n + 1) / 2 + 1
        have hmul : 2 * (n + 1) ≤ (n + 2) * (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
  simp only [binaryInput, List.length_append]
  omega
end Pack.Pnp77452.EncodingLoops
end

section
namespace Pack.Pnp77452.MatrixLoops
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Machines PEqualNP.Outside.L_meta_77452.Pack.Library.Universal
open PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.MachineOwn
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EncodingLoops
abbrev Total {α : Type} (ea : α → Bits) (f : α → Bits) :=
  SP (fun _ => True) ea f
section Generic
variable {α : Type} {ea : α → Bits}
theorem liftIndex {F : α → Bits} (h : Total ea F) :
    Total (ext ea) (fun a => F a.1) :=
  h.up (fun _ _ => trivial)
theorem sp_for {N : α → Nat} {F : α → Nat → Bits}
    (hN : Total ea (fun a => un (N a)))
    (hF : Total (ext ea) (fun t => F t.1 t.2)) :
    Total ea (fun a => (List.range (N a)).flatMap (F a)) :=
  SP.loop hN (hF.mono (fun _ _ => trivial))
theorem sp_classical_flag {P : α → Prop} {inst : DecidablePred P}
    (h : Total ea (fun a => bflag (@decide (P a) (inst a)))) :
    Total ea (fun a => bflag (@decide (P a) (Classical.propDecidable (P a)))) :=
  h.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
open Classical in
theorem existsIndex {N : α → Nat} {P : α → Nat → Prop}
    (hN : Total ea (fun a => un (N a)))
    (hP : Total (ext ea) (fun t => bflag (decide (P t.1 t.2)))) :
    Total ea (fun a => bflag (decide (∃ i < N a, P a i))) :=
  sp_exists_lt hN (hP.mono (fun _ _ => trivial))
open Classical in
theorem sp_or {P Q : α → Prop}
    (hP : Total ea (fun a => bflag (decide (P a))))
    (hQ : Total ea (fun a => bflag (decide (Q a)))) :
    Total ea (fun a => bflag (decide (P a ∨ Q a))) :=
  (hP.notF.andF hQ.notF).notF.congr (fun a _ => by
    by_cases p : P a <;> by_cases q : Q a <;> simp [p, q, bflag])
theorem sp_sub {A B : α → Nat} (hA : Total ea (fun a => un (A a)))
    (hB : Total ea (fun a => un (B a))) :
    Total ea (fun a => un (A a - B a)) :=
  (sp_drop hB hA).congr (fun a _ => by simp [un])
def halfStep (q : Bool) (_ : Bool) : Bool × Option Bool :=
  (!q, if q then some true else none)
def halfUnary (l : Bits) : Bits := fstRun halfStep (fun _ => none) false l
theorem halfStep_spec (q : Bool) (l : Bits) :
    fstRun halfStep (fun _ => none) q l = un ((l.length + (if q then 1 else 0)) / 2) := by
  induction l generalizing q with
  | nil => cases q <;> rfl
  | cons b l ih =>
    cases q
    · simp [fstRun, halfStep, ih]
    · have divEq : (l.length + 1 + 1) / 2 = l.length / 2 + 1 := by omega
      simp [fstRun, halfStep, ih, divEq, un_succ]
theorem cpt_halfUnary : CPT halfUnary :=
  fst_polyTime _ _ _ halfStep (fun _ => none) false (fun _ => rfl)
theorem sp_half {A : α → Nat} (hA : Total ea (fun a => un (A a))) :
    Total ea (fun a => un (A a / 2)) :=
  (hA.post cpt_halfUnary).congr (fun a _ => by simp [halfUnary, halfStep_spec, un_length])
end Generic
def matrix (n : Nat) (F : Nat → Nat → Bool) : Bits :=
  (List.range n).flatMap (fun i => (List.range n).flatMap (fun j => [F i j]))
theorem list_flatMap_one {α β : Type} (l : List α) (F : α → β) :
    l.flatMap (fun x => [F x]) = l.map F := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem matrix_length (n : Nat) (F : Nat → Nat → Bool) : (matrix n F).length = n * n := by
  unfold matrix
  have rowsLen (l : List Nat) :
      (l.flatMap (fun i => (List.range n).flatMap (fun j => [F i j]))).length =
      l.length * n := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp [List.flatMap_cons, list_flatMap_one, Nat.succ_mul, Nat.add_comm]
  simp only [rowsLen, List.length_range]
def read (n : Nat) (R : Bits) (i j : Nat) : Bool := R.getD (i * n + j) false
theorem read_matrix {n i j : Nat} (F : Nat → Nat → Bool) (hi : i < n) (hj : j < n) :
    read n (matrix n F) i j = F i j := by
  let row := fun k => (List.range n).map (F k)
  have len (k : Nat) : (row k).length = n := by simp [row]
  have get (l : List Nat) (k : Nat) (hk : k < l.length) :
      (l.flatMap row).getD (k * n + j) false = (row (l.getD k 0)).getD j false := by
    induction k generalizing l with
    | zero =>
      cases l with
      | nil => simp at hk
      | cons a l =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons]
        rw [List.getD_append (row a) (l.flatMap row) false j (by simpa [len] using hj)]
        rfl
    | succ k ih =>
      cases l with
      | nil => simp at hk
      | cons a l =>
        simp only [List.flatMap_cons]
        rw [List.getD_append_right _ _ _ _ (by rw [len, Nat.succ_mul]; omega), len]
        have hnum : (k + 1) * n + j - n = k * n + j := by rw [Nat.succ_mul]; omega
        rw [hnum]
        exact ih l (by simpa using hk)
  change ((List.range n).flatMap (fun i => (List.range n).flatMap (fun j => [F i j]))).getD
    (i * n + j) false = _
  simp only [list_flatMap_one]
  rw [get _ _ (by simpa using hi)]
  simp [row, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj]
theorem sp_matrix {α : Type} {ea : α → Bits} {N : α → Nat} {F : α → Nat → Nat → Bool}
    (hN : Total ea (fun a => un (N a)))
    (hF : Total (ext (ext ea)) (fun t => [F t.1.1 t.1.2 t.2])) :
    Total ea (fun a => matrix (N a) (F a)) :=
  sp_for hN (sp_for (liftIndex hN) hF)
theorem sp_read {α : Type} {ea : α → Bits} {N I J : α → Nat} {R : α → Bits}
    (hN : Total ea (fun a => un (N a)))
    (hR : Total ea R)
    (hI : Total ea (fun a => un (I a))) (hJ : Total ea (fun a => un (J a))) :
    Total ea (fun a => [read (N a) (R a) (I a) (J a)]) :=
  sp_at ((hI.mul hN).add hJ) hR
theorem unaryCount : Total unaryInput (fun p => un p.1) :=
  ((sp_id (D := fun _ : Input => True)).post cpt_unpairB1).congr
    (fun _ _ => by simp [unaryInput, unpairB_pairB])
theorem unaryData : Total unaryInput (fun p => p.2) :=
  ((sp_id (D := fun _ : Input => True)).post cpt_unpairB2).congr
    (fun _ _ => by simp [unaryInput, unpairB_pairB])
def index (n i j : Nat) : Nat := i * (2 * n - i - 1) / 2 + (j - i - 1)
def adj (p : Input) (i j : Nat) : Bool :=
  if i < j then p.2.getD (index p.1 i j) false
  else if j < i then p.2.getD (index p.1 j i) false else false
theorem adj_symmetric (p : Input) (i j : Nat) : adj p i j = adj p j i := by
  unfold adj
  by_cases h : i < j
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · by_cases h' : j < i <;> simp [h, h']
theorem adj_iff (p : Input) (i j : Nat) :
    adj p i j = true ↔
      i ≠ j ∧ p.2.getD (index p.1 (min i j) (max i j)) false = true := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [adj, h, Nat.ne_of_lt h, min_eq_left (Nat.le_of_lt h), max_eq_right (Nat.le_of_lt h)]
  · simp [adj]
  · simp [adj, h, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h),
      min_eq_right (Nat.le_of_lt h), max_eq_left (Nat.le_of_lt h)]
theorem sp_edgeIndex {α : Type} {ea : α → Bits} {N I J : α → Nat}
    (hN : Total ea (fun a => un (N a)))
    (hI : Total ea (fun a => un (I a))) (hJ : Total ea (fun a => un (J a))) :
    Total ea (fun a => un (index (N a) (I a) (J a))) := by
  exact (sp_half (hI.mul (sp_sub (sp_sub ((sp_num 2).mul hN) hI) (sp_num 1)))).add
    (sp_sub (sp_sub hJ hI) (sp_num 1))
theorem sp_adj {α : Type} {ea : α → Bits} {G : α → Input} {I J : α → Nat}
    (hN : Total ea (fun a => un (G a).1)) (hX : Total ea (fun a => (G a).2))
    (hI : Total ea (fun a => un (I a))) (hJ : Total ea (fun a => un (J a))) :
    Total ea (fun a => [adj (G a) (I a) (J a)]) := by
  have fwd := sp_at (sp_edgeIndex hN hI hJ) hX
  have rev := sp_at (sp_edgeIndex hN hJ hI) hX
  have h := (hI.ltN hJ).ite fwd ((hJ.ltN hI).ite rev (sp_const [false]))
  exact h.congr (fun a _ => by
    by_cases hij : I a < J a <;> by_cases hji : J a < I a <;> simp [adj, hij, hji])
open Classical in
noncomputable def squared (p : Input) : Bits :=
  matrix p.1 (fun i j => decide (read p.1 p.2 i j = true ∨
    ∃ k < p.1, read p.1 p.2 i k = true ∧ read p.1 p.2 k j = true))
open Classical in
theorem sp_squared : Total unaryInput squared := by
  let ea := ext (ext unaryInput)
  let p : ((Input × Nat) × Nat) → Input := fun t => t.1.1
  let i : ((Input × Nat) × Nat) → Nat := fun t => t.1.2
  let j : ((Input × Nat) × Nat) → Nat := fun t => t.2
  have hN : Total ea (fun t => un (p t).1) := liftIndex (liftIndex unaryCount)
  have hR : Total ea (fun t => (p t).2) := liftIndex (liftIndex unaryData)
  have hI : Total ea (fun t => un (i t)) := liftIndex sp_idx
  have hJ : Total ea (fun t => un (j t)) := sp_idx
  have direct := sp_flag_true (sp_read hN hR hI hJ)
  let ea3 := ext ea
  have hN3 : Total ea3 (fun t => un (p t.1).1) := liftIndex hN
  have hR3 : Total ea3 (fun t => (p t.1).2) := liftIndex hR
  have hI3 : Total ea3 (fun t => un (i t.1)) := liftIndex hI
  have hJ3 : Total ea3 (fun t => un (j t.1)) := liftIndex hJ
  have hK : Total ea3 (fun t => un t.2) := sp_idx
  have left := sp_flag_true (sp_read (ea := ea3) hN3 hR3 hI3 hK)
  have right := sp_flag_true (sp_read (ea := ea3) hN3 hR3 hK hJ3)
  let through t k :=
    read (p t).1 (p t).2 (i t) k = true ∧ read (p t).1 (p t).2 k (j t) = true
  let directProp t := read (p t).1 (p t).2 (i t) (j t) = true
  let indirectProp t := ∃ k < (p t).1, through t k
  have indirect := existsIndex (P := through) hN (sp_classical_flag (left.andF right))
  have flag := sp_or (P := directProp) (Q := indirectProp)
    (sp_classical_flag direct) (sp_classical_flag indirect)
  let P t := directProp t ∨ indirectProp t
  have combined : Total ea (fun t => bflag (@decide (P t) (Classical.propDecidable (P t)))) :=
    flag.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
  have bit := @sp_bit_flag _ (fun _ => True) ea P (fun t => Classical.propDecidable (P t)) combined
  let F (a : Input) (i j : ℕ) := @decide (P ((a,i),j)) (Classical.propDecidable (P ((a,i),j)))
  apply (sp_matrix (F := F) unaryCount bit).congr
  intro a _
  unfold squared
  apply congrArg (matrix a.1)
  funext i j
  exact decide_eq_decide.mpr Iff.rfl
noncomputable def guardedSquare (s : Bits) : Bits :=
  let t := pairB (unpairB s).1 (squared ((unpairB s).1.length, (unpairB s).2))
  if t.length ≤ s.length then t else s
theorem cpt_guardedSquare : CPT guardedSquare := by
  have base : Total (fun s : Bits => s) (fun s => s) := sp_id
  have left := base.post cpt_unpairB1
  have right := base.post cpt_unpairB2
  have ctx := sp_pair (sp_len left) right
  have sq := sp_recode (G := fun s => ((unpairB s).1.length, (unpairB s).2))
    (eb := unaryInput) (F := squared) ctx sp_squared (fun _ _ => trivial)
  have tgt := sp_pair left sq
  exact cpt_of_SP ((tgt.leF base).ite tgt base)
theorem guardedSquare_le (s : Bits) : (guardedSquare s).length ≤ s.length := by
  unfold guardedSquare
  dsimp only
  split
  · assumption
  · exact le_rfl
theorem guardedSquare_spec (n : Nat) (r : Bits) (hr : r.length = n * n) :
    guardedSquare (unaryInput (n,r)) = unaryInput (n, squared (n,r)) := by
  have h : (squared (n,r)).length = r.length := by
    rw [squared, matrix_length, hr]
  simp [guardedSquare, unaryInput, unpairB_pairB, un_length, pairB_length, h]
noncomputable def sqIter (p : Input) : Input :=
  (p.1, (unpairB (guardedSquare^[p.1 * p.1] (unaryInput p))).2)
theorem sp_sqIter : Total unaryInput (fun p => unaryInput (sqIter p)) := by
  have once := SP.iter cpt_guardedSquare guardedSquare_le (unaryCount.mul unaryCount) sp_id
  exact sp_pair unaryCount (once.post cpt_unpairB2)
end Pack.Pnp77452.MatrixLoops
end

section
namespace Pack.PnpMeta77452FiniteSquaring
variable {V : Type} [Fintype V] [DecidableEq V]
open Classical in
noncomputable def grow (R : Finset (V × V)) : Finset (V × V) :=
  R ∪ Finset.univ.filter (fun p => ∃ a : V, (p.1,a) ∈ R ∧ (a,p.2) ∈ R)
noncomputable def stage (R : Finset (V × V)) : ℕ → Finset (V × V)
  | 0 => R
  | k + 1 => grow (stage R k)
theorem grow_iff (R : Finset (V × V)) (a b : V) :
    (a,b) ∈ grow R ↔ (a,b) ∈ R ∨ ∃ c : V, (a,c) ∈ R ∧ (c,b) ∈ R := by
  classical
  simp [grow]
theorem stage_succ_subset (R : Finset (V × V)) (k : ℕ) :
    stage R k ⊆ stage R (k + 1) := by
  rintro ⟨a,b⟩ h
  exact (grow_iff _ a b).2 (Or.inl h)
theorem stage_le (R : Finset (V × V)) {i j : ℕ} (h : i ≤ j) :
    stage R i ⊆ stage R j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (stage_succ_subset R j)
theorem stage_stable_of (R : Finset (V × V)) {i j : ℕ} (h : i ≤ j)
    (fixed : stage R (i + 1) = stage R i) : stage R (j + 1) = stage R j := by
  induction j, h using Nat.le_induction with
  | base => exact fixed
  | succ j _ ih =>
    calc
      stage R (j + 1 + 1) = grow (stage R (j + 1)) := rfl
      _ = grow (stage R j) := congrArg grow ih
      _ = stage R (j + 1) := rfl
theorem stage_stable (R : Finset (V × V)) :
    let N := Fintype.card (V × V)
    stage R (N + 1) = stage R N := by
  let N := Fintype.card (V × V)
  change stage R (N + 1) = stage R N
  by_contra miss
  have step_lt (i : ℕ) (hi : i ≤ N) : (stage R i).card < (stage R (i + 1)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨stage_succ_subset R i, fun h => miss (stage_stable_of R hi h.symm)⟩)
  have step_card (i : ℕ) : i ≤ N + 1 → i ≤ (stage R i).card := by
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro h
      have prev := ih (by omega)
      have inc := step_lt i (by omega)
      omega
  have lower := step_card (N + 1) (le_refl _)
  have upper : (stage R (N + 1)).card ≤ N := Finset.card_le_univ _
  omega
open Classical in
noncomputable def initial (r : V → V → Prop) : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 = p.2 ∨ r p.1 p.2)
theorem initial_iff (r : V → V → Prop) (a b : V) :
    (a,b) ∈ initial r ↔ a = b ∨ r a b := by
  classical
  simp [initial]
theorem stage_forward (r : V → V → Prop) (k : ℕ) (a b : V)
    (h : (a,b) ∈ stage (initial r) k) : Relation.EqvGen r a b := by
  induction k generalizing a b with
  | zero =>
    rcases (initial_iff r a b).1 h with h | h
    · subst b
      exact Relation.EqvGen.refl a
    · exact Relation.EqvGen.rel a b h
  | succ k ih =>
    rcases (grow_iff _ a b).1 h with h | ⟨c, hac, hcb⟩
    · exact ih a b h
    · exact Relation.EqvGen.trans a c b (ih a c hac) (ih c b hcb)
theorem stage_symmetric (r : V → V → Prop) (sym : Symmetric r) (k : ℕ) :
    Symmetric (fun a b => (a,b) ∈ stage (initial r) k) := by
  induction k with
  | zero =>
    intro a b h
    rcases (initial_iff r a b).1 h with h | h
    · exact (initial_iff r b a).2 (Or.inl h.symm)
    · exact (initial_iff r b a).2 (Or.inr (sym h))
  | succ k ih =>
    intro a b h
    apply (grow_iff _ b a).2
    rcases (grow_iff _ a b).1 h with h | ⟨c, hac, hcb⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨c, ih hcb, ih hac⟩
theorem stage_eqvGen (r : V → V → Prop) (sym : Symmetric r) (a b : V) :
    let N := Fintype.card (V × V)
    (a,b) ∈ stage (initial r) N ↔ Relation.EqvGen r a b := by
  let N := Fintype.card (V × V)
  change (a,b) ∈ stage (initial r) N ↔ Relation.EqvGen r a b
  refine ⟨stage_forward r N a b, ?_⟩
  intro h
  have incl : initial r ⊆ stage (initial r) N := stage_le _ (Nat.zero_le _)
  induction h with
  | rel a b h => exact incl ((initial_iff r a b).2 (Or.inr h))
  | refl a => exact incl ((initial_iff r a a).2 (Or.inl rfl))
  | symm a b _ ih => exact stage_symmetric r sym N ih
  | trans a b c _ _ hab hbc =>
    have h' : (a,c) ∈ stage (initial r) (N + 1) :=
      (grow_iff _ a c).2 (Or.inr ⟨b, hab, hbc⟩)
    exact stage_stable (initial r) ▸ h'
end Pack.PnpMeta77452FiniteSquaring
end

section
namespace Pack.Pnp77452
def Joint {V : Type} (adj : V → V → Prop) (u v : V) : Prop :=
  ∃ a b, adj a b ∧ adj u a ∧ adj u b ∧ adj v a ∧ adj v b
def Proper {V : Type} (adj : V → V → Prop) (f : V → Fin 3) : Prop :=
  ∀ u v, adj u v → f u ≠ f v
def ImageAdj {V Q : Type} (p : V → Q) (adj : V → V → Prop) (i j : Q) : Prop :=
  ∃ u v, p u = i ∧ p v = j ∧ adj u v
theorem unique_third (a b c d : Fin 3) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) : c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
theorem connected_colour {V : Type} {adj : V → V → Prop} {f : V → Fin 3}
    (hf : Proper adj f) {u v : V} (h : Relation.EqvGen (Joint adj) u v) : f u = f v := by
  induction h with
  | rel u v huv =>
    obtain ⟨a, b, hab, hua, hub, hva, hvb⟩ := huv
    exact unique_third (f a) (f b) (f u) (f v)
      (hf a b hab) (hf u a hua) (hf u b hub) (hf v a hva) (hf v b hvb)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact hi.trans hj
theorem proper_iff_lift {V Q : Type} {adj : V → V → Prop} {p : V → Q}
    (onto : Function.Surjective p)
    (fibers : ∀ u v, p u = p v ↔ Relation.EqvGen (Joint adj) u v) (f : V → Fin 3) :
    Proper adj f ↔ ∃ g : Q → Fin 3, Proper (ImageAdj p adj) g ∧ ∀ v, f v = g (p v) := by
  classical
  constructor
  · intro hf
    let g : Q → Fin 3 := fun q => f (Classical.choose (onto q))
    have lifts (v : V) : f v = g (p v) :=
      connected_colour hf ((fibers v _).mp (Classical.choose_spec (onto (p v))).symm)
    refine ⟨g, ?_, lifts⟩
    rintro i j ⟨u, v, ri, rj, h⟩
    rw [← ri, ← rj, ← lifts u, ← lifts v]
    exact hf _ _ h
  · rintro ⟨g, hg, h⟩ u v adj_uv
    rw [h u, h v]
    exact hg _ _ ⟨u, v, rfl, rfl, adj_uv⟩
theorem pair_density_integer (a b m h : ℤ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hb : b ≤ m) (ordered : a ≤ b) (neighbors : 2*m ≤ a+b+h) (margin : 3*h < 2*m) :
    (2*m-h)*(2*m-3*h) ≤ 4*a*(b-h) := by
  let t := 2*m-h
  have ht : 0 ≤ t := by dsimp [t]; omega
  have sum_ab : t ≤ a+b := by dsimp [t]; omega
  have near : m-h ≤ a := by omega
  have bpos : 0 ≤ b-h := by dsimp [t] at sum_ab; omega
  by_cases small : 2*a ≤ t
  · have h' : 0 ≤ 2*a+2*h-t := by dsimp [t]; omega
    have left := mul_nonneg (sub_nonneg.mpr small) h'
    have right := mul_nonneg ha (show 0 ≤ b+a-t by omega)
    dsimp [t] at left right
    nlinarith only [left, right]
  · have left := mul_nonneg ht (show 0 ≤ 2*b-t by omega)
    have right := mul_nonneg (show 0 ≤ 2*a-t by omega) bpos
    dsimp [t] at left right
    nlinarith only [left, right]
private theorem pair_density_ordered (a b m h e : ℕ) (hb : b ≤ m) (ordered : a ≤ b)
    (neighbors : 2*m ≤ a+b+h) (margin : 3*h < 2*m) (count : a*(b-h) ≤ e) :
    (2*m-h)*(2*m-3*h) ≤ 4*e := by
  have hm1 : h ≤ 2*m := by omega
  have hm3 : 3*h ≤ 2*m := by omega
  have hbh : h ≤ b := by omega
  have low := pair_density_integer a b m h (by positivity) (by positivity)
    (by exact_mod_cast hb) (by exact_mod_cast ordered) (by exact_mod_cast neighbors)
    (by exact_mod_cast margin)
  have edgeCount : ((a*(b-h) : ℕ) : ℤ) ≤ (e : ℤ) := by exact_mod_cast count
  push_cast [Nat.cast_sub hbh] at edgeCount
  have bound : ((2*m-h : ℕ) : ℤ)*((2*m-3*h : ℕ) : ℤ) ≤ 4*(e : ℤ) := by
    push_cast [Nat.cast_sub hm1, Nat.cast_sub hm3]
    nlinarith only [low, edgeCount]
  exact_mod_cast bound
theorem pair_density (a b m h e : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (neighbors : 2*m ≤ a+b+h) (margin : 3*h < 2*m)
    (countA : a*(b-h) ≤ e) (countB : b*(a-h) ≤ e) :
    (2*m-h)*(2*m-3*h) ≤ 4*e := by
  rcases le_total a b with order | order
  · exact pair_density_ordered a b m h e hb order neighbors margin countA
  · exact pair_density_ordered b a m h e ha order (by omega) margin countB
private theorem card_pairs_lower {V : Type} [DecidableEq V] (A B : Finset V)
    (adj : V → V → Prop) [DecidableRel adj] (h : ℕ)
    (missing : ∀ u ∈ A, (B.filter (fun v => ¬adj u v)).card ≤ h) :
    A.card * (B.card-h) ≤ ((A.product B).filter (fun uv => adj uv.1 uv.2)).card := by
  classical
  let row (u : V) := ({u} : Finset V).product (B.filter (adj u))
  have rows : (A.product B).filter (fun uv => adj uv.1 uv.2) = A.biUnion row := by
    ext ⟨u,v⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_biUnion, row,
      Finset.mem_singleton]
    aesop
  have disj : (↑A : Set V).PairwiseDisjoint row := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr ?_
    intro uv hu hv
    exact huv ((Finset.mem_singleton.mp (Finset.mem_product.mp hu).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hv).1))
  rw [rows, Finset.card_biUnion disj]
  calc
    A.card * (B.card-h) = ∑ _u ∈ A, (B.card-h) := by simp
    _ ≤ ∑ u ∈ A, (row u).card := by
      refine Finset.sum_le_sum fun u hu => ?_
      have cards := Finset.card_filter_add_card_filter_not (s := B) (adj u)
      have misses := missing u hu
      simp only [row, Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, one_mul]
      omega
def WitnessPairs {V : Type}
    (adj : V → V → Prop) [DecidableRel adj] (A B : Finset V) (v : V) : Finset (V × V) :=
  (A.product B).filter (fun ab => adj ab.1 ab.2 ∧ adj v ab.1 ∧ adj v ab.2)
private theorem witness_pairs_lower {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (symm : Symmetric adj) (A B : Finset V) (v : V) (m h : ℕ)
    (ha : A.card = m) (hb : B.card = m)
    (disjoint : Disjoint A B)
    (missing_v : ((A ∪ B).filter (fun u => ¬adj v u)).card ≤ h)
    (missing_a : ∀ a ∈ A, (B.filter (fun b => ¬adj a b)).card ≤ h)
    (missing_b : ∀ b ∈ B, (A.filter (fun a => ¬adj b a)).card ≤ h)
    (margin : 3*h < 2*m) :
    (2*m-h)*(2*m-3*h) ≤ 4*(WitnessPairs adj A B v).card := by
  classical
  let X := A.filter (adj v)
  let Y := B.filter (adj v)
  have xle : X.card ≤ m := by rw [← ha]; exact Finset.card_filter_le _ _
  have yle : Y.card ≤ m := by rw [← hb]; exact Finset.card_filter_le _ _
  have joined : (A ∪ B).filter (adj v) = X ∪ Y := by
    simp [X, Y, Finset.filter_union]
  have disj : Disjoint X Y :=
    disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cards := Finset.card_filter_add_card_filter_not (s := A ∪ B) (adj v)
  rw [joined, Finset.card_union_of_disjoint disj,
    Finset.card_union_of_disjoint disjoint, ha, hb] at cards
  have neighbors : 2*m ≤ X.card + Y.card + h := by omega
  let E := WitnessPairs adj A B v
  have eXY : (X.product Y).filter (fun ab => adj ab.1 ab.2) = E := by
    ext ab
    simp only [WitnessPairs, E, X, Y, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    tauto
  let flip : V × V ↪ V × V := (Equiv.prodComm V V).toEmbedding
  have eYX : (Y.product X).filter (fun ab => adj ab.1 ab.2) = E.map flip := by
    ext ⟨b,a⟩
    rw [← eXY, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    constructor
    · rintro ⟨⟨hby, hax⟩, hba⟩
      exact ⟨(a,b), ⟨⟨hax, hby⟩, symm hba⟩, rfl⟩
    · rintro ⟨⟨a',b'⟩, ⟨⟨hax, hby⟩, hab⟩, heq⟩
      change (b',a') = (b,a) at heq
      cases heq
      exact ⟨⟨hby, hax⟩, symm hab⟩
  have countA := card_pairs_lower X Y adj h (fun a hax =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (missing_a a (Finset.mem_filter.mp hax).1))
  have countB := card_pairs_lower Y X adj h (fun b hby =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (missing_b b (Finset.mem_filter.mp hby).1))
  rw [eXY] at countA
  rw [eYX, Finset.card_map] at countB
  exact pair_density X.card Y.card m h E.card xle yle neighbors margin countA countB
private theorem two_other_colours (t : Fin 3) :
    ∃ i j : Fin 3, i ≠ t ∧ j ≠ t ∧ i ≠ j := by
  fin_cases t <;> decide
private theorem image_colour_bound {V Q : Type} [DecidableEq V] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (symm : Symmetric adj) (p : V → Q)
    (identify : ∀ u v, Joint adj u v → p u = p v)
    (C : Finset V) (z : V → Fin 3) (m h : ℕ) (t : Fin 3)
    (enough : ∀ i, m ≤ (C.filter (fun u => z u = i)).card)
    (missing : ∀ v ∈ C, (C.filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h)
    (margin : 3*h < 2*m) :
    ((C.filter (fun u => z u = t)).image p).card ≤ 4*m^2 / ((2*m-h)*(2*m-3*h)) := by
  classical
  obtain ⟨i, j, hit, hjt, hij⟩ := two_other_colours t
  obtain ⟨A, ha, hA⟩ := Finset.exists_subset_card_eq (enough i)
  obtain ⟨B, hb, hB⟩ := Finset.exists_subset_card_eq (enough j)
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun v hva hvb => ?_
    exact hij ((Finset.mem_filter.mp (ha hva)).2.symm.trans (Finset.mem_filter.mp (hb hvb)).2)
  have miss (S : Finset V) (v : V) (hv : v ∈ C)
      (opp : ∀ u ∈ S, u ∈ C ∧ z u ≠ z v) :
      (S.filter (fun u => ¬adj v u)).card ≤ h := by
    refine (Finset.card_le_card ?_).trans (missing v hv)
    intro u hu
    have ⟨hus, hn⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(opp u hus).1, (opp u hus).2, fun h => hn (symm h)⟩
  have missing_a (a) (hva : a ∈ A) : (B.filter (fun b => ¬adj a b)).card ≤ h := by
    have ⟨haC, hai⟩ := Finset.mem_filter.mp (ha hva)
    refine miss B a haC fun b hvb => ?_
    have ⟨hbC, hbj⟩ := Finset.mem_filter.mp (hb hvb)
    exact ⟨hbC, by simpa only [hbj, hai] using hij.symm⟩
  have missing_b (b) (hvb : b ∈ B) : (A.filter (fun a => ¬adj b a)).card ≤ h := by
    have ⟨hbC, hbj⟩ := Finset.mem_filter.mp (hb hvb)
    refine miss A b hbC fun a hva => ?_
    have ⟨haC, hai⟩ := Finset.mem_filter.mp (ha hva)
    exact ⟨haC, by simpa only [hai, hbj] using hij⟩
  let S := C.filter (fun u => z u = t)
  let R := S.image p
  have exists_rep (q : R) : ∃ v ∈ S, p v = q.val := Finset.mem_image.mp q.prop
  let v (q : R) := Classical.choose (exists_rep q)
  have vmem (q : R) : v q ∈ S := (Classical.choose_spec (exists_rep q)).1
  have vmap (q : R) : p (v q) = q.val := (Classical.choose_spec (exists_rep q)).2
  let E (q : R) := WitnessPairs adj A B (v q)
  let d := (2*m-h)*(2*m-3*h)
  have density (q : R) : d ≤ 4*(E q).card := by
    have ⟨hvC, hvt⟩ := Finset.mem_filter.mp (vmem q)
    have missing_v : ((A ∪ B).filter (fun u => ¬adj (v q) u)).card ≤ h := by
      refine miss (A ∪ B) (v q) hvC fun u hu => ?_
      rcases Finset.mem_union.mp hu with hua | hub
      · have ⟨huC, hui⟩ := Finset.mem_filter.mp (ha hua)
        exact ⟨huC, by simpa only [hui, hvt] using hit⟩
      · have ⟨huC, huj⟩ := Finset.mem_filter.mp (hb hub)
        exact ⟨huC, by simpa only [huj, hvt] using hjt⟩
    exact witness_pairs_lower adj symm A B (v q) m h hA hB disjoint missing_v
      missing_a missing_b margin
  have blocks : (↑R.attach : Set R).PairwiseDisjoint E := by
    intro a _ b _ ab
    refine Finset.disjoint_left.mpr fun x xa xb => ?_
    have ⟨_, ha₁, ha₂, ha₃⟩ := Finset.mem_filter.mp xa
    have ⟨_, _, hb₂, hb₃⟩ := Finset.mem_filter.mp xb
    have same := identify (v a) (v b) ⟨x.1, x.2, ha₁, ha₂, ha₃, hb₂, hb₃⟩
    rw [vmap, vmap] at same
    exact ab (Subtype.ext same)
  have subset : R.attach.biUnion E ⊆ A.product B := by
    intro x hx
    obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxq).1
  have pos : 0 < d := Nat.mul_pos (by omega) (by omega)
  change R.card ≤ 4*m^2 / d
  apply (Nat.le_div_iff_mul_le pos).2
  calc
    R.card*d = ∑ _q ∈ R.attach, d := by simp
    _ ≤ ∑ q ∈ R.attach, 4*(E q).card := Finset.sum_le_sum fun q _ => density q
    _ = 4 * (R.attach.biUnion E).card := by rw [Finset.card_biUnion blocks, Finset.mul_sum]
    _ ≤ 4 * (A.product B).card := Nat.mul_le_mul_left _ (Finset.card_le_card subset)
    _ = 4*m^2 := by rw [Finset.product_eq_sprod, Finset.card_product, hA, hB, pow_two]
theorem quotient_packing {V Q : Type} [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q]
    (adj : V → V → Prop) [DecidableRel adj] (symm : Symmetric adj) (p : V → Q)
    (onto : Function.Surjective p)
    (identify : ∀ u v, Joint adj u v → p u = p v)
    (D : Finset V) (z : V → Fin 3) (m h : ℕ) (margin : 3*h < 2*m)
    (enough : ∀ i, m ≤ ((Finset.univ \ D).filter (fun u => z u = i)).card)
    (missing : ∀ v ∈ Finset.univ \ D,
      ((Finset.univ \ D).filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) :
    Fintype.card Q ≤ D.card + 3 * (4*m^2 / ((2*m-h)*(2*m-3*h))) := by
  classical
  let C := (Finset.univ : Finset V) \ D
  let R (i : Fin 3) := (C.filter (fun u => z u = i)).image p
  let b := 4*m^2 / ((2*m-h)*(2*m-3*h))
  have bound (i : Fin 3) : (R i).card ≤ b :=
    image_colour_bound adj symm p identify C z m h i enough missing margin
  have colours (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> decide
  have cover : Finset.univ ⊆ (((D.image p ∪ R 0) ∪ R 1) ∪ R 2) := by
    intro q _
    obtain ⟨v, rfl⟩ := onto q
    by_cases hv : v ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem p hv)))
    · have vC : v ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      have vm (i : Fin 3) (hz : z v = i) : p v ∈ R i :=
        Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨vC, hz⟩)
      rcases colours (z v) with h₀ | h₁ | h₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (vm 0 h₀)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (vm 1 h₁))
      · exact Finset.mem_union_right _ (vm 2 h₂)
  have all := Finset.card_le_card cover
  rw [Finset.card_univ] at all
  have u₀ := Finset.card_union_le (D.image p) (R 0)
  have u₁ := Finset.card_union_le (D.image p ∪ R 0) (R 1)
  have u₂ := Finset.card_union_le ((D.image p ∪ R 0) ∪ R 1) (R 2)
  have d := Finset.card_image_le (s := D) (f := p)
  have b₀ := bound 0
  have b₁ := bound 1
  have b₂ := bound 2
  change Fintype.card Q ≤ D.card + 3*b
  omega
open Classical in
noncomputable def component {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Relation.EqvGen r v)
private theorem component_mem {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) :
    v ∈ component r v := by simp [component, Relation.EqvGen.refl]
noncomputable def representative {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) : Fin n :=
  (component r v).min' ⟨v, component_mem r v⟩
theorem representative_related {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) :
    Relation.EqvGen r v (representative r v) := by
  classical
  have hv := (component r v).min'_mem ⟨v, component_mem r v⟩
  exact (Finset.mem_filter.mp hv).2
theorem representative_min {n : ℕ} (r : Fin n → Fin n → Prop) (v w : Fin n)
    (related : Relation.EqvGen r v w) : representative r v ≤ w := by
  classical
  exact (component r v).min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, related⟩)
theorem representative_eq_iff {n : ℕ} (r : Fin n → Fin n → Prop) (u v : Fin n) :
    representative r u = representative r v ↔ Relation.EqvGen r u v := by
  constructor
  · intro h
    have step : Relation.EqvGen r v (representative r u) := by
      rw [h]
      exact representative_related r v
    exact Relation.EqvGen.trans _ _ _ (representative_related r u) step.symm
  · intro h
    exact le_antisymm
      (representative_min r u _ (Relation.EqvGen.trans _ _ _ h (representative_related r v)))
      (representative_min r v _ (Relation.EqvGen.trans _ _ _ h.symm (representative_related r u)))
noncomputable def representatives {n : ℕ} (r : Fin n → Fin n → Prop) : Finset (Fin n) :=
  Finset.univ.image (representative r)
theorem mem_representatives_iff {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) :
    v ∈ representatives r ↔ ∀ u : Fin n, u < v → ¬Relation.EqvGen r v u := by
  constructor
  · intro hv u hu related
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact (not_le_of_gt hu)
      (representative_min r w u (Relation.EqvGen.trans _ _ _ (representative_related r w) related))
  · intro minimal
    have h := representative_related r v
    have vmin : v ≤ representative r v := le_of_not_gt fun lt => minimal _ lt h
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, le_antisymm
      (representative_min r v v (Relation.EqvGen.refl _)) vmin⟩
noncomputable def classIndex {n : ℕ} (r : Fin n → Fin n → Prop) (v : Fin n) :
    Fin (representatives r).card :=
  ((representatives r).orderIsoOfFin rfl).symm
    ⟨representative r v, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
theorem classIndex_surjective {n : ℕ} (r : Fin n → Fin n → Prop) :
    Function.Surjective (classIndex r) := by
  intro i
  let e := (representatives r).orderIsoOfFin rfl
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (e i).prop
  have h : (⟨representative r v, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
      representatives r) = e i := Subtype.ext hv
  refine ⟨v, ?_⟩
  change e.symm _ = i
  rw [h, e.symm_apply_apply]
theorem classIndex_eq_iff {n : ℕ} (r : Fin n → Fin n → Prop) (u v : Fin n) :
    classIndex r u = classIndex r v ↔ Relation.EqvGen r u v := by
  rw [← representative_eq_iff r u v]
  exact ⟨fun h => congrArg Subtype.val (((representatives r).orderIsoOfFin rfl).symm.injective h),
    fun h => congrArg ((representatives r).orderIsoOfFin rfl).symm (Subtype.ext h)⟩
private theorem getD_ofFn_fin {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
open Classical in
noncomputable def edgeBits {q : ℕ} (edge : Fin q → Fin q → Prop) : List Bool :=
  List.ofFn (fun k : Fin (q*q) => decide (edge (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
theorem edgeBits_spec {q : ℕ} (edge : Fin q → Fin q → Prop) (i j : Fin q) :
    (edgeBits edge).getD (i.val*q + j.val) false = true ↔ edge i j := by
  have k : (finProdFinEquiv (i, j)).val = i.val*q + j.val := by
    change j.val + q*i.val = i.val*q + j.val
    ac_rfl
  rw [← k, edgeBits, getD_ofFn_fin]
  simp
noncomputable def canonicalOutput {n : ℕ} (adj : Fin n → Fin n → Prop) :
    ℕ × List Bool × List ℕ :=
  ((representatives (Joint adj)).card,
    edgeBits (ImageAdj (classIndex (Joint adj)) adj),
    List.ofFn (fun v => (classIndex (Joint adj) v).val))
theorem canonicalOutput_spec {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (symm : Symmetric adj) :
    let ans := canonicalOutput adj
    let q := ans.1
    let edge (i j : Fin q) := ans.2.1.getD (i.val*q+j.val) false = true
    q ≤ n ∧ ans.2.1.length = q*q ∧ ans.2.2.length = n ∧
    (∃ p : Fin n → Fin q, Function.Surjective p ∧
      (∀ v, (p v).val = ans.2.2.getD v.val 0) ∧
      (∀ u v, p u = p v ↔ Relation.EqvGen (Joint adj) u v) ∧
      (∀ i j, edge i j ↔ ImageAdj p adj i j) ∧
      (∀ f : Fin n → Fin 3, Proper adj f ↔
        ∃ g : Fin q → Fin 3, Proper edge g ∧ ∀ v, f v = g (p v))) ∧
    ∀ (m h : ℕ) (D : Finset (Fin n)) (z : Fin n → Fin 3),
      3*h < 2*m →
      (∀ i, m ≤ ((Finset.univ \ D).filter (fun v => z v = i)).card) →
      (∀ v ∈ Finset.univ \ D, ((Finset.univ \ D).filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
      q ≤ D.card + 3 * (4*m^2 / ((2*m-h)*(2*m-3*h))) := by
  dsimp only
  let p := classIndex (Joint adj)
  have onto := classIndex_surjective (Joint adj)
  have fibers := classIndex_eq_iff (Joint adj)
  have bits := edgeBits_spec (ImageAdj p adj)
  refine ⟨?_, by simp [canonicalOutput, edgeBits], by simp [canonicalOutput], ?_, ?_⟩
  · simpa [canonicalOutput, representatives] using
      (Finset.card_image_le (s := Finset.univ) (f := representative (Joint adj)))
  · refine ⟨p, onto, ?_, fibers, bits, ?_⟩
    · intro v
      exact (getD_ofFn_fin (fun u => (p u).val) v 0).symm
    · intro f
      let edge := fun (i j : Fin (representatives (Joint adj)).card) =>
        (edgeBits (ImageAdj p adj)).getD (i.val * (representatives (Joint adj)).card + j.val) false = true
      have edges : edge = ImageAdj p adj := by
        funext i j
        exact propext (bits i j)
      change Proper adj f ↔ ∃ g, Proper edge g ∧ ∀ v, f v = g (p v)
      rw [edges]
      exact proper_iff_lift onto fibers f
  · intro m h D z margin enough missing
    simpa [canonicalOutput] using
      quotient_packing adj symm p onto
        (fun u v h => (fibers u v).2 (Relation.EqvGen.rel _ _ h)) D z m h margin enough missing
end Pack.Pnp77452
end

section
namespace Pack.Pnp77452.QuotientMatrix
open PEqualNP.Outside.L_meta_77452.Pack.Library.Universal PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.MachineOwn
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EncodingLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.MatrixLoops
open PEqualNP.Outside.L_meta_77452.Pack.PnpMeta77452FiniteSquaring
def adjacent (p : Input) (i j : Fin p.1) : Prop := adj p i.val j.val = true
def witness (p : Input) (i j a b : Nat) : Prop :=
  adj p a b = true ∧ adj p i a = true ∧ adj p i b = true ∧
    adj p j a = true ∧ adj p j b = true
def joint (p : Input) (i j : Nat) : Prop :=
  ∃ a < p.1, ∃ b < p.1, witness p i j a b
theorem jointFin (p : Input) (i j : Fin p.1) :
    joint p i.val j.val ↔ PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p) i j := by
  constructor
  · rintro ⟨a, ha, b, hb, hw⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hw⟩
  · rintro ⟨a, b, hw⟩
    exact ⟨a.val, a.isLt, b.val, b.isLt, hw⟩
theorem joint_symmetric (p : Input) : Symmetric (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) := by
  rintro i j ⟨a, b, hab, hia, hib, hja, hjb⟩
  exact ⟨a, b, hab, hja, hjb, hia, hib⟩
open Classical in
noncomputable def initialMatrix (p : Input) : Bits :=
  matrix p.1 (fun i j => decide (i = j ∨ joint p i j))
abbrev PairCtx := (Input × Nat) × Nat
abbrev WitnessCtx := (PairCtx × Nat) × Nat
open Classical in
theorem sp_initialMatrix : Total unaryInput initialMatrix := by
  let e2 := ext (ext unaryInput)
  let e3 := ext e2
  let e4 := ext e3
  have hN : Total e2 (fun t : PairCtx => un t.1.1.1) :=
    liftIndex (liftIndex unaryCount)
  have hI : Total e2 (fun t : PairCtx => un t.1.2) := liftIndex sp_idx
  have hJ : Total e2 (fun t : PairCtx => un t.2) := sp_idx
  have hG4 : Total e4 (fun t : WitnessCtx => un t.1.1.1.1.1) :=
    liftIndex (liftIndex hN)
  have hX4 : Total e4 (fun t : WitnessCtx => t.1.1.1.1.2) :=
    liftIndex (liftIndex (liftIndex (liftIndex unaryData)))
  have hI4 : Total e4 (fun t : WitnessCtx => un t.1.1.1.2) :=
    liftIndex (liftIndex hI)
  have hJ4 : Total e4 (fun t : WitnessCtx => un t.1.1.2) :=
    liftIndex (liftIndex hJ)
  have hA4 : Total e4 (fun t : WitnessCtx => un t.1.2) := liftIndex sp_idx
  have hB4 : Total e4 (fun t : WitnessCtx => un t.2) := sp_idx
  have hAB := sp_flag_true (sp_adj hG4 hX4 hA4 hB4)
  have hIA := sp_flag_true (sp_adj hG4 hX4 hI4 hA4)
  have hIB := sp_flag_true (sp_adj hG4 hX4 hI4 hB4)
  have hJA := sp_flag_true (sp_adj hG4 hX4 hJ4 hA4)
  have hJB := sp_flag_true (sp_adj hG4 hX4 hJ4 hB4)
  let inner (t : PairCtx × Nat) (b : Nat) :=
    witness t.1.1.1 t.1.1.2 t.1.2 t.2 b
  have hw : Total e4 (fun t : WitnessCtx =>
      bflag (@decide (inner t.1 t.2) (Classical.propDecidable (inner t.1 t.2)))) :=
    (hAB.andF (hIA.andF (hIB.andF (hJA.andF hJB)))).congr
      (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
  have hN3 : Total e3 (fun t : PairCtx × Nat => un t.1.1.1.1) := liftIndex hN
  have hB := existsIndex (P := inner) hN3 hw
  let outer (t : PairCtx) (a : Nat) := ∃ b < t.1.1.1, inner (t,a) b
  have hb : Total e3 (fun t : PairCtx × Nat =>
      bflag (@decide (outer t.1 t.2) (Classical.propDecidable (outer t.1 t.2)))) :=
    hB.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
  have hJnt := existsIndex (P := outer) hN hb
  let diagonal (t : PairCtx) := t.1.2 = t.2
  let witnessed (t : PairCtx) := ∃ a < t.1.1.1, outer t a
  have flag := sp_or (P := diagonal) (Q := witnessed)
    (sp_classical_flag (hI.eqN hJ)) (sp_classical_flag hJnt)
  let P (t : PairCtx) := diagonal t ∨ witnessed t
  have combined : Total e2 (fun t => bflag (@decide (P t) (Classical.propDecidable (P t)))) :=
    flag.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
  have bit := @sp_bit_flag _ (fun _ => True) e2 P (fun t => Classical.propDecidable (P t)) combined
  let F (p : Input) (i j : ℕ) := @decide (P ((p,i),j)) (Classical.propDecidable (P ((p,i),j)))
  apply (sp_matrix (F := F) unaryCount bit).congr
  intro p _
  unfold initialMatrix
  apply congrArg (matrix p.1)
  funext i j
  exact decide_eq_decide.mpr Iff.rfl
noncomputable def close (p : Input) : Bits := (sqIter (p.1, initialMatrix p)).2
theorem sp_close : Total unaryInput close := by
  have ctx := sp_pair unaryCount sp_initialMatrix
  have h := sp_recode (G := fun p : Input => (p.1, initialMatrix p)) (eb := unaryInput)
    (F := fun p => unaryInput (sqIter p)) ctx sp_sqIter (fun _ _ => trivial)
  exact (h.post cpt_unpairB2).congr (fun p _ => by simp [unaryInput, close, unpairB_pairB])
open Classical in
noncomputable def relationBits {n : Nat} (r : Finset (Fin n × Fin n)) : Bits :=
  matrix n fun i j =>
    if hi : i < n then
      if hj : j < n then decide ((⟨i,hi⟩, ⟨j,hj⟩) ∈ r) else false
    else false
theorem matrix_congr {n : Nat} {F G : Nat → Nat → Bool}
    (h : ∀ i < n, ∀ j < n, F i j = G i j) : matrix n F = matrix n G := by
  unfold matrix
  apply List.flatMap_congr
  intro i hi
  apply List.flatMap_congr
  intro j hj
  rw [h i (List.mem_range.mp hi) j (List.mem_range.mp hj)]
theorem read_relationBits {n : Nat} (r : Finset (Fin n × Fin n)) (i j : Fin n) :
    read n (relationBits r) i.val j.val = true ↔ (i,j) ∈ r := by
  classical
  rw [relationBits, read_matrix _ i.isLt j.isLt]
  simp [i.isLt, j.isLt]
theorem initial_rel (p : Input) :
    initialMatrix p = relationBits (initial (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p))) := by
  classical
  unfold initialMatrix relationBits
  apply matrix_congr
  intro i hi j hj
  simp only [dite_eq_left hi, dite_eq_left hj]
  apply decide_eq_decide.mpr
  rw [initial_iff]
  change i = j ∨ joint p i j ↔
    (⟨i, hi⟩ : Fin p.1) = ⟨j,hj⟩ ∨ PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p) ⟨i,hi⟩ ⟨j,hj⟩
  rw [← jointFin, Fin.mk.injEq]
theorem square_rel {n : Nat} (r : Finset (Fin n × Fin n)) :
    squared (n, relationBits r) = relationBits (grow r) := by
  classical
  unfold squared relationBits
  change matrix n _ = matrix n _
  apply matrix_congr
  intro i hi j hj
  simp only [dite_eq_left hi, dite_eq_left hj]
  apply decide_eq_decide.mpr
  change (read n (relationBits r) i j = true ∨
    (∃ k < n, read n (relationBits r) i k = true ∧ read n (relationBits r) k j = true)) ↔
    ((⟨i,hi⟩, ⟨j,hj⟩) : Fin n × Fin n) ∈ grow r
  rw [grow_iff]
  constructor
  · rintro (h | ⟨k, hk, hik, hkj⟩)
    · exact Or.inl ((read_relationBits r ⟨i,hi⟩ ⟨j,hj⟩).mp h)
    · exact Or.inr ⟨⟨k,hk⟩, (read_relationBits r ⟨i,hi⟩ ⟨k,hk⟩).mp hik,
        (read_relationBits r ⟨k,hk⟩ ⟨j,hj⟩).mp hkj⟩
  · rintro (h | ⟨k, hik, hkj⟩)
    · exact Or.inl ((read_relationBits r ⟨i,hi⟩ ⟨j,hj⟩).mpr h)
    · exact Or.inr ⟨k.val, k.isLt, (read_relationBits r ⟨i,hi⟩ k).mpr hik,
        (read_relationBits r k ⟨j,hj⟩).mpr hkj⟩
theorem iter_rel {n : Nat} (r : Finset (Fin n × Fin n)) (k : Nat) :
    guardedSquare^[k] (unaryInput (n, relationBits r)) =
      unaryInput (n, relationBits (stage r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih,
      guardedSquare_spec n (relationBits (stage r k)) (matrix_length n _), square_rel, stage]
theorem close_rel (p : Input) :
    close p = relationBits (stage (initial (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p))) (p.1 * p.1)) := by
  unfold close sqIter
  rw [initial_rel, iter_rel, unaryInput, unpairB_pairB]
theorem read_close (p : Input) (i j : Fin p.1) :
    read p.1 (close p) i.val j.val = true ↔ Relation.EqvGen (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) i j := by
  rw [close_rel, read_relationBits]
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    stage_eqvGen (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) (joint_symmetric p) i j
end Pack.Pnp77452.QuotientMatrix
end

section
namespace Pack.Pnp77452.QuotientEmitter
open PEqualNP.Library PEqualNP.Outside.L_meta_77452.Pack.Library PEqualNP.Outside.L_meta_77452.Pack.Library.Universal PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_77452.Pack.MetaComplexity.MachineOwn
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EncodingLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.MatrixLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientMatrix
def related (p : Input) (v r : Nat) : Prop := read p.1 (close p) v r = true
def representative (p : Input) (r : Nat) : Prop := ¬ ∃ j < r, related p r j
open Classical in
noncomputable def repsBelow (p : Input) (r : Nat) : List Nat :=
  (List.range r).filter (fun v => decide (representative p v))
noncomputable def representatives (p : Input) : List Nat := repsBelow p p.1
noncomputable def rank (p : Input) (v : Nat) : Nat := (repsBelow p v).length
def quotientEdge (p : Input) (r s : Nat) : Prop :=
  ∃ v < p.1, ∃ w < p.1, related p v r ∧ related p w s ∧ adj p v w = true
open Classical in
noncomputable def blocks (p : Input) : Bits :=
  (representatives p).flatMap (fun r =>
    (representatives p).flatMap (fun s => [decide (quotientEdge p r s)]))
open Classical in
noncomputable def labels (p : Input) : List Nat :=
  (List.range p.1).flatMap (fun v =>
    (representatives p).flatMap (fun r => if related p v r then [rank p r] else []))
noncomputable def rawReduce (p : Input) : Output :=
  ((representatives p).length, blocks p, labels p)
noncomputable def reduce : Input → Output := bounded rawReduce
section Generic
variable {α β : Type} {ea : α → Bits}
open Classical in
theorem flatMap_selected (l : List α) (P : α → Prop) (F : α → List β) :
    (l.filter (fun a => decide (P a))).flatMap F =
      l.flatMap (fun a => if P a then F a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]
open Classical in
theorem flatMap_flags (l : List α) (P : α → Prop) :
    l.flatMap (fun a => bflag (decide (P a))) =
      un (l.filter (fun a => decide (P a))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    by_cases h : P a <;> simp [h, bflag, un_succ]
theorem inputCount {G : α → Input}
    (hG : Total ea (fun a => unaryInput (G a))) :
    Total ea (fun a => un (G a).1) :=
  sp_recode (eb := unaryInput) hG unaryCount (fun _ _ => trivial)
theorem inputGraph {G : α → Input}
    (hG : Total ea (fun a => unaryInput (G a))) :
    Total ea (fun a => (G a).2) :=
  sp_recode (eb := unaryInput) hG unaryData (fun _ _ => trivial)
theorem inputClose {G : α → Input}
    (hG : Total ea (fun a => unaryInput (G a))) :
    Total ea (fun a => close (G a)) :=
  sp_recode (eb := unaryInput) hG sp_close (fun _ _ => trivial)
open Classical in
theorem sp_related {G : α → Input} {V R : α → Nat}
    (hG : Total ea (fun a => unaryInput (G a)))
    (hV : Total ea (fun a => un (V a))) (hR : Total ea (fun a => un (R a))) :
    Total ea (fun a => bflag (decide (related (G a) (V a) (R a)))) :=
  (sp_flag_true (sp_read (inputCount hG) (inputClose hG) hV hR)).congr
    (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
open Classical in
theorem sp_representative {G : α → Input} {R : α → Nat}
    (hG : Total ea (fun a => unaryInput (G a))) (hR : Total ea (fun a => un (R a))) :
    Total ea (fun a => bflag (decide (representative (G a) (R a)))) := by
  let P (a : α) (j : Nat) := related (G a) (R a) j
  have hG' : Total (ext ea) (fun t : α × Nat => unaryInput (G t.1)) := liftIndex hG
  have hR' : Total (ext ea) (fun t : α × Nat => un (R t.1)) := liftIndex hR
  have hJ : Total (ext ea) (fun t : α × Nat => un t.2) := sp_idx
  have hP := sp_related (ea := ext ea) hG' hR' hJ
  have hit := existsIndex (P := P) hR (sp_classical_flag hP)
  let Q (a : α) := ∃ j < R a, P a j
  have hits : Total ea (fun a => bflag (@decide (Q a) (Classical.propDecidable (Q a)))) :=
    hit.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
  have absent := @SP.notF α (fun _ => True) ea Q (fun a => Classical.propDecidable (Q a)) hits
  exact absent.congr
    (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
theorem sp_representative_count {G : α → Input} {R : α → Nat}
    (hG : Total ea (fun a => unaryInput (G a))) (hR : Total ea (fun a => un (R a))) :
    Total ea (fun a => un (rank (G a) (R a))) := by
  classical
  let F (a : α) (j : Nat) := bflag (@decide (representative (G a) j) (Classical.propDecidable _))
  have hG' : Total (ext ea) (fun t : α × Nat => unaryInput (G t.1)) := liftIndex hG
  have hJ : Total (ext ea) (fun t : α × Nat => un t.2) := sp_idx
  have hF : Total (ext ea) (fun t => F t.1 t.2) :=
    sp_classical_flag (sp_representative (ea := ext ea) hG' hJ)
  exact (sp_for (F := F) hR hF).congr (fun a _ => flatMap_flags _ _)
open Classical in
theorem sp_quotientEdge {G : α → Input} {R S : α → Nat}
    (hG : Total ea (fun a => unaryInput (G a)))
    (hR : Total ea (fun a => un (R a))) (hS : Total ea (fun a => un (S a))) :
    Total ea (fun a => bflag (decide (quotientEdge (G a) (R a) (S a)))) := by
  let e1 := ext ea
  let e2 := ext e1
  have hN := inputCount hG
  have hN1 : Total e1 (fun t : α × Nat => un (G t.1).1) := liftIndex hN
  have hG2 : Total e2 (fun t : (α × Nat) × Nat => unaryInput (G t.1.1)) :=
    liftIndex (liftIndex hG)
  have hR2 : Total e2 (fun t : (α × Nat) × Nat => un (R t.1.1)) :=
    liftIndex (liftIndex hR)
  have hS2 : Total e2 (fun t : (α × Nat) × Nat => un (S t.1.1)) :=
    liftIndex (liftIndex hS)
  have hV : Total e2 (fun t : (α × Nat) × Nat => un t.1.2) := liftIndex sp_idx
  have hW : Total e2 (fun t : (α × Nat) × Nat => un t.2) := sp_idx
  have hr := sp_related (ea := e2) hG2 hV hR2
  have hs := sp_related (ea := e2) hG2 hW hS2
  have adjVW := sp_flag_true (sp_adj (ea := e2) (inputCount hG2) (inputGraph hG2) hV hW)
  let inner (t : α × Nat) (w : Nat) :=
    related (G t.1) t.2 (R t.1) ∧ related (G t.1) w (S t.1) ∧ adj (G t.1) t.2 w = true
  let outer (a : α) (v : Nat) := ∃ w < (G a).1, inner (a,v) w
  have hInner := existsIndex (P := inner) hN1 (sp_classical_flag (hr.andF (hs.andF adjVW)))
  have hOuter := existsIndex (P := outer) hN (sp_classical_flag hInner)
  exact hOuter.congr (fun _ _ => congrArg bflag (decide_eq_decide.mpr Iff.rfl))
end Generic
theorem sp_blocks : Total unaryInput blocks := by
  classical
  let ea := ext (ext unaryInput)
  have hG : Total ea (fun t : PairCtx => unaryInput t.1.1) :=
    liftIndex (liftIndex sp_id)
  have hI : Total ea (fun t : PairCtx => un t.1.2) := liftIndex sp_idx
  have hJ : Total ea (fun t : PairCtx => un t.2) := sp_idx
  have hVal := sp_bit_flag (sp_quotientEdge hG hI hJ)
  have hRepJ := sp_representative hG hJ
  let atJ (t : Input × Nat) (j : Nat) : Bits :=
    if representative t.1 j then [decide (quotientEdge t.1 t.2 j)] else []
  have hN1 : Total (ext unaryInput) (fun t : Input × Nat => un t.1.1) :=
    liftIndex unaryCount
  have hAtJ : Total ea (fun t : PairCtx => atJ t.1 t.2) :=
    hRepJ.ite hVal (sp_const [])
  have hRow := sp_for (F := atJ) hN1 hAtJ
  have hRepI : Total (ext unaryInput) (fun a : Input × Nat =>
      bflag (decide (representative a.1 a.2))) := sp_representative (liftIndex sp_id) sp_idx
  let atI (p : Input) (i : Nat) : Bits :=
    if representative p i then (List.range p.1).flatMap (atJ (p,i)) else []
  have hAtI : Total (ext unaryInput) (fun t : Input × Nat => atI t.1 t.2) :=
    hRepI.ite hRow (sp_const [])
  apply (sp_for (F := atI) unaryCount hAtI).congr
  intro p _
  unfold blocks representatives repsBelow
  rw [flatMap_selected]
  apply List.flatMap_congr
  intro i _
  by_cases hi : representative p i
  · simp [atI, atJ, hi, flatMap_selected]
  · simp [atI, hi]
theorem sp_labels : Total unaryInput (fun p => (labels p).flatMap encodeNat) := by
  classical
  let ea := ext (ext unaryInput)
  have hG : Total ea (fun t : PairCtx => unaryInput t.1.1) :=
    liftIndex (liftIndex sp_id)
  have hV : Total ea (fun t : PairCtx => un t.1.2) := liftIndex sp_idx
  have hR : Total ea (fun t : PairCtx => un t.2) := sp_idx
  have hRep := sp_representative hG hR
  have hRel := sp_related hG hV hR
  have hRank := sp_binary (sp_representative_count hG hR)
  let emit (t : Input × Nat) (r : Nat) : Bits :=
    if representative t.1 r then
      if related t.1 t.2 r then encodeNat (rank t.1 r) else []
    else []
  have hEmit : Total ea (fun t : PairCtx => emit t.1 t.2) :=
    hRep.ite (hRel.ite hRank (sp_const [])) (sp_const [])
  have hN1 : Total (ext unaryInput) (fun t : Input × Nat => un t.1.1) :=
    liftIndex unaryCount
  let row (p : Input) (v : Nat) := (List.range p.1).flatMap (emit (p,v))
  have hRow : Total (ext unaryInput) (fun t : Input × Nat => row t.1 t.2) :=
    sp_for (F := emit) hN1 hEmit
  apply (sp_for (F := row) unaryCount hRow).congr
  intro p _
  unfold labels representatives repsBelow
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro v _
  unfold row
  rw [List.flatMap_assoc, flatMap_selected]
  apply List.flatMap_congr
  intro r _
  by_cases h : representative p r <;> by_cases hr : related p v r <;> simp [emit, h, hr]
theorem sp_rawReduce : Total unaryInput (fun p => output (rawReduce p)) := by
  have hq := sp_binary (sp_representative_count sp_id unaryCount)
  have h := (hq.app sp_blocks).app sp_labels
  exact h.congr (fun p _ => by simp [output, rawReduce, rank, representatives, List.append_assoc])
theorem reduce_polyTime : ComputableInPolyTime binaryInput output reduce := cpt_bounded sp_rawReduce
theorem reduce_valid (p : Input) (h : p.2.length = Nat.choose p.1 2) :
    reduce p = rawReduce p := by
  simp [reduce, bounded, valid_header_bound p h]
end Pack.Pnp77452.QuotientEmitter
end

section
namespace Pack.Pnp77452.QuotientEmitterProperties
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EncodingLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.MatrixLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientMatrix
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter
theorem related_iff (p : Input) (v w : Fin p.1) :
    related p v.val w.val ↔ Relation.EqvGen (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) v w :=
  read_close p v w
theorem related_refl (p : Input) (v : Fin p.1) : related p v.val v.val :=
  (related_iff p v v).mpr (Relation.EqvGen.refl _)
theorem related_symm (p : Input) (v w : Fin p.1) (h : related p v.val w.val) :
    related p w.val v.val :=
  (related_iff p w v).mpr (Relation.EqvGen.symm _ _ ((related_iff p v w).mp h))
theorem related_trans (p : Input) (u v w : Fin p.1)
    (hu : related p u.val v.val) (hv : related p v.val w.val) : related p u.val w.val :=
  (related_iff p u w).mpr (Relation.EqvGen.trans u v w
    ((related_iff p u v).mp hu) ((related_iff p v w).mp hv))
theorem existsLeast (p : Input) (v : Fin p.1) : ∃ r < p.1, related p v.val r :=
  ⟨v.val, v.isLt, related_refl p v⟩
open Classical in
noncomputable def least (p : Input) (v : Fin p.1) : Nat := Nat.find (existsLeast p v)
theorem least_spec (p : Input) (v : Fin p.1) :
    least p v < p.1 ∧ related p v.val (least p v) := by
  classical
  exact Nat.find_spec (existsLeast p v)
theorem least_le (p : Input) (v : Fin p.1) (r : Fin p.1)
    (h : related p v.val r.val) : least p v ≤ r.val := by
  classical
  exact Nat.find_min' (existsLeast p v) ⟨r.isLt,h⟩
theorem least_rep (p : Input) (v : Fin p.1) : QuotientEmitter.representative p (least p v) := by
  rintro ⟨j, hj, hrel⟩
  have hr := least_spec p v
  have hjn : j < p.1 := hj.trans hr.1
  have reach := related_trans p v ⟨least p v, hr.1⟩ ⟨j,hjn⟩ hr.2 hrel
  exact (Nat.not_le_of_gt hj) (least_le p v ⟨j,hjn⟩ reach)
theorem least_unique (p : Input) (v r : Fin p.1) (rep : QuotientEmitter.representative p r.val)
    (hit : related p v.val r.val) : least p v = r.val := by
  apply Nat.le_antisymm (least_le p v r hit)
  by_contra h
  have hn : least p v < r.val := by omega
  have hh := least_spec p v
  exact rep ⟨least p v, hn, related_trans p r v ⟨least p v,hh.1⟩
    (related_symm p v r hit) hh.2⟩
theorem mem_representatives (p : Input) (r : Nat) :
    r ∈ QuotientEmitter.representatives p ↔ r < p.1 ∧ QuotientEmitter.representative p r := by
  classical
  simp [QuotientEmitter.representatives, repsBelow]
theorem least_mem (p : Input) (v : Fin p.1) : least p v ∈ QuotientEmitter.representatives p :=
  (mem_representatives p _).mpr ⟨(least_spec p v).1, least_rep p v⟩
theorem representatives_nodup (p : Input) : (QuotientEmitter.representatives p).Nodup :=
  List.Nodup.filter _ List.nodup_range
theorem num_classes_le (p : Input) : (QuotientEmitter.representatives p).length ≤ p.1 := by
  classical
  rw [QuotientEmitter.representatives, repsBelow]
  simpa only [List.length_range] using List.length_filter_le
    (fun v => decide (QuotientEmitter.representative p v)) (List.range p.1)
noncomputable def enum (p : Input) :
    Fin (QuotientEmitter.representatives p).length ≃ {r // r ∈ QuotientEmitter.representatives p} :=
  List.Nodup.getEquiv _ (representatives_nodup p)
noncomputable def classMap (p : Input) (v : Fin p.1) : Fin (QuotientEmitter.representatives p).length :=
  (enum p).symm ⟨least p v, least_mem p v⟩
theorem classMap_at (p : Input) (v : Fin p.1) :
    (enum p (classMap p v)).val = least p v := by
  simp [classMap]
theorem classMap_surj (p : Input) : Function.Surjective (classMap p) := by
  intro i
  let r := enum p i
  obtain ⟨hr, hrep⟩ := (mem_representatives p r.val).mp r.property
  let v : Fin p.1 := ⟨r.val,hr⟩
  have h := least_unique p v v hrep (related_refl p v)
  refine ⟨v, (enum p).injective (Subtype.ext ?_)⟩
  rw [classMap_at]
  exact h
theorem classMap_iff (p : Input) (v w : Fin p.1) :
    classMap p v = classMap p w ↔ related p v.val w.val := by
  constructor
  · intro h
    have hEq : least p v = least p w := by
      simpa only [classMap_at] using (congrArg (fun i => (enum p i).val) h)
    let r : Fin p.1 := ⟨least p v, (least_spec p v).1⟩
    have hv : related p v.val r.val := (least_spec p v).2
    have hw : related p w.val r.val := by simpa [r, hEq] using (least_spec p w).2
    exact related_trans p v r w hv (related_symm p w r hw)
  · intro h
    let r : Fin p.1 := ⟨least p w, (least_spec p w).1⟩
    have hv : related p v.val r.val := related_trans p v w r h (least_spec p w).2
    have same := least_unique p v r (least_rep p w) hv
    apply (enum p).injective
    apply Subtype.ext
    simpa only [classMap_at] using same
theorem related_enum_iff (p : Input) (v : Fin p.1) (i : Fin (QuotientEmitter.representatives p).length) :
    related p v.val (enum p i).val ↔ classMap p v = i := by
  constructor
  · intro h
    obtain ⟨hi,hRep⟩ := (mem_representatives p _).mp (enum p i).property
    have eq := least_unique p v ⟨(enum p i).val,hi⟩ hRep h
    apply (enum p).injective
    apply Subtype.ext
    simpa only [classMap_at] using eq
  · intro eq
    have hEq : least p v = (enum p i).val := by
      simpa only [classMap_at] using (congrArg (fun i => (enum p i).val) eq)
    rw [← hEq]
    exact (least_spec p v).2
theorem rank_eq_idx (p : Input) (r : Nat) (hr : r ∈ QuotientEmitter.representatives p) :
    rank p r = (QuotientEmitter.representatives p).idxOf r := by
  classical
  obtain ⟨hn, hp⟩ := (mem_representatives p r).mp hr
  have piece : repsBelow p (r + 1) = repsBelow p r ++ [r] := by
    simp [repsBelow, List.range_succ, hp]
  have pre : repsBelow p (r + 1) <+: QuotientEmitter.representatives p := by
    let t := p.1 - (r + 1)
    have ht : r + 1 + t = p.1 := by dsimp [t]; omega
    let keep := fun v => decide (QuotientEmitter.representative p v)
    let tail := (List.range t).map (r + 1 + ·)
    have ranges : List.range (r + 1) ++ tail = List.range p.1 := by
      dsimp [tail]
      rw [← List.range_add, ht]
    refine ⟨tail.filter keep, ?_⟩
    change (List.range (r + 1)).filter keep ++ tail.filter keep =
      (List.range p.1).filter keep
    rw [← List.filter_append, ranges]
  have inside : r ∈ repsBelow p (r + 1) := by rw [piece]; simp
  have first : r ∉ repsBelow p r := by simp [repsBelow]
  have ridx := pre.idxOf_eq_of_mem inside
  rw [piece, List.idxOf_append_of_notMem first] at ridx
  simpa [rank] using ridx
theorem classMap_val (p : Input) (v : Fin p.1) : (classMap p v).val = rank p (least p v) := by
  change (QuotientEmitter.representatives p).idxOf (least p v) = rank p (least p v)
  exact (rank_eq_idx p _ (least_mem p v)).symm
noncomputable def classVal (p : Input) (v : Nat) : Nat :=
  if h : v < p.1 then (classMap p ⟨v,h⟩).val else 0
theorem labels_eq_map (p : Input) : labels p = (List.range p.1).map (classVal p) := by
  classical
  rw [labels, ← list_flatMap_one]
  apply List.flatMap_congr
  intro v hv
  let vv : Fin p.1 := ⟨v, List.mem_range.mp hv⟩
  have hh := least_spec p vv
  rw [flatMap_single (representatives_nodup p) (least_mem p vv)]
  · rw [if_pos hh.2, classVal, dif_pos (List.mem_range.mp hv)]
    exact congrArg (fun j : Nat => [j]) (classMap_val p vv).symm
  · intro r hr ne
    have hrp := (mem_representatives p r).mp hr
    have nohit : ¬ related p v r := fun h => ne (least_unique p vv ⟨r,hrp.1⟩ hrp.2 h).symm
    simp [nohit]
theorem label_length (p : Input) : (labels p).length = p.1 := by simp [labels_eq_map]
theorem get_label (p : Input) (v : Fin p.1) :
    (labels p).getD v.val 0 = (classMap p v).val := by
  simp [labels_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.isLt, classVal, v.isLt]
theorem map_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]
open Classical in
theorem blocks_eq_matrix (p : Input) :
    blocks p = matrix (QuotientEmitter.representatives p).length (fun i j =>
      decide (quotientEdge p ((QuotientEmitter.representatives p).getD i 0) ((QuotientEmitter.representatives p).getD j 0))) := by
  let l := QuotientEmitter.representatives p
  let e (i j : Nat) := [decide (quotientEdge p i j)]
  have row (i : Nat) : (List.range l.length).flatMap (fun j => e i (l.getD j 0)) =
      l.flatMap (fun j => e i j) := by
    rw [← List.flatMap_map, map_range_getD]
  change l.flatMap (fun i => l.flatMap (e i)) =
    (List.range l.length).flatMap (fun i =>
      (List.range l.length).flatMap (fun j => e (l.getD i 0) (l.getD j 0)))
  simp only [row]
  let rowBits := fun i => l.flatMap (e i)
  change l.flatMap rowBits = (List.range l.length).flatMap (fun i => rowBits (l.getD i 0))
  calc
    _ = ((List.range l.length).map (fun i => l.getD i 0)).flatMap rowBits :=
      congrArg (fun xs => xs.flatMap rowBits) (map_range_getD l 0).symm
    _ = _ := by rw [List.flatMap_map]
theorem block_length (p : Input) : (blocks p).length = (QuotientEmitter.representatives p).length ^ 2 := by
  rw [blocks_eq_matrix, matrix_length, pow_two]
theorem get_block (p : Input) (i j : Fin (QuotientEmitter.representatives p).length) :
    read (QuotientEmitter.representatives p).length (blocks p) i.val j.val = true ↔
      PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.ImageAdj (classMap p) (adjacent p) i j := by
  classical
  rw [blocks_eq_matrix, read_matrix _ i.isLt j.isLt]
  simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  change quotientEdge p (enum p i).val (enum p j).val ↔
    PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.ImageAdj (classMap p) (adjacent p) i j
  constructor
  · rintro ⟨u, hu, v, hv, hui, hvj, edge⟩
    exact ⟨⟨u,hu⟩, ⟨v,hv⟩, (related_enum_iff p ⟨u,hu⟩ i).mp hui,
      (related_enum_iff p ⟨v,hv⟩ j).mp hvj, edge⟩
  · rintro ⟨u, v, hui, hvj, edge⟩
    exact ⟨u.val, u.isLt, v.val, v.isLt, (related_enum_iff p u i).mpr hui,
      (related_enum_iff p v j).mpr hvj, edge⟩
end Pack.Pnp77452.QuotientEmitterProperties
end

section
namespace Pack.Pnp77452.EmitterSpec
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EncodingLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.MatrixLoops PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientMatrix
open PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitterProperties
theorem adjacent_symmetric (p : Input) : Symmetric (adjacent p) := by
  intro i j h
  exact (adj_symmetric p j.val i.val).trans h
open Classical in
theorem rawReduce_spec (p : Input) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let ans := rawReduce p
    let q := ans.1
    let edge (i j : Fin q) := ans.2.1.getD (i.val*q+j.val) false = true
    q ≤ p.1 ∧ ans.2.1.length = q*q ∧ ans.2.2.length = p.1 ∧
    (∃ f : Fin p.1 → Fin q, Function.Surjective f ∧
      (∀ v, (f v).val = ans.2.2.getD v.val 0) ∧
      (∀ u v, f u = f v ↔ Relation.EqvGen (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) u v) ∧
      (∀ i j, edge i j ↔ PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.ImageAdj f (adjacent p) i j) ∧
      (∀ g : Fin p.1 → Fin 3, PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Proper (adjacent p) g ↔
        ∃ h : Fin q → Fin 3, PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Proper edge h ∧ ∀ v, g v = h (f v))) ∧
    ∀ (m h : ℕ) (D : Finset (Fin p.1)) (z : Fin p.1 → Fin 3),
      3*h < 2*m →
      (∀ i, m ≤ ((Finset.univ \ D).filter (fun v => z v = i)).card) →
      (∀ v ∈ Finset.univ \ D,
        ((Finset.univ \ D).filter (fun u => z u ≠ z v ∧ ¬adjacent p u v)).card ≤ h) →
      q ≤ D.card + 3 * (4*m^2 / ((2*m-h)*(2*m-3*h))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  have onto := classMap_surj p
  have fibers (u v : Fin p.1) :
      classMap p u = classMap p v ↔ Relation.EqvGen (PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint (adjacent p)) u v :=
    (classMap_iff p u v).trans (related_iff p u v)
  refine ⟨num_classes_le p, by simpa only [rawReduce, pow_two] using block_length p,
    label_length p, ?_, ?_⟩
  · refine ⟨classMap p, onto, fun v => (get_label p v).symm, fibers, get_block p, ?_⟩
    intro g
    let edge : Fin (QuotientEmitter.representatives p).length → Fin (QuotientEmitter.representatives p).length → Prop :=
      fun i j => read (QuotientEmitter.representatives p).length (blocks p) i.val j.val = true
    have edges : edge = PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.ImageAdj (classMap p) (adjacent p) := by
      funext i j
      exact propext (get_block p i j)
    change PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Proper (adjacent p) g ↔
      ∃ h, PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Proper edge h ∧ ∀ v, g v = h (classMap p v)
    rw [edges]
    exact PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.proper_iff_lift onto fibers g
  · intro m h D z margin enough missing
    have packed := @PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.quotient_packing (Fin p.1)
      (Fin (QuotientEmitter.representatives p).length)
      (fun a b => Classical.propDecidable (a = b)) inferInstance
      inferInstance inferInstance (adjacent p)
      (fun a b => Classical.propDecidable (adjacent p a b))
      (adjacent_symmetric p) (classMap p) onto
      (fun u v hit => (fibers u v).mpr (Relation.EqvGen.rel _ _ hit)) D z m h margin
    have result := packed (by
      intro i
      convert enough i using 4 <;> exact Subsingleton.elim _ _) (by
      intro v hv
      convert missing v hv using 4 <;> exact Subsingleton.elim _ _)
    simpa only [rawReduce, Fintype.card_fin] using result
theorem posted_adjacency (n : Nat) (x : Bits) :
    adjacent (n,x) = (fun u v : Fin n =>
      let a := min u.val v.val
      let j := max u.val v.val
      u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (j-a-1)) false = true) := by
  funext u v
  apply propext
  unfold adjacent
  rw [adj_iff]
  simp only [index]
  exact and_congr_left' ⟨fun h e => h (congrArg Fin.val e), fun h e => h (Fin.ext e)⟩
end Pack.Pnp77452.EmitterSpec
end

end PEqualNP.Outside.L_meta_77452

theorem PEqualNP.Outside.L_meta_77452 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let code := PEqualNP.CircuitLowerBounds.encodeNat
let enc := fun p : Nat × List Bool => code p.1 ++ p.2
let out := fun p : Nat × List Bool × List Nat =>
  code p.1 ++ p.2.1 ++ p.2.2.flatMap code
∃ reduce : Nat × List Bool → Nat × List Bool × List Nat,
  PEqualNP.Library.ComputableInPolyTime enc out reduce ∧
  ∀ (n : Nat) (x : List Bool), x.length = Nat.choose n 2 →
    let ans := reduce (n,x)
    let q := ans.1
    let adj := fun (u v : Fin n) =>
      let a := min u.val v.val
      let j := max u.val v.val
      u ≠ v ∧ x.getD (a*(2*n-a-1)/2 + (j-a-1)) false = true
    let edge := fun (i j : Fin q) => ans.2.1.getD (i.val*q+j.val) false = true
    let joint := fun (u v : Fin n) =>
      ∃ a b, adj a b ∧ adj u a ∧ adj u b ∧ adj v a ∧ adj v b
    let V := (Finset.univ : Finset (Fin n))
    q ≤ n ∧ ans.2.1.length = q*q ∧ ans.2.2.length = n ∧
    (∃ p : Fin n → Fin q, Function.Surjective p ∧
      (∀ v, (p v).val = ans.2.2.getD v.val 0) ∧
      (∀ u v, p u = p v ↔ Relation.EqvGen joint u v) ∧
      (∀ i j, edge i j ↔ ∃ u v, p u = i ∧ p v = j ∧ adj u v) ∧
      (∀ f : Fin n → Fin 3,
        (∀ u v, adj u v → f u ≠ f v) ↔
        ∃ g : Fin q → Fin 3, (∀ i j, edge i j → g i ≠ g j) ∧ ∀ v, f v = g (p v))) ∧
    ∀ (m h : Nat) (D : Finset (Fin n)) (z : Fin n → Fin 3),
      3*h < 2*m →
      (∀ i, m ≤ ((V \ D).filter (fun v => z v = i)).card) →
      (∀ v ∈ V \ D, ((V \ D).filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ h) →
      q ≤ D.card + 3 * (4*m^2 / ((2*m-h)*(2*m-3*h)))) := by
  classical
  dsimp only
  refine ⟨PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter.reduce, PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter.reduce_polyTime, ?_⟩
  intro n x hx
  have spec := PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EmitterSpec.rawReduce_spec (n,x)
  rw [PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.EmitterSpec.posted_adjacency] at spec
  dsimp only at spec
  generalize ha : PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter.reduce (n,x) = ans
  rw [PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.QuotientEmitter.reduce_valid (n,x) hx] at ha
  subst ans
  unfold PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Proper PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.ImageAdj PEqualNP.Outside.L_meta_77452.Pack.Pnp77452.Joint at spec
  exact spec
