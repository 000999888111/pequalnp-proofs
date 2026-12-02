import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents
import Mathlib

namespace PEqualNP.Outside.L_lib_2549_aux.Nec
open PEqualNP.CircuitLowerBounds

inductive Expr
  | lit (key : Nat) (sign : Bool)
  | and (l r : Expr)
  | or (l r : Expr)

def Expr.eval : Expr → (Nat → Bool) → Bool
  | .lit k sign, x => if sign then x k else !x k
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

def occurrences (i : Nat) : Expr → ℕ
  | .lit k _ => if k = i then 1 else 0
  | .and p q => occurrences i p + occurrences i q
  | .or p q => occurrences i p + occurrences i q

def hasPair (i j : Nat) (p : Expr) : Prop :=
  0 < occurrences i p ∨ 0 < occurrences j p

def pairInput (i j : Nat) (base : Nat → Bool) (a b : Bool) (k : Nat) : Bool :=
  if k = i then a else if k = j then b else base k

def pairValue (i j : Nat) (base : Nat → Bool) (p : Expr) :
    Bool → Bool → Bool :=
  fun a b => p.eval (pairInput i j base a b)

def binOp (conj : Bool) (a b : Bool) : Bool :=
  if conj then a && b else a || b

noncomputable def combine (conj : Bool) (i j : Nat) (p q : Expr)
    (P Q : Bool → Bool → Bool) : Bool → Bool → Bool := by
  classical
  exact if hasPair i j p then
    if hasPair i j q then fun a b => binOp conj (P a b) (Q a b) else P
    else Q

noncomputable def pairKernel (i j : Nat) : Expr → Bool → Bool → Bool
  | .lit k sign => fun a b =>
    let bit := if k = i then a else if k = j then b else false
    if sign then bit else !bit
  | .and p q => combine true i j p q (pairKernel i j p) (pairKernel i j q)
  | .or p q => combine false i j p q (pairKernel i j p) (pairKernel i j q)

theorem eval_agree (p : Expr) {x y : Nat → Bool}
    (h : ∀ k, 0 < occurrences k p → x k = y k) : p.eval x = p.eval y := by
  induction p with
  | lit k s =>
    have e := h k (by simp [occurrences])
    simp [Expr.eval, e]
  | and p q ihp ihq =>
    simp only [Expr.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]
  | or p q ihp ihq =>
    simp only [Expr.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]

private theorem absent_left {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : occurrences i p = 0) (a a' b : Bool) :
    pairValue i j base p a b = pairValue i j base p a' b := by
  apply eval_agree
  intro k hk
  have ne : k ≠ i := by rintro rfl; omega
  simp [pairInput, ne]

private theorem absent_right {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : occurrences j p = 0) (a b b' : Bool) :
    pairValue i j base p a b = pairValue i j base p a b' := by
  apply eval_agree
  intro k hk
  have ne : k ≠ j := by rintro rfl; omega
  simp [pairInput, ne]

def changes (f : Bool → Bool → Bool) : Prop :=
  ∃ b, f false b ≠ f true b

private theorem changes_left {op : Bool → Bool → Bool} {P Q : Bool → Bool → Bool}
    (h : changes fun a b => op (P a b) (Q a b))
    (hQ : ∀ b, Q false b = Q true b) : changes P := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun hp => hb (by
    change op (P false b) (Q false b) = op (P true b) (Q true b)
    rw [hp, hQ])⟩

private theorem changes_right {op : Bool → Bool → Bool} {P Q : Bool → Bool → Bool}
    (h : changes fun a b => op (P a b) (Q a b))
    (hP : ∀ b, P false b = P true b) : changes Q := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun hq => hb (by
    change op (P false b) (Q false b) = op (P true b) (Q true b)
    rw [hq, hP])⟩

private theorem constant_pair {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : ¬ hasPair i j p) (a b : Bool) :
    pairValue i j base p a b = pairValue i j base p false false := by
  have hi : occurrences i p = 0 := by
    by_contra e
    exact h (Or.inl (by omega))
  have hj : occurrences j p = 0 := by
    by_contra e
    exact h (Or.inr (by omega))
  exact (absent_left hi a false b).trans (absent_right hj false b false)

private theorem neutral_right (conj c : Bool) (P : Bool → Bool → Bool)
    (h : ∃ a b a' b', binOp conj (P a b) c ≠ binOp conj (P a' b') c) :
    ∀ a b, binOp conj (P a b) c = P a b := by
  cases conj <;> cases c <;> simp [binOp] at h ⊢

private theorem bin_comm (conj a b : Bool) : binOp conj a b = binOp conj b a := by
  cases conj <;> cases a <;> cases b <;> rfl

private theorem combine_stable (i j : Nat) (base : Nat → Bool)
    (conj : Bool) (p q : Expr)
    (hi : occurrences i p + occurrences i q ≤ 1)
    (hj : occurrences j p + occurrences j q ≤ 1)
    (present : hasPair i j p ∨ hasPair i j q)
    (dep_i : 0 < occurrences i p + occurrences i q →
      changes fun a b => binOp conj (pairValue i j base p a b) (pairValue i j base q a b))
    (dep_j : 0 < occurrences j p + occurrences j q →
      changes fun b a => binOp conj (pairValue i j base p a b) (pairValue i j base q a b))
    (ihp : occurrences i p ≤ 1 → occurrences j p ≤ 1 → hasPair i j p →
      (0 < occurrences i p → changes (pairValue i j base p)) →
      (0 < occurrences j p → changes fun b a => pairValue i j base p a b) →
      ∀ a b, pairValue i j base p a b = pairKernel i j p a b)
    (ihq : occurrences i q ≤ 1 → occurrences j q ≤ 1 → hasPair i j q →
      (0 < occurrences i q → changes (pairValue i j base q)) →
      (0 < occurrences j q → changes fun b a => pairValue i j base q a b) →
      ∀ a b, pairValue i j base q a b = pairKernel i j q a b)
    (a b : Bool) :
    binOp conj (pairValue i j base p a b) (pairValue i j base q a b) =
      combine conj i j p q (pairKernel i j p) (pairKernel i j q) a b := by
  classical
  have pl : hasPair i j p → ∀ a b, pairValue i j base p a b = pairKernel i j p a b := by
    intro hp
    apply ihp (by omega) (by omega) hp
    · intro h
      exact changes_left (dep_i (by omega)) (fun b => absent_left (by omega) false true b)
    · intro h
      exact changes_left (dep_j (by omega)) (fun a => absent_right (by omega) a false true)
  have ql : hasPair i j q → ∀ a b, pairValue i j base q a b = pairKernel i j q a b := by
    intro hq
    apply ihq (by omega) (by omega) hq
    · intro h
      exact changes_right (dep_i (by omega)) (fun b => absent_left (by omega) false true b)
    · intro h
      exact changes_right (dep_j (by omega)) (fun a => absent_right (by omega) a false true)
  have nonconst : ∃ a b a' b',
      binOp conj (pairValue i j base p a b) (pairValue i j base q a b) ≠
        binOp conj (pairValue i j base p a' b') (pairValue i j base q a' b') := by
    unfold hasPair at present
    rcases present with (h | h) | (h | h)
    · obtain ⟨b, h⟩ := dep_i (by omega)
      exact ⟨false, b, true, b, h⟩
    · obtain ⟨a, h⟩ := dep_j (by omega)
      exact ⟨a, false, a, true, h⟩
    · obtain ⟨b, h⟩ := dep_i (by omega)
      exact ⟨false, b, true, b, h⟩
    · obtain ⟨a, h⟩ := dep_j (by omega)
      exact ⟨a, false, a, true, h⟩
  by_cases hp : hasPair i j p
  · by_cases hq : hasPair i j q
    · simp [combine, hp, hq, pl hp, ql hq]
    · rw [constant_pair hq a b]
      have hn := nonconst
      simp_rw [constant_pair hq] at hn
      rw [neutral_right conj _ _ hn a b, pl hp]
      simp [combine, hp, hq]
  · have hq := present.resolve_left hp
    rw [constant_pair hp a b, bin_comm]
    have hn := nonconst
    simp_rw [constant_pair hp, bin_comm conj (pairValue i j base p false false)] at hn
    rw [neutral_right conj _ _ hn a b, ql hq]
    simp [combine, hp]

private theorem stable_pair (i j : Nat) (base : Nat → Bool) (p : Expr)
    (hi : occurrences i p ≤ 1) (hj : occurrences j p ≤ 1) (present : hasPair i j p)
    (dep_i : 0 < occurrences i p → changes (pairValue i j base p))
    (dep_j : 0 < occurrences j p → changes fun b a => pairValue i j base p a b) :
    ∀ a b, pairValue i j base p a b = pairKernel i j p a b := by
  induction p with
  | lit k s =>
    intro a b
    by_cases hki : k = i
    · simp [pairValue, pairKernel, Expr.eval, pairInput, hki]
    · have hkj : k = j := by
        by_contra h
        simp [hasPair, occurrences, hki, h] at present
      simp [pairValue, pairKernel, Expr.eval, pairInput, hkj]
  | and p q ihp ihq =>
    have present' : hasPair i j p ∨ hasPair i j q := by
      unfold hasPair at *
      simp only [occurrences] at present
      omega
    exact combine_stable i j base true p q hi hj present' dep_i dep_j ihp ihq
  | or p q ihp ihq =>
    have present' : hasPair i j p ∨ hasPair i j q := by
      unfold hasPair at *
      simp only [occurrences] at present
      omega
    exact combine_stable i j base false p q hi hj present' dep_i dep_j ihp ihq

-- A formula that reads each selected variable once cannot induce both AND and OR
-- by varying the other inputs and postprocessing its one output bit.
theorem fixed_pair_invariant (i j : Nat) (p : Expr)
    (hi : occurrences i p ≤ 1) (hj : occurrences j p ≤ 1)
    (baseA baseO : Nat → Bool) (outerA outerO : Bool → Bool)
    (hA : ∀ a b, outerA (pairValue i j baseA p a b) = (a && b))
    (hO : ∀ a b, outerO (pairValue i j baseO p a b) = (a || b)) : False := by
  have depAi : changes (pairValue i j baseA p) := by
    refine ⟨true, fun h => ?_⟩
    have e := congrArg outerA h
    rw [hA, hA] at e
    cases e
  have depAj : changes fun b a => pairValue i j baseA p a b := by
    refine ⟨true, fun h => ?_⟩
    have e := congrArg outerA h
    rw [hA, hA] at e
    cases e
  have depOi : changes (pairValue i j baseO p) := by
    refine ⟨false, fun h => ?_⟩
    have e := congrArg outerO h
    rw [hO, hO] at e
    cases e
  have depOj : changes fun b a => pairValue i j baseO p a b := by
    refine ⟨false, fun h => ?_⟩
    have e := congrArg outerO h
    rw [hO, hO] at e
    cases e
  have present : hasPair i j p := by
    left
    by_contra! h
    obtain ⟨b, hb⟩ := depAi
    exact hb (absent_left (by omega) false true b)
  have stableA := stable_pair i j baseA p hi hj present (fun _ => depAi) (fun _ => depAj)
  have stableO := stable_pair i j baseO p hi hj present (fun _ => depOi) (fun _ => depOj)
  simp_rw [stableA] at hA
  simp_rw [stableO] at hO
  have ne : pairKernel i j p false false ≠ pairKernel i j p false true := by
    intro e
    have f := congrArg outerO e
    rw [hO, hO] at f
    cases f
  have zeros := hA false false
  have other := hA false true
  have one := hA true true
  cases hk : pairKernel i j p false false <;>
    cases hl : pairKernel i j p false true <;>
    cases hm : pairKernel i j p true true <;>
    simp_all
def upd (s : Nat → Bool) (k : Nat) (v : Bool) (i : Nat) := if i = k then v else s i

def Expr.sub (f : Expr) (k : Nat) (e : Expr) : Expr :=
  match f with
  | .lit i s => if i = k then e else .lit i s
  | .and l r => .and (l.sub k e) (r.sub k e)
  | .or l r => .or (l.sub k e) (r.sub k e)

def Pos : Expr → Prop
  | .lit _ s => s = true
  | .and a b | .or a b => Pos a ∧ Pos b

theorem sub_eval (k : Nat) (e f : Expr) (x : Nat → Bool) (h : Pos f) :
    (f.sub k e).eval x = f.eval (upd x k (e.eval x)) := by
  induction f with
  | lit i s => change s = true at h; subst s; by_cases hi : i = k <;> simp [Expr.sub,Expr.eval,upd,hi]
  | and a b ia ib => simp [Expr.sub, Expr.eval, ia h.1, ib h.2]
  | or a b ia ib => simp [Expr.sub, Expr.eval, ia h.1, ib h.2]

theorem sub_pos {k : Nat} {e f : Expr} (he : Pos e) (hf : Pos f) : Pos (f.sub k e) := by
  induction f with
  | lit i s => by_cases hi : i = k <;> simp [Expr.sub,hi,he,hf]
  | and a b ia ib => exact ⟨ia hf.1,ib hf.2⟩
  | or a b ia ib => exact ⟨ia hf.1,ib hf.2⟩

theorem sub_occ (key k : Nat) (e f : Expr) :
    occurrences key (f.sub k e) = (if key = k then 0 else occurrences key f) +
      occurrences k f * occurrences key e := by
  induction f with
  | lit i s => by_cases h : i = k <;> by_cases h' : key = k <;> simp_all [Expr.sub,occurrences,eq_comm]
  | and a b ia ib => simp only [Expr.sub,occurrences,ia,ib]; split <;> ring
  | or a b ia ib => simp only [Expr.sub,occurrences,ia,ib]; split <;> ring

inductive Tape
  | done (f : Expr)
  | bind (key : Nat) (f : Expr) (tail : Tape)

def Tape.run : Tape → (Nat → Bool) → Bool
  | .done f, x => f.eval x
  | .bind k f t, x => t.run (upd x k (f.eval x))

def Tape.terms : Tape → List Expr
  | .done e => [e]
  | .bind _ e t => e :: t.terms

def Tape.occ (i : Nat) : Tape → Nat
  | .done e => occurrences i e
  | .bind _ e t => occurrences i e + t.occ i

def Tape.sub (k : Nat) (e : Expr) : Tape → Tape
  | .done a => .done (a.sub k e)
  | .bind w a t => .bind w (a.sub k e) (t.sub k e)

def Tape.safe (n : Nat) : Tape → Prop
  | .done f => Pos f
  | .bind w f t => n ≤ w ∧ Pos f ∧ t.safe n

theorem tape_occ_sub (i k : Nat) (e : Expr) (t : Tape) :
    (t.sub k e).occ i = (if i = k then 0 else t.occ i) + t.occ k * occurrences i e := by
  induction t with
  | done a => exact sub_occ i k e a
  | bind w a t ih => simp only [Tape.sub,Tape.occ,sub_occ,ih]; split <;> ring

theorem tape_sub_len (k : Nat) (e : Expr) (t : Tape) : (t.sub k e).terms.length = t.terms.length := by
  induction t <;> simp_all [Tape.sub,Tape.terms]

theorem tape_safe_weaken {a b : Nat} (h : a ≤ b) (t : Tape) (ht : t.safe b) : t.safe a := by
  induction t with
  | done e => exact ht
  | bind w f t ih => exact ⟨h.trans ht.1, ht.2.1, ih ht.2.2⟩

theorem tape_sub_safe {k n : Nat} {e : Expr} (he : Pos e) (t : Tape) (ht : t.safe n) :
    (t.sub k e).safe n := by
  induction t with
  | done a => exact sub_pos he ht
  | bind w f t ih => exact ⟨ht.1,sub_pos he ht.2.1,ih ht.2.2⟩

theorem tape_sub_run (k : Nat) (e : Expr) (t : Tape) (ht : t.safe (k+1))
    (early : ∀ i, 0 < occurrences i e → i < k) (x : Nat → Bool) :
    (t.sub k e).run x = t.run (upd x k (e.eval x)) := by
  induction t generalizing x with
  | done f => exact sub_eval k e f x ht
  | bind w f t ih =>
    simp only [Tape.run,Tape.sub,ih ht.2.2,sub_eval k e f x ht.2.1]
    congr 1
    have hw := ht.1
    have ee (b : Bool) : e.eval (upd x w b) = e.eval x := by
      apply eval_agree
      intro i hi
      have := early i hi
      simp [upd,show i ≠ w by omega]
    rw [ee]
    funext j
    by_cases hj : j = w <;> by_cases hk : j = k <;> simp_all [upd]
def pins (gs : List Gate) (out : Nat) := gs.flatMap Gate.inputs ++ [out]

def shape (k : Nat) (g : Gate) : Prop := ∃ a b, a < k ∧ b < k ∧ g.inputs = [a,b] ∧
  (g.op = .and ∨ g.op = .or)

def gatesOK (k : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => shape k g ∧ gatesOK (k+1) gs

def gateExpr (g : Gate) : Expr :=
  match g.inputs with
  | [a,b] => match g.op with
    | .and => .and (.lit a true) (.lit b true)
    | _ => .or (.lit a true) (.lit b true)
  | _ => .lit 0 true

theorem gateFacts {k : Nat} {g : Gate} (h : shape k g) :
    Pos (gateExpr g) ∧ (∀ i, occurrences i (gateExpr g) = g.inputs.count i) ∧
    (∀ i, 0 < occurrences i (gateExpr g) → i < k) ∧
    (∀ x, (gateExpr g).eval x = g.op.eval (g.inputs.map x)) := by
  obtain ⟨a,b,ha,hb,hg, hop | hop⟩ := h <;> simp only [gateExpr,hg,hop,Pos,occurrences,Expr.eval]
  all_goals
    refine ⟨by trivial,?_,?_,?_⟩
    · intro i; by_cases h : a = i <;> by_cases h' : b = i <;> simp_all [List.count_cons,beq_iff_eq,eq_comm]
    · intro i; by_cases h : a = i <;> by_cases h' : b = i <;> simp_all
    · intro x; simp [GateOp.eval]

-- Keep a separate binding for each shared gate. Inline every other gate.
def norm (cut : Nat → Bool) (out : Nat) (k : Nat) : List Gate → Tape
  | [] => .done (.lit out true)
  | g :: gs =>
    let t := norm cut out (k+1) gs
    if cut k then .bind k (gateExpr g) t else t.sub k (gateExpr g)

theorem norm_safe (cut : Nat → Bool) (out k : Nat) (gs : List Gate) (h : gatesOK k gs) :
    (norm cut out k gs).safe k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    have ht := tape_safe_weaken (Nat.le_succ k) _ (ih _ h.2)
    have hg := (gateFacts h.1).1
    simp only [norm]
    split
    · exact ⟨le_rfl,hg,ht⟩
    · exact tape_sub_safe hg _ ht

def runG (out k : Nat) : List Gate → (Nat → Bool) → Bool
  | [], x => x out
  | g :: gs, x => runG out (k+1) gs (upd x k (g.op.eval (g.inputs.map x)))

theorem norm_run (cut : Nat → Bool) (out k : Nat) (gs : List Gate) (h : gatesOK k gs)
    (x : Nat → Bool) : (norm cut out k gs).run x = runG out k gs x := by
  induction gs generalizing k x with
  | nil => rfl
  | cons g gs ih =>
    have hf := gateFacts h.1
    simp only [norm,runG]
    split
    · simp only [Tape.run,hf.2.2.2,ih _ h.2]
    · rw [tape_sub_run _ _ _ (norm_safe _ _ _ _ h.2) hf.2.2.1,hf.2.2.2,ih _ h.2]

theorem norm_occ (cut : Nat → Bool) (out k : Nat) (gs : List Gate) (h : gatesOK k gs)
    (bounded : ∀ i, cut i = false → (pins gs out).count i ≤ 1) (i : Nat) :
    (norm cut out k gs).occ i ≤ (pins gs out).count i := by
  induction gs generalizing k i with
  | nil => by_cases hi : out = i <;> simp_all [norm,Tape.occ,occurrences,pins,List.count_cons]
  | cons g gs ih =>
    have cnt (j : Nat) : (pins (g :: gs) out).count j = g.inputs.count j + (pins gs out).count j := by
      simp [pins,List.append_assoc,List.count_append,Nat.add_assoc]
    have rest (j : Nat) (hj : cut j = false) := (Nat.le_add_left ((pins gs out).count j) _).trans ((cnt j) ▸ bounded j hj)
    have hi := ih (k+1) h.2 rest i
    have ge := (gateFacts h.1).2.1 i
    rw [cnt]
    simp only [norm]
    split
    · simp only [Tape.occ,ge]; omega
    · rename_i hcut
      have hk : cut k = false := Bool.eq_false_iff.mpr hcut
      have hkt := ih (k+1) h.2 rest k
      have small : (norm cut out (k+1) gs).occ k ≤ 1 := hkt.trans (rest k hk)
      rw [tape_occ_sub,ge]
      have prod := Nat.mul_le_mul_right (g.inputs.count i) small
      simp only [one_mul] at prod
      split <;> omega

theorem norm_len (cut : Nat → Bool) (out k : Nat) (gs : List Gate) :
    (norm cut out k gs).terms.length = 1 + ∑ j ∈ Finset.range gs.length, (if cut (k+j) then 1 else 0) := by
  induction gs generalizing k with
  | nil => simp [norm,Tape.terms]
  | cons g gs ih =>
    simp only [List.length_cons,Finset.sum_range_succ',Nat.add_zero,norm]
    have h := ih (k+1)
    have shift : (∑ i ∈ Finset.range gs.length, if cut (k+(i+1)) then 1 else 0) =
        (∑ i ∈ Finset.range gs.length, if cut ((k+1)+i) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show k+(i+1) = (k+1)+i by omega]
    rw [shift]
    split <;> rename_i hh
    · simp [Tape.terms,h,hh] <;> omega
    · simp [tape_sub_len,h,hh]
-- Assign each input to its first formula occurrence, defaulting to the output.
def owner (i : Nat) : Tape → Nat
  | .done _ => 0
  | .bind _ e t => if occurrences i e = 0 then owner i t + 1 else 0

theorem owner_lt (i : Nat) (t : Tape) : owner i t < t.terms.length := by
  induction t with
  | done e => simp [owner,Tape.terms]
  | bind w e t ih => simp only [owner,Tape.terms,List.length_cons]; split <;> omega

theorem run_agree (t : Tape) (x y : Nat → Bool)
    (h : ∀ i, 0 < t.occ i → x i = y i) : t.run x = t.run y := by
  induction t generalizing x y with
  | done e => exact eval_agree e h
  | bind w e t ih =>
    have he : e.eval x = e.eval y := eval_agree e (fun i hi => h i (by simp only [Tape.occ];omega))
    apply ih
    intro i hi
    by_cases hw : i = w <;> simp [upd,hw,he,h i (by simp only [Tape.occ];omega)]

theorem clash {k i j : Nat} (hi : i < k) (hj : j < k) (t : Tape) (ht : t.safe k)
    (ci : t.occ i ≤ 1) (cj : t.occ j ≤ 1) (eq : owner i t = owner j t)
    (baseA baseO : Nat → Bool)
    (ha : ∀ a b, t.run (pairInput i j baseA a b) = (a && b))
    (ho : ∀ a b, t.run (pairInput i j baseO a b) = (a || b)) : False := by
  induction t generalizing baseA baseO with
  | done e => exact fixed_pair_invariant i j e ci cj baseA baseO id id ha ho
  | bind w e t ih =>
    have hw := ht.1
    have hwi : w ≠ i := by omega
    have hwj : w ≠ j := by omega
    simp only [Tape.occ] at ci cj
    by_cases ei : occurrences i e = 0
    · have ej : occurrences j e = 0 := by
        by_contra hn
        simp [owner,ei,hn] at eq
      have same := (Nat.add_right_cancel (by simpa only [owner,if_pos ei,if_pos ej] using eq) : owner i t = owner j t)
      have commute (base : Nat → Bool) (a b : Bool) :
          upd (pairInput i j base a b) w (e.eval (pairInput i j base a b)) =
          pairInput i j (upd base w (e.eval base)) a b := by
        have stable : e.eval (pairInput i j base a b) = e.eval base := by
          apply eval_agree
          intro v hv
          have vi : v ≠ i := by rintro rfl;omega
          have vj : v ≠ j := by rintro rfl;omega
          simp [pairInput,vi,vj]
        funext v
        rw [stable]
        by_cases vi : v = i <;> by_cases vj : v = j <;> by_cases vw : v = w <;> simp_all [pairInput,upd]
      simp only [Tape.run,commute] at ha ho
      exact ih ht.2.2 (by omega) (by omega) same _ _ ha ho
    · have ej : occurrences j e ≠ 0 := by
        intro hn
        simp [owner,ei,hn] at eq
      have factor (base : Nat → Bool) (a b : Bool) :
          t.run (upd (pairInput i j base a b) w (e.eval (pairInput i j base a b))) =
          t.run (upd base w (e.eval (pairInput i j base a b))) := by
        apply run_agree
        intro v hv
        have vi : v ≠ i := by rintro rfl;omega
        have vj : v ≠ j := by rintro rfl;omega
        simp [upd,pairInput,vi,vj]
      simp only [Tape.run,factor] at ha ho
      exact fixed_pair_invariant i j e (by omega) (by omega) baseA baseO
        (fun v => t.run (upd baseA w v)) (fun v => t.run (upd baseO w v)) ha ho

theorem countCuts {p k : Nat} (rows : Fin p → Nat) (hr : ∀ z, rows z < k)
    (t : Tape) (ht : t.safe k) (hc : ∀ z, t.occ (rows z) ≤ 1)
    (probes : ∀ u v : Fin p, u ≠ v → ∃ A O : Nat → Bool,
      (∀ a b, t.run (pairInput (rows u) (rows v) A a b) = (a && b)) ∧
      (∀ a b, t.run (pairInput (rows u) (rows v) O a b) = (a || b))) : p ≤ t.terms.length := by
  let f (z : Fin p) : Fin t.terms.length := ⟨owner (rows z) t,owner_lt _ _⟩
  have inj : Function.Injective f := by
    intro u v he
    by_contra hne
    obtain ⟨A,O,ha,ho⟩ := probes u v hne
    exact clash (hr u) (hr v) t ht (hc u) (hc v) (congrArg Fin.val he) A O ha ho
  simpa using Fintype.card_le_of_injective f inj
def phys (gs : List Gate) (out a b : Nat) : Prop :=
  (pins gs out).count a = 1 ∧ (pins gs out).count b = 1 ∧
  ∃ g ∈ gs, g.op = GateOp.or ∧ (g.inputs = [a,b] ∨ g.inputs = [b,a])

theorem one_reader {gs : List Gate} {a : Nat} {g h : Gate}
    (cnt : (gs.flatMap Gate.inputs).count a ≤ 1) (hg : g ∈ gs) (hh : h ∈ gs)
    (ga : a ∈ g.inputs) (ha : a ∈ h.inputs) : g = h := by
  induction gs with
  | nil => simp at hg
  | cons u us ih =>
    simp only [List.flatMap_cons,List.count_append] at cnt
    rcases List.mem_cons.mp hg with eg | tg
    · rcases List.mem_cons.mp hh with eh | th
      · exact eg.trans eh.symm
      · subst g
        have c := List.count_pos_iff.mpr ga
        have d := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨h,th,ha⟩ : a ∈ us.flatMap Gate.inputs)
        omega
    · rcases List.mem_cons.mp hh with eh | th
      · subst h
        have c := List.count_pos_iff.mpr ha
        have d := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨g,tg,ga⟩ : a ∈ us.flatMap Gate.inputs)
        omega
      · exact ih (by omega) tg th

theorem phys_props {gs : List Gate} {out a b : Nat} (hp : phys gs out a b) :
    out ≠ a ∧ out ≠ b ∧ ∀ g ∈ gs, a ∈ g.inputs ∨ b ∈ g.inputs →
      g.op = GateOp.or ∧ (g.inputs = [a,b] ∨ g.inputs = [b,a]) := by
  obtain ⟨ca,cb,h,hh,op,xy⟩ := hp
  have aa : a ∈ h.inputs := by rcases xy with z|z <;> simp [z]
  have bb : b ∈ h.inputs := by rcases xy with z|z <;> simp [z]
  have ax := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨h,hh,aa⟩ : a ∈ gs.flatMap Gate.inputs)
  have bx := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨h,hh,bb⟩ : b ∈ gs.flatMap Gate.inputs)
  simp only [pins,List.count_append] at ca cb
  refine ⟨?_,?_,?_⟩
  · rintro rfl; simp at ca; omega
  · rintro rfl; simp at cb; omega
  · intro g hg read
    have eq : g = h := by rcases read with r|r; exact one_reader (by omega) hg hh r aa; exact one_reader (by omega) hg hh r bb
    simpa [eq] using And.intro op xy

def same {p : Nat} (row col : Fin p → Nat) (x y : Nat → Bool) : Prop :=
    (∀ i, (x (row i) || x (col i)) = (y (row i) || y (col i))) ∧
    (∀ w, (∀ i, w ≠ row i ∧ w ≠ col i) → x w = y w)

-- Reassigning bits inside a private OR pair preserves every subsequent gate value.
theorem fold_same {p : Nat} (row col : Fin p → Nat) (out k : Nat) (gs : List Gate)
    (bound : ∀ i, row i < k ∧ col i < k)
    (outside : ∀ i, out ≠ row i ∧ out ≠ col i)
    (gates : ∀ g ∈ gs, ∀ i, row i ∈ g.inputs ∨ col i ∈ g.inputs →
      g.op = .or ∧ (g.inputs = [row i,col i] ∨ g.inputs = [col i,row i]))
    (x y : Nat → Bool) (agree : same row col x y) :
    runG out k gs x = runG out k gs y := by
  induction gs generalizing k x y with
  | nil => exact agree.2 _ outside
  | cons g gs ih =>
    have gate : g.op.eval (g.inputs.map x) = g.op.eval (g.inputs.map y) := by
      by_cases h : ∃ i, row i ∈ g.inputs ∨ col i ∈ g.inputs
      · obtain ⟨i,hi⟩ := h
        obtain ⟨op,e|e⟩ := gates g (by simp) i hi
        · simpa [op,e,GateOp.eval] using agree.1 i
        · simpa [op,e,GateOp.eval,Bool.or_comm] using agree.1 i
      · congr 1; apply List.map_congr_left
        intro w hw; apply agree.2; intro i
        constructor
        · rintro rfl; exact h ⟨i,Or.inl hw⟩
        · rintro rfl; exact h ⟨i,Or.inr hw⟩
    simp only [runG,gate]
    apply ih (k+1) (fun i => ⟨(bound i).1.trans_le (Nat.le_succ k),(bound i).2.trans_le (Nat.le_succ k)⟩)
      (fun z hz => gates z (by simp [hz]))
    constructor
    · intro i; have h := bound i
      simpa [upd,show row i ≠ k by omega,show col i ≠ k by omega] using agree.1 i
    · intro w hw; by_cases h : w = k <;> simp [upd,h,agree.2 w hw]
def bits (a b : Nat) (w : Nat) : Bool := decide (w = a ∨ w = b)

theorem makeProbes {p : Nat} (large : 3 ≤ p) (row : Fin p → Nat) (inj : Function.Injective row)
    (F : (Nat → Bool) → Bool) (mono : Monotone F)
    (table : ∀ i j, F (bits (row i) (row j)) = decide (i ≠ j))
    (i j : Fin p) (neq : i ≠ j) : ∃ A O : Nat → Bool,
      (∀ a b, F (pairInput (row i) (row j) A a b) = (a && b)) ∧
      (∀ a b, F (pairInput (row i) (row j) O a b) = (a || b)) := by
  classical
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin p, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have su : (Finset.univ : Finset (Fin p)) ⊆ {i,j} := by
      intro z _
      by_cases hz : z = i
      · simp [hz]
      · simp [h z hz]
    have hcard := Finset.card_le_card su
    have c := Finset.card_insert_le i ({j} : Finset (Fin p))
    simp at hcard c
    omega
  have rij := inj.ne neq
  have rki := inj.ne ki
  have rkj := inj.ne kj
  let pi := pairInput (row i) (row j)
  let A : Nat → Bool := fun _ => false
  let O : Nat → Bool := bits (row k) (row k)
  have ai : pi A true false = bits (row i) (row i) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> simp [pi,A,pairInput,bits,wi,wj,rij,Ne.symm rij]
  have aj : pi A false true = bits (row j) (row j) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> simp_all [pi,A,pairInput,bits]
  have aij : pi A true true = bits (row i) (row j) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> simp_all [pi,A,pairInput,bits]
  have aempty : pi A false false ≤ bits (row i) (row i) := by
    intro w; simp [pi,A,pairInput]
  have ok : pi O false false = bits (row k) (row k) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> by_cases wk : w = row k <;> simp [pi,O,pairInput,bits,wi,wj,wk] <;> omega
  have oi : pi O true false = bits (row i) (row k) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> by_cases wk : w = row k <;> simp [pi,O,pairInput,bits,wi,wj,wk] <;> omega
  have oj : pi O false true = bits (row j) (row k) := by
    funext w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> by_cases wk : w = row k <;> simp [pi,O,pairInput,bits,wi,wj,wk] <;> omega
  have oall : bits (row i) (row k) ≤ pi O true true := by
    intro w; by_cases wi : w = row i <;> by_cases wj : w = row j <;> by_cases wk : w = row k <;> simp [pi,O,pairInput,bits,wi,wj,wk] <;> omega
  refine ⟨A,O,?_,?_⟩
  · intro a b; change F (pi A a b) = _
    cases a <;> cases b
    · have h := mono aempty; rw [table] at h; exact le_antisymm (by simpa using h) bot_le
    · simp [aj,table]
    · simp [ai,table]
    · simp [aij,table,neq]
  · intro a b; change F (pi O a b) = _
    cases a <;> cases b
    · simp [ok,table]
    · simp [oj,table,Ne.symm kj]
    · simp [oi,table,Ne.symm ki]
    · have h := mono oall; rw [table] at h; exact le_antisymm le_top (by simpa [Ne.symm ki] using h)
open PEqualNP.Represents PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

theorem ok_at (k : Nat) (gs : List Gate) (h : ∀ j (hj : j < gs.length), shape (k+j) gs[j]) : gatesOK k gs := by
  induction gs generalizing k with
  | nil => trivial
  | cons g gs ih =>
    have first := h 0 (by simp)
    change shape (k+0) g at first
    refine ⟨first,?_⟩
    apply ih
    intro j hj
    have next := h (j+1) (by simp;omega)
    change shape (k+(j+1)) gs[j] at next
    rwa [show k+1+j = k+(j+1) by omega]

theorem ok_of_ao {k : Nat} {C : Circuit} (ao : IsAO2 k C) : gatesOK k C.gates := by
  apply ok_at
  intro j hj
  let g := C.gates[j]
  have gm : g ∈ C.gates := List.getElem_mem hj
  have atj : gateAt C j = g := by simp [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,g]
  have before := ao.2.1 j hj
  rw [atj] at before
  have ar := ao.2.2 g gm
  obtain ⟨a,b,ab⟩ : ∃ a b, g.inputs = [a,b] := by
    generalize he : g.inputs = l at ar ⊢
    cases l with
    | nil => simp at ar
    | cons a t => cases t with
      | nil => simp at ar
      | cons b t => cases t with
        | nil => exact ⟨_,_,rfl⟩
        | cons z t => simp at ar
  exact ⟨a,b,before a (by simp [ab]),before b (by simp [ab]),ab,ao.1 g gm⟩

theorem run_mono (out k : Nat) (gs : List Gate) (h : gatesOK k gs) : Monotone (runG out k gs) := by
  induction gs generalizing k with
  | nil => intro x y leq;exact leq out
  | cons g gs ih =>
    intro x y leq
    obtain ⟨a,b,_,_,inputs,op⟩ := h.1
    have ge : g.op.eval (g.inputs.map x) ≤ g.op.eval (g.inputs.map y) := by
      have ha := leq a
      have hb := leq b
      rcases op with eq | eq <;> cases va : x a <;> cases vb : x b <;> cases wa : y a <;> cases wb : y b <;> simp_all [eq,inputs,GateOp.eval]
    apply ih _ h.2
    intro w; by_cases eq : w = k <;> simp [upd,eq,leq w,ge]

def listEnv (xs : List Bool) (i : Nat) := xs.getD i false

theorem nextEnv (xs : List Bool) (b : Bool) : listEnv (xs ++ [b]) = upd (listEnv xs) xs.length b := by
  funext w
  by_cases early : w < xs.length
  · simp only [listEnv,upd,if_neg (show w ≠ xs.length by omega)]
    exact List.getD_append _ _ _ _ early
  · by_cases eq : w = xs.length
    · subst w; simp [listEnv,upd,List.getD_eq_getElem?_getD]
    · have h1 : (xs ++ [b]).length ≤ w := by simp; omega
      have h2 : xs.length ≤ w := by omega
      simp [listEnv,upd,eq,List.getD_eq_getElem?_getD,List.getElem?_eq_none h1,List.getElem?_eq_none h2]

theorem run_list (out : Nat) (gs : List Gate) (xs : List Bool) :
    runG out xs.length gs (listEnv xs) = listEnv (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (listEnv w))]) xs) out := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map (listEnv xs))
    have h := ih (xs ++ [b])
    rw [nextEnv] at h
    simpa only [List.foldl_cons,runG,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,b] using h

theorem oneEnv {n m : Nat} (u : Fin n) (v : Fin m) : listEnv (oneEach u v) = bits u.val (n+v.val) := by
  funext w
  by_cases early : w < n
  · have ne : w ≠ n+v.val := by omega
    simp [bits,listEnv,oneEach,List.getD_eq_getElem?_getD,List.getElem?_append_left,early,Fin.ext_iff,ne,eq_comm]
  · by_cases within : w < n+m
    · let j := w-n
      have eq : w = n+j := by dsimp [j];omega
      have hj : j < m := by dsimp [j];omega
      have ne : n+j ≠ u.val := by have := u.isLt;omega
      rw [eq];simp [listEnv,bits,oneEach,List.getD_eq_getElem?_getD,hj,Fin.ext_iff,eq_comm,ne,Ne.symm ne]
    · have big : (oneEach u v).length ≤ w := by simp [oneEach];omega
      have a : w ≠ u.val := by have := u.isLt;omega
      have b : w ≠ n+v.val := by have := v.isLt;omega
      simp [listEnv,bits,a,b,List.getD_eq_getElem?_getD,List.getElem?_eq_none big]

theorem same_bits {p : Nat} (r c : Fin p → Nat) (ri : Function.Injective r) (ci : Function.Injective c)
    (sep : ∀ i j, r i ≠ c j) (i j : Fin p) : same r c (bits (r i) (r j)) (bits (r i) (c j)) := by
  constructor
  · intro l
    simp [bits,sep,fun a b => Ne.symm (sep a b),ri.eq_iff,ci.eq_iff]
  · intro w outside
    simp [bits,(outside i).1,(outside j).1,(outside j).2]

theorem necessity (p : Nat) (large : 3 ≤ p) (n m : Nat) (row : Fin p ↪ Fin n) (col : Fin p ↪ Fin m)
    (A : Fin n → Fin m → Bool) (crown : ∀ i j, A (row i) (col j) = decide (i ≠ j))
    (C : Circuit) (ao : IsAO2 (n+m) C) (_outValid : C.output < n+m+C.size) (rep : Represents A C)
    (pr : ∀ i, phys C.gates C.output (row i).val (n+(col i).val)) :
    p ≤ 1 + ((Finset.range C.size).filter (fun j => 2 ≤ (pins C.gates C.output).count (n+m+j))).card := by
  classical
  let r (i : Fin p) := (row i).val
  let c (i : Fin p) := n+(col i).val
  let k := n+m
  let cut (i : Nat) := decide (2 ≤ (pins C.gates C.output).count i)
  let t := norm cut C.output k C.gates
  have bound (i : Fin p) : r i < k ∧ c i < k := by
    have hr := (row i).isLt; have hc := (col i).isLt
    dsimp [r,c,k];omega
  have ri : Function.Injective r := fun _ _ h => row.injective (Fin.ext h)
  have ci : Function.Injective c := by intro i j h; apply col.injective; apply Fin.ext; dsimp [c] at h;omega
  have sep (i j : Fin p) : r i ≠ c j := by have := (row i).isLt;dsimp [r,c];omega
  have hok := ok_of_ao ao
  have hc (i : Fin p) := phys_props (pr i)
  have sameOut (i j : Fin p) := fold_same r c C.output k C.gates bound
    (fun z => ⟨(hc z).1,(hc z).2.1⟩) (fun g hg z h => (hc z).2.2 g hg h) _ _ (same_bits r c ri ci sep i j)
  have tab (i j : Fin p) : runG C.output k C.gates (bits (r i) (r j)) = decide (i ≠ j) := by
    rw [sameOut i j]
    have h := run_list C.output C.gates (oneEach (row i) (col j))
    rw [oneEnv] at h
    have len : (oneEach (row i) (col j)).length = k := by simp [oneEach,k]
    rw [len] at h
    exact h.trans ((rep (row i) (col j)).trans (crown i j))
  have ot (z : Fin p) : t.occ (r z) ≤ 1 := by
    have bdd : ∀ i, cut i = false → (pins C.gates C.output).count i ≤ 1 := by
      intro i hi; simp [cut] at hi;omega
    exact (norm_occ cut C.output k C.gates hok bdd _).trans (pr z).1.le
  have hcount := countCuts r (fun z => (bound z).1) t (norm_safe cut C.output k C.gates hok) ot (by
    intro i j hne
    obtain ⟨X,Y,x,y⟩ := makeProbes large r ri _ (run_mono C.output k C.gates hok) tab i j hne
    exact ⟨X,Y,fun a b => (norm_run _ _ _ _ hok _).trans (x a b),fun a b => (norm_run _ _ _ _ hok _).trans (y a b)⟩)
  simpa only [t,norm_len,cut,decide_eq_true_eq,Finset.sum_boole,Nat.cast_id,Circuit.size,k] using hcount

end PEqualNP.Outside.L_lib_2549_aux.Nec

namespace PEqualNP.Outside.L_lib_2549_aux.Attainment
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem run_len (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [step]; omega

theorem run_old (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by simp [step]; omega)]
    simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def valid (n : ℕ) (gs : List Gate) : Prop := ∀ j (hj : j < gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧
  ∀ i ∈ gs[j].inputs, i < n+j

theorem valid_append {n : ℕ} {a b : List Gate} (ha : valid n a)
    (hb : valid (n+a.length) b) : valid n (a++b) := by
  intro j hj
  by_cases h : j < a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have h2 : j-a.length < b.length := by simp only [List.length_append] at hj; omega
    have e : n+a.length+(j-a.length)=n+j := by omega
    simpa only [List.getElem_append_right (by omega : a.length ≤ j), e] using hb (j-a.length) h2

theorem valid_gate {n i j : ℕ} {o : GateOp} (ho : o=.and ∨ o=.or)
    (hi : i<n) (hj : j<n) : valid n [⟨o,[i,j]⟩] := by
  intro k hk
  have : k=0 := by simpa using hk
  subst k
  simpa using And.intro ho (And.intro (by rfl : [i,j].length=2) (by simp [hi,hj] : ∀ t∈[i,j], t<n))

theorem valid_iso {n : ℕ} {gs : List Gate} (ho : valid n gs) (out : ℕ) :
    PEqualNP.TopForm.IsAO2 n ⟨gs,out⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
    rw [← he]; exact (ho j hj).1
  · intro j hj i hi
    change j < gs.length at hj
    have e : (gateAt ⟨gs,out⟩ j) = gs[j] := by simp [gateAt,List.getD_eq_getElem?_getD,hj]
    rw [e] at hi
    exact (ho j hj).2.2 i hi
  · intro g hg
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
    rw [← he]; exact (ho j hj).2.1

inductive Tree where
  | leaf (w : ℕ)
  | join (useAnd : Bool) (l r : Tree)

def op (b : Bool) : GateOp := if b then .and else .or

def Tree.leaves : Tree → List ℕ
  | .leaf w => [w]
  | .join _ l r => l.leaves ++ r.leaves

def Tree.sz : Tree → ℕ
  | .leaf _ => 0
  | .join _ l r => l.sz+r.sz+1

def Tree.root : Tree → ℕ → ℕ
  | .leaf w, _ => w
  | .join _ l r, n => n+l.sz+r.sz

def Tree.emit : Tree → ℕ → List Gate
  | .leaf _, _ => []
  | .join b l r, n => l.emit n ++ r.emit (n+l.sz) ++
      [⟨op b, [l.root n,r.root (n+l.sz)]⟩]

def Tree.value : Tree → (ℕ → Bool) → Bool
  | .leaf i,v => v i
  | .join b l r,v => (op b).eval [l.value v,r.value v]

@[simp] theorem emit_len (t : Tree) (n : ℕ) : (t.emit n).length=t.sz := by
  induction t generalizing n with
  | leaf => rfl
  | join b l r il ir => simp [Tree.emit,Tree.sz,il,ir,Nat.add_assoc]

@[simp] theorem root_lt (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n) : t.root n < n+t.sz := by
  cases t with
  | leaf i => simpa [Tree.root,Tree.sz] using h i (by simp [Tree.leaves])
  | join b l r => simp [Tree.root,Tree.sz]; omega

theorem emit_valid (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n) : valid n (t.emit n) := by
  induction t generalizing n with
  | leaf => simp [Tree.emit,valid]
  | join b l r il ir =>
    have hl : ∀ i ∈ l.leaves,i<n := fun i hi => h i (by simp [Tree.leaves,hi])
    have hr : ∀ i ∈ r.leaves,i<n+l.sz := by
      intro i hi; have := h i (by simp [Tree.leaves,hi]); omega
    apply valid_append (valid_append (il n hl) (by simpa using ir (n+l.sz) hr))
    apply valid_gate (by cases b <;> simp [op])
    · have := root_lt l n hl; simp only [List.length_append,emit_len]; omega
    · have := root_lt r (n+l.sz) hr; simp only [List.length_append,emit_len]; omega

def uses (gs : List Gate) (w : ℕ) := (gs.flatMap Gate.inputs).count w

theorem emit_uses (t : Tree) (n k : ℕ) :
    uses (t.emit n) k + ([t.root n].count k) = t.leaves.count k +
        (if n ≤ k ∧ k < n+t.sz then 1 else 0) := by
  induction t generalizing n with
  | leaf i => simp [Tree.emit,Tree.root,Tree.leaves,Tree.sz,uses]
  | join b l r il ir =>
    have joinCount (a c : List Gate) (x y : ℕ) :
        uses (a ++ c ++ [⟨op b,[x,y]⟩]) k =
          uses a k + uses c k + ([x].count k + [y].count k) := by
      simp [uses,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have interval :
        (if n ≤ k ∧ k < n+l.sz then 1 else 0) +
        (if n+l.sz ≤ k ∧ k < n+l.sz+r.sz then 1 else 0) +
        [n+l.sz+r.sz].count k =
        (if n ≤ k ∧ k < n+(l.sz+r.sz+1) then 1 else 0) := by
      simp only [List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq]
      split_ifs <;> omega
    change uses (l.emit n ++ r.emit (n+l.sz) ++
      [⟨op b, [l.root n,r.root (n+l.sz)]⟩]) k + [n+l.sz+r.sz].count k =
      (l.leaves ++ r.leaves).count k + _
    rw [joinCount,List.count_append]
    have hl := il n
    have hr := ir (n+l.sz)
    change _ = _ + (if n ≤ k ∧ k < n+(l.sz+r.sz+1) then 1 else 0)
    omega

theorem emit_value (t : Tree) (n : ℕ) (w : List Bool) (hn : w.length=n)
    (v : ℕ → Bool) (h : ∀ i ∈ t.leaves, i<n ∧ w.getD i false=v i) :
    ((t.emit n).foldl step w).getD (t.root n) false = t.value v := by
  induction t generalizing n w with
  | leaf i => exact (h i (by simp [Tree.leaves])).2
  | join b l r il ir =>
    have hl : ∀ i ∈ l.leaves, i<n ∧ w.getD i false=v i := fun i hi => h i (by simp [Tree.leaves,hi])
    have hr : ∀ i ∈ r.leaves, i<n ∧ w.getD i false=v i := fun i hi => h i (by simp [Tree.leaves,hi])
    let u := (l.emit n).foldl step w
    let z := (r.emit (n+l.sz)).foldl step u
    have lu : u.length=n+l.sz := by simp [u,run_len,hn]
    have lz : z.length=n+l.sz+r.sz := by simp [z,run_len,lu]
    have vl : z.getD (l.root n) false=l.value v := by
      rw [show z.getD (l.root n) false=u.getD (l.root n) false from
        run_old _ _ _ (by rw [lu]; exact root_lt _ _ fun i hi => (hl i hi).1)]
      exact il n w hn hl
    have vr : z.getD (r.root (n+l.sz)) false=r.value v := by
      apply ir (n+l.sz) u lu
      intro i hi
      have hh := hr i hi
      refine ⟨by omega,?_⟩
      exact (run_old _ w i (by omega)).trans hh.2
    simp only [Tree.emit,List.foldl_append,List.foldl_cons,List.foldl_nil,Tree.root,Tree.value]
    change (step z ⟨op b,[l.root n,r.root (n+l.sz)]⟩).getD (n+l.sz+r.sz) false=_
    rw [← lz]
    simp only [List.getD_eq_getElem?_getD] at vl vr
    simp [step,vl,vr]

def row (k a : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | b+1,t => .join false (.join true (.leaf (k+a)) (.leaf (k+b))) (row k a b t)

def tri (k : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => row k n n (tri k n t)

def someWire (k : ℕ) : ℕ → Tree
  | 0 => .leaf k
  | n+1 => .join false (.leaf (k+(n+1))) (someWire k n)

def tree (k q : ℕ) : Tree := tri k (q+1) (.join true (.leaf (k+(q+1))) (someWire k q))

theorem row_sz (k a n : ℕ) (t : Tree) : (row k a n t).sz = t.sz+2*n := by
  induction n with
  | zero => simp [row]
  | succ n ih => simp [row,Tree.sz,ih]; omega

theorem tri_sz (k n : ℕ) (t : Tree) : (tri k (n+1) t).sz = t.sz+n*(n+1) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih => rw [tri,row_sz,ih]; ring

theorem some_sz (k n : ℕ) : (someWire k n).sz=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [someWire,Tree.sz,ih]

theorem tree_sz (k q : ℕ) : (tree k q).sz=(q+1)*(q+1) := by
  rw [tree,tri_sz]; simp [Tree.sz,some_sz]; ring

def inside (k n w : ℕ) : ℕ := if k≤w ∧ w<k+n then 1 else 0

theorem row_count (k a n w : ℕ) (t : Tree) : (row k a n t).leaves.count w =
    t.leaves.count w + (if w=k+a then n else 0) + inside k n w := by
  induction n with
  | zero => simp [row,inside]
  | succ n ih =>
    simp only [row, Tree.leaves, List.count_append, List.count_cons, List.count_nil] at *
    rw [ih]; unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tri_count (k n w : ℕ) (t : Tree) : (tri k (n+1) t).leaves.count w =
    t.leaves.count w + (if k≤w ∧ w<k+(n+1) then n else 0) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih =>
    rw [tri,row_count,ih]; unfold inside; split_ifs at * <;> omega

theorem some_count (k q w : ℕ) : (someWire k q).leaves.count w = inside k (q+1) w := by
  induction q with
  | zero => simp [someWire,Tree.leaves,List.count_cons,inside]; split_ifs at * <;> omega
  | succ q ih =>
    simp only [someWire,Tree.leaves,List.count_append,List.count_cons,List.count_nil,ih]
    unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_count (k q w : ℕ) : (tree k q).leaves.count w =
    if k≤w ∧ w<k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0 := by
  simp only [tree,tri_count,Tree.leaves,List.count_append,List.count_cons,List.count_nil,some_count]
  unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_below (k q i : ℕ) (hi : i∈(tree k q).leaves) : i<k+(q+2) := by
  have h := List.count_pos_iff.mpr hi
  rw [tree_count] at h; split_ifs at h <;> omega

theorem row_value (k a n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (row k a n t).value v=true ↔ t.value v=true ∨
    ∃ b<n, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row,Tree.value,op, Bool.false_eq_true,if_false,if_true,GateOp.eval, List.any_cons,
      List.any_nil,List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,Bool.or_eq_true,
      Bool.and_eq_true,ih]
    constructor
    · rintro (h|h|⟨b,hb,h⟩)
      · exact Or.inr ⟨n,by omega,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩
    · rintro (h|⟨b,hb,h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases he : b=n
        · subst b; exact Or.inl h
        · exact Or.inr (Or.inr ⟨b,by omega,h⟩)

theorem tri_value (k n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (tri k n t).value v=true ↔ t.value v=true ∨
    ∃ a<n, ∃ b<a, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,row_value,ih]
    constructor
    · rintro ((h|⟨a,ha,b,hb,h⟩)|⟨b,hb,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,by omega,b,hb,h⟩
      · exact Or.inr ⟨n,by omega,b,hb,h⟩
    · rintro (h|⟨a,ha,b,hb,h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : a=n
        · subst a; exact Or.inr ⟨b,hb,h⟩
        · exact Or.inl (Or.inr ⟨a,by omega,b,hb,h⟩)

theorem some_value (k q : ℕ) (v : ℕ → Bool) :
    (someWire k q).value v=true ↔ ∃ b<q+1, v (k+b)=true := by
  induction q with
  | zero => simp [someWire,Tree.value]
  | succ q ih =>
    simp only [someWire,Tree.value,op,Bool.false_eq_true,if_false,GateOp.eval,List.any_cons,
      List.any_nil,id_eq,Bool.or_false,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨q+1,by omega,h⟩
      · exact ⟨b,by omega,h⟩
    · rintro ⟨b,hb,h⟩; by_cases he : b=q+1
      · subst b; exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩

def active (k u v w : ℕ) : Bool := decide (w=k+u ∨ w=k+v)

theorem tree_value (k q u v : ℕ) (hu : u<q+2) (hv : v<q+2) :
    (tree k q).value (active k u v) = decide (u≠v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tree,tri_value,Tree.value,op,if_true,GateOp.eval,List.all_cons,List.all_nil,
    id_eq,Bool.and_true,Bool.and_eq_true,some_value,active,decide_eq_true_eq,Nat.add_left_cancel_iff]
  constructor
  · rintro (⟨huv,b,hb,hw⟩|⟨a,ha,b,hb,hw,hw'⟩) <;> omega
  · intro hn
    let a := max u v
    let b := min u v
    have hb : b<a := by dsimp [a,b]; omega
    have ha : a<q+2 := by dsimp [a]; omega
    have h1 : a=u ∨ a=v := by dsimp [a]; omega
    have h2 : b=u ∨ b=v := by dsimp [b]; omega
    by_cases he : a=q+1
    · exact Or.inl ⟨he ▸ h1,b,by omega,h2⟩
    · exact Or.inr ⟨a,by omega,b,hb,h1,h2⟩

def pairGate (p i : ℕ) : Gate := ⟨.or,[i,p+i]⟩

def bank (p : ℕ) : ℕ → List Gate
  | 0 => []
  | n+1 => bank p n ++ [pairGate p n]

@[simp] theorem bank_len (p n : ℕ) : (bank p n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bank,ih]

theorem bank_valid (p n : ℕ) (hn : n≤p) : valid (p+p) (bank p n) := by
  induction n with
  | zero => simp [bank,valid]
  | succ n ih =>
    rw [bank]; apply valid_append (ih (by omega))
    apply valid_gate (Or.inr rfl) <;> simp only [bank_len] <;> omega

theorem bank_mem (p n i : ℕ) (hi : i<n) : pairGate p i ∈ bank p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [bank]
    · exact List.mem_append_left _ (ih (by omega))

theorem bank_uses (p n w : ℕ) : uses (bank p n) w = inside 0 n w + inside p n w := by
  induction n with
  | zero => simp [bank,uses,inside]
  | succ n ih =>
    change ((bank p n ++ [pairGate p n]).flatMap Gate.inputs).count w = _
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.count_append,pairGate,List.count_cons,List.count_nil,beq_iff_eq]
    unfold uses at ih; rw [ih]; unfold inside; split_ifs at * <;> omega

theorem input_left {p : ℕ} (u v : Fin p) (i : ℕ) (hi : i<p) :
    (PEqualNP.Represents.oneEach u v).getD i false = decide (i=u.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_append _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [Fin.ext_iff]

theorem input_right {p : ℕ} (u v : Fin p) (i : ℕ) (hi : i<p) :
    (PEqualNP.Represents.oneEach u v).getD (p+i) false = decide (i=v.val) := by
  simp [PEqualNP.Represents.oneEach,List.getD_eq_getElem?_getD,List.getElem?_append_right,
    List.getElem?_ofFn,hi,Fin.ext_iff]

theorem bank_value {p : ℕ} (u v : Fin p) (n i : ℕ) (hn : n≤p) (hi : i<n) :
    ((bank p n).foldl step (PEqualNP.Represents.oneEach u v)).getD (p+p+i) false =
      decide (i=u.val ∨ i=v.val) := by
  let inp := PEqualNP.Represents.oneEach u v
  have ln : inp.length=p+p := by simp [inp,PEqualNP.Represents.oneEach]
  induction n with
  | zero => omega
  | succ n ih =>
    let pre := (bank p n).foldl step inp
    have lp : pre.length = p+p+n := by simp [pre,run_len,ln]
    change ((bank p n ++ [pairGate p n]).foldl step inp).getD (p+p+i) false = _
    rw [List.foldl_append]
    by_cases ni : i=n
    · subst i
      have l : pre.getD n false = decide (n=u.val) :=
        (run_old _ inp n (by omega)).trans (input_left _ _ _ (by omega))
      have r : pre.getD (p+n) false = decide (n=v.val) :=
        (run_old _ inp _ (by omega)).trans (input_right _ _ _ (by omega))
      change (step pre (pairGate p n)).getD (p+p+n) false=_
      rw [← lp]
      change (pre++[_]).getD pre.length false=_
      simp only [List.getD_eq_getElem?_getD] at l r
      rw [List.getD_eq_getElem?_getD]; simp [pairGate,GateOp.eval,l,r]
    · have hlt : p+p+i<pre.length := by omega
      rw [run_old [pairGate p n] pre _ hlt]
      apply ih <;> omega

theorem attainment (p : ℕ) (hp : 3 ≤ p) :
    let pins := fun C : Circuit => C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let paired := fun (C : Circuit) (u v : ℕ) => (pins C).count u = 1 ∧ (pins C).count v = 1 ∧
      ∃ g ∈ C.gates, g.op = GateOp.or ∧ (g.inputs = [u,v] ∨ g.inputs = [v,u])
    let forks := fun (k : ℕ) (C : Circuit) => ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (k+j))).card
    ∃ C : Circuit, PEqualNP.TopForm.IsAO2 (p+p) C ∧ C.output < p+p+C.size ∧
      C.size ≤ p*p ∧ PEqualNP.Represents.Represents (fun i j : Fin p => decide (i ≠ j)) C ∧
      (∀ i : Fin p, paired C i.val (p+i.val)) ∧ forks (p+p) C = p-1 := by
  classical
  let q := p-2
  have hpq : p = q+2 := by dsimp [q]; omega
  let k := p+p
  let n := k+p
  let t := tree k q
  let C : Circuit := ⟨bank p p ++ t.emit n, t.root n⟩
  let pins := C.gates.flatMap Gate.inputs ++ [C.output]
  have ts : t.sz=(q+1)*(q+1) := tree_sz k q
  have cs : C.size=p+t.sz := by simp only [C,Circuit.size,List.length_append,bank_len,emit_len]
  have bounds (i : ℕ) (hi : i ∈ t.leaves) : k ≤ i ∧ i < n := by
    have hc := List.count_pos_iff.mpr hi
    change 0 < (tree k q).leaves.count i at hc
    rw [tree_count] at hc
    dsimp [n]
    split_ifs at hc <;> omega
  have counts (w : ℕ) : pins.count w =
      inside 0 p w + inside p p w +
      (if k ≤ w ∧ w < k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0) +
      (if n ≤ w ∧ w < n+t.sz then 1 else 0) := by
    have et := emit_uses t n w
    have bc := bank_uses p p w
    have tc := tree_count k q w
    change t.leaves.count w = _ at tc
    rw [tc] at et
    dsimp only [pins,C]
    simp only [List.flatMap_append,List.count_append]
    unfold uses at et bc
    omega
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · apply valid_iso
    apply valid_append (bank_valid p p (by omega))
    simpa only [bank_len] using emit_valid t n (fun i hi => (bounds i hi).2)
  · change t.root n < k+C.size
    have h := root_lt t n (fun i hi => (bounds i hi).2)
    rw [cs]
    simpa only [n,Nat.add_assoc] using h
  · rw [cs,ts,hpq]; nlinarith
  · intro u v
    let inp := PEqualNP.Represents.oneEach u v
    let w := (bank p p).foldl step inp
    have hl : w.length=n := by simp [w,run_len,inp,PEqualNP.Represents.oneEach,n,k,bank_len]
    have eval := emit_value t n w hl (active k u.val v.val) (by
      intro i hi
      obtain ⟨lo,up⟩ := bounds i hi
      have hi' : i-k < p := by dsimp [n] at up; omega
      have e : k+(i-k)=i := by omega
      have hv := bank_value u v p (i-k) (by omega) hi'
      change w.getD (k+(i-k)) false = _ at hv
      refine ⟨up,?_⟩
      rw [e] at hv
      rw [hv]
      unfold active
      congr 1
      apply propext
      omega)
    change ((bank p p ++ t.emit n).foldl step inp).getD (t.root n) false = _
    rw [List.foldl_append,eval]
    simpa only [ne_eq,Fin.ext_iff] using tree_value k q u.val v.val (by omega) (by omega)
  · intro i
    have hi := i.isLt
    have left : pins.count i.val=1 := by
      rw [counts]; unfold inside; dsimp [n,k]; split_ifs <;> omega
    have right : pins.count (p+i.val)=1 := by
      rw [counts]; unfold inside; dsimp [n,k]; split_ifs <;> omega
    refine ⟨left,right,pairGate p i.val,?_,rfl,Or.inl rfl⟩
    exact List.mem_append_left _ (bank_mem p p i.val hi)
  · change ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (k+j))).card=p-1
    have same : (Finset.range C.size).filter (fun j => 2 ≤ pins.count (k+j)) =
        Finset.range (p-1) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      rw [counts,cs]
      unfold inside
      dsimp [n,k]
      split_ifs <;> omega
    rw [same,Finset.card_range]

end PEqualNP.Outside.L_lib_2549_aux.Attainment

theorem PEqualNP.Outside.L_lib_2549 : ∀ p : Nat, 3 ≤ p →
  let pins := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  let paired := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    (pins C).count u = 1 ∧ (pins C).count v = 1 ∧
    ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
      (g.inputs = [u,v] ∨ g.inputs = [v,u])
  let forks := fun (k : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (k+j))).card
  (∀ (n m : Nat) (row : Fin p ↪ Fin n) (col : Fin p ↪ Fin m) (A : Fin n → Fin m → Bool),
    (∀ i j, A (row i) (col j) = decide (i ≠ j)) →
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 (n+m) C → C.output < n+m+C.size →
      PEqualNP.Represents.Represents A C →
      (∀ i, paired C (row i).val (n+(col i).val)) → p ≤ 1 + forks (n+m) C) ∧
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.TopForm.IsAO2 (p+p) C ∧ C.output < p+p+C.size ∧ C.size ≤ p*p ∧
    PEqualNP.Represents.Represents (fun i j : Fin p => decide (i ≠ j)) C ∧
    (∀ i : Fin p, paired C i.val (p+i.val)) ∧ forks (p+p) C = p-1 := by
  intro p hp
  constructor
  · exact PEqualNP.Outside.L_lib_2549_aux.Nec.necessity p hp
  · exact PEqualNP.Outside.L_lib_2549_aux.Attainment.attainment p hp
