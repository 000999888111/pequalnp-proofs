import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_132996_aux

variable {α : Type*} [DecidableEq α]

/-- Positive and negative dependencies share the same wire when both paths are present. -/
def signedScore (P N : Finset α) : Nat :=
  (P ∪ N).card + (if (P ∩ N).Nonempty then 1 else 0) + (if N.Nonempty then 1 else 0)

/-- Substitute the inputs of a gate for its output in the signed dependencies. An absent
    input contributes no variable. The second input is ignored by NOT. -/
def signedStep (w : α) (a b : Option α) (notGate : Bool) (P N : Finset α) :
    Finset α × Finset α :=
  let D := a.toFinset ∪ (if notGate then ∅ else b.toFinset)
  (P.erase w ∪ (if w ∈ (if notGate then N else P) then D else ∅),
    N.erase w ∪ (if w ∈ (if notGate then P else N) then D else ∅))

@[simp] theorem signedScore_singleton_empty (w : α) : signedScore {w} ∅ = 1 := by
  simp [signedScore]

private def signedRank (P N : Finset α) : Nat :=
  (P ∪ N).card + (if (P ∩ N).Nonempty then 1 else 0)

private theorem signedRank_le_union_succ (P N : Finset α) :
    signedRank P N ≤ (P ∪ N).card + 1 := by
  unfold signedRank
  split <;> omega

private theorem signedRank_le_sum (P N : Finset α) :
    signedRank P N ≤ P.card + N.card := by
  have hcard := Finset.card_union_add_card_inter P N
  unfold signedRank
  split
  · rename_i h
    have := h.card_pos
    omega
  · omega

theorem score_step_le (w : α) (a b : Option α) (notGate : Bool) (P N : Finset α) :
    let Q := signedStep w a b notGate P N
    signedScore Q.1 Q.2 ≤ signedScore P N + 1 := by
  let Q := signedStep w a b notGate P N
  let D := a.toFinset ∪ (if notGate then ∅ else b.toFinset)
  let extra := if notGate then 0 else 1
  have hD : D.card ≤ extra + 1 := by
    have ha : a.toFinset.card ≤ 1 := by cases a <;> simp
    have hb : b.toFinset.card ≤ 1 := by cases b <;> simp
    have hab := Finset.card_union_le a.toFinset b.toFinset
    cases notGate <;> simp [D, extra] <;> omega
  by_cases hw : w ∈ P ∪ N
  · have hUnion : Q.1 ∪ Q.2 = ((P ∪ N).erase w) ∪ D := by
      ext x
      cases notGate <;> by_cases hp : w ∈ P <;> by_cases hn : w ∈ N <;>
        simp [Q, signedStep, D, hp, hn, Finset.mem_union, Finset.mem_erase] at hw ⊢ <;>
        aesop
    have hCard : (Q.1 ∪ Q.2).card ≤ (P ∪ N).card + extra := by
      rw [hUnion]
      have h := Finset.card_union_le ((P ∪ N).erase w) D
      rw [Finset.card_erase_of_mem hw] at h
      have hpos : 0 < (P ∪ N).card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    have hRank : signedRank Q.1 Q.2 ≤ signedRank P N + extra := by
      by_cases hm : (P ∩ N).Nonempty
      · have := signedRank_le_union_succ Q.1 Q.2
        simp only [signedRank, ite_eq_left hm] at *
        omega
      · have hsum : (P ∪ N).card = P.card + N.card := by
          have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hm
          simpa [hEmpty] using Finset.card_union_add_card_inter P N
        have hSumStep : Q.1.card + Q.2.card ≤ P.card + N.card + extra := by
          by_cases hp : w ∈ P
          · have hn : w ∉ N := fun hn => hm ⟨w, Finset.mem_inter.mpr ⟨hp, hn⟩⟩
            have hpos : 0 < P.card := Finset.card_pos.mpr ⟨w, hp⟩
            have hc := Finset.card_erase_of_mem hp
            have hP := Finset.card_union_le (P.erase w) D
            have hN := Finset.card_union_le N D
            cases notGate
            · have heq : Q.1.card + Q.2.card = ((P.erase w) ∪ D).card + N.card := by
                simp [Q, signedStep, D, hp, hn, Finset.erase_eq_of_notMem]
              omega
            · have heq : Q.1.card + Q.2.card = (P.erase w).card + (N ∪ D).card := by
                simp [Q, signedStep, D, hp, hn, Finset.erase_eq_of_notMem]
              omega
          · have hn : w ∈ N := (Finset.mem_union.mp hw).resolve_left hp
            have hpos : 0 < N.card := Finset.card_pos.mpr ⟨w, hn⟩
            have hc := Finset.card_erase_of_mem hn
            have hP := Finset.card_union_le P D
            have hN := Finset.card_union_le (N.erase w) D
            cases notGate
            · have heq : Q.1.card + Q.2.card = P.card + ((N.erase w) ∪ D).card := by
                simp [Q, signedStep, D, hp, hn, Finset.erase_eq_of_notMem]
              omega
            · have heq : Q.1.card + Q.2.card = (P ∪ D).card + (N.erase w).card := by
                simp [Q, signedStep, D, hp, hn, Finset.erase_eq_of_notMem]
              omega
        have := signedRank_le_sum Q.1 Q.2
        have hR : signedRank P N = P.card + N.card := by simp [signedRank, hm, hsum]
        omega
    have hNeg : (if Q.2.Nonempty then 1 else 0) ≤
        (if N.Nonempty then 1 else 0) + (if notGate then 1 else 0) := by
      cases notGate
      · by_cases hn : N.Nonempty
        · simp only [ite_eq_left hn, Bool.false_eq_true, ite_false, Nat.add_zero]
          split <;> omega
        · have hN := Finset.not_nonempty_iff_eq_empty.mp hn
          simp [Q, signedStep, hN]
      · simp only [ite_true]
        split <;> omega
    change signedRank Q.1 Q.2 + (if Q.2.Nonempty then 1 else 0) ≤
      signedRank P N + (if N.Nonempty then 1 else 0) + 1
    cases notGate <;> simp [extra] at hRank hNeg <;> omega
  · have hp : w ∉ P := fun hp => hw (Finset.mem_union_left N hp)
    have hn : w ∉ N := fun hn => hw (Finset.mem_union_right P hn)
    have hQ : Q = (P, N) := by
      cases notGate <;> simp [Q, signedStep, hp, hn, Finset.erase_eq_of_notMem]
    change signedScore Q.1 Q.2 ≤ signedScore P N + 1
    rw [hQ]
    exact Nat.le_succ _

end PEqualNP.Outside.L_meta_132996_aux

namespace PEqualNP.Outside.L_meta_132996_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- A gate whose operands are earlier wires. Each constructor costs one gate. -/
inductive Instr (n : Nat) where
  | and (left right : Fin n)
  | or (left right : Fin n)
  | not (src : Fin n)
  | copy (src : Fin n)
  | constant (value : Bool)

def Instr.eval {n : Nat} (instr : Instr n) (w : List Bool) : Bool :=
  match instr with
  | .and left right => w.getD left.val false && w.getD right.val false
  | .or left right => w.getD left.val false || w.getD right.val false
  | .not src => !(w.getD src.val false)
  | .copy src => w.getD src.val false
  | .constant value => value

/-- A straight-line program with `n` input wires and exactly `k` gates. -/
inductive Program : Nat → Nat → Type where
  | nil {n : Nat} : Program n 0
  | cons {n k : Nat} (head : Instr n) (tail : Program (n + 1) k) : Program n (k + 1)

def Program.run : {n k : Nat} → Program n k → List Bool → List Bool
  | _, _, .nil, w => w
  | _, _, .cons head tail, w => tail.run (w ++ [head.eval w])

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem fold_length (gates : List Gate) (x : List Bool) :
    (gates.foldl step x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp
  | cons g gates ih => simp [List.foldl_cons, ih, step, Nat.add_right_comm, Nat.add_assoc]

private theorem fold_extends (gates : List Gate) (x : List Bool) :
    ∃ ys : List Bool, gates.foldl step x = x ++ ys := by
  induction gates generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gates ih =>
    obtain ⟨ys, hys⟩ := ih (step x g)
    exact ⟨g.op.eval (g.inputs.map fun i => x.getD i false) :: ys,
      by simpa [List.foldl_cons, step, List.append_assoc] using hys⟩

private abbrev Allowed (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def Bounded (n : Nat) (gates : List Gate) : Prop :=
  ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n + j

private theorem encode_instr {n : Nat} {g : Gate} (h : Allowed g)
    (hBack : ∀ i ∈ g.inputs, i < n) :
    ∃ instr : Instr n, ∀ x : List Bool, step x g = x ++ [instr.eval x] := by
  rcases g with ⟨op, inputs⟩
  obtain ⟨hop, harity⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact ⟨.constant true, fun _ => rfl⟩
    · exact ⟨.constant false, fun _ => rfl⟩
    · exact ⟨.constant true, fun _ => rfl⟩
  · let a' : Fin n := ⟨a, hBack a (by simp)⟩
    rcases hop with rfl | rfl | rfl
    · exact ⟨.copy a', by simp [step, GateOp.eval, Instr.eval, a']⟩
    · exact ⟨.copy a', by simp [step, GateOp.eval, Instr.eval, a']⟩
    · exact ⟨.not a', fun _ => rfl⟩
  · let a' : Fin n := ⟨a, hBack a (by simp)⟩
    let b' : Fin n := ⟨b, hBack b (by simp)⟩
    rcases hop with rfl | rfl | rfl
    · exact ⟨.and a' b', by simp [step, GateOp.eval, Instr.eval, a', b']⟩
    · exact ⟨.or a' b', by simp [step, GateOp.eval, Instr.eval, a', b']⟩
    · exact ⟨.not a', fun _ => rfl⟩
  · simp at harity

/-- Compile a gate list and use any remaining slots to copy the designated output. -/
private theorem compile (n k output : Nat) (gates : List Gate)
    (hFan : ∀ g ∈ gates, Allowed g) (hBack : Bounded n gates)
    (hSize : gates.length ≤ k) (hOut : output < n + gates.length) :
    ∃ p : Program n k, ∀ x : List Bool, x.length = n →
      p.run x = gates.foldl step x ++
        List.replicate (k - gates.length) ((gates.foldl step x).getD output false) := by
  induction k generalizing n gates with
  | zero =>
    have hg : gates = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hSize)
    subst gates
    exact ⟨.nil, by simp [Program.run]⟩
  | succ k ih =>
    cases gates with
    | nil =>
      have hOut' : output < n := by simpa using hOut
      obtain ⟨p, hp⟩ := ih (n + 1) [] (by simp) (by simp [Bounded]) (by simp)
        (by simpa using Nat.lt_succ_of_lt hOut')
      refine ⟨.cons (.copy ⟨output, hOut'⟩) p, ?_⟩
      intro x hx
      have hRead : output < x.length := by simpa [hx] using hOut'
      rw [Program.run, Instr.eval, hp _ (by simp [hx])]
      simp only [List.foldl_nil]
      rw [List.getD_append _ _ _ _ hRead]
      simp [List.replicate_succ, List.append_assoc]
    | cons g gs =>
      have hgBack : ∀ i ∈ g.inputs, i < n := fun i hi => hBack 0 (by simp) i hi
      have hgsBack : Bounded (n + 1) gs := by
        intro j hj i hi
        have h := hBack (j + 1) (by simpa using hj) i (by simpa using hi)
        omega
      have hgsSize : gs.length ≤ k := by simpa using hSize
      have hgsOut : output < n + 1 + gs.length := by simp at hOut; omega
      obtain ⟨instr, hinstr⟩ := encode_instr (hFan g (by simp)) hgBack
      obtain ⟨p, hp⟩ := ih (n + 1) gs (fun a ha => hFan a (by simp [ha])) hgsBack hgsSize hgsOut
      refine ⟨.cons instr p, ?_⟩
      intro x hx
      simpa only [Program.run, ← hinstr x, List.foldl_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub] using hp (step x g) (by simp [step, hx])

private def zeroProgram (n : Nat) : (k : Nat) → Program n k
  | 0 => .nil
  | k + 1 => .cons (.constant false) (zeroProgram (n + 1) k)

private theorem zeroProgram_run (n k : Nat) (x : List Bool) :
    (zeroProgram n k).run x = x ++ List.replicate k false := by
  induction k generalizing n x with
  | zero => simp [zeroProgram, Program.run]
  | succ k ih => simp [zeroProgram, Program.run, Instr.eval, ih, List.replicate_succ, List.append_assoc]

/-- Every circuit with at most four gates and ten inputs has the same output as an
exactly four-gate program whose output is its final gate. -/
theorem toFour (C : Circuit) (hFan : FanInTwo C) (hBack : NestedCover.ReadsBack 10 C)
    (hSize : C.size ≤ 4) :
    ∃ p : Program 10 4, ∀ x : List Bool, x.length = 10 →
      (p.run x).getD 13 false = C.eval x := by
  change C.gates.length ≤ 4 at hSize
  by_cases hOut : C.output < 10 + C.gates.length
  · let count := C.output + 1 - 10
    let gs := C.gates.take count
    have hCount : count ≤ C.gates.length := by dsimp [count]; omega
    have hLen : gs.length = count := by simp [gs, List.length_take, Nat.min_eq_left hCount]
    have hGsOut : C.output < 10 + gs.length := by rw [hLen]; dsimp [count]; omega
    have hFan' : ∀ g ∈ gs, Allowed g := fun g hg => hFan g (List.mem_of_mem_take hg)
    have hBack' : Bounded 10 gs := by
      intro j hj i hi
      have hj' : j < C.gates.length := by omega
      apply hBack j hj' i
      rw [NestedCover.gateAt, List.getD_eq_getElem _ _ hj']
      simpa [gs] using hi
    obtain ⟨p, hp⟩ := compile 10 4 C.output gs hFan' hBack' (by omega) hGsOut
    refine ⟨p, ?_⟩
    intro x hx
    let w := gs.foldl step x
    have hwLen : w.length = 10 + gs.length := by simp [w, fold_length, hx]
    have hRead : C.output < w.length := by simpa [hwLen] using hGsOut
    have hOrig : C.eval x = w.getD C.output false := by
      have hFold : C.gates.foldl step x = (C.gates.drop count).foldl step w := by
        dsimp [w, gs]
        rw [← List.foldl_append, List.take_append_drop]
      obtain ⟨ys, hys⟩ := fold_extends (C.gates.drop count) w
      change (C.gates.foldl step x).getD C.output false = _
      rw [hFold, hys, List.getD_append _ _ _ _ hRead]
    rw [hp x hx, hOrig]
    change (w ++ List.replicate (4 - gs.length) (w.getD C.output false)).getD 13 false = _
    by_cases hFull : gs.length = 4
    · have hOut13 : C.output = 13 := by rw [hLen] at hFull; dsimp [count] at hFull; omega
      simp [hFull, hOut13]
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      exact List.getD_replicate _ (by omega)
  · refine ⟨zeroProgram 10 4, ?_⟩
    intro x hx
    have h : (C.gates.foldl step x).length ≤ C.output := by rw [fold_length, hx]; omega
    change _ = (C.gates.foldl step x).getD C.output false
    rw [List.getD_eq_default _ _ h, zeroProgram_run, List.getD_append_right _ _ _ _ (by omega)]
    exact List.getD_replicate _ (by omega)

end PEqualNP.Outside.L_meta_132996_aux

namespace PEqualNP.Outside.L_meta_132996_aux

def Instr.pull {n : Nat} (i : Instr n) (P N : Finset Nat) : Finset Nat × Finset Nat :=
  match i with
  | .and a b | .or a b => signedStep n (some a.val) (some b.val) false P N
  | .copy a => signedStep n (some a.val) none false P N
  | .not a => signedStep n (some a.val) none true P N
  | .constant _ => signedStep n none none false P N

def AgreeOn (P N : Finset Nat) (x y : List Bool) : Prop :=
  (∀ j ∈ P, x.getD j false = true → y.getD j false = true) ∧
  (∀ j ∈ N, y.getD j false = true → x.getD j false = true)

theorem pull_swap {n : Nat} (i : Instr n) (P N : Finset Nat) :
    i.pull N P = (i.pull P N).swap := by cases i <;> rfl

theorem bitpos {n : Nat} (i : Instr n) (P N : Finset Nat) (x y : List Bool)
    (hn : n ∈ P) (h : AgreeOn (i.pull P N).1 (i.pull P N).2 x y) :
    i.eval x = true → i.eval y = true := by
  cases i with
  | and a b =>
    simp only [Instr.eval, Bool.and_eq_true]
    rintro ⟨ha,hb⟩
    exact ⟨h.1 a.val (by simp [Instr.pull, signedStep, hn]) ha,
      h.1 b.val (by simp [Instr.pull, signedStep, hn]) hb⟩
  | or a b =>
    simp only [Instr.eval, Bool.or_eq_true]
    exact Or.imp (h.1 a.val (by simp [Instr.pull, signedStep, hn]))
      (h.1 b.val (by simp [Instr.pull, signedStep, hn]))
  | not a =>
    have hh := h.2 a.val (by simp [Instr.pull, signedStep, hn])
    simp only [Instr.eval] at *
    cases hx : x.getD a.val false <;> cases hy : y.getD a.val false <;> simp_all
  | copy a => exact h.1 a.val (by simp [Instr.pull, signedStep, hn])
  | constant _ => exact id

theorem append_keep (x : List Bool) (v : Bool) (j : Nat) (h : j ≠ x.length) :
    (x ++ [v]).getD j false = x.getD j false := by
  by_cases hj : j < x.length
  · exact List.getD_append x _ false j hj
  · rw [List.getD_eq_default, List.getD_eq_default]
    · omega
    · simp; omega

theorem agrees_next_pos {n : Nat} (i : Instr n) (P N : Finset Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (h : AgreeOn (i.pull P N).1 (i.pull P N).2 x y) :
    ∀ j ∈ P, (x ++ [i.eval x]).getD j false = true → (y ++ [i.eval y]).getD j false = true := by
  intro j hj
  by_cases he : j = n
  · subst j
    rw [List.getD_append_right _ _ _ _ hx.le, List.getD_append_right _ _ _ _ hy.le, hx, hy, Nat.sub_self]
    exact bitpos i P N x y hj h
  · rw [append_keep _ _ _ (by simpa [hx] using he), append_keep _ _ _ (by simpa [hy] using he)]
    apply h.1
    cases i <;> simp [Instr.pull, signedStep, he, hj]

theorem agrees_next {n : Nat} (i : Instr n) (P N : Finset Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (h : AgreeOn (i.pull P N).1 (i.pull P N).2 x y) :
    AgreeOn P N (x ++ [i.eval x]) (y ++ [i.eval y]) := by
  refine ⟨agrees_next_pos i P N x y hx hy h, agrees_next_pos i N P y x hy hx ?_⟩
  rw [pull_swap]
  exact ⟨h.2,h.1⟩

def Program.front {n k : Nat} (p : Program n k) (P N : Finset Nat) : Finset Nat × Finset Nat :=
  match p with
  | .nil => (P,N)
  | .cons i q =>
    let f := q.front P N
    i.pull f.1 f.2

theorem front_correct {n k : Nat} (p : Program n k) (P N : Finset Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (h : AgreeOn (p.front P N).1 (p.front P N).2 x y) :
    AgreeOn P N (p.run x) (p.run y) := by
  induction p generalizing x y with
  | nil => exact h
  | cons i q ih =>
    apply ih (x ++ [i.eval x]) (y ++ [i.eval y]) (by simp [hx]) (by simp [hy])
    exact agrees_next i _ _ x y hx hy h

theorem front_witness {n k : Nat} (p : Program n k) (out : Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (h1 : (p.run x).getD out false = true) (h0 : (p.run y).getD out false = false) :
    (∃ i ∈ (p.front {out} ∅).1, x.getD i false = true ∧ y.getD i false = false) ∨
    (∃ i ∈ (p.front {out} ∅).2, x.getD i false = false ∧ y.getD i false = true) := by
  by_contra h
  have hh : AgreeOn (p.front {out} ∅).1 (p.front {out} ∅).2 x y := by
    constructor
    · intro i hi hx
      cases he : y.getD i false with
      | false => exact False.elim (h (Or.inl ⟨i,hi,hx,he⟩))
      | true => rfl
    · intro i hi hy
      cases he : x.getD i false with
      | false => exact False.elim (h (Or.inr ⟨i,hi,he,hy⟩))
      | true => rfl
  have bad := (front_correct p {out} ∅ x y hx hy hh).1 out (by simp) h1
  exact Bool.noConfusion (h0.symm.trans bad)

theorem front_budget {n k : Nat} (p : Program n k) (P N : Finset Nat) :
    signedScore (p.front P N).1 (p.front P N).2 ≤ signedScore P N + k := by
  induction p with
  | nil => simp [Program.front]
  | cons i q ih =>
    let F := q.front P N
    have one : signedScore (i.pull F.1 F.2).1 (i.pull F.1 F.2).2 ≤ signedScore F.1 F.2 + 1 := by
      cases i <;> apply score_step_le
    exact one.trans (Nat.add_le_add_right ih 1)

end PEqualNP.Outside.L_meta_132996_aux

namespace PEqualNP.Outside.L_meta_132996_aux

open PEqualNP.Represents (oneEach)

def cut10 (S : Finset Nat) : Finset (Fin 10) :=
  Finset.univ.filter fun i => i.val ∈ S

theorem mem_cut10 {S : Finset Nat} {i : Fin 10} : i ∈ cut10 S ↔ i.val ∈ S := by
  simp [cut10]

theorem signedScore_cut10_le (P N : Finset Nat) :
    signedScore (cut10 P) (cut10 N) ≤ signedScore P N := by
  have hcard : (cut10 P ∪ cut10 N).card ≤ (P ∪ N).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa only [Finset.mem_union, mem_cut10, Fin.valEmbedding_apply] using hi
  have hnonempty {A B : Prop} [Decidable A] [Decidable B] (h : A → B) :
      (if A then 1 else 0 : Nat) ≤ (if B then 1 else 0) := by
    by_cases hA : A
    · simp [hA, h hA]
    · simp [hA]
  refine Nat.add_le_add (Nat.add_le_add hcard (hnonempty ?_)) (hnonempty ?_)
  · intro hn
    obtain ⟨i, hi⟩ := hn
    exact ⟨i.val, by simpa only [Finset.mem_inter, mem_cut10] using hi⟩
  · intro hn
    obtain ⟨i, hi⟩ := hn
    exact ⟨i.val, mem_cut10.mp hi⟩

theorem cut10_flip (S : Finset Nat) (u v u' v' : Fin 5) {b b' : Bool}
    (hne : b ≠ b')
    (h : ∃ i ∈ S, (oneEach u v).getD i false = b ∧ (oneEach u' v').getD i false = b') :
    ∃ i ∈ cut10 S, (oneEach u v).getD i.val false = b ∧
      (oneEach u' v').getD i.val false = b' := by
  obtain ⟨i, hi, h₁, h₂⟩ := h
  have hlen (a c : Fin 5) : (oneEach a c).length = 10 := by simp [oneEach]
  have hlt : i < 10 := by
    by_contra! hge
    rw [List.getD_eq_default _ _ (by rwa [hlen])] at h₁
    rw [List.getD_eq_default _ _ (by rwa [hlen])] at h₂
    exact hne (h₁.symm.trans h₂)
  exact ⟨⟨i, hlt⟩, mem_cut10.mpr hi, h₁, h₂⟩

theorem cut10_signed_flip (P N : Finset Nat) (u v u' v' : Fin 5)
    (h : (∃ i ∈ P, (oneEach u v).getD i false = true ∧ (oneEach u' v').getD i false = false) ∨
      (∃ i ∈ N, (oneEach u v).getD i false = false ∧ (oneEach u' v').getD i false = true)) :
    (∃ i ∈ cut10 P, (oneEach u v).getD i.val false = true ∧ (oneEach u' v').getD i.val false = false) ∨
      (∃ i ∈ cut10 N, (oneEach u v).getD i.val false = false ∧ (oneEach u' v').getD i.val false = true) := by
  rcases h with hp | hn
  · exact Or.inl (cut10_flip P u v u' v' (by decide) hp)
  · exact Or.inr (cut10_flip N u v u' v' (by decide) hn)

end PEqualNP.Outside.L_meta_132996_aux

namespace PEqualNP.Outside.L_meta_132996_aux

def target (u v : Fin 5) : Bool := Nat.testBit 18318369 (5 * u.val + v.val)

def input (u v : Fin 5) (i : Fin 10) : Bool :=
  (PEqualNP.Represents.oneEach u v).getD i.val false

/-- Every target-positive input has a signed literal separating it from every
target-negative input. -/
def SeparatesTarget (P N : Finset (Fin 10)) : Prop :=
  ∀ u v u' v' : Fin 5, target u v = true → target u' v' = false →
    (∃ i ∈ P, input u v i = true ∧ input u' v' i = false) ∨
    (∃ i ∈ N, input u v i = false ∧ input u' v' i = true)

private abbrev rowWire : Fin 5 ↪ Fin 10 := Fin.castAddEmb 5
private abbrev colWire : Fin 5 ↪ Fin 10 := Fin.natAddEmb 5

private theorem input_description : ∀ (u v : Fin 5) (i : Fin 10),
    input u v i = decide (i = rowWire u ∨ i = colWire v) := by decide +kernel

private theorem row_flip {u u' v i} (hp : input u v i = true) (hn : input u' v i = false) :
    i = rowWire u := by
  rw [input_description] at hp hn
  exact (of_decide_eq_true hp).resolve_right fun h => of_decide_eq_false hn (Or.inr h)

private theorem col_flip {u v v' i} (hp : input u v i = true) (hn : input u v' i = false) :
    i = colWire v := by
  rw [input_description] at hp hn
  exact (of_decide_eq_true hp).resolve_left fun h => of_decide_eq_false hn (Or.inl h)

private def side (w : Fin 5 ↪ Fin 10) (S : Finset (Fin 10)) : Finset (Fin 5) :=
  Finset.univ.filter fun i => w i ∈ S

private theorem mem_side {w : Fin 5 ↪ Fin 10} {S : Finset (Fin 10)} {i : Fin 5} :
    i ∈ side w S ↔ w i ∈ S := by simp [side]

private theorem side_union (w : Fin 5 ↪ Fin 10) (P N : Finset (Fin 10)) :
    side w (P ∪ N) = side w P ∪ side w N := by
  ext i
  simp only [mem_side, Finset.mem_union]

private theorem card_sides (S : Finset (Fin 10)) :
    (side rowWire S).card + (side colWire S).card = S.card := by
  have hUnion : (side rowWire S).map rowWire ∪ (side colWire S).map colWire = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_map, mem_side]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
    · intro hi
      by_cases h : i.val < 5
      · let j : Fin 5 := ⟨i.val, h⟩
        have he : rowWire j = i := Fin.ext rfl
        exact Or.inl ⟨j, he ▸ hi, he⟩
      · let j : Fin 5 := ⟨i.val - 5, by have := i.isLt; omega⟩
        have he : colWire j = i := by
          apply Fin.ext
          change 5 + (i.val - 5) = i.val
          omega
        exact Or.inr ⟨j, he ▸ hi, he⟩
  have hDisjoint : Disjoint ((side rowWire S).map rowWire) ((side colWire S).map colWire) := by
    rw [Finset.disjoint_left]
    intro i hr hc
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hr
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hc
    have h := congrArg Fin.val (hu.trans hv.symm)
    change u.val = 5 + v.val at h
    have := u.isLt
    omega
  calc
    _ = ((side rowWire S).map rowWire).card + ((side colWire S).map colWire).card := by simp
    _ = ((side rowWire S).map rowWire ∪ (side colWire S).map colWire).card :=
      (Finset.card_union_of_disjoint hDisjoint).symm
    _ = S.card := congrArg Finset.card hUnion

private def RowConstraints (P N : Finset (Fin 5)) : Prop :=
  ∀ u u' v : Fin 5, target u v = true → target u' v = false → u ∈ P ∨ u' ∈ N

private def ColConstraints (P N : Finset (Fin 5)) : Prop :=
  ∀ u v v' : Fin 5, target u v = true → target u v' = false → v ∈ P ∨ v' ∈ N

private theorem row_constraints {P N : Finset (Fin 10)} (h : SeparatesTarget P N) :
    RowConstraints (side rowWire P) (side rowWire N) := by
  intro u u' v hp hn
  rcases h u v u' v hp hn with ⟨i, hi, h₁, h₀⟩ | ⟨i, hi, h₀, h₁⟩
  · exact Or.inl (mem_side.mpr (row_flip h₁ h₀ ▸ hi))
  · exact Or.inr (mem_side.mpr (row_flip h₁ h₀ ▸ hi))

private theorem col_constraints {P N : Finset (Fin 10)} (h : SeparatesTarget P N) :
    ColConstraints (side colWire P) (side colWire N) := by
  intro u v v' hp hn
  rcases h u v u v' hp hn with ⟨i, hi, h₁, h₀⟩ | ⟨i, hi, h₀, h₁⟩
  · exact Or.inl (mem_side.mpr (col_flip h₁ h₀ ▸ hi))
  · exact Or.inr (mem_side.mpr (col_flip h₁ h₀ ▸ hi))

-- The first two coordinates name the positive and negative vertices on the
-- chosen side. The third gives a witness on the opposite side.
private abbrev Comparison := Fin 5 × Fin 5 × Fin 5

private def rowPairs : List Comparison :=
  [(3, 2, 1), (4, 2, 4), (4, 3, 4)]

private def colPairs : List Comparison :=
  [(0, 3, 0), (2, 4, 3), (3, 4, 3), (4, 2, 4)]

private def covers (P N : Finset (Fin 5)) (pairs : List Comparison) : Bool :=
  pairs.all fun t => decide (t.1 ∈ P ∨ t.2.1 ∈ N)

private theorem covers_rows {P N : Finset (Fin 5)} (h : RowConstraints P N) :
    covers P N rowPairs = true := by
  have hw : ∀ t : Comparison, t ∈ rowPairs →
      target t.1 t.2.2 = true ∧ target t.2.1 t.2.2 = false := by decide +kernel
  exact List.all_eq_true.mpr fun t ht =>
    decide_eq_true (h t.1 t.2.1 t.2.2 (hw t ht).1 (hw t ht).2)

private theorem covers_cols {P N : Finset (Fin 5)} (h : ColConstraints P N) :
    covers P N colPairs = true := by
  have hw : ∀ t : Comparison, t ∈ colPairs →
      target t.2.2 t.1 = true ∧ target t.2.2 t.2.1 = false := by decide +kernel
  exact List.all_eq_true.mpr fun t ht =>
    decide_eq_true (h t.2.2 t.1 t.2.1 (hw t ht).1 (hw t ht).2)

-- Each certificate considers only the 4^5 sign patterns for its side.
set_option maxHeartbeats 0 in
private theorem row_certificate : ∀ P N : Finset (Fin 5),
    covers P N rowPairs = true → 2 ≤ (P ∪ N).card := by decide +kernel

set_option maxHeartbeats 0 in
private theorem col_certificate : ∀ P N : Finset (Fin 5), covers P N colPairs = true →
    4 ≤ (P ∪ N).card + (if (P ∩ N).Nonempty then 1 else 0) + (if N.Nonempty then 1 else 0) := by
  decide +kernel

private theorem bonus_le {A B : Prop} [Decidable A] [Decidable B] (h : A → B) :
    (if A then 1 else 0 : Nat) ≤ (if B then 1 else 0 : Nat) := by
  by_cases ha : A
  · simp [ha, h ha]
  · simp [ha]

/-- A signed separator for this table has score at least six. -/
theorem signedTarget_lower_bound (P N : Finset (Fin 10)) (h : SeparatesTarget P N) :
    6 ≤ (P ∪ N).card + (if (P ∩ N).Nonempty then 1 else 0) + (if N.Nonempty then 1 else 0) := by
  have hr := row_certificate _ _ (covers_rows (row_constraints h))
  have hc := col_certificate _ _ (covers_cols (col_constraints h))
  have ht := card_sides (P ∪ N)
  rw [side_union, side_union] at ht
  have hBoth : (side colWire P ∩ side colWire N).Nonempty → (P ∩ N).Nonempty := by
    rintro ⟨i, hi⟩
    simp only [Finset.mem_inter, mem_side] at hi
    exact ⟨colWire i, Finset.mem_inter.mpr hi⟩
  have hNeg : (side colWire N).Nonempty → N.Nonempty := by
    rintro ⟨i, hi⟩
    exact ⟨colWire i, mem_side.mp hi⟩
  have hd := bonus_le hBoth
  have hn := bonus_le hNeg
  omega

end PEqualNP.Outside.L_meta_132996_aux

open PEqualNP.Outside.L_meta_132996_aux in
theorem PEqualNP.Outside.L_meta_132996 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18318369 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hF, hB, hS, hR⟩
  obtain ⟨p, hp⟩ := toFour C hF hB hS
  let front := p.front {13} ∅
  have sep : SeparatesTarget (cut10 front.1) (cut10 front.2) := by
    intro u v u' v' hyes hno
    let x := PEqualNP.Represents.oneEach u v
    let y := PEqualNP.Represents.oneEach u' v'
    have hx : x.length = 10 := by simp [x, PEqualNP.Represents.oneEach]
    have hy : y.length = 10 := by simp [y, PEqualNP.Represents.oneEach]
    have h1 : (p.run x).getD 13 false = true := (hp x hx).trans ((hR u v).trans hyes)
    have h0 : (p.run y).getD 13 false = false := (hp y hy).trans ((hR u' v').trans hno)
    exact cut10_signed_flip front.1 front.2 u v u' v' (front_witness p 13 x y hx hy h1 h0)
  have lower : 6 ≤ signedScore (cut10 front.1) (cut10 front.2) := signedTarget_lower_bound _ _ sep
  have upper : signedScore front.1 front.2 ≤ 5 := by
    simpa [front] using front_budget p ({13} : Finset Nat) ∅
  exact (by decide : ¬ (6 ≤ 5)) (lower.trans ((signedScore_cut10_le _ _).trans upper))
