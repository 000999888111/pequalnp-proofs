import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7456
open PEqualNP.UniformTemplate

private def T : List Rule := [PEqualNP.UniformTemplate.Rule.prev 84, PEqualNP.UniformTemplate.Rule.prev 94, PEqualNP.UniformTemplate.Rule.prev 104, PEqualNP.UniformTemplate.Rule.prev 105, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 7 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 17 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 17 38, PEqualNP.UniformTemplate.Rule.and 25 29, PEqualNP.UniformTemplate.Rule.and 40 36, PEqualNP.UniformTemplate.Rule.and 17 41, PEqualNP.UniformTemplate.Rule.and 40 33, PEqualNP.UniformTemplate.Rule.and 17 43, PEqualNP.UniformTemplate.Rule.ex 1 44, PEqualNP.UniformTemplate.Rule.and 21 1, PEqualNP.UniformTemplate.Rule.and 21 2, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.and 29 33, PEqualNP.UniformTemplate.Rule.and 46 49, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 45 52, PEqualNP.UniformTemplate.Rule.and 46 35, PEqualNP.UniformTemplate.Rule.and 29 36, PEqualNP.UniformTemplate.Rule.and 46 55, PEqualNP.UniformTemplate.Rule.and 25 33, PEqualNP.UniformTemplate.Rule.and 47 57, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.not 59, PEqualNP.UniformTemplate.Rule.and 60 61, PEqualNP.UniformTemplate.Rule.and 47 34, PEqualNP.UniformTemplate.Rule.and 25 36, PEqualNP.UniformTemplate.Rule.and 47 64, PEqualNP.UniformTemplate.Rule.and 48 40, PEqualNP.UniformTemplate.Rule.ex 1 66, PEqualNP.UniformTemplate.Rule.and 60 59, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.and 48 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 48 72, PEqualNP.UniformTemplate.Rule.and 68 67, PEqualNP.UniformTemplate.Rule.and 53 46, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 1 76, PEqualNP.UniformTemplate.Rule.and 53 17, PEqualNP.UniformTemplate.Rule.or 37 78, PEqualNP.UniformTemplate.Rule.and 62 63, PEqualNP.UniformTemplate.Rule.and 70 71, PEqualNP.UniformTemplate.Rule.or 80 81, PEqualNP.UniformTemplate.Rule.or 79 82, PEqualNP.UniformTemplate.Rule.or 77 83, PEqualNP.UniformTemplate.Rule.and 62 47, PEqualNP.UniformTemplate.Rule.not 85, PEqualNP.UniformTemplate.Rule.and 2 86, PEqualNP.UniformTemplate.Rule.and 62 17, PEqualNP.UniformTemplate.Rule.or 39 88, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 70 73, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.or 87 93, PEqualNP.UniformTemplate.Rule.and 70 48, PEqualNP.UniformTemplate.Rule.not 95, PEqualNP.UniformTemplate.Rule.and 3 96, PEqualNP.UniformTemplate.Rule.and 70 17, PEqualNP.UniformTemplate.Rule.or 42 98, PEqualNP.UniformTemplate.Rule.and 53 56, PEqualNP.UniformTemplate.Rule.and 62 65, PEqualNP.UniformTemplate.Rule.or 100 101, PEqualNP.UniformTemplate.Rule.or 99 102, PEqualNP.UniformTemplate.Rule.or 97 103, PEqualNP.UniformTemplate.Rule.or 4 74, PEqualNP.UniformTemplate.Rule.not 105]

private theorem iterAdd (n r m : ℕ) (T : List Rule) (a b : ℕ) (s : List ℕ) :
    iter n r m T (a+b) s = iter n r m T b (iter n r m T a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
      rw [Nat.succ_add, iter, iter, ih]

private theorem iterFixed (n r m : ℕ) (T : List Rule) (s : List ℕ)
    (h : round n r m T s = s) (a : ℕ) :
    iter n r m T a s = s := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iter, h, ih]

private def stateAt (n r m t : ℕ) (T : List Rule) : List ℕ :=
  iter n r m T t (T.map fun _ => 0)

private def outputAt (n r m t : ℕ) (T : List Rule) : Bool :=
  getRel (stateAt n r m t T) T.length == 2^(n^r)-1

private theorem answerAt (n r m t : ℕ) (T : List Rule)
    (h : round n r m T (stateAt n r m t T) = stateAt n r m t T)
    (hle : t ≤ T.length * n^r) :
    answer n r m T = outputAt n r m t T := by
  unfold answer outputAt
  rw [show T.length * n^r = t + (T.length * n^r-t) by omega, iterAdd]
  change (getRel (iter n r m T _ (stateAt n r m t T)) T.length == _) = _
  rw [iterFixed n r m T _ h]

private def graphBound (n : ℕ) : ℕ := 2^(n*(n-1)/2)

private theorem testBitPower (k t : ℕ) : (1 <<< t : ℕ).testBit k = (t == k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff, beq_iff_eq]

private theorem foldMaskBit (p : ℕ → Bool) (ts : List ℕ) (x k : ℕ) :
    (ts.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) x).testBit k =
      (x.testBit k || ts.any (fun t => p t && (t == k))) := by
  induction ts generalizing x with
  | nil => simp
  | cons t ts ih =>
      rw [List.foldl_cons, ih]
      cases h : p t
      · simp [h]
      · simp only [h, ite_true, Nat.testBit_or, testBitPower, List.any_cons,
          Bool.true_and, Bool.or_assoc]

private theorem maskBit (N : ℕ) (p : ℕ → Bool) (k : ℕ) :
    (maskOf N p).testBit k = (decide (k < N) && p k) := by
  rw [maskOf, foldMaskBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨j,hj,h⟩
    have hh : p j = true ∧ (j == k) = true := by simpa only [Bool.and_eq_true] using h
    obtain ⟨hp,he⟩ := hh
    have e : j = k := beq_iff_eq.mp he
    subst j
    exact ⟨decide_eq_true (List.mem_range.mp hj),hp⟩
  · rintro ⟨hb,hp⟩
    exact ⟨k,List.mem_range.mpr (of_decide_eq_true hb),by simp [hp]⟩

private def allGraph (n : ℕ) : ℕ := 2 ^ graphBound n - 1

private theorem allGraphBit (n m : ℕ) (hm : m < graphBound n) :
    (allGraph n).testBit m = true := by
  simp [allGraph, Nat.testBit_two_pow_sub_one, hm]

private def joinHalves {n : Nat} (hi lo : BitVec (2^n)) : BitVec (2^(n+1)) :=
  (hi ++ lo).cast (by rw [Nat.pow_succ, Nat.mul_two])

private theorem joinBit {n : Nat} (hi lo : BitVec (2^n)) (r : Nat) :
    (joinHalves hi lo).getLsbD r =
      if r < 2^n then lo.getLsbD r else hi.getLsbD (r - 2^n) := by
  simp only [joinHalves, BitVec.getLsbD_cast, BitVec.getLsbD_append]

private def binaryColumn : (n i : Nat) → BitVec (2^n)
  | 0, _ => 0
  | n+1, i =>
      if i < n then
        let old := binaryColumn n i
        joinHalves old old
      else
        joinHalves (BitVec.allOnes (2^n)) 0

private theorem binaryColumnBit {n i r : Nat} (hi : i < n) (hr : r < 2^n) :
    (binaryColumn n i).getLsbD r = r.testBit i := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    have half : r - 2^n < 2^n := by rw [Nat.pow_succ, Nat.mul_two] at hr; omega
    by_cases lower : i < n
    · rw [binaryColumn, ite_eq_left lower, joinBit]
      by_cases head : r < 2^n
      · exact (ite_eq_left head).trans (ih lower head)
      · rw [ite_eq_right head, ih lower half]
        have split : 2^n+(r-2^n)=r := by omega
        exact ((congrArg (fun t : Nat => t.testBit i) split).symm.trans
          (Nat.testBit_two_pow_add_gt lower (r-2^n))).symm
    · have eq : i=n := by omega
      subst i
      rw [binaryColumn, ite_eq_right (by omega), joinBit]
      by_cases head : r < 2^n
      · rw [ite_eq_left head, Nat.testBit_lt_two_pow head]
        simp [BitVec.getLsbD]
      · rw [ite_eq_right head, BitVec.getLsbD_allOnes,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt head) hr]
        exact decide_eq_true half

private def graphColumn (n e : ℕ) : ℕ :=
  if e < n*(n-1)/2 then (binaryColumn (n*(n-1)/2) e).toNat else 0

private theorem graphColumnBit (n e m : ℕ) (hm : m < graphBound n) :
    (graphColumn n e).testBit m = m.testBit e := by
  unfold graphColumn
  by_cases h : e < n*(n-1)/2
  · rw [ite_eq_left h]
    exact binaryColumnBit h hm
  · rw [ite_eq_right h, Nat.zero_testBit]
    symm
    apply Nat.testBit_lt_two_pow
    exact hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))

private def readRel (n r m : ℕ) (R : List ℕ) : ℕ :=
  maskOf (n^r) (fun t => (R.getD t 0).testBit m)

private theorem readNil (n r m : ℕ) : readRel n r m [] = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [readRel, maskBit]

private def getPacked (s : List (List ℕ)) (i : ℕ) : List ℕ := s.getD (i-1) []

private theorem getRelRead (n r m i : ℕ) (s : List (List ℕ)) :
    getRel (s.map (readRel n r m)) i = readRel n r m (getPacked s i) := by
  unfold getRel getPacked
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : s[i-1]? <;> simp [readNil]

private def orBits : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| orBits xs

private theorem orBitsRead (l : List ℕ) (m : ℕ) :
    (orBits l).testBit m = l.any (fun x => x.testBit m) := by
  induction l with
  | nil => simp [orBits]
  | cons a b ih => simp [orBits, Nat.testBit_or, ih]

private def packRule (n r : ℕ) (prv cur : List (List ℕ)) (rl : Rule) : List ℕ :=
  (List.range (n^r)).map fun t =>
    match rl with
    | .E a b => if dig n t a = dig n t b then 0 else
        graphColumn n (pairIdx (dig n t a) (dig n t b))
    | .eq a b => if dig n t a = dig n t b then allGraph n else 0
    | .lt a b => if dig n t a < dig n t b then allGraph n else 0
    | .and i j => (getPacked cur i).getD t 0 &&& (getPacked cur j).getD t 0
    | .or i j => (getPacked cur i).getD t 0 ||| (getPacked cur j).getD t 0
    | .not i => allGraph n ^^^ (getPacked cur i).getD t 0
    | .ex a i => orBits ((List.range n).map fun v =>
        let t' := setDig n t a v
        if t' < n^r then (getPacked cur i).getD t' 0 else 0)
    | .prev i => (getPacked prv i).getD t 0

private theorem rangeMap (N t : ℕ) (f : ℕ → ℕ) (h : t < N) :
    ((List.range N).map f).getD t 0 = f t := by
  simp [h]

private theorem packRuleRead (n r m : ℕ) (hm : m < graphBound n)
    (prv cur : List (List ℕ)) (rl : Rule) :
    readRel n r m (packRule n r prv cur rl) =
      evalRule n r m (prv.map (readRel n r m)) (cur.map (readRel n r m)) rl := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [show readRel n r m (packRule n r prv cur rl) =
    maskOf (n^r) (fun u => ((packRule n r prv cur rl).getD u 0).testBit m) from rfl, maskBit]
  by_cases ht : t < n^r
  · simp only [decide_eq_true ht, Bool.true_and]
    unfold packRule
    rw [rangeMap _ _ _ ht]
    cases rl with
    | E a b =>
      simp only [evalRule, maskBit, decide_eq_true ht, Bool.true_and]
      by_cases h : dig n t a = dig n t b
      · simp [h, adj]
      · simp [h, adj, graphColumnBit _ _ _ hm]
    | eq a b =>
      simp only [evalRule, maskBit, decide_eq_true ht, Bool.true_and]
      by_cases h : dig n t a = dig n t b <;> simp [h, allGraphBit _ _ hm]
    | lt a b =>
      simp only [evalRule, maskBit, decide_eq_true ht, Bool.true_and]
      by_cases h : dig n t a < dig n t b <;> simp [h, allGraphBit _ _ hm]
    | and i j =>
      simp only [evalRule, Nat.testBit_and, getRelRead]; simp [readRel, maskBit, ht]
    | or i j =>
      simp only [evalRule, Nat.testBit_or, getRelRead]; simp [readRel, maskBit, ht]
    | not i =>
      simp only [evalRule, Nat.testBit_xor, getRelRead]
      simp [readRel, maskBit, ht, allGraphBit _ _ hm, Nat.testBit_two_pow_sub_one]
    | prev i =>
      simp only [evalRule, getRelRead]; simp [readRel, maskBit, ht]
    | ex a i =>
      simp only [evalRule, maskBit, decide_eq_true ht, Bool.true_and]
      rw [orBitsRead, List.any_map]
      congr 1
      funext v
      simp only [Function.comp_apply, getRelRead]
      simp only [readRel, maskBit]
      by_cases hv : setDig n t a v < n^r <;> simp [hv]
  · simp only [decide_eq_false ht, Bool.false_and]
    cases rl <;> simp only [evalRule, getRelRead, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
      simp [maskBit, readRel, ht, Nat.testBit_two_pow_sub_one]

private def packRound (n r : ℕ) (T : List Rule) (prv : List (List ℕ)) : List (List ℕ) :=
  T.foldl (fun cur rl => cur ++ [packRule n r prv cur rl]) []

private theorem packRoundRead (n r m : ℕ) (hm : m < graphBound n)
    (T : List Rule) (prv : List (List ℕ)) :
    (packRound n r T prv).map (readRel n r m) =
      round n r m T (prv.map (readRel n r m)) := by
  have h (rules : List Rule) (cur : List (List ℕ)) :
      (rules.foldl (fun cur rl => cur ++ [packRule n r prv cur rl]) cur).map (readRel n r m) =
        rules.foldl (fun cur rl =>
          cur ++ [evalRule n r m (prv.map (readRel n r m)) cur rl]) (cur.map (readRel n r m)) := by
    induction rules generalizing cur with
    | nil => rfl
    | cons rl rules ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, List.map_append, List.map_singleton,
        packRuleRead n r m hm]
  exact h T []

private def packIter (n r : ℕ) (T : List Rule) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, s => s
  | t+1, s => packIter n r T t (packRound n r T s)

private theorem packIterRead (n r m : ℕ) (hm : m < graphBound n)
    (T : List Rule) (t : ℕ) (S : List (List ℕ)) :
    (packIter n r T t S).map (readRel n r m) = iter n r m T t (S.map (readRel n r m)) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => rw [packIter, iter, ih, packRoundRead n r m hm]

private def packState (n r t : ℕ) (T : List Rule) : List (List ℕ) :=
  packIter n r T t (T.map fun _ => [])

private theorem packStateRead (n r m : ℕ) (hm : m < graphBound n) (t : ℕ) (T : List Rule) :
    (packState n r t T).map (readRel n r m) = stateAt n r m t T := by
  rw [packState, stateAt, packIterRead n r m hm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact readNil n r m

private theorem maskAll (N : ℕ) (p : ℕ → Bool) :
    maskOf N p = 2^N-1 ↔ ∀ t < N, p t = true := by
  constructor
  · intro h t ht
    have e := congrArg (fun q : ℕ => q.testBit t) h
    simpa [maskBit, Nat.testBit_two_pow_sub_one, ht] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < N
    · simp [maskBit, Nat.testBit_two_pow_sub_one, ht, h t ht]
    · simp [maskBit, Nat.testBit_two_pow_sub_one, ht]

private def packedOutput (n r t : ℕ) (T : List Rule) : ℕ :=
  let v := getPacked (packState n r t T) T.length
  (List.range (n^r)).foldr (fun i a => v.getD i 0 &&& a) (allGraph n)

private theorem testAndFold (l : List ℕ) (f : ℕ → ℕ) (x m : ℕ) :
    (l.foldr (fun i a => f i &&& a) x).testBit m =
      (l.all (fun i => (f i).testBit m) && x.testBit m) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [Nat.testBit_and, ih, Bool.and_assoc]

private theorem readPackedOutput (n r t m : ℕ) (hm : m < graphBound n) (T : List Rule)
    (hfix : packRound n r T (packState n r t T) = packState n r t T)
    (hle : t ≤ T.length * n^r) :
    answer n r m T = (packedOutput n r t T).testBit m := by
  have hf := congrArg (List.map (readRel n r m)) hfix
  rw [packRoundRead n r m hm, packStateRead n r m hm] at hf
  rw [answerAt n r m t T hf hle]
  unfold outputAt packedOutput
  rw [← packStateRead n r m hm, getRelRead, testAndFold, allGraphBit n m hm, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, readRel, maskAll, List.all_eq_true]
  simp [List.mem_range]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stable1 : packRound 1 2 T (packState 1 2 7 T) = packState 1 2 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem output1 : packedOutput 1 2 7 T = maskOf (graphBound 1) (threeCol 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stable2 : packRound 2 2 T (packState 2 2 7 T) = packState 2 2 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem output2 : packedOutput 2 2 7 T = maskOf (graphBound 2) (threeCol 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stable3 : packRound 3 2 T (packState 3 2 7 T) = packState 3 2 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem output3 : packedOutput 3 2 7 T = maskOf (graphBound 3) (threeCol 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stable4 : packRound 4 2 T (packState 4 2 7 T) = packState 4 2 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem output4 : packedOutput 4 2 7 T = maskOf (graphBound 4) (threeCol 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stable5 : packRound 5 2 T (packState 5 2 7 T) = packState 5 2 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem output5 : packedOutput 5 2 7 T = maskOf (graphBound 5) (threeCol 5) := by decide +kernel

private theorem agreement : rightTo 5 2 T = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro m hm
  apply beq_iff_eq.mpr
  have hk' := List.mem_range.mp hk
  have hm' : m < graphBound (k+1) := List.mem_range.mp hm
  interval_cases k
  · change answer 1 2 m T = threeCol 1 m
    rw [readPackedOutput 1 2 7 m hm' T stable1 (by decide), output1, maskBit]
    simp [hm']
  · change answer 2 2 m T = threeCol 2 m
    rw [readPackedOutput 2 2 7 m hm' T stable2 (by decide), output2, maskBit]
    simp [hm']
  · change answer 3 2 m T = threeCol 3 m
    rw [readPackedOutput 3 2 7 m hm' T stable3 (by decide), output3, maskBit]
    simp [hm']
  · change answer 4 2 m T = threeCol 4 m
    rw [readPackedOutput 4 2 7 m hm' T stable4 (by decide), output4, maskBit]
    simp [hm']
  · change answer 5 2 m T = threeCol 5 m
    rw [readPackedOutput 5 2 7 m hm' T stable5 (by decide), output5, maskBit]
    simp [hm']
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stableSix : round 6 2 13420 T (stateAt 6 2 13420 7 T) = stateAt 6 2 13420 7 T := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem falseSix : outputAt 6 2 13420 7 T = false := by decide +kernel

end PEqualNP.Outside.L_lib_7456

open PEqualNP.Outside.L_lib_7456 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7456 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 84, PEqualNP.UniformTemplate.Rule.prev 94, PEqualNP.UniformTemplate.Rule.prev 104, PEqualNP.UniformTemplate.Rule.prev 105, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.and 7 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 17 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 17 38, PEqualNP.UniformTemplate.Rule.and 25 29, PEqualNP.UniformTemplate.Rule.and 40 36, PEqualNP.UniformTemplate.Rule.and 17 41, PEqualNP.UniformTemplate.Rule.and 40 33, PEqualNP.UniformTemplate.Rule.and 17 43, PEqualNP.UniformTemplate.Rule.ex 1 44, PEqualNP.UniformTemplate.Rule.and 21 1, PEqualNP.UniformTemplate.Rule.and 21 2, PEqualNP.UniformTemplate.Rule.and 21 3, PEqualNP.UniformTemplate.Rule.and 29 33, PEqualNP.UniformTemplate.Rule.and 46 49, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 45 52, PEqualNP.UniformTemplate.Rule.and 46 35, PEqualNP.UniformTemplate.Rule.and 29 36, PEqualNP.UniformTemplate.Rule.and 46 55, PEqualNP.UniformTemplate.Rule.and 25 33, PEqualNP.UniformTemplate.Rule.and 47 57, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.not 59, PEqualNP.UniformTemplate.Rule.and 60 61, PEqualNP.UniformTemplate.Rule.and 47 34, PEqualNP.UniformTemplate.Rule.and 25 36, PEqualNP.UniformTemplate.Rule.and 47 64, PEqualNP.UniformTemplate.Rule.and 48 40, PEqualNP.UniformTemplate.Rule.ex 1 66, PEqualNP.UniformTemplate.Rule.and 60 59, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.and 48 34, PEqualNP.UniformTemplate.Rule.and 25 35, PEqualNP.UniformTemplate.Rule.and 48 72, PEqualNP.UniformTemplate.Rule.and 68 67, PEqualNP.UniformTemplate.Rule.and 53 46, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 1 76, PEqualNP.UniformTemplate.Rule.and 53 17, PEqualNP.UniformTemplate.Rule.or 37 78, PEqualNP.UniformTemplate.Rule.and 62 63, PEqualNP.UniformTemplate.Rule.and 70 71, PEqualNP.UniformTemplate.Rule.or 80 81, PEqualNP.UniformTemplate.Rule.or 79 82, PEqualNP.UniformTemplate.Rule.or 77 83, PEqualNP.UniformTemplate.Rule.and 62 47, PEqualNP.UniformTemplate.Rule.not 85, PEqualNP.UniformTemplate.Rule.and 2 86, PEqualNP.UniformTemplate.Rule.and 62 17, PEqualNP.UniformTemplate.Rule.or 39 88, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 70 73, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.or 87 93, PEqualNP.UniformTemplate.Rule.and 70 48, PEqualNP.UniformTemplate.Rule.not 95, PEqualNP.UniformTemplate.Rule.and 3 96, PEqualNP.UniformTemplate.Rule.and 70 17, PEqualNP.UniformTemplate.Rule.or 42 98, PEqualNP.UniformTemplate.Rule.and 53 56, PEqualNP.UniformTemplate.Rule.and 62 65, PEqualNP.UniformTemplate.Rule.or 100 101, PEqualNP.UniformTemplate.Rule.or 99 102, PEqualNP.UniformTemplate.Rule.or 97 103, PEqualNP.UniformTemplate.Rule.or 4 74, PEqualNP.UniformTemplate.Rule.not 105]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 5 2 T = true ∧
  PEqualNP.UniformTemplate.answer 6 2 13420 T = false ∧
  PEqualNP.UniformTemplate.threeCol 6 13420 = true)) := by
  change PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
    PEqualNP.UniformTemplate.rightTo 5 2 T = true ∧
    PEqualNP.UniformTemplate.answer 6 2 13420 T = false ∧
    PEqualNP.UniformTemplate.threeCol 6 13420 = true
  refine ⟨by decide +kernel, agreement, ?_, by decide +kernel⟩
  rw [answerAt 6 2 13420 7 T stableSix (by decide)]
  exact falseSix
