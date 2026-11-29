import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69713_aux

set_option maxRecDepth 16000 in
def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [13, 18]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [9, 17]⟩,
    ⟨.and, [5, 19]⟩,
    ⟨.and, [8, 18]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.and, [15, 19]⟩,
    ⟨.and, [17, 20]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.and, [6, 24]⟩,
    ⟨.and, [7, 24]⟩,
    ⟨.and, [8, 28]⟩,
    ⟨.and, [16, 25]⟩,
    ⟨.and, [13, 29]⟩,
    ⟨.and, [23, 29]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.and, [15, 25]⟩,
    ⟨.and, [10, 29]⟩,
    ⟨.and, [17, 21]⟩,
    ⟨.and, [14, 32]⟩,
    ⟨.and, [5, 16]⟩,
    ⟨.and, [20, 23]⟩,
    ⟨.and, [14, 31]⟩,
    ⟨.and, [15, 23]⟩,
    ⟨.and, [16, 23]⟩,
    ⟨.and, [15, 26]⟩,
    ⟨.and, [20, 25]⟩,
    ⟨.and, [15, 24]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.and, [16, 26]⟩,
    ⟨.and, [14, 46]⟩,
    ⟨.and, [21, 25]⟩,
    ⟨.and, [20, 24]⟩,
    ⟨.and, [21, 26]⟩,
    ⟨.and, [5, 28]⟩,
    ⟨.and, [13, 27]⟩,
    ⟨.and, [10, 34]⟩,
    ⟨.and, [10, 20]⟩,
    ⟨.and, [17, 28]⟩,
    ⟨.and, [15, 22]⟩,
    ⟨.and, [10, 27]⟩,
    ⟨.and, [16, 22]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [14, 33]⟩,
    ⟨.and, [10, 30]⟩,
    ⟨.and, [23, 27]⟩,
    ⟨.and, [16, 24]⟩,
    ⟨.or, [47, 60]⟩,
    ⟨.or, [55, 64]⟩,
    ⟨.or, [39, 43]⟩,
    ⟨.or, [40, 58]⟩,
    ⟨.or, [52, 72]⟩,
    ⟨.or, [49, 62]⟩,
    ⟨.or, [33, 37]⟩,
    ⟨.or, [66, 68]⟩,
    ⟨.or, [53, 81]⟩,
    ⟨.or, [35, 44]⟩,
    ⟨.or, [45, 73]⟩,
    ⟨.or, [48, 82]⟩,
    ⟨.or, [22, 54]⟩,
    ⟨.or, [75, 86]⟩,
    ⟨.or, [38, 42]⟩,
    ⟨.or, [32, 87]⟩,
    ⟨.or, [17, 30]⟩,
    ⟨.or, [65, 70]⟩,
    ⟨.or, [89, 90]⟩,
    ⟨.or, [61, 80]⟩,
    ⟨.or, [63, 71]⟩,
    ⟨.or, [74, 91]⟩,
    ⟨.or, [34, 92]⟩,
    ⟨.or, [41, 56]⟩,
    ⟨.or, [51, 56]⟩,
    ⟨.or, [84, 85]⟩,
    ⟨.or, [53, 57]⟩,
    ⟨.or, [50, 76]⟩,
    ⟨.or, [36, 83]⟩,
    ⟨.or, [31, 58]⟩,
    ⟨.or, [77, 78]⟩,
    ⟨.or, [74, 93]⟩,
    ⟨.or, [67, 79]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 107]⟩,
    ⟨.and, [2, 108]⟩,
    ⟨.and, [1, 109]⟩,
    ⟨.and, [0, 110]⟩,
    ⟨.and, [108, 109]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [111, 113]⟩,
    ⟨.and, [107, 110]⟩,
    ⟨.and, [111, 114]⟩,
    ⟨.and, [4, 115]⟩,
    ⟨.and, [4, 112]⟩,
    ⟨.and, [111, 115]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 113]⟩,
    ⟨.and, [117, 124]⟩,
    ⟨.and, [4, 114]⟩,
    ⟨.and, [108, 123]⟩,
    ⟨.and, [114, 119]⟩,
    ⟨.and, [3, 118]⟩,
    ⟨.and, [116, 119]⟩,
    ⟨.and, [1, 122]⟩,
    ⟨.and, [4, 126]⟩,
    ⟨.and, [117, 121]⟩,
    ⟨.and, [110, 125]⟩,
    ⟨.and, [112, 118]⟩,
    ⟨.and, [107, 127]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 120]⟩,
    ⟨.and, [116, 122]⟩,
    ⟨.and, [115, 116]⟩,
    ⟨.and, [112, 114]⟩,
    ⟨.and, [117, 123]⟩,
    ⟨.and, [109, 110]⟩,
    ⟨.and, [124, 127]⟩,
    ⟨.and, [116, 121]⟩,
    ⟨.and, [109, 123]⟩,
    ⟨.and, [112, 113]⟩,
    ⟨.and, [113, 121]⟩,
    ⟨.and, [0, 118]⟩,
    ⟨.and, [124, 125]⟩,
    ⟨.and, [110, 120]⟩,
    ⟨.and, [118, 119]⟩,
    ⟨.and, [119, 120]⟩,
    ⟨.and, [117, 122]⟩,
    ⟨.and, [111, 112]⟩,
    ⟨.and, [114, 121]⟩,
    ⟨.and, [116, 123]⟩,
    ⟨.and, [2, 122]⟩,
    ⟨.and, [113, 119]⟩,
    ⟨.and, [3, 120]⟩,
    ⟨.and, [110, 118]⟩,
    ⟨.and, [112, 117]⟩,
    ⟨.and, [112, 116]⟩,
    ⟨.and, [112, 120]⟩,
    ⟨.and, [107, 125]⟩,
    ⟨.or, [131, 133]⟩,
    ⟨.or, [153, 154]⟩,
    ⟨.or, [145, 155]⟩,
    ⟨.or, [134, 140]⟩,
    ⟨.or, [146, 151]⟩,
    ⟨.or, [158, 159]⟩,
    ⟨.or, [128, 155]⟩,
    ⟨.or, [112, 115]⟩,
    ⟨.or, [150, 167]⟩,
    ⟨.or, [152, 170]⟩,
    ⟨.or, [113, 174]⟩,
    ⟨.or, [142, 157]⟩,
    ⟨.or, [135, 166]⟩,
    ⟨.or, [126, 148]⟩,
    ⟨.or, [141, 173]⟩,
    ⟨.or, [136, 165]⟩,
    ⟨.or, [143, 164]⟩,
    ⟨.or, [139, 148]⟩,
    ⟨.or, [147, 181]⟩,
    ⟨.or, [162, 171]⟩,
    ⟨.or, [149, 178]⟩,
    ⟨.or, [129, 157]⟩,
    ⟨.or, [156, 180]⟩,
    ⟨.or, [134, 151]⟩,
    ⟨.or, [138, 177]⟩,
    ⟨.or, [169, 186]⟩,
    ⟨.or, [161, 184]⟩,
    ⟨.or, [176, 192]⟩,
    ⟨.or, [130, 175]⟩,
    ⟨.or, [167, 182]⟩,
    ⟨.or, [144, 191]⟩,
    ⟨.or, [187, 189]⟩,
    ⟨.or, [146, 168]⟩,
    ⟨.or, [132, 172]⟩,
    ⟨.or, [168, 170]⟩,
    ⟨.or, [137, 188]⟩,
    ⟨.or, [167, 193]⟩,
    ⟨.or, [142, 195]⟩,
    ⟨.or, [160, 179]⟩,
    ⟨.or, [131, 198]⟩,
    ⟨.or, [145, 190]⟩,
    ⟨.or, [163, 200]⟩,
    ⟨.and, [96, 206]⟩,
    ⟨.and, [99, 194]⟩,
    ⟨.and, [104, 196]⟩,
    ⟨.and, [95, 197]⟩,
    ⟨.and, [52, 208]⟩,
    ⟨.and, [106, 202]⟩,
    ⟨.and, [101, 205]⟩,
    ⟨.and, [105, 203]⟩,
    ⟨.and, [103, 183]⟩,
    ⟨.and, [100, 204]⟩,
    ⟨.and, [98, 199]⟩,
    ⟨.and, [94, 207]⟩,
    ⟨.and, [69, 201]⟩,
    ⟨.and, [41, 169]⟩,
    ⟨.and, [102, 185]⟩,
    ⟨.and, [88, 155]⟩,
    ⟨.and, [30, 152]⟩,
    ⟨.and, [34, 162]⟩,
    ⟨.and, [59, 134]⟩,
    ⟨.and, [51, 145]⟩,
    ⟨.and, [97, 171]⟩,
    ⟨.or, [217, 226]⟩,
    ⟨.or, [224, 229]⟩,
    ⟨.or, [215, 216]⟩,
    ⟨.or, [218, 219]⟩,
    ⟨.or, [227, 233]⟩,
    ⟨.or, [210, 214]⟩,
    ⟨.or, [221, 225]⟩,
    ⟨.or, [228, 232]⟩,
    ⟨.or, [213, 223]⟩,
    ⟨.or, [209, 237]⟩,
    ⟨.or, [236, 239]⟩,
    ⟨.or, [220, 235]⟩,
    ⟨.or, [211, 230]⟩,
    ⟨.or, [212, 241]⟩,
    ⟨.or, [238, 240]⟩,
    ⟨.or, [234, 244]⟩,
    ⟨.or, [222, 242]⟩,
    ⟨.or, [243, 245]⟩,
    ⟨.or, [231, 246]⟩,
    ⟨.or, [247, 248]⟩], 249⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem fan : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

open PEqualNP.MetaComplexity

-- The column evaluation lemmas are from L_meta_10750.
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

-- The input indexing lemmas are from MetaComplexity.Helpers.Columns.
theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j


def joinHalves {{n : Nat}} (hi lo : BitVec (2^n)) : BitVec (2^(n+1)) :=
  (hi ++ lo).cast (by rw [Nat.pow_succ, Nat.mul_two])

theorem joinBit {{n : Nat}} (hi lo : BitVec (2^n)) (r : Nat) :
    (joinHalves hi lo).getLsbD r =
      if r < 2^n then lo.getLsbD r else hi.getLsbD (r - 2^n) := by
  simp only [joinHalves, BitVec.getLsbD_cast, BitVec.getLsbD_append]

def binaryColumn : (n i : Nat) → BitVec (2^n)
  | 0, _ => 0
  | n+1, i =>
      if i < n then
        let old := binaryColumn n i
        joinHalves old old
      else
        joinHalves (BitVec.allOnes (2^n)) 0

theorem binaryColumnBit {{n i r : Nat}} (hi : i < n) (hr : r < 2^n) :
    (binaryColumn n i).getLsbD r = r.testBit i := by
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    have half : r - 2^n < 2^n := by rw [Nat.pow_succ, Nat.mul_two] at hr; omega
    by_cases lower : i < n
    · rw [binaryColumn, if_pos lower, joinBit]
      by_cases head : r < 2^n
      · exact (if_pos head).trans (ih lower head)
      · rw [if_neg head, ih lower half]
        have split : 2^n+(r-2^n)=r := by omega
        exact ((congrArg (fun t : Nat => t.testBit i) split).symm.trans
          (Nat.testBit_two_pow_add_gt lower (r-2^n))).symm
    · have eq : i=n := by omega
      subst i
      rw [binaryColumn, if_neg (by omega), joinBit]
      by_cases head : r < 2^n
      · rw [if_pos head, Nat.testBit_lt_two_pow head]
        simp [BitVec.getLsbD]
      · rw [if_neg head, BitVec.getLsbD_allOnes,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt head) hr]
        exact decide_eq_true half

def col (i : Fin 10) : BitVec 1024 := binaryColumn 10 i.val

theorem inputBit (k : Fin 1024) (i : Fin 10) : (col i).getLsbD k.val = k.val.testBit i.val :=
  binaryColumnBit i.isLt k.isLt

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem computed : (witness.gates.foldl hcsStep (List.ofFn col)).getD witness.output 0 =
    BitVec.ofNat 1024 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 := by decide +kernel

theorem evaluates (x : Fin 10 → Bool) : witness.eval (List.ofFn x) =
    Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 (tableIndex x) := by
  let k : Fin 1024 := ⟨tableIndex x, tableIndex_lt x⟩
  have hx : (List.ofFn col).map (fun w => w.getLsbD k.val) = List.ofFn x := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact (inputBit k i).trans (testBit_tableIndex x i)
  have eqn := hcsFoldBits (List.ofFn col) k witness.gates fan
  rw [hx] at eqn
  unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
  rw [← eqn, ← hcsGetDBit, computed]
  rw [BitVec.getLsbD_ofNat]
  simp only [k.isLt, decide_true, Bool.true_and]
  rfl

end PEqualNP.Outside.L_meta_69713_aux

open PEqualNP.Outside.L_meta_69713_aux

set_option maxRecDepth 60000 in
theorem PEqualNP.Outside.L_meta_69713 : PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 (∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0)) 245 := by
  exact ⟨witness, fan, by decide, evaluates⟩
