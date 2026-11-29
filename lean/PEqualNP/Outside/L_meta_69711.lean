import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.OfFn
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69711_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The bit-parallel evaluation proof follows L_meta_12917 in this repository.
def mask1024 : Nat := 2 ^ 1024 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask1024) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
theorem mask1024_bit (i : Nat) : mask1024.testBit i = decide (i < 1024) := by
  rw [mask1024, Nat.testBit_two_pow_sub_one]

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask1024 (w.getD i 0) acc) mask1024
  | .or  => g.inputs.foldr (fun i acc => orD mask1024 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask1024 | i :: _ => negD mask1024 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 1024)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask1024.testBit r = true := by simp [mask1024_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 1024)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

def roots : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def gs : List Gate := [
  ⟨.not, [5]⟩,
  ⟨.not, [6]⟩,
  ⟨.not, [7]⟩,
  ⟨.not, [8]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.and, [12, 13]⟩,
  ⟨.and, [14, 16]⟩,
  ⟨.and, [15, 17]⟩,
  ⟨.and, [6, 10]⟩,
  ⟨.and, [8, 12]⟩,
  ⟨.and, [14, 20]⟩,
  ⟨.and, [19, 21]⟩,
  ⟨.and, [7, 8]⟩,
  ⟨.and, [14, 23]⟩,
  ⟨.and, [15, 24]⟩,
  ⟨.and, [9, 16]⟩,
  ⟨.and, [15, 26]⟩,
  ⟨.and, [5, 6]⟩,
  ⟨.and, [9, 23]⟩,
  ⟨.and, [28, 29]⟩,
  ⟨.or, [18, 22]⟩,
  ⟨.or, [25, 27]⟩,
  ⟨.or, [31, 32]⟩,
  ⟨.or, [30, 33]⟩,
  ⟨.and, [5, 11]⟩,
  ⟨.and, [17, 35]⟩,
  ⟨.and, [17, 19]⟩,
  ⟨.and, [17, 28]⟩,
  ⟨.and, [7, 13]⟩,
  ⟨.and, [14, 39]⟩,
  ⟨.and, [15, 40]⟩,
  ⟨.and, [35, 40]⟩,
  ⟨.and, [28, 40]⟩,
  ⟨.and, [15, 21]⟩,
  ⟨.and, [21, 28]⟩,
  ⟨.and, [24, 35]⟩,
  ⟨.and, [19, 24]⟩,
  ⟨.and, [24, 28]⟩,
  ⟨.and, [26, 35]⟩,
  ⟨.and, [19, 26]⟩,
  ⟨.and, [26, 28]⟩,
  ⟨.and, [9, 39]⟩,
  ⟨.and, [15, 52]⟩,
  ⟨.and, [35, 52]⟩,
  ⟨.and, [28, 52]⟩,
  ⟨.and, [9, 20]⟩,
  ⟨.and, [15, 56]⟩,
  ⟨.and, [19, 56]⟩,
  ⟨.and, [28, 56]⟩,
  ⟨.and, [15, 29]⟩,
  ⟨.and, [29, 35]⟩,
  ⟨.and, [19, 29]⟩,
  ⟨.not, [0]⟩,
  ⟨.not, [1]⟩,
  ⟨.not, [2]⟩,
  ⟨.not, [3]⟩,
  ⟨.not, [4]⟩,
  ⟨.and, [63, 64]⟩,
  ⟨.and, [65, 66]⟩,
  ⟨.and, [67, 69]⟩,
  ⟨.and, [68, 70]⟩,
  ⟨.and, [0, 64]⟩,
  ⟨.and, [70, 72]⟩,
  ⟨.and, [1, 63]⟩,
  ⟨.and, [70, 74]⟩,
  ⟨.and, [0, 1]⟩,
  ⟨.and, [70, 76]⟩,
  ⟨.and, [2, 66]⟩,
  ⟨.and, [67, 78]⟩,
  ⟨.and, [68, 79]⟩,
  ⟨.and, [72, 79]⟩,
  ⟨.and, [76, 79]⟩,
  ⟨.and, [3, 65]⟩,
  ⟨.and, [67, 83]⟩,
  ⟨.and, [68, 84]⟩,
  ⟨.and, [74, 84]⟩,
  ⟨.and, [76, 84]⟩,
  ⟨.and, [2, 3]⟩,
  ⟨.and, [67, 88]⟩,
  ⟨.and, [68, 89]⟩,
  ⟨.and, [72, 89]⟩,
  ⟨.and, [74, 89]⟩,
  ⟨.and, [76, 89]⟩,
  ⟨.and, [4, 69]⟩,
  ⟨.and, [68, 94]⟩,
  ⟨.and, [72, 94]⟩,
  ⟨.and, [74, 94]⟩,
  ⟨.and, [76, 94]⟩,
  ⟨.and, [4, 78]⟩,
  ⟨.and, [68, 99]⟩,
  ⟨.and, [72, 99]⟩,
  ⟨.and, [76, 99]⟩,
  ⟨.and, [4, 83]⟩,
  ⟨.and, [68, 103]⟩,
  ⟨.and, [74, 103]⟩,
  ⟨.and, [76, 103]⟩,
  ⟨.and, [4, 88]⟩,
  ⟨.and, [68, 107]⟩,
  ⟨.and, [72, 107]⟩,
  ⟨.and, [74, 107]⟩,
  ⟨.and, [76, 107]⟩,
  ⟨.or, [71, 86]⟩,
  ⟨.or, [90, 95]⟩,
  ⟨.or, [111, 112]⟩,
  ⟨.or, [113, 114]⟩,
  ⟨.or, [105, 115]⟩,
  ⟨.or, [92, 108]⟩,
  ⟨.or, [98, 116]⟩,
  ⟨.or, [85, 93]⟩,
  ⟨.or, [101, 117]⟩,
  ⟨.or, [118, 119]⟩,
  ⟨.or, [120, 121]⟩,
  ⟨.or, [75, 122]⟩,
  ⟨.or, [80, 123]⟩,
  ⟨.or, [106, 109]⟩,
  ⟨.or, [77, 110]⟩,
  ⟨.or, [96, 124]⟩,
  ⟨.or, [102, 104]⟩,
  ⟨.or, [81, 125]⟩,
  ⟨.or, [126, 127]⟩,
  ⟨.or, [128, 129]⟩,
  ⟨.or, [130, 131]⟩,
  ⟨.or, [73, 132]⟩,
  ⟨.or, [87, 100]⟩,
  ⟨.or, [91, 97]⟩,
  ⟨.or, [133, 134]⟩,
  ⟨.or, [80, 100]⟩,
  ⟨.or, [81, 91]⟩,
  ⟨.or, [110, 122]⟩,
  ⟨.or, [108, 115]⟩,
  ⟨.or, [82, 135]⟩,
  ⟨.or, [136, 141]⟩,
  ⟨.or, [73, 110]⟩,
  ⟨.or, [116, 117]⟩,
  ⟨.or, [143, 144]⟩,
  ⟨.or, [77, 97]⟩,
  ⟨.or, [102, 123]⟩,
  ⟨.or, [125, 146]⟩,
  ⟨.or, [147, 148]⟩,
  ⟨.or, [87, 123]⟩,
  ⟨.or, [126, 150]⟩,
  ⟨.or, [102, 122]⟩,
  ⟨.or, [129, 137]⟩,
  ⟨.or, [152, 153]⟩,
  ⟨.or, [80, 138]⟩,
  ⟨.or, [139, 155]⟩,
  ⟨.or, [82, 85]⟩,
  ⟨.or, [104, 115]⟩,
  ⟨.or, [157, 158]⟩,
  ⟨.or, [82, 132]⟩,
  ⟨.or, [77, 87]⟩,
  ⟨.or, [140, 161]⟩,
  ⟨.or, [116, 138]⟩,
  ⟨.or, [96, 125]⟩,
  ⟨.or, [139, 164]⟩,
  ⟨.or, [75, 97]⟩,
  ⟨.or, [118, 166]⟩,
  ⟨.or, [97, 132]⟩,
  ⟨.or, [101, 137]⟩,
  ⟨.or, [140, 169]⟩,
  ⟨.or, [100, 132]⟩,
  ⟨.or, [124, 128]⟩,
  ⟨.or, [82, 122]⟩,
  ⟨.or, [128, 173]⟩,
  ⟨.or, [133, 135]⟩,
  ⟨.or, [106, 127]⟩,
  ⟨.or, [109, 127]⟩,
  ⟨.or, [73, 81]⟩,
  ⟨.or, [96, 122]⟩,
  ⟨.or, [126, 178]⟩,
  ⟨.or, [179, 180]⟩,
  ⟨.and, [34, 142]⟩,
  ⟨.and, [36, 145]⟩,
  ⟨.and, [37, 149]⟩,
  ⟨.and, [38, 151]⟩,
  ⟨.and, [41, 154]⟩,
  ⟨.and, [42, 156]⟩,
  ⟨.and, [43, 159]⟩,
  ⟨.and, [44, 160]⟩,
  ⟨.and, [45, 162]⟩,
  ⟨.and, [46, 163]⟩,
  ⟨.and, [47, 133]⟩,
  ⟨.and, [48, 132]⟩,
  ⟨.and, [49, 165]⟩,
  ⟨.and, [50, 167]⟩,
  ⟨.and, [51, 168]⟩,
  ⟨.and, [53, 170]⟩,
  ⟨.and, [54, 171]⟩,
  ⟨.and, [55, 172]⟩,
  ⟨.and, [57, 174]⟩,
  ⟨.and, [58, 175]⟩,
  ⟨.and, [59, 176]⟩,
  ⟨.and, [60, 136]⟩,
  ⟨.and, [61, 177]⟩,
  ⟨.and, [62, 181]⟩,
  ⟨.or, [182, 183]⟩,
  ⟨.or, [184, 185]⟩,
  ⟨.or, [186, 187]⟩,
  ⟨.or, [188, 189]⟩,
  ⟨.or, [190, 191]⟩,
  ⟨.or, [192, 193]⟩,
  ⟨.or, [194, 195]⟩,
  ⟨.or, [196, 197]⟩,
  ⟨.or, [198, 199]⟩,
  ⟨.or, [200, 201]⟩,
  ⟨.or, [202, 203]⟩,
  ⟨.or, [204, 205]⟩,
  ⟨.or, [206, 207]⟩,
  ⟨.or, [208, 209]⟩,
  ⟨.or, [210, 211]⟩,
  ⟨.or, [212, 213]⟩,
  ⟨.or, [214, 215]⟩,
  ⟨.or, [216, 217]⟩,
  ⟨.or, [218, 219]⟩,
  ⟨.or, [220, 221]⟩,
  ⟨.or, [222, 223]⟩,
  ⟨.or, [224, 225]⟩,
  ⟨.or, [226, 227]⟩]

def circ : Circuit := ⟨gs, 228⟩
def target : Nat := 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343

def valid (g : Gate) : Bool :=
  (match g.op with | .and | .or | .not => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem fan : FanInTwo circ := by
  have h : gs.all valid = true := by decide +kernel
  intro g hg
  have hv := List.all_eq_true.mp h g hg
  cases hgo : g.op <;> simp_all [valid]

set_option maxRecDepth 40000 in
theorem computed : (execN gs roots).getD circ.output 0 = target := by decide +kernel

def point (r : Fin 1024) : Fin 10 → Bool := fun i => r.val.testBit i.val
def idx (x : Fin 10 → Bool) : Nat := ∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0

set_option maxRecDepth 40000 in
theorem root_bits : ∀ r : Fin 1024, roots.map (·.testBit r.val) = List.ofFn (point r) := by
  decide +kernel

set_option maxRecDepth 40000 in
theorem index_eq : ∀ r : Fin 1024, idx (point r) = r.val := by decide +kernel

theorem surj : Function.Surjective point := by
  apply (Fintype.bijective_iff_injective_and_card _).2 ?_ |>.surjective
  refine ⟨?_, by simp⟩
  intro r s h
  exact Fin.ext ((index_eq r).symm.trans ((congrArg idx h).trans (index_eq s)))

theorem computes (x : Fin 10 → Bool) : circ.eval (List.ofFn x) = target.testBit (idx x) := by
  obtain ⟨r, rfl⟩ := surj x
  rw [index_eq]
  have h := execN_bit gs roots r.val r.isLt (fun g hg => (fan g hg).1)
  rw [root_bits] at h
  have h' := congrArg (fun l : List Bool => l.getD circ.output false) h
  change _ = circ.eval (List.ofFn (point r)) at h'
  rw [← h', ← computed]
  generalize (execN gs roots) = ws
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[circ.output]? <;> simp

end PEqualNP.Outside.L_meta_69711_aux

open PEqualNP.Outside.L_meta_69711_aux

theorem PEqualNP.Outside.L_meta_69711 : PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => Nat.testBit 178189285638309374843275186947559873094829164134117715721627731678731232224819810941989424965943414637090680921956765989056386150179846161375510179421050277996288960218541823846571878995981649456673398292775856446063087575894225953763849819681949810451849286870785522867112447779572272543062481947239823441343 (∑ i : Fin 10, if x i then 2 ^ (i : ℕ) else 0)) 280 :=
  ⟨circ, fan, by decide +kernel, computes⟩
