import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7496

open PEqualNP.UniformTemplate

private lemma coloring : threeCol 9 39782223157 = true := by
  rw [threeCol, List.any_eq_true]
  exact ⟨12171, by decide +kernel, by decide +kernel⟩

private def previousRules : List Rule :=
  [.prev 37, .prev 60, .prev 66, .prev 83, .prev 80, .prev 226, .prev 236, .prev 244, .prev 246, .prev 248, .prev 249, .prev 250]

private def bodyRules : List Rule :=
  [.eq 1 2, .eq 1 3, .eq 2 3, .lt 2 1, .E 1 2, .or 2 13, .or 3 17, .ex 1 1,
    .and 13 1, .ex 1 21, .and 22 16, .ex 2 23, .ex 1 24, .not 25, .or 24 26, .and 13 27,
    .ex 1 28, .and 29 16, .ex 2 30, .not 31, .and 27 32, .and 5 1, .not 5, .and 35 33,
    .or 34 36, .and 33 19, .ex 1 38, .and 13 39, .ex 2 40, .and 15 39, .ex 2 42, .and 15 18,
    .ex 2 44, .and 14 18, .ex 1 46, .and 15 19, .ex 2 48, .and 14 19, .ex 1 50, .and 45 47,
    .ex 3 52, .and 49 51, .and 43 54, .ex 3 55, .and 41 39, .and 57 56, .or 53 58, .or 18 59,
    .and 45 51, .ex 3 61, .and 49 47, .ex 3 63, .or 62 64, .or 19 65, .not 2, .and 60 67,
    .ex 1 68, .ex 2 69, .not 3, .and 66 71, .ex 1 72, .ex 2 73, .or 70 74, .or 4 75,
    .and 20 26, .not 76, .and 77 78, .or 5 79, .not 80, .and 81 25, .and 82 76, .and 13 66,
    .ex 1 84, .ex 2 85, .not 86, .not 9, .and 87 88, .and 5 89, .or 6 7, .or 6 8,
    .or 7 8, .or 91 8, .not 94, .and 13 6, .ex 1 96, .and 66 97, .ex 2 98, .and 13 7,
    .ex 1 100, .and 66 101, .ex 2 102, .and 13 8, .ex 1 104, .and 66 105, .ex 2 106, .and 99 103,
    .and 99 107, .and 103 107, .and 108 107, .and 95 111, .or 108 109, .or 113 110, .and 95 114, .or 99 103,
    .or 116 107, .and 95 117, .ex 1 112, .ex 1 115, .ex 1 118, .not 119, .and 122 115, .or 112 123,
    .not 120, .and 125 118, .not 121, .and 127 95, .or 126 128, .or 124 129, .and 13 130, .ex 1 131,
    .and 132 16, .ex 2 133, .not 134, .and 130 135, .and 90 136, .and 13 137, .ex 1 138, .and 60 139,
    .ex 2 140, .not 99, .and 141 142, .not 103, .and 99 144, .and 141 145, .not 107, .and 108 147,
    .and 141 148, .and 141 111, .ex 1 150, .and 13 150, .ex 1 152, .and 66 153, .ex 2 154, .and 155 6,
    .and 155 7, .and 155 8, .or 10 156, .and 13 10, .ex 1 160, .and 66 161, .ex 2 162, .and 91 163,
    .or 159 164, .not 10, .and 165 166, .ex 1 167, .or 11 156, .and 13 11, .ex 1 170, .and 66 171,
    .ex 2 172, .and 92 173, .or 169 174, .not 11, .and 175 176, .ex 1 177, .or 12 157, .and 13 12,
    .ex 1 180, .and 66 181, .ex 2 182, .and 93 183, .or 179 184, .not 12, .and 185 186, .ex 1 187,
    .or 168 178, .or 189 188, .not 190, .and 151 191, .and 10 157, .ex 1 193, .not 194, .and 192 195,
    .not 196, .and 192 197, .and 11 158, .ex 1 199, .not 200, .and 198 201, .not 202, .and 197 203,
    .and 192 204, .and 12 158, .ex 1 206, .not 207, .and 205 208, .not 209, .and 204 210, .and 192 211,
    .and 196 10, .and 202 11, .and 209 12, .or 213 214, .not 216, .and 6 217, .and 7 213, .or 218 219,
    .and 8 214, .or 220 221, .or 196 202, .and 223 150, .or 143 224, .or 222 225, .or 213 215, .not 227,
    .and 7 228, .and 6 213, .or 229 230, .and 8 215, .or 231 232, .and 209 150, .or 146 234, .or 233 235,
    .or 214 215, .not 237, .and 8 238, .and 6 214, .or 239 240, .and 7 215, .or 241 242, .or 243 149,
    .or 212 86, .or 9 245, .and 151 190, .and 247 165, .and 247 175, .and 247 185, .not 246, .or 226 236,
    .or 252 244, .and 251 253]

private def rules : List Rule := previousRules ++ bodyRules


private lemma foldBits (p : Nat → Bool) (xs : List Nat) (acc t : Nat) :
    ((xs.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) acc).testBit t = true)
      ↔ acc.testBit t = true ∨ (t ∈ xs ∧ p t = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hpow : (1 <<< i).testBit t = true ↔ t = i := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    by_cases hp : p i = true
    · simp only [hp, if_true, Nat.testBit_or, Bool.or_eq_true, hpow]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, hpt⟩
    · simp only [hp, if_false]
      constructor
      · rintro (h | ⟨h, hpt⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hpt⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl h
        · subst t
          exact False.elim (hp hpt)
        · exact Or.inr ⟨h, hpt⟩

private lemma maskBits (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  simp only [maskOf, foldBits, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]

private def pack (p : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.bit (p i) (pack p (i + 1) k)

private lemma packBits (p : Nat → Bool) (i k t : Nat) :
    (pack p i k).testBit t = true ↔ t < k ∧ p (i + t) = true := by
  induction k generalizing i t with
  | zero => simp [pack]
  | succ k ih =>
    cases t with
    | zero => simp [pack, Nat.testBit_bit_zero]
    | succ t =>
      rw [pack, Nat.testBit_bit_succ, ih, Nat.succ_lt_succ_iff]
      rw [show i + 1 + t = i + (t + 1) by omega]

private lemma packMask (N : Nat) (p : Nat → Bool) : pack p 0 N = maskOf N p := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Bool.eq_iff_iff, packBits, maskBits, Nat.zero_add]

private def union (xs : List Nat) (f : Nat → Nat) : Nat :=
  (xs.map f).foldr Nat.lor 0

private lemma unionBits (xs : List Nat) (f : Nat → Nat) (t : Nat) :
    (union xs f).testBit t = true ↔ ∃ v ∈ xs, (f v).testBit t = true := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih =>
    change (f x ||| union xs f).testBit t = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨v, hv, ht⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v, rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v, hv, ht⟩

private abbrev stride (a : Nat) : Nat := 9 ^ (a - 1)

private def zeroMask (a : Nat) : Nat :=
  pack (fun t => dig 9 t a == 0) 0 729

private lemma zeroBits (a t : Nat) :
    (zeroMask a).testBit t = true ↔ t < 729 ∧ dig 9 t a = 0 := by
  rw [zeroMask, packBits, Nat.zero_add, beq_iff_eq]

private def project (a w : Nat) : Nat :=
  let xs := List.range 9
  let z := zeroMask a &&& union xs (fun v => w >>> (v * stride a))
  union xs (fun v => z <<< (v * stride a))

private lemma moveDigit {a b v : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3)
    (hb : b < 729) (hz : dig 9 b a = 0) (hv : v < 9) :
    b + v * stride a < 729 ∧ dig 9 (b + v * stride a) a = v := by
  rcases ha with rfl | rfl | rfl <;>
    simp only [dig, stride, Nat.reduceSub, Nat.reducePow, Nat.div_one, Nat.mul_one] at * <;>
    omega

private lemma eraseDigit {a t : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) (ht : t < 729) :
    let d := dig 9 t a
    let b := t - d * stride a
    d < 9 ∧ d * stride a ≤ t ∧ b < 729 ∧ dig 9 b a = 0 := by
  dsimp only
  rcases ha with rfl | rfl | rfl <;>
    simp only [dig, stride, Nat.reduceSub, Nat.reducePow, Nat.div_one, Nat.mul_one] at * <;>
    omega

private lemma projectBits {a w t : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) :
    (project a w).testBit t = true ↔
      t < 729 ∧ (List.range 9).any (fun v => w.testBit (setDig 9 t a v)) = true := by
  simp only [project, unionBits, List.mem_range, Nat.testBit_shiftLeft,
    Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq, zeroBits,
    Nat.testBit_shiftRight, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hle, ⟨hb, hz⟩, u, hu, hw⟩
    have ht : t - v * stride a + v * stride a = t := Nat.sub_add_cancel hle
    have hm := moveDigit ha hb hz hv
    rw [ht] at hm
    exact ⟨hm.1, u, hu, by simpa only [setDig, ← hm.2, Nat.add_comm] using hw⟩
  · rintro ⟨ht, u, hu, hw⟩
    obtain ⟨hd, hle, hb, hz⟩ := eraseDigit ha ht
    exact ⟨dig 9 t a, hd, hle, ⟨hb, hz⟩, u, hu, by
      simpa only [setDig, Nat.add_comm] using hw⟩

private lemma projectCorrect {a w : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) :
    project a w = maskOf 729 (fun t => (List.range 9).any fun v =>
      w.testBit (setDig 9 t a v)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Bool.eq_iff_iff, projectBits ha, maskBits]



private def ruleAllowed : Rule → Bool
  | .ex a _ => a == 1 || a == 2 || a == 3
  | .prev _ => false
  | _ => true

private lemma rulesAllowed : bodyRules.all ruleAllowed = true := by decide +kernel

private def fastEval (cur : List Nat) : Rule → Nat
  | .E a b => pack (fun t => adj 39782223157 (dig 9 t a) (dig 9 t b)) 0 729
  | .eq a b => pack (fun t => dig 9 t a == dig 9 t b) 0 729
  | .lt a b => pack (fun t => decide (dig 9 t a < dig 9 t b)) 0 729
  | .ex a i => project a (getRel cur i)
  | r => evalRule 9 3 39782223157 [] cur r

private lemma fastEvalCorrect (s cur : List Nat) (r : Rule)
    (h : ruleAllowed r = true) :
    fastEval cur r = evalRule 9 3 39782223157 s cur r := by
  cases r with
  | E a b => exact packMask _ _
  | eq a b => exact packMask _ _
  | lt a b => exact packMask _ _
  | ex a i =>
    apply projectCorrect
    simpa only [ruleAllowed, Bool.or_eq_true, beq_iff_eq, or_assoc] using h
  | prev i => cases h
  | and | or | not => rfl

-- The next round reads only the twelve entries selected here.
private def view (s : List Nat) : List Nat :=
  [getRel s 37, getRel s 60, getRel s 66, getRel s 83, getRel s 80, getRel s 226,
    getRel s 236, getRel s 244, getRel s 246, getRel s 248, getRel s 249, getRel s 250]

private def fastRound (p : List Nat) : List Nat :=
  bodyRules.foldl (fun cur r => cur ++ [fastEval cur r]) p

private def advance (p : List Nat) : List Nat := view (fastRound p)

private lemma fastFoldCorrect (s cur : List Nat) (rs : List Rule)
    (h : rs.all ruleAllowed = true) :
    rs.foldl (fun cur r => cur ++ [fastEval cur r]) cur =
      rs.foldl (fun cur r => cur ++ [evalRule 9 3 39782223157 s cur r]) cur := by
  induction rs generalizing cur with
  | nil => rfl
  | cons r rs ih =>
    have hh : ruleAllowed r = true ∧ rs.all ruleAllowed = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using h
    obtain ⟨hr, hrs⟩ := hh
    simp only [List.foldl_cons, fastEvalCorrect s cur r hr]
    exact ih _ hrs

private lemma roundCorrect (s : List Nat) :
    PEqualNP.UniformTemplate.round 9 3 39782223157 rules s = fastRound (view s) := by
  unfold PEqualNP.UniformTemplate.round rules
  rw [List.foldl_append]
  exact (fastFoldCorrect s (view s) bodyRules rulesAllowed).symm

private def initial : List Nat := rules.map fun _ => 0

private lemma iterSucc (s : List Nat) (k : Nat) :
    iter 9 3 39782223157 rules (k + 1) s =
      PEqualNP.UniformTemplate.round 9 3 39782223157 rules (iter 9 3 39782223157 rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (PEqualNP.UniformTemplate.round 9 3 39782223157 rules s)

private lemma viewStep (s : List Nat) (k : Nat) :
    view (iter 9 3 39782223157 rules (k + 1) s) =
      advance (view (iter 9 3 39782223157 rules k s)) := by
  rw [iterSucc, roundCorrect]
  rfl

-- The chunks encode a mask in base 2 ^ 60, most significant first.
private def fromChunks (chunks : List Nat) : Nat :=
  chunks.foldl (fun acc chunk => acc * 2 ^ 60 + chunk) 0

private def maskValue : Nat → Nat
  | 1 => fromChunks
    [1, 2256206466940992, 144397213884223496, 18049651735527937, 2256206466940992, 144397213884223496,
      18049651735527937, 2256206466940992, 144397213884223496, 18049651735527937, 2256206466940992, 144397213884223496,
      18049651735527937]
  | 2 => fromChunks
    [256, 288520922368049416, 288652726194274432, 144260461251067970, 72128031570853984, 36065115296006177,
      36081590774284304, 18032557656383496, 297246380098068492, 4508139412000772, 148625386922641410, 2254069707047937,
      37155797512258561]
  | 3 => fromChunks
    [148, 632936649594193541, 784270950784056355, 118011506734543401, 152578735102933138, 655577833502697680,
      818609809227286404, 447097002569385541, 163187529963722514, 370177605339548954, 102326226153410800, 632347877624596680,
      740974381624744674]
  | 4 => fromChunks
    [2, 4512412933881984, 288794427768446992, 36099303471055874, 4512412933881984, 288794427768446992,
      36099303471055874, 4512412933881984, 288794427768446992, 36099303471055874, 4512412933881984, 288794427768446992,
      36099303471055874]
  | 5 => fromChunks
    [148, 632954241780242053, 784270950792444963, 120263306548228653, 152578736176674962, 655580032525953744,
      818609809228334980, 447378477546096197, 739648282401363730, 370177880217455962, 102326226153541872, 632383061996685512,
      813031975679449826]
  | 6 => fromChunks
    [511, 1152921504606846975, 1152921504606846975, 1152921504606846975, 1152921504606846975, 1152921504606846975,
      1152921504606846975, 1152921504606846975, 1152921504606846975, 1152921504606846975, 1152921504606846975, 1152921504606846975,
      1152921504606846975]
  | 7 => fromChunks
    [4, 9024825867763968, 577588855536893984, 72198606942111748, 9024825867763968, 577588855536893984,
      72198606942111748, 9024825867763968, 577588855536893984, 72198606942111748, 9024825867763968, 577588855536893984,
      72198606942111748]
  | 8 => fromChunks
    [8, 18049651735527937, 2256206466940992, 144397213884223496, 18049651735527937, 2256206466940992,
      144397213884223496, 18049651735527937, 2256206466940992, 144397213884223496, 18049651735527937, 2256206466940992,
      144397213884223496]
  | 9 => fromChunks
    [16, 36099303471055874, 4512412933881984, 288794427768446992, 36099303471055874, 4512412933881984,
      288794427768446992, 36099303471055874, 4512412933881984, 288794427768446992, 36099303471055874, 4512412933881984,
      288794427768446992]
  | 10 => fromChunks
    [256, 297528121622798600, 288652730489241728, 148764060878440514, 72128033718337632, 37191015202849825,
      36081591311155216, 18595507609805064, 297246380366503948, 4648876900356228, 148625386989750274, 2324438451225633,
      37155797545812993]
  | 11 => fromChunks
    [32, 72198606942111748, 9024825867763968, 577588855536893984, 72198606942111748, 9024825867763968,
      577588855536893984, 72198606942111748, 9024825867763968, 577588855536893984, 72198606942111748, 9024825867763968,
      577588855536893984]
  | 12 => fromChunks
    [148, 782135979436889813, 785396921834683427, 120307287550244525, 152578736197646738, 674227749733034714,
      818750555608614788, 447383975171348181, 739648282403985202, 372508844868341083, 390574195602788592, 632383749199842010,
      813031975679777510]
  | 13 => fromChunks
    [64, 144397213884223496, 18049651735527937, 2256206466940992, 144397213884223496, 18049651735527937,
      2256206466940992, 144397213884223496, 18049651735527937, 2256206466940992, 144397213884223496, 18049651735527937,
      2256206466940992]
  | 14 => fromChunks
    [256, 369586849532127496, 290904564663206016, 167904360368523330, 369365618251596384, 46198356191515937,
      36363070582900752, 20988045046065416, 334401078433161292, 5774794523939492, 148660571898718466, 2623505630758177,
      41800134804145161]
  | 15 => fromChunks
    [128, 288794427768446992, 36099303471055874, 4512412933881984, 288794427768446992, 36099303471055874,
      4512412933881984, 288794427768446992, 36099303471055874, 4512412933881984, 288794427768446992, 36099303471055874,
      4512412933881984]
  | 16 => fromChunks
    [180, 782138385156495061, 785414514021874979, 696768039862056621, 783223696395778454, 674228050447985370,
      818752754632013732, 519441569210324693, 818478902428751666, 948969634761133403, 390574470480713460, 641390948454714074,
      822885803182873318]
  | 17 => fromChunks
    [256, 577588855536893984, 72198606942111748, 9024825867763968, 577588855536893984, 72198606942111748,
      9024825867763968, 577588855536893984, 72198606942111748, 9024825867763968, 577588855536893984, 72198606942111748,
      9024825867763968]
  | 18 => fromChunks
    [9, 20305858202468929, 146653420351164488, 162446865619751433, 20305858202468929, 146653420351164488,
      162446865619751433, 20305858202468929, 146653420351164488, 162446865619751433, 20305858202468929, 146653420351164488,
      162446865619751433]
  | 19 => fromChunks
    [66, 148909626818105480, 306844079503974929, 38355509937996866, 148909626818105480, 306844079503974929,
      38355509937996866, 148909626818105480, 306844079503974929, 38355509937996866, 148909626818105480, 306844079503974929,
      38355509937996866]
  | 20 => fromChunks
    [164, 370017860578322708, 622712984875713826, 654299875412887716, 370017860578322708, 622712984875713826,
      654299875412887716, 370017860578322708, 622712984875713826, 654299875412887716, 370017860578322708, 622712984875713826,
      654299875412887716]
  | 21 => fromChunks
    [25, 56405161673524803, 151165833285046472, 451241293388198425, 56405161673524803, 151165833285046472,
      451241293388198425, 56405161673524803, 151165833285046472, 451241293388198425, 56405161673524803, 151165833285046472,
      451241293388198425]
  | 22 => fromChunks
    [322, 726498482354999464, 379042686446086677, 47380335805760834, 726498482354999464, 379042686446086677,
      47380335805760834, 726498482354999464, 379042686446086677, 47380335805760834, 726498482354999464, 379042686446086677,
      47380335805760834]
  | _ => 0

-- Each row stores the twelve masks retained after that many rounds.
private def checkpoint : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [maskValue 1, maskValue 2, maskValue 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [maskValue 4, maskValue 2, maskValue 5, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [maskValue 7, maskValue 2, maskValue 5, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [maskValue 8, maskValue 2, maskValue 5, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [maskValue 9, maskValue 10, maskValue 5, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [maskValue 11, maskValue 10, maskValue 12, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [maskValue 13, maskValue 14, maskValue 12, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8 => [maskValue 15, maskValue 14, maskValue 16, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9 => [maskValue 17, maskValue 14, maskValue 16, maskValue 6, 0, 0, 0, 0, 0, 0, 0, 0]
  | 10 => [maskValue 1, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => [maskValue 4, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 12 => [maskValue 7, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [maskValue 8, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 14 => [maskValue 9, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => [maskValue 11, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 16 => [maskValue 13, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 17 => [maskValue 15, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 18 => [maskValue 17, maskValue 14, maskValue 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 19 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, 0, 0, 0, 0, 0, 0, 0]
  | 20 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 18, 0, 0, 0, 0, 0, 0]
  | 21 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 18, maskValue 19, 0, 0, 0, 0, 0]
  | 22 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 18, maskValue 19, maskValue 20, 0, 0, 0, 0]
  | 23 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 21, maskValue 19, maskValue 20, 0, 0, 0, 0]
  | 24 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 21, maskValue 22, maskValue 20, 0, 0, 0, 0]
  | 25 => [maskValue 1, maskValue 14, maskValue 16, 0, maskValue 6, maskValue 21, maskValue 22, maskValue 20, 0, 0, 0, 0]
  | _ => []

private lemma checkRound1 : advance (checkpoint 0) = checkpoint 1 := by
  decide +kernel

private lemma checkRound2 : advance (checkpoint 1) = checkpoint 2 := by
  decide +kernel

private lemma checkRound3 : advance (checkpoint 2) = checkpoint 3 := by
  decide +kernel

private lemma checkRound4 : advance (checkpoint 3) = checkpoint 4 := by
  decide +kernel

private lemma checkRound5 : advance (checkpoint 4) = checkpoint 5 := by
  decide +kernel

private lemma checkRound6 : advance (checkpoint 5) = checkpoint 6 := by
  decide +kernel

private lemma checkRound7 : advance (checkpoint 6) = checkpoint 7 := by
  decide +kernel

private lemma checkRound8 : advance (checkpoint 7) = checkpoint 8 := by
  decide +kernel

private lemma checkRound9 : advance (checkpoint 8) = checkpoint 9 := by
  decide +kernel

private lemma checkRound10 : advance (checkpoint 9) = checkpoint 10 := by
  decide +kernel

private lemma checkRound11 : advance (checkpoint 10) = checkpoint 11 := by
  decide +kernel

private lemma checkRound12 : advance (checkpoint 11) = checkpoint 12 := by
  decide +kernel

private lemma checkRound13 : advance (checkpoint 12) = checkpoint 13 := by
  decide +kernel

private lemma checkRound14 : advance (checkpoint 13) = checkpoint 14 := by
  decide +kernel

private lemma checkRound15 : advance (checkpoint 14) = checkpoint 15 := by
  decide +kernel

private lemma checkRound16 : advance (checkpoint 15) = checkpoint 16 := by
  decide +kernel

private lemma checkRound17 : advance (checkpoint 16) = checkpoint 17 := by
  decide +kernel

private lemma checkRound18 : advance (checkpoint 17) = checkpoint 18 := by
  decide +kernel

private lemma checkRound19 : advance (checkpoint 18) = checkpoint 19 := by
  decide +kernel

private lemma checkRound20 : advance (checkpoint 19) = checkpoint 20 := by
  decide +kernel

private lemma checkRound21 : advance (checkpoint 20) = checkpoint 21 := by
  decide +kernel

private lemma checkRound22 : advance (checkpoint 21) = checkpoint 22 := by
  decide +kernel

private lemma checkRound23 : advance (checkpoint 22) = checkpoint 23 := by
  decide +kernel

private lemma checkRound24 : advance (checkpoint 23) = checkpoint 24 := by
  decide +kernel

private lemma checkRound25 : advance (checkpoint 24) = checkpoint 25 := by
  decide +kernel

private lemma checkStable : advance (checkpoint 25) = checkpoint 25 := by
  decide +kernel

private lemma checkAccepted :
    (getRel (fastRound (checkpoint 25)) rules.length == 2 ^ (9 ^ 3) - 1) = true := by
  decide +kernel


private lemma checkpointNext (k : Nat) (hk : k < 25) :
    advance (checkpoint k) = checkpoint (k + 1) := by
  interval_cases k
  · exact checkRound1
  · exact checkRound2
  · exact checkRound3
  · exact checkRound4
  · exact checkRound5
  · exact checkRound6
  · exact checkRound7
  · exact checkRound8
  · exact checkRound9
  · exact checkRound10
  · exact checkRound11
  · exact checkRound12
  · exact checkRound13
  · exact checkRound14
  · exact checkRound15
  · exact checkRound16
  · exact checkRound17
  · exact checkRound18
  · exact checkRound19
  · exact checkRound20
  · exact checkRound21
  · exact checkRound22
  · exact checkRound23
  · exact checkRound24
  · exact checkRound25

private lemma reached (k : Nat) (hk : k ≤ 25) :
    view (iter 9 3 39782223157 rules k initial) = checkpoint k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have hk' : k < 25 := Nat.lt_of_succ_le hk
    exact (viewStep initial k).trans
      ((congrArg advance (ih (Nat.le_of_lt hk'))).trans (checkpointNext k hk'))

private lemma stable (k : Nat) :
    view (iter 9 3 39782223157 rules (25 + k) initial) = checkpoint 25 := by
  induction k with
  | zero => exact reached 25 (by decide)
  | succ k ih =>
    exact (viewStep initial (25 + k)).trans ((congrArg advance ih).trans checkStable)

private def answerAt (n r m : Nat) (rs : List Rule) (k : Nat) : Bool :=
  getRel (iter n r m rs k (rs.map fun _ => 0)) rs.length == 2 ^ (n ^ r) - 1

private lemma answerIsAnswerAt (n r m : Nat) (rs : List Rule) :
    answer n r m rs = answerAt n r m rs (rs.length * n ^ r) := by
  unfold answer answerAt
  rfl

private lemma runAccepts (k : Nat) : answerAt 9 3 39782223157 rules ((25 + k) + 1) = true := by
  show (getRel (iter 9 3 39782223157 rules ((25 + k) + 1) initial) rules.length ==
    2 ^ (9 ^ 3) - 1) = true
  have he : iter 9 3 39782223157 rules ((25 + k) + 1) initial = fastRound (checkpoint 25) :=
    (iterSucc initial (25 + k)).trans
      ((roundCorrect _).trans (congrArg fastRound (stable k)))
  rewrite [he]
  exact checkAccepted

private lemma runAcceptsAt (i : Nat) (hi : 26 ≤ i) : answerAt 9 3 39782223157 rules i = true := by
  obtain ⟨k, hk⟩ : ∃ k, i = (25 + k) + 1 := ⟨i - 26, by omega⟩
  exact hk.symm ▸ runAccepts k

private lemma largeClock : 26 ≤ rules.length * 9 ^ 3 := by decide +kernel

private lemma accepted : answer 9 3 39782223157 rules = true :=
  (answerIsAnswerAt 9 3 39782223157 rules).trans (runAcceptsAt (rules.length * 9 ^ 3) largeClock)

private lemma acceptedFor (rs : List Rule) (h : rs = rules) :
    answer 9 3 39782223157 rs = true :=
  h.symm ▸ accepted

end PEqualNP.Outside.L_lib_7496

theorem PEqualNP.Outside.L_lib_7496 : (
let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 37, PEqualNP.UniformTemplate.Rule.prev 60, PEqualNP.UniformTemplate.Rule.prev 66, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 226, PEqualNP.UniformTemplate.Rule.prev 236, PEqualNP.UniformTemplate.Rule.prev 244, PEqualNP.UniformTemplate.Rule.prev 246, PEqualNP.UniformTemplate.Rule.prev 248, PEqualNP.UniformTemplate.Rule.prev 249, PEqualNP.UniformTemplate.Rule.prev 250, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 13, PEqualNP.UniformTemplate.Rule.or 3 17, PEqualNP.UniformTemplate.Rule.ex 1 1, PEqualNP.UniformTemplate.Rule.and 13 1, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.and 22 16, PEqualNP.UniformTemplate.Rule.ex 2 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.or 24 26, PEqualNP.UniformTemplate.Rule.and 13 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 29 16, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.and 27 32, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.or 34 36, PEqualNP.UniformTemplate.Rule.and 33 19, PEqualNP.UniformTemplate.Rule.ex 1 38, PEqualNP.UniformTemplate.Rule.and 13 39, PEqualNP.UniformTemplate.Rule.ex 2 40, PEqualNP.UniformTemplate.Rule.and 15 39, PEqualNP.UniformTemplate.Rule.ex 2 42, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 2 44, PEqualNP.UniformTemplate.Rule.and 14 18, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.and 15 19, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.and 14 19, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.and 45 47, PEqualNP.UniformTemplate.Rule.ex 3 52, PEqualNP.UniformTemplate.Rule.and 49 51, PEqualNP.UniformTemplate.Rule.and 43 54, PEqualNP.UniformTemplate.Rule.ex 3 55, PEqualNP.UniformTemplate.Rule.and 41 39, PEqualNP.UniformTemplate.Rule.and 57 56, PEqualNP.UniformTemplate.Rule.or 53 58, PEqualNP.UniformTemplate.Rule.or 18 59, PEqualNP.UniformTemplate.Rule.and 45 51, PEqualNP.UniformTemplate.Rule.ex 3 61, PEqualNP.UniformTemplate.Rule.and 49 47, PEqualNP.UniformTemplate.Rule.ex 3 63, PEqualNP.UniformTemplate.Rule.or 62 64, PEqualNP.UniformTemplate.Rule.or 19 65, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 60 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.ex 2 69, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 66 71, PEqualNP.UniformTemplate.Rule.ex 1 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.or 70 74, PEqualNP.UniformTemplate.Rule.or 4 75, PEqualNP.UniformTemplate.Rule.and 20 26, PEqualNP.UniformTemplate.Rule.not 76, PEqualNP.UniformTemplate.Rule.and 77 78, PEqualNP.UniformTemplate.Rule.or 5 79, PEqualNP.UniformTemplate.Rule.not 80, PEqualNP.UniformTemplate.Rule.and 81 25, PEqualNP.UniformTemplate.Rule.and 82 76, PEqualNP.UniformTemplate.Rule.and 13 66, PEqualNP.UniformTemplate.Rule.ex 1 84, PEqualNP.UniformTemplate.Rule.ex 2 85, PEqualNP.UniformTemplate.Rule.not 86, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 87 88, PEqualNP.UniformTemplate.Rule.and 5 89, PEqualNP.UniformTemplate.Rule.or 6 7, PEqualNP.UniformTemplate.Rule.or 6 8, PEqualNP.UniformTemplate.Rule.or 7 8, PEqualNP.UniformTemplate.Rule.or 91 8, PEqualNP.UniformTemplate.Rule.not 94, PEqualNP.UniformTemplate.Rule.and 13 6, PEqualNP.UniformTemplate.Rule.ex 1 96, PEqualNP.UniformTemplate.Rule.and 66 97, PEqualNP.UniformTemplate.Rule.ex 2 98, PEqualNP.UniformTemplate.Rule.and 13 7, PEqualNP.UniformTemplate.Rule.ex 1 100, PEqualNP.UniformTemplate.Rule.and 66 101, PEqualNP.UniformTemplate.Rule.ex 2 102, PEqualNP.UniformTemplate.Rule.and 13 8, PEqualNP.UniformTemplate.Rule.ex 1 104, PEqualNP.UniformTemplate.Rule.and 66 105, PEqualNP.UniformTemplate.Rule.ex 2 106, PEqualNP.UniformTemplate.Rule.and 99 103, PEqualNP.UniformTemplate.Rule.and 99 107, PEqualNP.UniformTemplate.Rule.and 103 107, PEqualNP.UniformTemplate.Rule.and 108 107, PEqualNP.UniformTemplate.Rule.and 95 111, PEqualNP.UniformTemplate.Rule.or 108 109, PEqualNP.UniformTemplate.Rule.or 113 110, PEqualNP.UniformTemplate.Rule.and 95 114, PEqualNP.UniformTemplate.Rule.or 99 103, PEqualNP.UniformTemplate.Rule.or 116 107, PEqualNP.UniformTemplate.Rule.and 95 117, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.ex 1 115, PEqualNP.UniformTemplate.Rule.ex 1 118, PEqualNP.UniformTemplate.Rule.not 119, PEqualNP.UniformTemplate.Rule.and 122 115, PEqualNP.UniformTemplate.Rule.or 112 123, PEqualNP.UniformTemplate.Rule.not 120, PEqualNP.UniformTemplate.Rule.and 125 118, PEqualNP.UniformTemplate.Rule.not 121, PEqualNP.UniformTemplate.Rule.and 127 95, PEqualNP.UniformTemplate.Rule.or 126 128, PEqualNP.UniformTemplate.Rule.or 124 129, PEqualNP.UniformTemplate.Rule.and 13 130, PEqualNP.UniformTemplate.Rule.ex 1 131, PEqualNP.UniformTemplate.Rule.and 132 16, PEqualNP.UniformTemplate.Rule.ex 2 133, PEqualNP.UniformTemplate.Rule.not 134, PEqualNP.UniformTemplate.Rule.and 130 135, PEqualNP.UniformTemplate.Rule.and 90 136, PEqualNP.UniformTemplate.Rule.and 13 137, PEqualNP.UniformTemplate.Rule.ex 1 138, PEqualNP.UniformTemplate.Rule.and 60 139, PEqualNP.UniformTemplate.Rule.ex 2 140, PEqualNP.UniformTemplate.Rule.not 99, PEqualNP.UniformTemplate.Rule.and 141 142, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 99 144, PEqualNP.UniformTemplate.Rule.and 141 145, PEqualNP.UniformTemplate.Rule.not 107, PEqualNP.UniformTemplate.Rule.and 108 147, PEqualNP.UniformTemplate.Rule.and 141 148, PEqualNP.UniformTemplate.Rule.and 141 111, PEqualNP.UniformTemplate.Rule.ex 1 150, PEqualNP.UniformTemplate.Rule.and 13 150, PEqualNP.UniformTemplate.Rule.ex 1 152, PEqualNP.UniformTemplate.Rule.and 66 153, PEqualNP.UniformTemplate.Rule.ex 2 154, PEqualNP.UniformTemplate.Rule.and 155 6, PEqualNP.UniformTemplate.Rule.and 155 7, PEqualNP.UniformTemplate.Rule.and 155 8, PEqualNP.UniformTemplate.Rule.or 10 156, PEqualNP.UniformTemplate.Rule.and 13 10, PEqualNP.UniformTemplate.Rule.ex 1 160, PEqualNP.UniformTemplate.Rule.and 66 161, PEqualNP.UniformTemplate.Rule.ex 2 162, PEqualNP.UniformTemplate.Rule.and 91 163, PEqualNP.UniformTemplate.Rule.or 159 164, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 165 166, PEqualNP.UniformTemplate.Rule.ex 1 167, PEqualNP.UniformTemplate.Rule.or 11 156, PEqualNP.UniformTemplate.Rule.and 13 11, PEqualNP.UniformTemplate.Rule.ex 1 170, PEqualNP.UniformTemplate.Rule.and 66 171, PEqualNP.UniformTemplate.Rule.ex 2 172, PEqualNP.UniformTemplate.Rule.and 92 173, PEqualNP.UniformTemplate.Rule.or 169 174, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 175 176, PEqualNP.UniformTemplate.Rule.ex 1 177, PEqualNP.UniformTemplate.Rule.or 12 157, PEqualNP.UniformTemplate.Rule.and 13 12, PEqualNP.UniformTemplate.Rule.ex 1 180, PEqualNP.UniformTemplate.Rule.and 66 181, PEqualNP.UniformTemplate.Rule.ex 2 182, PEqualNP.UniformTemplate.Rule.and 93 183, PEqualNP.UniformTemplate.Rule.or 179 184, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 185 186, PEqualNP.UniformTemplate.Rule.ex 1 187, PEqualNP.UniformTemplate.Rule.or 168 178, PEqualNP.UniformTemplate.Rule.or 189 188, PEqualNP.UniformTemplate.Rule.not 190, PEqualNP.UniformTemplate.Rule.and 151 191, PEqualNP.UniformTemplate.Rule.and 10 157, PEqualNP.UniformTemplate.Rule.ex 1 193, PEqualNP.UniformTemplate.Rule.not 194, PEqualNP.UniformTemplate.Rule.and 192 195, PEqualNP.UniformTemplate.Rule.not 196, PEqualNP.UniformTemplate.Rule.and 192 197, PEqualNP.UniformTemplate.Rule.and 11 158, PEqualNP.UniformTemplate.Rule.ex 1 199, PEqualNP.UniformTemplate.Rule.not 200, PEqualNP.UniformTemplate.Rule.and 198 201, PEqualNP.UniformTemplate.Rule.not 202, PEqualNP.UniformTemplate.Rule.and 197 203, PEqualNP.UniformTemplate.Rule.and 192 204, PEqualNP.UniformTemplate.Rule.and 12 158, PEqualNP.UniformTemplate.Rule.ex 1 206, PEqualNP.UniformTemplate.Rule.not 207, PEqualNP.UniformTemplate.Rule.and 205 208, PEqualNP.UniformTemplate.Rule.not 209, PEqualNP.UniformTemplate.Rule.and 204 210, PEqualNP.UniformTemplate.Rule.and 192 211, PEqualNP.UniformTemplate.Rule.and 196 10, PEqualNP.UniformTemplate.Rule.and 202 11, PEqualNP.UniformTemplate.Rule.and 209 12, PEqualNP.UniformTemplate.Rule.or 213 214, PEqualNP.UniformTemplate.Rule.not 216, PEqualNP.UniformTemplate.Rule.and 6 217, PEqualNP.UniformTemplate.Rule.and 7 213, PEqualNP.UniformTemplate.Rule.or 218 219, PEqualNP.UniformTemplate.Rule.and 8 214, PEqualNP.UniformTemplate.Rule.or 220 221, PEqualNP.UniformTemplate.Rule.or 196 202, PEqualNP.UniformTemplate.Rule.and 223 150, PEqualNP.UniformTemplate.Rule.or 143 224, PEqualNP.UniformTemplate.Rule.or 222 225, PEqualNP.UniformTemplate.Rule.or 213 215, PEqualNP.UniformTemplate.Rule.not 227, PEqualNP.UniformTemplate.Rule.and 7 228, PEqualNP.UniformTemplate.Rule.and 6 213, PEqualNP.UniformTemplate.Rule.or 229 230, PEqualNP.UniformTemplate.Rule.and 8 215, PEqualNP.UniformTemplate.Rule.or 231 232, PEqualNP.UniformTemplate.Rule.and 209 150, PEqualNP.UniformTemplate.Rule.or 146 234, PEqualNP.UniformTemplate.Rule.or 233 235, PEqualNP.UniformTemplate.Rule.or 214 215, PEqualNP.UniformTemplate.Rule.not 237, PEqualNP.UniformTemplate.Rule.and 8 238, PEqualNP.UniformTemplate.Rule.and 6 214, PEqualNP.UniformTemplate.Rule.or 239 240, PEqualNP.UniformTemplate.Rule.and 7 215, PEqualNP.UniformTemplate.Rule.or 241 242, PEqualNP.UniformTemplate.Rule.or 243 149, PEqualNP.UniformTemplate.Rule.or 212 86, PEqualNP.UniformTemplate.Rule.or 9 245, PEqualNP.UniformTemplate.Rule.and 151 190, PEqualNP.UniformTemplate.Rule.and 247 165, PEqualNP.UniformTemplate.Rule.and 247 175, PEqualNP.UniformTemplate.Rule.and 247 185, PEqualNP.UniformTemplate.Rule.not 246, PEqualNP.UniformTemplate.Rule.or 226 236, PEqualNP.UniformTemplate.Rule.or 252 244, PEqualNP.UniformTemplate.Rule.and 251 253]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  PEqualNP.UniformTemplate.answer 9 3 39782223157 T = true ∧
  PEqualNP.UniformTemplate.threeCol 9 39782223157 = true)
) := by
  refine ⟨?_, ?_, PEqualNP.Outside.L_lib_7496.coloring⟩
  · decide +kernel
  · exact PEqualNP.Outside.L_lib_7496.acceptedFor _ rfl
