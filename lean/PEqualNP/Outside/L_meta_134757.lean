import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def Covers {X : Type*} (U : Finset X) (pieces : List (Finset X)) : Prop :=
  ∀ x ∈ U, ∃ S ∈ pieces, x ∈ S

theorem weight_le_of_cover {X : Type*} [DecidableEq X] (w : X → ℕ)
    (cap : ℕ) (pieces : List (Finset X)) (U : Finset X)
    (cover : Covers U pieces)
    (bounded : ∀ S ∈ pieces, ∑ x ∈ U ∩ S, w x ≤ cap) :
    ∑ x ∈ U, w x ≤ pieces.length * cap := by
  induction pieces generalizing U with
  | nil =>
    have empty : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨S, hS, _⟩ := cover x hx
      exact List.not_mem_nil hS
    simp [empty]
  | cons S rest ih =>
    have remaining : Covers (U \ S) rest := by
      intro x hx
      obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨T, hT, hxT⟩ := cover x hxU
      rcases List.mem_cons.mp hT with rfl | hT
      · exact (hxS hxT).elim
      · exact ⟨T, hT, hxT⟩
    have restBound : ∀ T ∈ rest, ∑ x ∈ (U \ S) ∩ T, w x ≤ cap := by
      intro T hT
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by simp))
        (bounded T (List.mem_cons_of_mem _ hT))
      intro x hx
      obtain ⟨hxU, hxT⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxU).1, hxT⟩
    have part := ih (U \ S) remaining restBound
    have first := bounded S List.mem_cons_self
    have split :
        (∑ x ∈ U \ S, w x) + (∑ x ∈ U ∩ S, w x) = ∑ x ∈ U, w x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U S), Finset.sdiff_union_inter]
    rw [← split, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add part first

def cells {P L : Type*} (R : Finset P × Finset L) : Finset (P × L) :=
  R.1 ×ˢ R.2

def ZeroRectangle {P L : Type*} (inc : P → L → Bool)
    (R : Finset P × Finset L) : Prop :=
  ∀ p ∈ R.1, ∀ l ∈ R.2, inc p l = false

section Closure

variable {P L : Type*} [DecidableEq P] [DecidableEq L] [Fintype P] [Fintype L]

def rowsAvoiding (inc : P → L → Bool) (C : Finset L) : Finset P :=
  Finset.univ.filter fun p => ∀ l ∈ C, inc p l = false

def colsAvoiding (inc : P → L → Bool) (A : Finset P) : Finset L :=
  Finset.univ.filter fun l => ∀ p ∈ A, inc p l = false

omit [DecidableEq P] in
theorem mem_rowsAvoiding {inc : P → L → Bool} {C : Finset L} {p : P} :
    p ∈ rowsAvoiding inc C ↔ ∀ l ∈ C, inc p l = false := by
  simp [rowsAvoiding]

omit [DecidableEq L] in
theorem mem_colsAvoiding {inc : P → L → Bool} {A : Finset P} {l : L} :
    l ∈ colsAvoiding inc A ↔ ∀ p ∈ A, inc p l = false := by
  simp [colsAvoiding]

theorem cols_subset_closure (inc : P → L → Bool) (C : Finset L) :
    C ⊆ colsAvoiding inc (rowsAvoiding inc C) := by
  intro l hl
  exact mem_colsAvoiding.mpr fun p hp => mem_rowsAvoiding.mp hp l hl

theorem rows_closed (inc : P → L → Bool) (C : Finset L) :
    rowsAvoiding inc (colsAvoiding inc (rowsAvoiding inc C)) = rowsAvoiding inc C := by
  ext p
  constructor
  · intro hp
    exact mem_rowsAvoiding.mpr fun l hl =>
      mem_rowsAvoiding.mp hp l (cols_subset_closure inc C hl)
  · intro hp
    exact mem_rowsAvoiding.mpr fun l hl => mem_colsAvoiding.mp hl p hp

theorem weight_bound_from_closed_rectangles (inc : P → L → Bool)
    (U : Finset (P × L)) (w : P × L → ℕ) (cap : ℕ)
    (checked : ∀ C : Finset L, C.Nonempty →
      (rowsAvoiding inc C).Nonempty → colsAvoiding inc (rowsAvoiding inc C) = C →
      ∑ x ∈ U ∩ cells (rowsAvoiding inc C, C), w x ≤ cap)
    {R : Finset P × Finset L} (zero : ZeroRectangle inc R) :
    ∑ x ∈ U ∩ cells R, w x ≤ cap := by
  by_cases row : R.1.Nonempty
  · by_cases col : R.2.Nonempty
    · let A := rowsAvoiding inc R.2
      let B := colsAvoiding inc A
      have rowSub : R.1 ⊆ A := fun p hp => mem_rowsAvoiding.mpr (zero p hp)
      have colSub : R.2 ⊆ B := cols_subset_closure inc R.2
      have eqA : rowsAvoiding inc B = A := rows_closed inc R.2
      have closed : colsAvoiding inc (rowsAvoiding inc B) = B := by rw [eqA]
      have Bne : B.Nonempty := col.mono colSub
      have Ane : (rowsAvoiding inc B).Nonempty := eqA.symm ▸ row.mono rowSub
      have h := checked B Bne Ane closed
      rw [eqA] at h
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by simp)) h
      intro x hx
      obtain ⟨hxU, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨p, l⟩ := x
      obtain ⟨hp, hl⟩ := Finset.mem_product.mp hxR
      exact Finset.mem_inter.mpr ⟨hxU, Finset.mem_product.mpr ⟨rowSub hp, colSub hl⟩⟩
    · have empty : R.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp col
      simp [cells, empty]
  · have empty : R.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp row
    simp [cells, empty]

theorem no_cover_after_fixing_rectangle (inc : P → L → Bool)
    (U : Finset (P × L)) (fixed : Finset P × Finset L) (w : P × L → ℕ)
    (cap k : ℕ)
    (heavy : k * cap < ∑ x ∈ U \ cells fixed, w x)
    (checked : ∀ C : Finset L, C.Nonempty →
      (rowsAvoiding inc C).Nonempty → colsAvoiding inc (rowsAvoiding inc C) = C →
      ∑ x ∈ (U \ cells fixed) ∩ cells (rowsAvoiding inc C, C), w x ≤ cap)
    (remaining : List (Finset P × Finset L)) (len : remaining.length ≤ k)
    (zero : ∀ R ∈ remaining, ZeroRectangle inc R) :
    ¬ Covers U ((fixed :: remaining).map cells) := by
  intro h
  have covered : Covers (U \ cells fixed) (remaining.map cells) := by
    intro x hx
    obtain ⟨hxU, hxF⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨S, hS, hxS⟩ := h x hxU
    change S ∈ cells fixed :: remaining.map cells at hS
    rcases List.mem_cons.mp hS with rfl | hS
    · exact (hxF hxS).elim
    · exact ⟨S, hS, hxS⟩
  have bounded : ∀ S ∈ remaining.map cells, ∑ x ∈ (U \ cells fixed) ∩ S, w x ≤ cap := by
    intro S hS
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hS
    exact weight_bound_from_closed_rectangles inc _ w cap checked (zero R hR)
  have limit := weight_le_of_cover w cap (remaining.map cells) (U \ cells fixed) covered bounded
  rw [List.length_map] at limit
  exact (not_lt_of_ge (limit.trans (Nat.mul_le_mul_right cap len))) heavy

end Closure

theorem exists_large_piece {X : Type*} [DecidableEq X] (U : Finset X)
    (pieces : List (Finset X)) (k cap : ℕ)
    (heavy : k * cap < U.card) (hlen : pieces.length ≤ k)
    (cover : Covers U pieces) :
    ∃ S ∈ pieces, cap < S.card := by
  classical
  by_contra h
  have bounded : ∀ S ∈ pieces, ∑ x ∈ U ∩ S, (1 : ℕ) ≤ cap := by
    intro S hS
    have card : S.card ≤ cap := le_of_not_gt (fun lt => h ⟨S, hS, lt⟩)
    simpa using (Finset.card_le_card (Finset.inter_subset_right : U ∩ S ⊆ S)).trans card
  have b := weight_le_of_cover (fun _ => 1) cap pieces U cover bounded
  have cardBound : U.card ≤ pieces.length * cap := by simpa using b
  exact (not_lt_of_ge (cardBound.trans (Nat.mul_le_mul_right cap hlen))) heavy

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

abbrev Point := Fin 25
abbrev Line := Fin 20

def lineMasks : Array Nat :=
  #[8470657, 16909570, 1313284, 2625576, 4235344, 4720897, 8425986, 16850980, 1196104, 2360464, 2236929, 4472866, 8913988, 16812168, 1118480, 31, 992, 31744, 1015808, 32505856]

def incidence (p : Point) (l : Line) : Bool :=
  (lineMasks.getD l.val 0).testBit p.val

def zeroCells : Finset (Point × Line) :=
  Finset.univ.filter fun x => incidence x.1 x.2 = false

def packingWeight (entries : Array Nat) (x : Point × Line) : Nat :=
  entries.getD (20 * x.1.val + x.2.val) 0

def anchor48 : Finset Point × Finset Line :=
  ({0, 2, 4, 7, 8, 10, 11, 13}, {3, 6, 8, 11, 18, 19})

def weights48 : Array Nat := #[
  0, 12275, 21542, 0, 37133, 0, 0, 47978, 0, 29898, 0, 0, 12275, 37133, 21542, 0, 47978, 29898, 0, 0,
  51576, 0, 29840, 20492, 0, 43890, 0, 20064, 8597, 24093, 1055, 0, 0, 15256, 17083, 0, 9121, 0, 18755, 21236,
  37246, 17354, 0, 0, 37854, 34035, 0, 0, 0, 34035, 37854, 0, 0, 17354, 37246, 0, 39702, 11822, 0, 0,
  17083, 15256, 0, 0, 1055, 24093, 8597, 20064, 0, 43890, 0, 20492, 29840, 0, 51576, 0, 9121, 0, 18755, 21236,
  21542, 37133, 12275, 0, 0, 29898, 0, 47978, 0, 0, 37133, 0, 21542, 12275, 0, 0, 47978, 29898, 0, 0,
  44113, 44113, 44113, 0, 44113, 11064, 17402, 0, 17402, 11064, 44113, 0, 44113, 44113, 44113, 11064, 0, 11064, 17402, 17402,
  1443, 31477, 40815, 60353, 0, 0, 58531, 35895, 0, 0, 40815, 60353, 0, 1443, 31477, 7472, 0, 7472, 43349, 43349,
  0, 37854, 17354, 0, 37246, 11822, 0, 39702, 0, 0, 17354, 0, 37246, 0, 37854, 34035, 0, 34035, 0, 0,
  37854, 0, 37246, 0, 17354, 0, 0, 39702, 0, 11822, 37246, 0, 17354, 37854, 0, 34035, 0, 34035, 0, 0,
  31477, 1443, 0, 60353, 40815, 0, 0, 35895, 58531, 0, 0, 60353, 40815, 31477, 1443, 7472, 0, 7472, 43349, 43349,
  12275, 0, 37133, 0, 21542, 29898, 0, 47978, 0, 0, 12275, 0, 0, 21542, 37133, 29898, 47978, 0, 0, 0,
  37133, 21542, 0, 0, 12275, 0, 0, 47978, 0, 29898, 21542, 0, 37133, 0, 12275, 29898, 47978, 0, 0, 0,
  15256, 17083, 1055, 0, 0, 43890, 0, 20064, 8597, 24093, 29840, 20492, 0, 51576, 0, 0, 9121, 0, 21236, 18755,
  17354, 37246, 37854, 0, 0, 34035, 0, 0, 0, 34035, 0, 0, 37854, 37246, 17354, 11822, 39702, 0, 0, 0,
  0, 51576, 0, 20492, 29840, 24093, 8597, 20064, 0, 43890, 0, 0, 1055, 17083, 15256, 0, 9121, 0, 21236, 18755,
  0, 21214, 1516, 22577, 0, 0, 0, 26517, 36814, 32474, 0, 22577, 21214, 0, 1516, 0, 26517, 32474, 0, 36814,
  0, 40815, 1443, 60353, 31477, 7472, 43349, 0, 43349, 7472, 31477, 60353, 1443, 40815, 0, 0, 35895, 0, 0, 58531,
  1516, 0, 21214, 22577, 0, 32474, 36814, 26517, 0, 0, 0, 22577, 1516, 21214, 0, 0, 26517, 32474, 0, 36814,
  29840, 0, 0, 20492, 51576, 0, 21236, 9121, 18755, 0, 15256, 0, 17083, 0, 1055, 43890, 20064, 24093, 0, 8597,
  1055, 0, 17083, 0, 15256, 0, 18755, 9121, 21236, 0, 51576, 20492, 0, 0, 29840, 43890, 20064, 24093, 0, 8597,
  21214, 0, 0, 22577, 1516, 32474, 36814, 26517, 0, 0, 21214, 22577, 0, 1516, 0, 32474, 26517, 0, 36814, 0,
  0, 1055, 15256, 0, 17083, 0, 21236, 9121, 18755, 0, 0, 20492, 51576, 29840, 0, 24093, 20064, 43890, 8597, 0,
  0, 29840, 51576, 20492, 0, 0, 18755, 9121, 21236, 0, 17083, 0, 15256, 1055, 0, 24093, 20064, 43890, 8597, 0,
  0, 1516, 0, 22577, 21214, 0, 0, 26517, 36814, 32474, 1516, 22577, 0, 0, 21214, 32474, 26517, 0, 36814, 0,
  40815, 0, 31477, 60353, 1443, 7472, 43349, 0, 43349, 7472, 1443, 60353, 31477, 0, 40815, 0, 35895, 0, 58531, 0]

theorem anchor48_zero : ZeroRectangle incidence anchor48 := by
  unfold ZeroRectangle
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weight48_total :
    ∑ x ∈ zeroCells \ cells anchor48, packingWeight weights48 x = 8109720 := by
  decide

def anchor45 : Finset Point × Finset Line :=
  ({0, 2, 4, 6, 7, 8, 10, 11, 13}, {3, 6, 11, 18, 19})

def weights45 : Array Nat := #[
  0, 13605, 17542, 0, 0, 0, 0, 26613, 97256, 39226, 0, 0, 6984, 44009, 3914, 0, 0, 31009, 0, 0,
  19770, 0, 13350, 16688, 14688, 27449, 0, 32841, 0, 29659, 1460, 0, 73032, 0, 19924, 0, 18312, 9429, 11270, 0,
  31546, 3939, 0, 0, 26375, 33049, 0, 0, 94243, 26728, 27637, 0, 0, 602, 57431, 0, 11160, 0, 0, 0,
  0, 81620, 36034, 0, 13480, 0, 52549, 0, 0, 17225, 0, 32794, 26992, 0, 21690, 0, 0, 32721, 27129, 102860,
  38463, 33564, 40662, 0, 0, 24544, 0, 24741, 71067, 0, 38481, 0, 18015, 0, 0, 0, 52764, 0, 0, 0,
  47824, 11888, 0, 0, 29740, 24691, 16093, 0, 0, 5084, 0, 0, 29740, 47824, 11888, 16405, 0, 16405, 0, 0,
  70860, 22460, 63632, 0, 0, 0, 0, 42800, 0, 3503, 63632, 0, 0, 70860, 22460, 0, 0, 0, 0, 0,
  0, 35541, 0, 0, 12979, 14216, 0, 43289, 87722, 0, 0, 0, 12979, 0, 35541, 17409, 0, 17409, 0, 0,
  26539, 0, 33100, 0, 8680, 0, 0, 0, 130767, 13905, 33100, 0, 8680, 26539, 0, 2203, 0, 2203, 0, 0,
  30955, 13193, 0, 28393, 0, 22702, 0, 19142, 0, 14551, 0, 28393, 0, 30955, 13193, 19037, 0, 19037, 40126, 40126,
  0, 0, 38481, 0, 18015, 24544, 0, 24741, 71067, 0, 40662, 0, 0, 38463, 33564, 0, 52764, 0, 0, 0,
  44009, 3914, 0, 0, 6984, 0, 0, 26613, 97256, 39226, 17542, 0, 0, 0, 13605, 31009, 0, 0, 0, 0,
  0, 19924, 1460, 0, 73032, 27449, 0, 32841, 0, 29659, 13350, 16688, 14688, 19770, 0, 9429, 18312, 0, 0, 11270,
  602, 57431, 27637, 0, 0, 33049, 0, 0, 94243, 26728, 0, 0, 26375, 31546, 3939, 0, 11160, 0, 0, 0,
  0, 21690, 0, 32794, 26992, 0, 52549, 0, 0, 17225, 36034, 0, 13480, 0, 81620, 32721, 0, 0, 102860, 27129,
  16705, 12348, 0, 1008, 0, 21301, 0, 18912, 0, 10151, 54818, 10797, 19139, 0, 41823, 58007, 26227, 12425, 0, 4405,
  0, 43929, 0, 50193, 0, 14785, 39215, 0, 0, 5338, 46184, 27336, 14688, 20089, 0, 38308, 9136, 12783, 0, 39308,
  0, 0, 52430, 79227, 28483, 0, 32913, 31605, 0, 0, 0, 85137, 21487, 38358, 17100, 0, 27743, 0, 0, 92536,
  1493, 20976, 0, 7918, 31412, 8424, 38720, 12263, 0, 0, 10694, 0, 34823, 38669, 0, 16448, 23048, 58084, 0, 2809,
  0, 0, 0, 0, 0, 0, 13053, 7006, 0, 36284, 17664, 7142, 0, 8933, 0, 33192, 20268, 42863, 0, 24568,
  38358, 17100, 0, 85137, 21487, 0, 32913, 31605, 0, 0, 52430, 79227, 28483, 0, 0, 0, 27743, 0, 92536, 0,
  38669, 0, 10694, 0, 34823, 8424, 38720, 12263, 0, 0, 0, 7918, 31412, 1493, 20976, 58084, 23048, 16448, 2809, 0,
  8933, 0, 17664, 7142, 0, 0, 13053, 7006, 0, 36284, 0, 0, 0, 0, 0, 42863, 20268, 33192, 24568, 0,
  0, 41823, 54818, 10797, 19139, 21301, 0, 18912, 0, 10151, 0, 1008, 0, 16705, 12348, 12425, 26227, 58007, 4405, 0,
  20089, 0, 46184, 27336, 14688, 14785, 39215, 0, 0, 5338, 0, 50193, 0, 0, 43929, 12783, 9136, 38308, 39308, 0]

theorem anchor45_zero : ZeroRectangle incidence anchor45 := by
  unfold ZeroRectangle
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weight45_total :
    ∑ x ∈ zeroCells \ cells anchor45, packingWeight weights45 x = 8222925 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem zeroCells_card : zeroCells.card = 400 := by decide

theorem no_cover_with_anchor48
    (checked : ∀ C : Finset Line, C.Nonempty →
      (rowsAvoiding incidence C).Nonempty → colsAvoiding incidence (rowsAvoiding incidence C) = C →
      ∑ x ∈ (zeroCells \ cells anchor48) ∩ cells (rowsAvoiding incidence C, C),
        packingWeight weights48 x ≤ 1000000)
    (remaining : List (Finset Point × Finset Line)) (len : remaining.length ≤ 8)
    (zero : ∀ R ∈ remaining, ZeroRectangle incidence R) :
    ¬ Covers zeroCells ((anchor48 :: remaining).map cells) := by
  apply no_cover_after_fixing_rectangle incidence zeroCells anchor48
    (packingWeight weights48) 1000000 8 _ checked remaining len zero
  rw [weight48_total]
  decide

theorem no_cover_with_anchor45
    (checked : ∀ C : Finset Line, C.Nonempty →
      (rowsAvoiding incidence C).Nonempty → colsAvoiding incidence (rowsAvoiding incidence C) = C →
      ∑ x ∈ (zeroCells \ cells anchor45) ∩ cells (rowsAvoiding incidence C, C),
        packingWeight weights45 x ≤ 1000000)
    (remaining : List (Finset Point × Finset Line)) (len : remaining.length ≤ 8)
    (zero : ∀ R ∈ remaining, ZeroRectangle incidence R) :
    ¬ Covers zeroCells ((anchor45 :: remaining).map cells) := by
  apply no_cover_after_fixing_rectangle incidence zeroCells anchor45
    (packingWeight weights45) 1000000 8 _ checked remaining len zero
  rw [weight45_total]
  decide

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

section CapSearch

variable {P L : Type*} [DecidableEq P] [DecidableEq L] [Fintype P] [Fintype L]

def partialRectangleWeight (inc : P → L → Bool) (U : Finset (P × L))
    (w : P × L → ℕ) (required allowed : Finset L) : ℕ :=
  ∑ x ∈ U ∩ cells (rowsAvoiding inc required, allowed), w x

theorem partialRectangleWeight_le (inc : P → L → Bool) (U : Finset (P × L))
    (w : P × L → ℕ) {required cols allowed : Finset L}
    (lower : required ⊆ cols) (upper : cols ⊆ allowed) :
    partialRectangleWeight inc U w cols cols ≤ partialRectangleWeight inc U w required allowed := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by simp)
  intro x hx
  obtain ⟨hxU, hxR⟩ := Finset.mem_inter.mp hx
  obtain ⟨p, l⟩ := x
  obtain ⟨hp, hl⟩ := Finset.mem_product.mp hxR
  have row : p ∈ rowsAvoiding inc required :=
    mem_rowsAvoiding.mpr fun line hline => mem_rowsAvoiding.mp hp line (lower hline)
  exact Finset.mem_inter.mpr ⟨hxU, Finset.mem_product.mpr ⟨row, upper hl⟩⟩

def checkColumnWeights (inc : P → L → Bool) (U : Finset (P × L))
    (w : P × L → ℕ) (cap : ℕ) (required : Finset L) (undecided : List L) : Bool :=
  if partialRectangleWeight inc U w required (required ∪ undecided.toFinset) ≤ cap then true
  else match undecided with
    | [] => false
    | line :: rest => checkColumnWeights inc U w cap required rest &&
        checkColumnWeights inc U w cap (insert line required) rest

theorem checkColumnWeights_sound (inc : P → L → Bool) (U : Finset (P × L))
    (w : P × L → ℕ) (cap : ℕ) (required : Finset L) (undecided : List L)
    (checked : checkColumnWeights inc U w cap required undecided = true)
    {cols : Finset L} (lower : required ⊆ cols) (upper : cols ⊆ required ∪ undecided.toFinset) :
    partialRectangleWeight inc U w cols cols ≤ cap := by
  induction undecided generalizing required with
  | nil =>
    have bound : partialRectangleWeight inc U w required (required ∪ ([] : List L).toFinset) ≤ cap := by
      simpa [checkColumnWeights] using checked
    exact (partialRectangleWeight_le inc U w lower upper).trans bound
  | cons line rest ih =>
    by_cases bound : partialRectangleWeight inc U w required (required ∪ (line :: rest).toFinset) ≤ cap
    · exact (partialRectangleWeight_le inc U w lower upper).trans bound
    · rw [checkColumnWeights] at checked
      simp only [bound, ite_false, Bool.and_eq_true] at checked
      by_cases present : line ∈ cols
      · apply ih (insert line required) checked.2 (Finset.insert_subset_iff.mpr ⟨present, lower⟩)
        intro l hl
        simpa [or_assoc, or_left_comm, or_comm] using upper hl
      · apply ih required checked.1 lower
        intro l hl
        have choice : l ∈ required ∨ l = line ∨ l ∈ rest.toFinset := by
          simpa [or_assoc, or_left_comm, or_comm] using upper hl
        rcases choice with h | rfl | h
        · exact Finset.mem_union_left _ h
        · exact (present hl).elim
        · exact Finset.mem_union_right _ h

theorem checkColumnWeights_all (inc : P → L → Bool) (U : Finset (P × L))
    (w : P × L → ℕ) (cap : ℕ) (order : List L) (complete : order.toFinset = Finset.univ)
    (checked : checkColumnWeights inc U w cap ∅ order = true) (cols : Finset L) :
    ∑ x ∈ U ∩ cells (rowsAvoiding inc cols, cols), w x ≤ cap := by
  change partialRectangleWeight inc U w cols cols ≤ cap
  apply checkColumnWeights_sound inc U w cap ∅ order checked (Finset.empty_subset cols)
  simp [complete]

end CapSearch

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def radixBits : Nat := 24

def weightRadix : Nat := 2 ^ radixBits

def packValues : List Nat → Nat
  | [] => 0
  | x :: rest => x + weightRadix * packValues rest

def packPointWeights (points : List Point) (weights : Point → Nat) : Nat :=
  packValues (points.map weights)

theorem land_packed_digits (x y a b : Nat) (hx : x < weightRadix) (hy : y < weightRadix) :
    (x + weightRadix * a) &&& (y + weightRadix * b) =
      (x &&& y) + weightRadix * (a &&& b) := by
  have hxy := Nat.lt_of_le_of_lt (Nat.and_le_left (n := x) (m := y)) hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y)]
  change (Nat.testBit (2 ^ radixBits * a + x) i &&
    Nat.testBit (2 ^ radixBits * b + y) i) =
    Nat.testBit (2 ^ radixBits * (a &&& b) + (x &&& y)) i
  rw [Nat.testBit_two_pow_mul_add a hx, Nat.testBit_two_pow_mul_add b hy,
    Nat.testBit_two_pow_mul_add (a &&& b) hxy]
  split <;> simp_all [Nat.testBit_and]

theorem packPointWeights_mask (points : List Point) (f : Point → Nat) (allowed : Point → Bool)
    (small : ∀ p ∈ points, f p < weightRadix) :
    packPointWeights points f &&&
      packPointWeights points (fun p => if allowed p then weightRadix - 1 else 0) =
      packPointWeights points (fun p => if allowed p then f p else 0) := by
  induction points with
  | nil => simp [packPointWeights, packValues]
  | cons p rest ih =>
    have hs := small p List.mem_cons_self
    have maskSmall : (if allowed p then weightRadix - 1 else 0) < weightRadix := by
      cases allowed p <;> decide
    have eq := ih (fun q h => small q (List.mem_cons_of_mem p h))
    simp only [packPointWeights, List.map_cons, packValues] at eq ⊢
    rw [land_packed_digits _ _ _ _ hs maskSmall, eq]
    cases allowed p
    · simp
    · simp [weightRadix, Nat.and_two_pow_sub_one_of_lt_two_pow hs]

theorem packPointWeights_add (points : List Point) (f g : Point → Nat) :
    packPointWeights points (fun p => f p + g p) =
      packPointWeights points f + packPointWeights points g := by
  induction points with
  | nil => rfl
  | cons p rest ih =>
    simp only [packPointWeights, List.map_cons, packValues] at ih ⊢
    rw [ih, Nat.mul_add]
    ac_rfl

theorem packPointWeights_zero (points : List Point) :
    packPointWeights points (fun _ => 0) = 0 := by
  induction points with
  | nil => rfl
  | cons p rest ih =>
    simp only [packPointWeights, List.map_cons, packValues] at ih ⊢
    rw [ih]
    simp

theorem packPointWeights_sum (points : List Point) (C : Finset Line) (w : Point → Line → Nat) :
    packPointWeights points (fun p => ∑ l ∈ C, w p l) =
      ∑ l ∈ C, packPointWeights points (fun p => w p l) := by
  induction C using Finset.induction_on with
  | empty => simp [packPointWeights_zero]
  | @insert l rest hl ih =>
    simp only [Finset.sum_insert hl, packPointWeights_add, ih]

theorem packValues_mod (values : List Nat) :
    packValues values % (weightRadix - 1) = values.sum % (weightRadix - 1) := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    have hr : weightRadix % (weightRadix - 1) = 1 := by decide
    simp only [packValues, List.sum_cons]
    rw [Nat.add_mod v (weightRadix * packValues rest), Nat.mul_mod, hr, Nat.one_mul,
      Nat.mod_mod, ih, ← Nat.add_mod]

theorem packPointWeights_sum_mask (points : List Point) (f : Point → Nat) (allowed : Point → Bool)
    (small : ∀ p ∈ points, f p < weightRadix)
    (sumSmall : (points.map (fun p => if allowed p then f p else 0)).sum < weightRadix - 1) :
    (packPointWeights points f &&&
      packPointWeights points (fun p => if allowed p then weightRadix - 1 else 0))
        % (weightRadix - 1) = (points.map (fun p => if allowed p then f p else 0)).sum := by
  rw [packPointWeights_mask points f allowed small]
  unfold packPointWeights
  rw [packValues_mod, Nat.mod_eq_of_lt sumSmall]

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

abbrev Rect := Finset Point × Finset Line

def PreservesIncidence (pMap : Point ≃ Point) (lMap : Line ≃ Line) : Prop :=
  ∀ p l, incidence (pMap p) (lMap l) = incidence p l

def relabel (pMap : Point ≃ Point) (lMap : Line ≃ Line) (R : Rect) : Rect :=
  (R.1.map pMap.toEmbedding, R.2.map lMap.toEmbedding)

theorem relabel_mem {pMap : Point ≃ Point} {lMap : Line ≃ Line} {p l R} :
    (pMap p, lMap l) ∈ cells (relabel pMap lMap R) ↔ (p, l) ∈ cells R := by
  simp [cells, relabel]

theorem relabel_zero {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) {R : Rect}
    (zero : ZeroRectangle incidence R) :
    ZeroRectangle incidence (relabel pMap lMap R) := by
  intro p hp l hl
  change p ∈ R.1.map pMap.toEmbedding at hp
  change l ∈ R.2.map lMap.toEmbedding at hl
  obtain ⟨q, hq, pq⟩ := Finset.mem_map.mp hp
  obtain ⟨m, hm, lm⟩ := Finset.mem_map.mp hl
  have pq' : pMap q = p := pq
  have lm' : lMap m = l := lm
  rw [← pq', ← lm', preserves q m]
  exact zero q hq m hm

theorem relabel_cover {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) {rectangles : List Rect}
    (cover : Covers zeroCells (rectangles.map cells)) :
    Covers zeroCells ((rectangles.map (relabel pMap lMap)).map cells) := by
  intro x hx
  obtain ⟨p, l⟩ := x
  let q := pMap.symm p
  let m := lMap.symm l
  have equiv p' l' : (pMap p', lMap l') ∈ zeroCells ↔ (p', l') ∈ zeroCells := by
    simp [zeroCells, preserves p' l']
  have x_eq : (pMap q, lMap m) = (p, l) := by simp [q, m]
  have pre : (q, m) ∈ zeroCells := (equiv q m).mp (x_eq.symm ▸ hx)
  obtain ⟨S, hS, hxS⟩ := cover _ pre
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hS
  refine ⟨cells (relabel pMap lMap R), ?_, x_eq ▸ relabel_mem.mpr hxS⟩
  exact List.mem_map.mpr ⟨relabel pMap lMap R, List.mem_map_of_mem hR, rfl⟩

def closeRect (R : Rect) : Rect :=
  let A := rowsAvoiding incidence R.2
  (A, colsAvoiding incidence A)

theorem closeRect_closed (R : Rect) :
    rowsAvoiding incidence (closeRect R).2 = (closeRect R).1 ∧
    colsAvoiding incidence (closeRect R).1 = (closeRect R).2 := by
  exact ⟨rows_closed incidence R.2, rfl⟩

theorem closeRect_sub {R : Rect} (zero : ZeroRectangle incidence R) :
    cells R ⊆ cells (closeRect R) := by
  rintro ⟨p, l⟩ h
  obtain ⟨hp, hl⟩ := Finset.mem_product.mp h
  exact Finset.mem_product.mpr
    ⟨mem_rowsAvoiding.mpr (zero p hp), cols_subset_closure incidence R.2 hl⟩

def CapCertificate (anchor : Rect) (entries : Array Nat) : Prop :=
  ∀ C : Finset Line, C.Nonempty → (rowsAvoiding incidence C).Nonempty →
    colsAvoiding incidence (rowsAvoiding incidence C) = C →
    ∑ x ∈ (zeroCells \ cells anchor) ∩ cells (rowsAvoiding incidence C, C),
      packingWeight entries x ≤ 1000000

def LargeClassification : Prop :=
  ∀ R : Rect, (cells R).card ≥ 45 →
    rowsAvoiding incidence R.2 = R.1 → colsAvoiding incidence R.1 = R.2 →
    ∃ pMap : Point ≃ Point, ∃ lMap : Line ≃ Line, PreservesIncidence pMap lMap ∧
      (relabel pMap lMap R = anchor48 ∨ relabel pMap lMap R = anchor45)

theorem fixedLowerBound_of_certificates
    (cap48 : CapCertificate anchor48 weights48)
    (cap45 : CapCertificate anchor45 weights45)
    (classification : LargeClassification)
    (rectangles : List Rect) (zero : ∀ R ∈ rectangles, ZeroRectangle incidence R)
    (cover : Covers zeroCells (rectangles.map cells)) : 10 ≤ rectangles.length := by
  by_contra! length_lt
  have h9 : rectangles.length ≤ 9 := by omega
  obtain ⟨S, hS, big⟩ := exists_large_piece zeroCells (rectangles.map cells) 9 44
    (by rw [zeroCells_card]; decide) (by simpa using h9) cover
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hS
  have big' : (cells (closeRect R)).card ≥ 45 :=
    (Nat.succ_le_of_lt big).trans (Finset.card_le_card (closeRect_sub (zero R hR)))
  obtain ⟨pMap, lMap, preserves, anchor⟩ :=
    classification (closeRect R) big' (closeRect_closed R).1 (closeRect_closed R).2
  let rest := rectangles.erase R
  have perm : rectangles.Perm (R :: rest) := List.perm_cons_erase hR
  have lengthRest : rest.length ≤ 8 := by
    have eq := perm.length_eq
    simp only [List.length_cons] at eq
    omega
  have restZero : ∀ T ∈ rest, ZeroRectangle incidence T := by
    intro T hT
    exact zero T (perm.mem_iff.mpr (List.mem_cons_of_mem R hT))
  have expanded : Covers zeroCells ((closeRect R :: rest).map cells) := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := cover x hx
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
    rcases List.mem_cons.mp (perm.mem_iff.mp hQ) with same | restMem
    · rw [same] at hxT
      exact ⟨cells (closeRect R), List.mem_cons_self, closeRect_sub (zero R hR) hxT⟩
    · exact ⟨cells Q, List.mem_cons_of_mem _ (List.mem_map_of_mem restMem), hxT⟩
  let normalizedRest := rest.map (relabel pMap lMap)
  have normalizedLen : normalizedRest.length ≤ 8 := by simpa [normalizedRest] using lengthRest
  have normalizedZero : ∀ T ∈ normalizedRest, ZeroRectangle incidence T := by
    intro T hT
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
    exact relabel_zero preserves (restZero Q hQ)
  have normCover : Covers zeroCells ((relabel pMap lMap (closeRect R) :: normalizedRest).map cells) :=
    relabel_cover preserves expanded
  rcases anchor with h | h
  · exact no_cover_with_anchor48 cap48 normalizedRest normalizedLen normalizedZero (h ▸ normCover)
  · exact no_cover_with_anchor45 cap45 normalizedRest normalizedLen normalizedZero (h ▸ normCover)

theorem fixedPredicates_of_certificates
    (cap48 : CapCertificate anchor48 weights48)
    (cap45 : CapCertificate anchor45 weights45)
    (classification : LargeClassification)
    (k : Nat) (rows : Fin k → Point → Prop) (cols : Fin k → Line → Prop)
    (h : ∀ p l, incidence p l = false ↔ ∃ i : Fin k, rows i p ∧ cols i l) : 10 ≤ k := by
  classical
  let rectangle (i : Fin k) : Rect :=
    (Finset.univ.filter (rows i), Finset.univ.filter (cols i))
  have mem (i : Fin k) (p : Point) (l : Line) :
      (p, l) ∈ cells (rectangle i) ↔ rows i p ∧ cols i l := by
    simp [rectangle, cells]
  have zero : ∀ R ∈ List.ofFn rectangle, ZeroRectangle incidence R := by
    intro R hR p hp l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR
    exact (h p l).mpr ⟨i, (mem i p l).mp (Finset.mem_product.mpr ⟨hp, hl⟩)⟩
  have cover : Covers zeroCells ((List.ofFn rectangle).map cells) := by
    rintro ⟨p, l⟩ hx
    have noninc : incidence p l = false := by simpa [zeroCells] using hx
    obtain ⟨i, hi⟩ := (h p l).mp noninc
    exact ⟨cells (rectangle i), List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩), (mem i p l).mpr hi⟩
  simpa using fixedLowerBound_of_certificates cap48 cap45 classification (List.ofFn rectangle) zero cover

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

abbrev SourcePoint := Fin 5 × Fin 5
abbrev SourceLine := Fin 6 × Fin 5

def sourceIncidence (p : SourcePoint) (l : SourceLine) : Bool :=
  if l.1.val = 5 then decide (p.1 = l.2)
  else decide (p.2.val = (l.1.val * p.1.val + l.2.val) % 5)

def formValue (d : Fin 6) (p : SourcePoint) : Fin 5 :=
  if d.val = 5 then p.1
  else ⟨(p.2.val + 25 - d.val * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩

def pointLabel (a b : Fin 6) (p : SourcePoint) : Point :=
  let x := (formValue a p).val
  let y := (formValue b p).val
  ⟨x + 5 * ((x + 5 - y) % 5), by
    have hx := (formValue a p).isLt
    have hy := Nat.mod_lt (x + 5 - y) (by decide : 0 < 5)
    change x + 5 * ((x + 5 - y) % 5) < 25
    dsimp [x] at *
    omega⟩

def samplePoint (l : SourceLine) (i : Fin 5) : SourcePoint :=
  if l.1.val = 5 then (l.2, i)
  else (i, ⟨(l.1.val * i.val + l.2.val) % 5, Nat.mod_lt _ (by decide)⟩)

def lineLabel (a b : Fin 6) (l : SourceLine) : Line :=
  let x₀ := (formValue a (samplePoint l 0)).val
  let x₁ := (formValue a (samplePoint l 1)).val
  let y₀ := (formValue b (samplePoint l 0)).val
  let y₁ := (formValue b (samplePoint l 1)).val
  let inverse := (2 * (x₁ + 5 - x₀)^3) % 5
  let m := ((y₁ + 5 - y₀) * (3 * inverse)) % 5
  let t := (y₀ + 25 - m * x₀) % 5
  if m = 3 then ⟨2 * t % 5, by
    have h := Nat.mod_lt (2 * t) (by decide : 0 < 5)
    omega⟩
  else if m = 4 then ⟨5 + 3 * t % 5, by
    have h := Nat.mod_lt (3 * t) (by decide : 0 < 5)
    omega⟩
  else if m = 2 then ⟨10 + 4 * t % 5, by
    have h := Nat.mod_lt (4 * t) (by decide : 0 < 5)
    omega⟩
  else ⟨15 + 4 * t % 5, by
    have h := Nat.mod_lt (4 * t) (by decide : 0 < 5)
    omega⟩

theorem nonincidence_at (p : SourcePoint) (l : SourceLine) :
    sourceIncidence p l = false ↔
      (if l.1.val = 5 then p.1 ≠ l.2 else p.2.val ≠ (l.1.val * p.1.val + l.2.val) % 5) := by
  unfold sourceIncidence
  split <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem pointLabel_surj (a b : Fin 6) :
    a < b → ∀ q : Point, ∃ p : SourcePoint, pointLabel a b p = q := by
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem lineLabel_surj (a b : Fin 6) :
    a < b → ∀ q : Line, ∃ l : SourceLine, l.1 ≠ a ∧ l.1 ≠ b ∧ lineLabel a b l = q := by
  fin_cases a <;> fin_cases b <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem label_preserves_incidence (a b : Fin 6) :
    a < b → ∀ (l : SourceLine) (p : SourcePoint), l.1 ≠ a → l.1 ≠ b →
      incidence (pointLabel a b p) (lineLabel a b l) = sourceIncidence p l := by
  fin_cases a <;> fin_cases b <;> decide

theorem normalizeDirections (d : Fin 4 → Fin 6) (injective : Function.Injective d) :
    ∃ pLabel : Point → SourcePoint, ∃ lLabel : Line → Fin 4 × Fin 5,
      ∀ p l, incidence p l = sourceIncidence (pLabel p) (d (lLabel l).1, (lLabel l).2) := by
  classical
  let taken : Finset (Fin 6) := Finset.univ.image d
  have takenCard : taken.card = 4 := by
    simp [taken, Finset.card_image_of_injective _ injective]
  have restCard : (Finset.univ \ taken).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ taken), takenCard]
    decide
  obtain ⟨a, b, distinct, complement⟩ := Finset.card_eq_two.mp restCard
  have ordered : ∃ a b : Fin 6, a < b ∧ Finset.univ \ taken = {a, b} := by
    rcases lt_or_gt_of_ne distinct with h | h
    · exact ⟨a, b, h, complement⟩
    · exact ⟨b, a, h, complement.trans (Finset.pair_comm _ _)⟩
  obtain ⟨a, b, ht, complement⟩ := ordered
  choose pLabel pLabel_eq using pointLabel_surj a b ht
  choose source source_ne_a source_ne_b source_eq using lineLabel_surj a b ht
  have coveredDir (l : Line) : ∃ i : Fin 4, d i = (source l).1 := by
    have contained : (source l).1 ∈ taken := by
      by_contra h
      have m := Finset.mem_sdiff.mpr ⟨Finset.mem_univ (source l).1, h⟩
      rw [complement] at m
      simpa [source_ne_a l, source_ne_b l] using m
    simpa [taken] using contained
  choose sourceDir dir_eq using coveredDir
  refine ⟨pLabel, fun l => (sourceDir l, (source l).2), ?_⟩
  intro p l
  have h := label_preserves_incidence a b ht (source l) (pLabel p) (source_ne_a l) (source_ne_b l)
  rw [pLabel_eq p, source_eq l] at h
  simpa only [dir_eq l, Prod.eta] using h

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

theorem unit_from_finite_certificates
    (cap48 : CapCertificate anchor48 weights48)
    (cap45 : CapCertificate anchor45 weights45)
    (classification : LargeClassification) :
    ∀ (d : Fin 4 → Fin 6), (∀ i j, d i = d j → i = j) →
      ∀ (k : Nat) (rows : Fin k → (Fin 5 × Fin 5) → Prop)
        (cols : Fin k → (Fin 4 × Fin 5) → Prop),
        (∀ (p : Fin 5 × Fin 5) (l : Fin 4 × Fin 5),
          (if (d l.1).val = 5 then p.1 ≠ l.2
           else p.2.val ≠ ((d l.1).val * p.1.val + l.2.val) % 5) ↔
          ∃ i : Fin k, rows i p ∧ cols i l) →
        10 ≤ k := by
  intro d injective k rows cols cover
  obtain ⟨pLabel, lLabel, preserve⟩ := normalizeDirections d (fun i j h => injective i j h)
  apply fixedPredicates_of_certificates cap48 cap45 classification k
    (fun i p => rows i (pLabel p)) (fun i l => cols i (lLabel l))
  intro p l
  have hp : (incidence p l = false) =
      (sourceIncidence (pLabel p) (d (lLabel l).1, (lLabel l).2) = false) :=
    congrArg (fun b : Bool => b = false) (preserve p l)
  exact (Iff.of_eq hp).trans
    ((nonincidence_at (pLabel p) (d (lLabel l).1, (lLabel l).2)).trans
      (cover (pLabel p) (lLabel l)))

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

def sumMask (rows weight : Nat) : Nat :=
  if rows = 0 then 0 else
    (if rows % 2 = 1 then weight % 16777216 else 0) +
      sumMask (rows / 2) (weight / 16777216)
termination_by rows
decreasing_by omega

def fastCheck (items : List (Nat × Nat)) (rows weight : Nat) : Bool :=
  if sumMask rows weight ≤ 1000000 then true
  else match items with
    | [] => false
    | (avoid, colWeight) :: rest =>
      fastCheck rest rows (weight - colWeight) && fastCheck rest (rows &&& avoid) weight

def splitCheck : Nat → List (Nat × Nat) → Nat → Nat → Bool
  | 0, items, rows, weight => fastCheck items rows weight
  | _ + 1, [], rows, weight => fastCheck [] rows weight
  | depth + 1, (avoid, w) :: rest, rows, weight =>
    splitCheck depth rest rows (weight - w) &&
      splitCheck depth rest (rows &&& avoid) weight

theorem splitStep (depth : Nat) (rest : List (Nat × Nat)) (rows weight avoid w : Nat)
    (skip : splitCheck depth rest rows (weight - w) = true)
    (take : splitCheck depth rest (rows &&& avoid) weight = true) :
    splitCheck (depth + 1) ((avoid, w) :: rest) rows weight = true := by
  simp [splitCheck, skip, take]

theorem splitBase (items : List (Nat × Nat)) (rows weight : Nat)
    (checked : fastCheck items rows weight = true) :
    splitCheck 0 items rows weight = true := checked

def items : List (Nat × Nat) := [
  (25083774, (449974440886272 + 1000000000000000 * (874504317749358 + 1000000000000000 * (401475929189211 + 1000000000000000 * (550361050962855 + 1000000000000000 * (516816816445725 + 1000000000000000 * (887892632201752 + 1000000000000000 * (781902279895812 + 1000000000000000 * (187563772536298 + 1000000000000000 * (406366103651146 + 1000000000000000 * (483124835226594 + 1000000000000000 * (761557679410395 + 1000000000000000 * 10094790336124)))))))))))),
  (16644861, (350481424691187 + 1000000000000000 * (789984386804753 + 1000000000000000 * (519565601551277 + 1000000000000000 * (951702797356667 + 1000000000000000 * (245799296749295 + 1000000000000000 * (296458688762894 + 1000000000000000 * (781604447287921 + 1000000000000000 * (423374998689011 + 1000000000000000 * (768403746526982 + 1000000000000000 * (205335888834410 + 1000000000000000 * (959954722079272 + 1000000000000000 * 22348)))))))))))),
  (32241147, (315391939728422 + 1000000000000000 * (851416571918000 + 1000000000000000 * (767885482525844 + 1000000000000000 * (971516492430093 + 1000000000000000 * (152739950550872 + 1000000000000000 * (470369773145920 + 1000000000000000 * (86947524686137 + 1000000000000000 * (615452187210641 + 1000000000000000 * (730567291638854 + 1000000000000000 * (419072088594376 + 1000000000000000 * (956738150164094 + 1000000000000000 * 7785219047168)))))))))))),
  (30928855, (29430918873088 + 1000000000000000 * (8748853255130 + 1000000000000000 * (371954751394407 + 1000000000000000 * (630521596353132 + 1000000000000000 * (770182627976487 + 1000000000000000 * (94302301851912 + 1000000000000000 * (740897491391429 + 1000000000000000 * (843583295265925 + 1000000000000000 * (310591134716854 + 1000000000000000 * (624682525061945 + 1000000000000000 * (349330024653176 + 1000000000000000 * 14927132052937)))))))))))),
  (29319087, (320651944071437 + 1000000000000000 * (187619004176011 + 1000000000000000 * (422270551941988 + 1000000000000000 * (102767788912240 + 1000000000000000 * (19667475406883 + 1000000000000000 * (381905028002251 + 1000000000000000 * (296631259646032 + 1000000000000000 * (706516008023886 + 1000000000000000 * (406062251304185 + 1000000000000000 * (348607259765529 + 1000000000000000 * (341718291521122 + 1000000000000000 * 356898082063)))))))))))),
  (28833534, (877554989301760 + 1000000000000000 * (79070452670635 + 1000000000000000 * (230763338552425 + 1000000000000000 * (33739817828983 + 1000000000000000 * (135454498134347 + 1000000000000000 * (388672565315002 + 1000000000000000 * (499931503402424 + 1000000000000000 * (7344062309869 + 1000000000000000 * (972206162323410 + 1000000000000000 * (160179466365462 + 1000000000000000 * (37078500074837 + 1000000000000000 * 1848052759807)))))))))))),
  (25128445, (756006391971840 + 1000000000000000 * (257611520514326 + 1000000000000000 * (594946354488753 + 1000000000000000 * (534348135876812 + 1000000000000000 * (727750536717880 + 1000000000000000 * (878102962533497 + 1000000000000000 * (118307438173338 + 1000000000000000 * (325466887227230 + 1000000000000000 * (164200446853850 + 1000000000000000 * (309704789104358 + 1000000000000000 * (624926897690819 + 1000000000000000 * 10721525573457)))))))))))),
  (16703451, (685592076401514 + 1000000000000000 * (749440894459976 + 1000000000000000 * (395782987120261 + 1000000000000000 * (646582926790838 + 1000000000000000 * (538033909906405 + 1000000000000000 * (370740609162829 + 1000000000000000 * (562115449258290 + 1000000000000000 * (885093928439553 + 1000000000000000 * (749407079141066 + 1000000000000000 * (231772420662746 + 1000000000000000 * (701838760040357 + 1000000000000000 * 390914)))))))))))),
  (32358327, (811083536302080 + 1000000000000000 * (637280630932507 + 1000000000000000 * (736966779335054 + 1000000000000000 * (176864141345137 + 1000000000000000 * (94455188262356 + 1000000000000000 * (576528408561362 + 1000000000000000 * (652398400973612 + 1000000000000000 * (172127065541019 + 1000000000000000 * (582053701448448 + 1000000000000000 * (462856693770716 + 1000000000000000 * (114245141621638 + 1000000000000000 * 10721526116171)))))))))))),
  (31193967, (459705998865610 + 1000000000000000 * (811756287494882 + 1000000000000000 * (811464902163259 + 1000000000000000 * (145212106758979 + 1000000000000000 * (661696426801478 + 1000000000000000 * (877326843360367 + 1000000000000000 * (23136587788843 + 1000000000000000 * (542594683801112 + 1000000000000000 * (423437769367070 + 1000000000000000 * (262879831337204 + 1000000000000000 * (67483401379027 + 1000000000000000 * 1848053238540)))))))))))),
  (31317502, (802122279616512 + 1000000000000000 * (230613270864658 + 1000000000000000 * (8373149641949 + 1000000000000000 * (401827766396344 + 1000000000000000 * (576556537785637 + 1000000000000000 * (974960255037268 + 1000000000000000 * (162039718581793 + 1000000000000000 * (786097361507532 + 1000000000000000 * (9433155046038 + 1000000000000000 * (637369125437639 + 1000000000000000 * (638587870689118 + 1000000000000000 * 356897791674)))))))))))),
  (29081565, (140847627993088 + 1000000000000000 * (879389635713513 + 1000000000000000 * (935478819418174 + 1000000000000000 * (876300775748763 + 1000000000000000 * (471656366773028 + 1000000000000000 * (301273303021453 + 1000000000000000 * (920084157997823 + 1000000000000000 * (807248183775959 + 1000000000000000 * (735932755585925 + 1000000000000000 * (3926888335880 + 1000000000000000 * (331323826219051 + 1000000000000000 * 14927132052937)))))))))))),
  (24640443, (978842982952947 + 1000000000000000 * (953838561844252 + 1000000000000000 * (730877814253879 + 1000000000000000 * (765836343816902 + 1000000000000000 * (62683369377493 + 1000000000000000 * (398703680512162 + 1000000000000000 * (540195595955026 + 1000000000000000 * (17143234848542 + 1000000000000000 * (90043839010662 + 1000000000000000 * (369792129121694 + 1000000000000000 * (924823982336286 + 1000000000000000 * 7785219047168)))))))))))),
  (16742263, (669904594505997 + 1000000000000000 * (994513639115426 + 1000000000000000 * (60567127409959 + 1000000000000000 * (457888161726165 + 1000000000000000 * (383279387689872 + 1000000000000000 * (378241494628411 + 1000000000000000 * (257458078721180 + 1000000000000000 * (73794266624169 + 1000000000000000 * (49462981954047 + 1000000000000000 * (654102415932582 + 1000000000000000 * 927023838871))))))))))),
  (32435951, (867557142221862 + 1000000000000000 * (309836558931947 + 1000000000000000 * (906711935089210 + 1000000000000000 * (274278570631727 + 1000000000000000 * (360394732514077 + 1000000000000000 * (420928061550615 + 1000000000000000 * (742267294120301 + 1000000000000000 * (225944096258671 + 1000000000000000 * (597739297911442 + 1000000000000000 * (621348821075049 + 1000000000000000 * (413433320731670 + 1000000000000000 * 10094790648862)))))))))))),
  (33554400, (903917527695360 + 1000000000000000 * (165076165846030 + 1000000000000000 * (135404537867664 + 1000000000000000 * (276882334019973 + 1000000000000000 * (193615846724483 + 1000000000000000 * (508294757550623 + 1000000000000000 * (201261851512192 + 1000000000000000 * (233013559908322 + 1000000000000000 * (148209562700255 + 1000000000000000 * (531930837465298 + 1000000000000000 * (51575279529310 + 1000000000000000 * 478733)))))))))))),
  (33553439, (161967796337514 + 1000000000000000 * (985519224887327 + 1000000000000000 * (675350695132097 + 1000000000000000 * (593614731802111 + 1000000000000000 * (653837067823900 + 1000000000000000 * (135697530627549 + 1000000000000000 * (536588278465705 + 1000000000000000 * (366930220687450 + 1000000000000000 * (209573326646727 + 1000000000000000 * (232313842706072 + 1000000000000000 * (798704411893216 + 1000000000000000 * 8877925151791)))))))))))),
  (33522687, (441494946936010 + 1000000000000000 * (404012703221170 + 1000000000000000 * (29461149620134 + 1000000000000000 * (29874418704551 + 1000000000000000 * (389247285933913 + 1000000000000000 * (741737739556482 + 1000000000000000 * (752560571780762 + 1000000000000000 * (557914571036988 + 1000000000000000 * (203301267148862 + 1000000000000000 * (775418982269937 + 1000000000000000 * 38565886369506))))))))))),
  (32538623, (569744505569280 + 1000000000000000 * (481060002014804 + 1000000000000000 * (223848561093869 + 1000000000000000 * (279008411944083 + 1000000000000000 * (216531793735909 + 1000000000000000 * (663286100874457 + 1000000000000000 * (926166998414189 + 1000000000000000 * (966971601958519 + 1000000000000000 * (732748133491213 + 1000000000000000 * (49992215918908 + 1000000000000000 * (776175432902717 + 1000000000000000 * 14476496271335)))))))))))),
  (1048575, (389461499248640 + 1000000000000000 * (61298645616214 + 1000000000000000 * (503058442204957 + 1000000000000000 * (920824639270697 + 1000000000000000 * (728185407927968 + 1000000000000000 * (17068940186401 + 1000000000000000 * (3516126248629 + 1000000000000000 * (772089067341990 + 1000000000000000 * (18615538881684 + 1000000000000000 * 1599650))))))))))]
def total : Nat := (981734564170420 + 1000000000000000 * (712591328030929 + 1000000000000000 * (462208909994381 + 1000000000000000 * (619953008677061 + 1000000000000000 * (898584523238017 + 1000000000000000 * (762491676443214 + 1000000000000000 * (586011054301447 + 1000000000000000 * (516263052992695 + 1000000000000000 * (308355545348729 + 1000000000000000 * (384411058586057 + 1000000000000000 * (888988603144489 + 1000000000000000 * 114821659062037)))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : splitCheck 8 items 33554431 total = true := by
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals
    apply splitBase
    decide +kernel

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def pointOrder : List Point := List.ofFn id

def maskOf (points : List Point) (keep : Point → Bool) : Nat :=
  match points with
  | [] => 0
  | p :: rest => (if keep p then 1 else 0) + 2 * maskOf rest keep

theorem sumMask_zero (weight : Nat) : sumMask 0 weight = 0 := by
  rw [sumMask]
  rfl

theorem sumMask_step (rows w x : Nat) (b : Bool) (hx : x < weightRadix) :
    sumMask ((if b then 1 else 0) + 2 * rows) (x + weightRadix * w) =
      (if b then x else 0) + sumMask rows w := by
  rw [sumMask]
  by_cases h : (if b then 1 else 0) + 2 * rows = 0
  · have hr : rows = 0 := by omega
    have hb : b = false := by
      cases b <;> simp_all
    simp only [ite_true, hr, hb, Bool.false_eq_true, ite_false, sumMask_zero]
  · simp only [h, ite_false]
    have hy : (x + weightRadix * w) % 16777216 = x := by
      change (x + weightRadix * w) % weightRadix = x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hz : (x + weightRadix * w) / 16777216 = w := by
      change (x + weightRadix * w) / weightRadix = w
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < weightRadix),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    have rem : ((if b then 1 else 0) + 2 * rows) % 2 = (if b then 1 else 0) := by
      cases b <;> simp
    have div : ((if b then 1 else 0) + 2 * rows) / 2 = rows := by
      cases b <;> omega
    rw [rem, div, hy, hz]
    cases b <;> simp

theorem land_two_digits (x y a b : Nat) (hx : x < 2) (hy : y < 2) :
    (x + 2 * a) &&& (y + 2 * b) = (x &&& y) + 2 * (a &&& b) := by
  have hxy := Nat.lt_of_le_of_lt (Nat.and_le_left (n := x) (m := y)) hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y)]
  change (Nat.testBit (2 ^ 1 * a + x) i && Nat.testBit (2 ^ 1 * b + y) i) =
    Nat.testBit (2 ^ 1 * (a &&& b) + (x &&& y)) i
  have hx' : x < 2 ^ 1 := hx
  have hy' : y < 2 ^ 1 := hy
  have hxy' : x &&& y < 2 ^ 1 := hxy
  rw [Nat.testBit_two_pow_mul_add a hx', Nat.testBit_two_pow_mul_add b hy',
    Nat.testBit_two_pow_mul_add (a &&& b) hxy']
  split <;> simp_all [Nat.testBit_and]

theorem maskOf_and (points : List Point) (f g : Point → Bool) :
    maskOf points f &&& maskOf points g = maskOf points (fun p => f p && g p) := by
  induction points with
  | nil => simp [maskOf]
  | cons p rest ih =>
    simp only [maskOf]
    have hf : (if f p then 1 else 0) < 2 := by cases f p <;> decide
    have hg : (if g p then 1 else 0) < 2 := by cases g p <;> decide
    rw [land_two_digits _ _ _ _ hf hg, ih]
    have digit (x y : Bool) :
        ((if x then 1 else 0) &&& (if y then 1 else 0)) = (if x && y then 1 else 0) := by
      cases x <;> cases y <;> decide
    rw [digit]

theorem sumMask_pack (points : List Point) (f : Point → ℕ) (keep : Point → Bool)
    (small : ∀ p ∈ points, f p < weightRadix) :
    sumMask (maskOf points keep) (packPointWeights points f) =
      (points.map fun p => if keep p then f p else 0).sum := by
  induction points with
  | nil => simp [maskOf, sumMask_zero]
  | cons p rest ih =>
    simp only [maskOf, packPointWeights, List.map_cons, packValues, List.sum_cons] at ih ⊢
    rw [sumMask_step _ _ _ _ (small p List.mem_cons_self), ih]
    exact fun q h => small q (List.mem_cons_of_mem p h)

def rowMask (required : Finset Line) : Nat :=
  maskOf pointOrder (fun p => decide (p ∈ rowsAvoiding incidence required))

theorem rowMask_insert (line : Line) (required : Finset Line) :
    rowMask (insert line required) = rowMask required &&& rowMask {line} := by
  simp only [rowMask, maskOf_and]
  congr 1
  funext p
  have same : p ∈ rowsAvoiding incidence (insert line required) ↔
      p ∈ rowsAvoiding incidence required ∧ p ∈ rowsAvoiding incidence ({line} : Finset Line) := by
    simp only [mem_rowsAvoiding, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨fun l hl => h l (Or.inr hl), fun l hl => h l (Or.inl hl)⟩
    · rintro ⟨hR, hS⟩ l (hl | hl)
      · exact hS l hl
      · exact hR l hl
  simp [same]

def colWeight (entries : Array Nat) (l : Line) : Nat :=
  packPointWeights pointOrder (fun p => packingWeight entries (p, l))

def codeWeight (entries : Array Nat) (allowed : Finset Line) : Nat :=
  ∑ l ∈ allowed, colWeight entries l

theorem sumMask_eq_weight (entries : Array Nat) (required allowed : Finset Line)
    (small : ∀ p : Point, ∑ l : Line, packingWeight entries (p, l) < weightRadix) :
    sumMask (rowMask required) (codeWeight entries allowed) =
      ∑ x ∈ cells (rowsAvoiding incidence required, allowed), packingWeight entries x := by
  simp only [codeWeight, colWeight]
  rw [← packPointWeights_sum]
  rw [rowMask, sumMask_pack]
  · have unique : pointOrder.Nodup := by decide +kernel
    have exhaustive : pointOrder.toFinset = Finset.univ := by
      exact Finset.eq_univ_of_forall
        (fun p => List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨p, rfl⟩))
    rw [← List.sum_toFinset _ unique, exhaustive]
    simp only [decide_eq_true_eq]
    rw [cells, Finset.sum_product]
    change (∑ p : Point, if p ∈ rowsAvoiding incidence required then
      ∑ l ∈ allowed, packingWeight entries (p, l) else 0) =
      ∑ p ∈ rowsAvoiding incidence required, ∑ l ∈ allowed, packingWeight entries (p, l)
    rw [← Finset.sum_filter]
    simp
  · intro p _
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ allowed)).trans_lt (small p)

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

theorem splitSound (depth : Nat) (items : List (Nat × Nat)) (rows weight : Nat)
    (checked : splitCheck depth items rows weight = true) : fastCheck items rows weight = true := by
  induction depth generalizing items rows weight with
  | zero => exact checked
  | succ depth ih =>
    cases items with
    | nil => exact checked
    | cons first rest =>
      obtain ⟨avoid, w⟩ := first
      simp only [splitCheck, Bool.and_eq_true] at checked
      simp [fastCheck, ih _ _ _ checked.1, ih _ _ _ checked.2]

def dataFor (entries : Array Nat) (order : List Line) : List (Nat × Nat) :=
  order.map fun l => (rowMask {l}, colWeight entries l)

theorem fastCheck_sound (entries : Array Nat)
    (small : ∀ p : Point, ∑ l : Line, packingWeight entries (p, l) < weightRadix)
    (required : Finset Line) (todo : List Line) (unique : todo.Nodup)
    (separate : Disjoint required todo.toFinset)
    (checked : fastCheck (dataFor entries todo) (rowMask required)
      (codeWeight entries (required ∪ todo.toFinset)) = true)
    {C : Finset Line} (low : required ⊆ C) (high : C ⊆ required ∪ todo.toFinset) :
    ∑ x ∈ cells (rowsAvoiding incidence C, C), packingWeight entries x ≤ 1000000 := by
  induction todo generalizing required with
  | nil =>
    have h : sumMask (rowMask required) (codeWeight entries (required ∪ ([] : List Line).toFinset))
        ≤ 1000000 := by
      by_contra h
      simp only [dataFor, List.map_nil, fastCheck, h, ite_false, Bool.false_eq_true] at checked
    have up := partialRectangleWeight_le incidence Finset.univ (packingWeight entries) low high
    simp only [partialRectangleWeight, Finset.univ_inter] at up
    exact up.trans ((sumMask_eq_weight entries _ _ small) ▸ h)
  | cons l rest ih =>
    by_cases h : sumMask (rowMask required) (codeWeight entries (required ∪ (l :: rest).toFinset))
        ≤ 1000000
    · have up := partialRectangleWeight_le incidence Finset.univ (packingWeight entries) low high
      simp only [partialRectangleWeight, Finset.univ_inter] at up
      exact up.trans ((sumMask_eq_weight entries _ _ small) ▸ h)
    · have hl : l ∉ required := by
        intro mem
        exact Finset.disjoint_left.mp separate mem (by simp)
      have hr : l ∉ rest.toFinset := by
        simpa using (List.nodup_cons.mp unique).1
      have restUnique : rest.Nodup := (List.nodup_cons.mp unique).2
      have dis : Disjoint required rest.toFinset := by
        refine Finset.disjoint_left.mpr fun l' hReq hRest => ?_
        exact Finset.disjoint_left.mp separate hReq (by simpa using Or.inr hRest : l' ∈ (l :: rest).toFinset)
      have ins : required ∪ (l :: rest).toFinset = insert l (required ∪ rest.toFinset) := by
        simp [Finset.union_insert]
      have difference :
          codeWeight entries (required ∪ (l :: rest).toFinset) - colWeight entries l =
          codeWeight entries (required ∪ rest.toFinset) := by
        rw [ins, codeWeight, Finset.sum_insert (by simp [hl, hr])]
        simp [codeWeight]
      have dataCons : dataFor entries (l :: rest) = (rowMask {l}, colWeight entries l) :: dataFor entries rest := rfl
      rw [dataCons, fastCheck] at checked
      simp only [h, ite_false, Bool.and_eq_true] at checked
      rw [difference] at checked
      by_cases mem : l ∈ C
      · have hs : insert l required ∪ rest.toFinset = required ∪ (l :: rest).toFinset := by
          rw [ins, Finset.insert_union]
        have insDis : Disjoint (insert l required) rest.toFinset := by
          refine Finset.disjoint_left.mpr fun l' he hf => ?_
          rcases Finset.mem_insert.mp he with rfl | he
          · exact hr hf
          · exact Finset.disjoint_left.mp dis he hf
        apply ih (insert l required) restUnique insDis
        · rw [rowMask_insert, hs]
          exact checked.2
        · exact Finset.insert_subset_iff.mpr ⟨mem, low⟩
        · simpa only [hs] using high
      · apply ih required restUnique dis checked.1 low
        intro q hq
        rw [ins] at high
        rcases Finset.mem_insert.mp (high hq) with rfl | other
        · exact (mem hq).elim
        · exact other

theorem capFromFastCheck (anchor : Rect) (entries : Array Nat) (order : List Line)
    (small : ∀ p : Point, ∑ l : Line, packingWeight entries (p, l) < weightRadix)
    (unique : order.Nodup) (all : order.toFinset = Finset.univ)
    (checked : fastCheck (dataFor entries order) (rowMask ∅) (codeWeight entries Finset.univ) = true) :
    CapCertificate anchor entries := by
  intro C _ _ _
  refine (Finset.sum_le_sum_of_subset (Finset.inter_subset_right)).trans ?_
  apply fastCheck_sound entries small ∅ order unique (Finset.disjoint_empty_left _)
  · simpa [all] using checked
  · exact Finset.empty_subset _
  · simp [all]

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def order48 : List Line := List.ofFn id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem data48_at (l : Line) :
    items.getD l.val (0, 0) = (rowMask {l}, colWeight weights48 l) := by
  fin_cases l <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem data48_verified : items = dataFor weights48 order48 := by
  simp only [dataFor, order48, List.map_ofFn]
  refine List.ext_getElem (by decide) ?_
  intro n hItems hFn
  have hn : n < 20 := by simpa only [List.length_ofFn] using hFn
  have eq := data48_at (⟨n, hn⟩ : Line)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hItems] at eq
  rw [List.getElem_ofFn]
  exact eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem total48_verified : total = codeWeight weights48 Finset.univ := by
  have numeric : total = (items.map Prod.snd).sum := by decide +kernel
  have unique : order48.Nodup := by decide
  have all : order48.toFinset = Finset.univ := by decide
  rw [numeric, data48_verified, dataFor, List.map_map, codeWeight, ← all]
  exact (List.sum_toFinset _ unique).symm

theorem startMask_verified : rowMask ∅ = 33554431 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem small48_verified (p : Point) :
    ∑ l : Line, packingWeight weights48 (p, l) < weightRadix := by
  fin_cases p <;> decide +kernel

theorem certificate48 : CapCertificate anchor48 weights48 := by
  apply capFromFastCheck anchor48 weights48 order48 small48_verified
  · decide
  · decide
  · rw [← data48_verified, startMask_verified, ← total48_verified]
    exact splitSound 8 items 33554431 total checked

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

def items45 : List (Nat × Nat) := [
  (32358327, (995785577364456 + 1000000000000000 * (286821054334066 + 1000000000000000 * (133257670725521 + 1000000000000000 * (799703659154827 + 1000000000000000 * (298057157094280 + 1000000000000000 * (696465105184531 + 1000000000000000 * 786335258))))))),
  (16644861, (585133505754405 + 1000000000000000 * (762297450045617 + 1000000000000000 * (471159510039879 + 1000000000000000 * (874222983576512 + 1000000000000000 * (153128960967095 + 1000000000000000 * (481807414339002 + 1000000000000000 * (275041065195814 + 1000000000000000 * (747278194125701 + 1000000000000000 * (327991563490162 + 1000000000000000 * (610167996586848 + 1000000000000000 * (369114497359276 + 1000000000000000 * 616556)))))))))))),
  (32435951, (585230609846090 + 1000000000000000 * (777338686992035 + 1000000000000000 * (151464404993239 + 1000000000000000 * (15621001733065 + 1000000000000000 * (732452865580438 + 1000000000000000 * (238788674171661 + 1000000000000000 * (963868861499587 + 1000000000000000 * (256432449647939 + 1000000000000000 * (666661308702183 + 1000000000000000 * (160575324959163 + 1000000000000000 * (727911496447510 + 1000000000000000 * 10864977388346)))))))))))),
  (32241147, (762429605397638 + 1000000000000000 * (839968562339149 + 1000000000000000 * (107323579251987 + 1000000000000000 * (403463238878337 + 1000000000000000 * (866581815608584 + 1000000000000000 * (435829524578811 + 1000000000000000 * (219076113087792 + 1000000000000000 * (741040163301995 + 1000000000000000 * (598633746132440 + 1000000000000000 * (562741781675931 + 1000000000000000 * (63618659860035 + 1000000000000000 * 11422708069763)))))))))))),
  (31317502, (910296098930688 + 1000000000000000 * (102119063009492 + 1000000000000000 * (669435664009381 + 1000000000000000 * (393790852760009 + 1000000000000000 * (616700354066398 + 1000000000000000 * (734155199676860 + 1000000000000000 * (773710522954483 + 1000000000000000 * (645355208191132 + 1000000000000000 * (673140201607825 + 1000000000000000 * 163673279779820)))))))))),
  (25083774, (616816698490880 + 1000000000000000 * (919747751466675 + 1000000000000000 * (525288078831194 + 1000000000000000 * (76904295993803 + 1000000000000000 * (716052342105244 + 1000000000000000 * (208895278166375 + 1000000000000000 * (81693235079480 + 1000000000000000 * (187024806938454 + 1000000000000000 * (448025107457856 + 1000000000000000 * (928386949533258 + 1000000000000000 * (204834117860141 + 1000000000000000 * 4968620435193)))))))))))),
  (16742263, (55558280752105 + 1000000000000000 * (180776391234852 + 1000000000000000 * (160485139713843 + 1000000000000000 * (427244498035951 + 1000000000000000 * (552387983308843 + 1000000000000000 * (349048483182774 + 1000000000000000 * (772454451354138 + 1000000000000000 * (279497946099229 + 1000000000000000 * (544603174664434 + 1000000000000000 * (423471406765691 + 1000000000000000 * (790260327610574 + 1000000000000000 * 246265)))))))))))),
  (16703451, (580614800533493 + 1000000000000000 * (401030316783077 + 1000000000000000 * (909314541369175 + 1000000000000000 * (134806541719836 + 1000000000000000 * (16372450352362 + 1000000000000000 * (71209977510657 + 1000000000000000 * (176597156657218 + 1000000000000000 * (939162195678438 + 1000000000000000 * (143730498681299 + 1000000000000000 * (374514505837960 + 1000000000000000 * (480289822877742 + 1000000000000000 * 278801)))))))))))),
  (33554400, (657872511827968 + 1000000000000000 * (758742347334208 + 1000000000000000 * (655414773618946 + 1000000000000000 * (484762865201161 + 1000000000000000 * (822275161218684 + 1000000000000000 * (862861826961068 + 1000000000000000 * (304783778457036 + 1000000000000000 * (815040933022189 + 1000000000000000 * (644535682289558 + 1000000000000000 * (820893298093484 + 1000000000000000 * (588892706063319 + 1000000000000000 * 3161624705200)))))))))))),
  (33522687, (187901310368033 + 1000000000000000 * (215857380989426 + 1000000000000000 * (496608239521226 + 1000000000000000 * (452494733071519 + 1000000000000000 * (201089928321386 + 1000000000000000 * (248324855640211 + 1000000000000000 * (991356607801333 + 1000000000000000 * (269924177987632 + 1000000000000000 * (919854132087526 + 1000000000000000 * (523008577877746 + 1000000000000000 * (273815089352352 + 1000000000000000 * 9474733874773)))))))))))),
  (29319087, (980016427302912 + 1000000000000000 * (401710375641796 + 1000000000000000 * (532287247775344 + 1000000000000000 * (246758763176046 + 1000000000000000 * (42789254720456 + 1000000000000000 * (181844839952333 + 1000000000000000 * (312567920420222 + 1000000000000000 * (747885670488264 + 1000000000000000 * (710037012376528 + 1000000000000000 * (79660862529136 + 1000000000000000 * (876773858578375 + 1000000000000000 * 3632789218984)))))))))))),
  (24640443, (695819356281672 + 1000000000000000 * (974279861172970 + 1000000000000000 * (832426798034326 + 1000000000000000 * (235310254774845 + 1000000000000000 * (878466458728027 + 1000000000000000 * (61924739836242 + 1000000000000000 * (868204792924167 + 1000000000000000 * (33175625917814 + 1000000000000000 * (461973271248196 + 1000000000000000 * (21320501693384 + 1000000000000000 * 1645180))))))))))),
  (33553439, (276195049701376 + 1000000000000000 * (710496958294269 + 1000000000000000 * (398632298505076 + 1000000000000000 * (177675513922941 + 1000000000000000 * (488107977739377 + 1000000000000000 * (270327332726703 + 1000000000000000 * (217410901653705 + 1000000000000000 * (756529083001083 + 1000000000000000 * (526432273120632 + 1000000000000000 * (276930170545700 + 1000000000000000 * (802847372506729 + 1000000000000000 * 2259610934497)))))))))))),
  (25128445, (871447981621248 + 1000000000000000 * (700100797888487 + 1000000000000000 * (622592920129419 + 1000000000000000 * (61950370958167 + 1000000000000000 * (13753841865777 + 1000000000000000 * (12958019942588 + 1000000000000000 * (618493348378305 + 1000000000000000 * (709248723439319 + 1000000000000000 * (822701075077184 + 1000000000000000 * (498236523824462 + 1000000000000000 * (805772778728076 + 1000000000000000 * 9699061693767)))))))))))),
  (31193967, (82239407200570 + 1000000000000000 * (34510604419903 + 1000000000000000 * (579788989411804 + 1000000000000000 * (776830108638308 + 1000000000000000 * (787812305402297 + 1000000000000000 * (696836813279955 + 1000000000000000 * (36825092935610 + 1000000000000000 * (134281512692340 + 1000000000000000 * (702557534043493 + 1000000000000000 * (42322982513913 + 1000000000000000 * (919253958994984 + 1000000000000000 * 1320249832709)))))))))))),
  (30928855, (377675158683648 + 1000000000000000 * (416080345665539 + 1000000000000000 * (795661691762199 + 1000000000000000 * (595138157903123 + 1000000000000000 * (910268806712156 + 1000000000000000 * (710474230610922 + 1000000000000000 * (391547307536985 + 1000000000000000 * (504138278158675 + 1000000000000000 * (737973815931191 + 1000000000000000 * (388121864119385 + 1000000000000000 * (605493704061022 + 1000000000000000 * 6761024013838)))))))))))),
  (29081565, (718477105266688 + 1000000000000000 * (397045128505565 + 1000000000000000 * (337573021376365 + 1000000000000000 * (996153540180994 + 1000000000000000 * (633362372245616 + 1000000000000000 * (783196690416530 + 1000000000000000 * (188351689209842 + 1000000000000000 * (249641516535705 + 1000000000000000 * (946157862414675 + 1000000000000000 * (546932492220686 + 1000000000000000 * (512925834036811 + 1000000000000000 * 12414254855999)))))))))))),
  (32538623, (674699717574656 + 1000000000000000 * (4023253879946 + 1000000000000000 * (422502972727498 + 1000000000000000 * (345217418787796 + 1000000000000000 * (40372289930907 + 1000000000000000 * (628429925670186 + 1000000000000000 * (300013546120677 + 1000000000000000 * (522837614336485 + 1000000000000000 * (764255177217770 + 1000000000000000 * (353227520042358 + 1000000000000000 * (503992837078940 + 1000000000000000 * 9722063486043)))))))))))),
  (1048575, (560228943364096 + 1000000000000000 * (830575684161697 + 1000000000000000 * (414098271836492 + 1000000000000000 * (185358712832734 + 1000000000000000 * (345709933409367 + 1000000000000000 * (610853789201129 + 1000000000000000 * (930321609636420 + 1000000000000000 * (194102658606417 + 1000000000000000 * (318448362196894 + 1000000000000000 * 4571385)))))))))),
  (28833534, (670179319840768 + 1000000000000000 * (994771036785229 + 1000000000000000 * (97613492950949 + 1000000000000000 * (742669773076314 + 1000000000000000 * (339979564171551 + 1000000000000000 * (659355468446522 + 1000000000000000 * (445359441915761 + 1000000000000000 * (11456943288069 + 1000000000000000 * (437576497418328 + 1000000000000000 * (85467947126770 + 1000000000000000 * (59954536737943 + 1000000000000000 * 3656780299800))))))))))))]
def total45 : Nat := (844617466103390 + 1000000000000000 * (708293050944009 + 1000000000000000 * (312929306583873 + 1000000000000000 * (426077284376297 + 1000000000000000 * (455721823548853 + 1000000000000000 * (943588189495069 + 1000000000000000 * (867678229153841 + 1000000000000000 * (744053701456888 + 1000000000000000 * (395288296158182 + 1000000000000000 * (859653990297091 + 1000000000000000 * (585751599799015 + 1000000000000000 * 89358499950542)))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked45 : splitCheck 8 items45 33554431 total45 = true := by
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals apply splitStep
  all_goals
    apply splitBase
    decide +kernel

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def order45 : List Line := [8, 1, 14, 2, 10, 0, 13, 7, 15, 17, 4, 12, 16, 6, 9, 3, 11, 18, 19, 5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem data45_at (l : Line) :
    items45.getD l.val (0, 0) =
      (rowMask {order45.getD l.val 0}, colWeight weights45 (order45.getD l.val 0)) := by
  fin_cases l <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem data45_verified : items45 = dataFor weights45 order45 := by
  unfold dataFor
  refine List.ext_getElem (by decide) ?_
  intro n hItems hFn
  rw [List.getElem_map]
  have hn : n < 20 := by
    have h : items45.length = 20 := by decide
    omega
  have hn' : n < order45.length := by simpa only [List.length_map] using hFn
  have eq := data45_at (⟨n, hn⟩ : Line)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hItems] at eq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn', Option.getD_some] at eq
  exact eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem total45_verified : total45 = codeWeight weights45 Finset.univ := by
  have numeric : total45 = (items45.map Prod.snd).sum := by decide +kernel
  have unique : order45.Nodup := by decide
  have all : order45.toFinset = Finset.univ := by decide
  rw [numeric, data45_verified, dataFor, List.map_map, codeWeight, ← all]
  exact (List.sum_toFinset _ unique).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem small45_verified (p : Point) :
    ∑ l : Line, packingWeight weights45 (p, l) < weightRadix := by
  fin_cases p <;> decide +kernel

theorem certificate45 : CapCertificate anchor45 weights45 := by
  apply capFromFastCheck anchor45 weights45 order45 small45_verified
  · decide
  · decide
  · rw [← data45_verified, startMask_verified, ← total45_verified]
    exact splitSound 8 items45 33554431 total45 checked45

end PEqualNP.Outside.L_meta_134757_aux

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_134757_aux

def incidentPoints (l : Line) : Finset Point :=
  Finset.univ.filter fun p => incidence p l = true

def hits (C : Finset Line) : Finset Point := C.biUnion incidentPoints

theorem complement_hits (C : Finset Line) :
    rowsAvoiding incidence C = Finset.univ \ hits C := by
  ext p
  simp only [mem_rowsAvoiding, Finset.mem_sdiff, Finset.mem_univ, true_and,
    hits, Finset.mem_biUnion, incidentPoints, Finset.mem_filter, not_exists, not_and]
  simp

set_option maxRecDepth 8192 in
theorem incidentPoints_card (l : Line) : (incidentPoints l).card = 5 := by
  fin_cases l <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem incidentPoints_inter_card (l : Line) :
    ∀ m : Line, l ≠ m → (incidentPoints l ∩ incidentPoints m).card ≤ 1 := by
  fin_cases l <;> decide +kernel

theorem incidentPoints_inter_hits (C : Finset Line) {l : Line} (fresh : l ∉ C) :
    ((incidentPoints l) ∩ hits C).card ≤ C.card := by
  calc
    _ ≤ (C.biUnion (fun m => incidentPoints l ∩ incidentPoints m)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hp
      obtain ⟨m, hm, hp⟩ := Finset.mem_biUnion.mp hright
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_inter.mpr ⟨hleft, hp⟩⟩
    _ ≤ ∑ m ∈ C, (incidentPoints l ∩ incidentPoints m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ C, 1 := by
      apply Finset.sum_le_sum
      intro m hm
      exact incidentPoints_inter_card l m (fun eq => fresh (eq ▸ hm))
    _ = _ := by simp

def unionBoundSmall (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 5 else if k = 2 then 9 else if k = 3 then 12 else 14

theorem hits_card_small (C : Finset Line) (small : C.card ≤ 4) :
    unionBoundSmall C.card ≤ (hits C).card := by
  induction C using Finset.induction_on with
  | empty => decide
  | @insert l C fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at small ⊢
    have cardBound : C.card ≤ 3 := by omega
    have lower := ih (by omega)
    have interBound := incidentPoints_inter_hits C fresh
    have add : (hits (insert l C)).card + (incidentPoints l ∩ hits C).card =
        (incidentPoints l).card + (hits C).card := by
      simpa [hits, Finset.biUnion_insert] using Finset.card_union_add_card_inter (incidentPoints l) (hits C)
    rw [incidentPoints_card] at add
    interval_cases size : C.card <;> simp [unionBoundSmall] at lower ⊢ <;> omega

theorem small_column_area (R : Rect) (big : (cells R).card ≥ 45)
    (rowsClosed : rowsAvoiding incidence R.2 = R.1) : 5 ≤ R.2.card := by
  by_contra! h
  have lower := hits_card_small R.2 (by omega)
  have comp := complement_hits R.2
  rw [rowsClosed] at comp
  have size : R.1.card = 25 - (hits R.2).card := by
    rw [comp, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rfl
  rw [cells, Finset.card_product, size] at big
  interval_cases c : R.2.card <;> simp [unionBoundSmall] at lower <;> omega

def direction (l : Line) : Fin 4 := ⟨l.val / 5, by have h := l.isLt; omega⟩

theorem parallel_pair_of_large (C : Finset Line) (big : 5 ≤ C.card) :
    ∃ l ∈ C, ∃ m ∈ C, l ≠ m ∧ direction l = direction m := by
  by_contra! h
  have inj : Set.InjOn direction (↑C : Set Line) := fun l hl m hm eq => by
    by_contra ne
    exact h l hl m hm ne eq
  have size := Finset.card_image_of_injOn inj
  have bound : (C.image direction).card ≤ 4 := Finset.card_le_univ (C.image direction)
  omega

def firstDirection : Finset Line := {0, 1, 2, 3, 4}

theorem some_other_direction (R : Rect) (big : (cells R).card ≥ 45)
    (rowsClosed : rowsAvoiding incidence R.2 = R.1) : ∃ l ∈ R.2, 5 ≤ l.val := by
  have few := small_column_area R big rowsClosed
  by_contra! h
  have sub : R.2 ⊆ firstDirection := by
    intro l hl
    have : l.val < 5 := h l hl
    fin_cases l <;> first | decide | contradiction
  have size : firstDirection.card = 5 := by decide
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have empty : rowsAvoiding incidence firstDirection = ∅ := by decide +kernel
  have emptyRows : R.1 = ∅ := by simpa only [← eq, rowsClosed] using empty
  simp [cells, emptyRows] at big

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

abbrev BasicMotion := Fin 5

def motionRows : Array (Array Point) := #[
  #[6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 1, 2, 3, 4, 0],
  #[20, 21, 22, 23, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
  #[0, 7, 14, 16, 23, 5, 12, 19, 21, 3, 10, 17, 24, 1, 8, 15, 22, 4, 6, 13, 20, 2, 9, 11, 18],
  #[0, 21, 17, 13, 9, 10, 6, 2, 23, 19, 20, 16, 12, 8, 4, 5, 1, 22, 18, 14, 15, 11, 7, 3, 24],
  #[0, 1, 2, 3, 4, 24, 20, 21, 22, 23, 18, 19, 15, 16, 17, 12, 13, 14, 10, 11, 6, 7, 8, 9, 5]]

def motionRowsInv : Array (Array Point) := #[
  #[24, 20, 21, 22, 23, 4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18],
  #[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0, 1, 2, 3, 4],
  #[0, 13, 21, 9, 17, 5, 18, 1, 14, 22, 10, 23, 6, 19, 2, 15, 3, 11, 24, 7, 20, 8, 16, 4, 12],
  #[0, 16, 7, 23, 14, 15, 6, 22, 13, 4, 5, 21, 12, 3, 19, 20, 11, 2, 18, 9, 10, 1, 17, 8, 24],
  #[0, 1, 2, 3, 4, 24, 20, 21, 22, 23, 18, 19, 15, 16, 17, 12, 13, 14, 10, 11, 6, 7, 8, 9, 5]]

def motionCols : Array (Array Line) := #[
  #[4, 0, 1, 2, 3, 8, 9, 5, 6, 7, 12, 13, 14, 10, 11, 16, 17, 18, 19, 15],
  #[2, 3, 4, 0, 1, 8, 9, 5, 6, 7, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18],
  #[5, 9, 8, 7, 6, 10, 13, 11, 14, 12, 15, 16, 17, 18, 19, 0, 3, 1, 4, 2],
  #[15, 19, 18, 17, 16, 0, 3, 1, 4, 2, 5, 9, 8, 7, 6, 10, 12, 14, 11, 13],
  #[10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 15, 19, 18, 17, 16]]

def motionColsInv : Array (Array Line) := #[
  #[1, 2, 3, 4, 0, 7, 8, 9, 5, 6, 13, 14, 10, 11, 12, 19, 15, 16, 17, 18],
  #[3, 4, 0, 1, 2, 7, 8, 9, 5, 6, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15],
  #[15, 17, 19, 16, 18, 0, 4, 3, 2, 1, 5, 7, 9, 6, 8, 10, 11, 12, 13, 14],
  #[5, 7, 9, 6, 8, 10, 14, 13, 12, 11, 15, 18, 16, 19, 17, 0, 4, 3, 2, 1],
  #[10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 15, 19, 18, 17, 16]]

def applyMotionTable {X : Type} [Inhabited X] (data : Array (Array X))
    (motion : BasicMotion) (i : Nat) : X :=
  (data.getD motion.val #[]).getD i default

set_option maxRecDepth 8192 in
theorem motionRows_inverses :
    (∀ (g : BasicMotion) (p : Point), applyMotionTable motionRowsInv g (applyMotionTable motionRows g p.val).val = p) ∧
    (∀ (g : BasicMotion) (p : Point), applyMotionTable motionRows g (applyMotionTable motionRowsInv g p.val).val = p) := by
  constructor <;> intro g <;> fin_cases g <;> decide +kernel

set_option maxRecDepth 8192 in
theorem motionCols_inverses :
    (∀ (g : BasicMotion) (l : Line), applyMotionTable motionColsInv g (applyMotionTable motionCols g l.val).val = l) ∧
    (∀ (g : BasicMotion) (l : Line), applyMotionTable motionCols g (applyMotionTable motionColsInv g l.val).val = l) := by
  constructor <;> intro g <;> fin_cases g <;> decide +kernel

def rowMotion (g : BasicMotion) : Point ≃ Point where
  toFun p := applyMotionTable motionRows g p.val
  invFun p := applyMotionTable motionRowsInv g p.val
  left_inv p := motionRows_inverses.1 g p
  right_inv p := motionRows_inverses.2 g p

def colMotion (g : BasicMotion) : Line ≃ Line where
  toFun l := applyMotionTable motionCols g l.val
  invFun l := applyMotionTable motionColsInv g l.val
  left_inv l := motionCols_inverses.1 g l
  right_inv l := motionCols_inverses.2 g l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem motionPreserves_raw (g : BasicMotion) (p : Point) :
    ∀ l : Line, incidence (rowMotion g p) (colMotion g l) = incidence p l := by
  fin_cases g <;> fin_cases p <;> decide +kernel

theorem motionPreserves (g : BasicMotion) :
    PreservesIncidence (rowMotion g) (colMotion g) := motionPreserves_raw g

def rowWord : List BasicMotion → Point ≃ Point
  | [] => Equiv.refl _
  | g :: rest => (rowMotion g).trans (rowWord rest)

def colWord : List BasicMotion → Line ≃ Line
  | [] => Equiv.refl _
  | g :: rest => (colMotion g).trans (colWord rest)

theorem wordPreserves (word : List BasicMotion) :
    PreservesIncidence (rowWord word) (colWord word) := by
  induction word with
  | nil => intro p l; rfl
  | cons g rest ih =>
    intro p l
    exact (ih (rowMotion g p) (colMotion g l)).trans (motionPreserves g p l)

theorem inversePreserves {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (h : PreservesIncidence pMap lMap) : PreservesIncidence pMap.symm lMap.symm := by
  intro p l
  simpa using (h (pMap.symm p) (lMap.symm l)).symm

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

def seedPair : Finset Line := {0, 1}

def pairTable : List (Finset Line × List BasicMotion) := [
  ({0, 1}, []),
  ({0, 2}, [2, 3]),
  ({0, 3}, [0, 2, 3]),
  ({0, 4}, [0]),
  ({1, 2}, [0, 1]),
  ({1, 3}, [0, 0, 2, 3]),
  ({1, 4}, [1, 2, 3]),
  ({2, 3}, [1]),
  ({2, 4}, [2, 3, 1]),
  ({3, 4}, [0, 0]),
  ({5, 6}, [0, 2]),
  ({5, 7}, [3, 3, 3]),
  ({5, 8}, [2, 2, 3]),
  ({5, 9}, [2]),
  ({6, 7}, [0, 0, 2]),
  ({6, 8}, [2, 2, 0, 3]),
  ({6, 9}, [1, 2, 2, 3]),
  ({7, 8}, [1, 2]),
  ({7, 9}, [3, 1, 3, 3]),
  ({8, 9}, [0, 1, 2]),
  ({10, 11}, [4]),
  ({10, 12}, [2, 2]),
  ({10, 13}, [3, 3]),
  ({10, 14}, [0, 4]),
  ({11, 12}, [0, 1, 4]),
  ({11, 13}, [3, 1, 3]),
  ({11, 14}, [1, 2, 2]),
  ({12, 13}, [1, 4]),
  ({12, 14}, [2, 2, 0]),
  ({13, 14}, [0, 0, 4]),
  ({15, 16}, [0, 3]),
  ({15, 17}, [2, 2, 2]),
  ({15, 18}, [2, 3, 3]),
  ({15, 19}, [3]),
  ({16, 17}, [0, 0, 3]),
  ({16, 18}, [2, 2, 2, 0]),
  ({16, 19}, [1, 2, 2, 2]),
  ({17, 18}, [1, 3]),
  ({17, 19}, [2, 2, 0, 2]),
  ({18, 19}, [3, 1])]

def pairWord (a b : Line) : List BasicMotion := (pairTable.lookup {a, b}).getD []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pairWord_verified (a : Line) :
    ∀ b : Line, a ≠ b → a.val / 5 = b.val / 5 →
      seedPair.map (colWord (pairWord a b)).toEmbedding = {a, b} := by
  fin_cases a <;> decide +kernel

def seedTable : List (Line × (Line × List BasicMotion)) := [
  (5, (5, [])),
  (6, (5, [2, 2, 0, 3, 3, 1])),
  (7, (5, [0, 1, 1, 1])),
  (8, (5, [0, 0, 0, 0, 1, 1])),
  (9, (5, [0, 0, 1])),
  (15, (5, [2, 3, 3, 3, 4])),
  (16, (5, [2, 0, 3, 3, 1, 3, 4])),
  (17, (5, [0, 2, 2, 2, 3, 4])),
  (18, (5, [1, 2, 0, 2, 2, 3, 4])),
  (19, (5, [1, 1, 2, 2, 2, 3, 4])),
  (10, (10, [])),
  (11, (10, [0, 0, 0, 0, 1, 1])),
  (12, (10, [0, 2, 2, 2, 3, 4])),
  (13, (10, [0, 0, 1])),
  (14, (10, [0, 1, 1, 1]))]

def seedWord (l : Line) : Line × List BasicMotion := (seedTable.lookup l).getD (5, [])

def seedTriple (l : Line) : Finset Line := insert l seedPair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem seedWord_verified (l : Line) :
    5 ≤ l.val →
      ((seedWord l).1 = 5 ∨ (seedWord l).1 = 10) ∧
      (seedTriple (seedWord l).1).map (colWord (seedWord l).2).toEmbedding = seedTriple l := by
  fin_cases l <;> decide +kernel

def largeColsTable : List (Finset Line × (Bool × List BasicMotion)) := [
  ({0, 1, 5, 13, 18}, (false, [2, 2, 2, 0, 4])),
  ({0, 1, 5, 11, 18}, (false, [0, 1, 2, 2, 3, 1])),
  ({0, 1, 5, 11, 13, 18}, (true, [2, 0, 4])),
  ({0, 1, 7, 10, 16}, (false, [2, 2, 3, 1])),
  ({0, 1, 7, 10, 12, 16}, (true, [3, 1])),
  ({0, 1, 6, 10, 17}, (false, [0, 0, 1, 3, 3, 3])),
  ({0, 1, 6, 10, 13, 17}, (true, [0, 0, 1, 3]))]

def anchorOf (shape48 : Bool) : Rect := if shape48 then anchor48 else anchor45

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem largeColsTable_verified :
    ∀ entry ∈ largeColsTable,
      ((anchorOf entry.2.1).2.map (colWord entry.2.2).toEmbedding) = entry.1 := by decide +kernel

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

theorem rowsAvoiding_relabel {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) (C : Finset Line) :
    rowsAvoiding incidence (C.map lMap.toEmbedding) =
      (rowsAvoiding incidence C).map pMap.toEmbedding := by
  ext p
  obtain ⟨q, rfl⟩ := pMap.surjective p
  constructor
  · intro h
    refine Finset.mem_map.mpr ⟨q, mem_rowsAvoiding.mpr ?_, rfl⟩
    intro l hl
    exact (preserves q l).symm.trans (mem_rowsAvoiding.mp h _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩))
  · intro h
    obtain ⟨r, hr, eq⟩ := Finset.mem_map.mp h
    have : r = q := pMap.injective eq
    subst r
    apply mem_rowsAvoiding.mpr
    intro m hm
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hm
    exact (preserves q l).trans (mem_rowsAvoiding.mp hr l hl)

theorem colsAvoiding_relabel {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) (A : Finset Point) :
    colsAvoiding incidence (A.map pMap.toEmbedding) =
      (colsAvoiding incidence A).map lMap.toEmbedding := by
  ext l
  obtain ⟨m, rfl⟩ := lMap.surjective l
  constructor
  · intro h
    refine Finset.mem_map.mpr ⟨m, mem_colsAvoiding.mpr ?_, rfl⟩
    intro p hp
    exact (preserves p m).symm.trans (mem_colsAvoiding.mp h _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro h
    obtain ⟨n, hn, eq⟩ := Finset.mem_map.mp h
    have : n = m := lMap.injective eq
    subst n
    apply mem_colsAvoiding.mpr
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact (preserves p m).trans (mem_colsAvoiding.mp hn p hp)

theorem relabel_colsClosed {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) {R : Rect}
    (closed : colsAvoiding incidence R.1 = R.2) :
    colsAvoiding incidence (relabel pMap lMap R).1 = (relabel pMap lMap R).2 := by
  change colsAvoiding incidence (R.1.map pMap.toEmbedding) = R.2.map lMap.toEmbedding
  rw [colsAvoiding_relabel preserves, closed]

theorem relabel_rowsClosed {pMap : Point ≃ Point} {lMap : Line ≃ Line}
    (preserves : PreservesIncidence pMap lMap) {R : Rect}
    (closed : rowsAvoiding incidence R.2 = R.1) :
    rowsAvoiding incidence (relabel pMap lMap R).2 = (relabel pMap lMap R).1 := by
  change rowsAvoiding incidence (R.2.map lMap.toEmbedding) = R.1.map pMap.toEmbedding
  rw [rowsAvoiding_relabel preserves, closed]

theorem relabel_area (pMap : Point ≃ Point) (lMap : Line ≃ Line) (R : Rect) :
    (cells (relabel pMap lMap R)).card = (cells R).card := by
  simp [cells, relabel, Finset.card_product]

theorem relabel_trans (p₁ p₂ : Point ≃ Point) (l₁ l₂ : Line ≃ Line) (R : Rect) :
    relabel p₂ l₂ (relabel p₁ l₁ R) = relabel (p₁.trans p₂) (l₁.trans l₂) R := by
  apply Prod.ext <;> simp [relabel, Finset.map_map]

theorem relabel_inverse (p : Point ≃ Point) (l : Line ≃ Line) (R : Rect) :
    relabel p.symm l.symm (relabel p l R) = R := by
  rw [relabel_trans]
  simp [relabel]

theorem transPreserves {p₁ p₂ : Point ≃ Point} {l₁ l₂ : Line ≃ Line}
    (a : PreservesIncidence p₁ l₁) (b : PreservesIncidence p₂ l₂) :
    PreservesIncidence (p₁.trans p₂) (l₁.trans l₂) := by
  intro p l
  exact (b (p₁ p) (l₁ l)).trans (a p l)

theorem mapped_subset_inverse (p : Line ≃ Line) {C D : Finset Line} (h : C.map p.toEmbedding ⊆ D) :
    C ⊆ D.map p.symm.toEmbedding := by
  intro l hl
  refine Finset.mem_map.mpr ⟨p l, h (Finset.mem_map.mpr ⟨l, hl, rfl⟩), ?_⟩
  exact p.symm_apply_apply l

set_option maxRecDepth 8192 in
theorem anchor_rowsClosed (flag : Bool) :
    rowsAvoiding incidence (anchorOf flag).2 = (anchorOf flag).1 := by
  cases flag <;> decide +kernel

def SevenCasesExhaustive : Prop :=
  ∀ R : Rect, (cells R).card ≥ 45 →
    rowsAvoiding incidence R.2 = R.1 → colsAvoiding incidence R.1 = R.2 →
    (seedTriple 5 ⊆ R.2 ∨ seedTriple 10 ⊆ R.2) →
    ∃ entry ∈ largeColsTable, entry.1 = R.2

theorem restricted_cases_classify (seven : SevenCasesExhaustive) : LargeClassification := by
  intro R big hR hC
  obtain ⟨l, hl, m, hm, ne, parallel⟩ := parallel_pair_of_large R.2 (small_column_area R big hR)
  have parallel' : l.val / 5 = m.val / 5 := congrArg Fin.val parallel
  let w₁ := pairWord l m
  let P₁ := (rowWord w₁).symm
  let L₁ := (colWord w₁).symm
  let R₁ := relabel P₁ L₁ R
  have pres₁ : PreservesIncidence P₁ L₁ := inversePreserves (wordPreserves w₁)
  have seed₁ : seedPair ⊆ R₁.2 := by
    apply mapped_subset_inverse (colWord w₁)
    rw [pairWord_verified l m ne parallel']
    exact Finset.insert_subset_iff.mpr ⟨hl, Finset.singleton_subset_iff.mpr hm⟩
  have big₁ : (cells R₁).card ≥ 45 := by rwa [relabel_area]
  have rows₁ := relabel_rowsClosed pres₁ hR
  obtain ⟨n, hn, other⟩ := some_other_direction R₁ big₁ rows₁
  let w₂ := (seedWord n).2
  let P₂ := (rowWord w₂).symm
  let L₂ := (colWord w₂).symm
  let R₂ := relabel P₂ L₂ R₁
  have pres₂ : PreservesIncidence P₂ L₂ := inversePreserves (wordPreserves w₂)
  have seed₂ : seedTriple (seedWord n).1 ⊆ R₂.2 := by
    apply mapped_subset_inverse (colWord w₂)
    rw [(seedWord_verified n other).2]
    exact Finset.insert_subset_iff.mpr ⟨hn, seed₁⟩
  have big₂ : (cells R₂).card ≥ 45 := by rwa [relabel_area]
  have rows₂ := relabel_rowsClosed pres₂ rows₁
  have cols₁ := relabel_colsClosed pres₁ hC
  have cols₂ := relabel_colsClosed pres₂ cols₁
  have seed : seedTriple 5 ⊆ R₂.2 ∨ seedTriple 10 ⊆ R₂.2 := by
    rcases (seedWord_verified n other).1 with h | h
    · exact Or.inl (h ▸ seed₂)
    · exact Or.inr (h ▸ seed₂)
  obtain ⟨entry, he, same⟩ := seven R₂ big₂ rows₂ cols₂ seed
  let anchor := anchorOf entry.2.1
  let w₃ := entry.2.2
  have displayed : relabel (rowWord w₃) (colWord w₃) anchor = R₂ := by
    have eq : (relabel (rowWord w₃) (colWord w₃) anchor).2 = R₂.2 :=
      (largeColsTable_verified entry he).trans same
    exact Prod.ext
      ((relabel_rowsClosed (wordPreserves w₃) (anchor_rowsClosed entry.2.1)).symm.trans
        ((congrArg (rowsAvoiding incidence) eq).trans rows₂)) eq
  let P₃ := (rowWord w₃).symm
  let L₃ := (colWord w₃).symm
  have final : relabel P₃ L₃ R₂ = anchor :=
    (congrArg (relabel P₃ L₃) displayed.symm).trans (relabel_inverse _ _ _)
  have composed : relabel ((P₁.trans P₂).trans P₃) ((L₁.trans L₂).trans L₃) R = anchor := by
    calc
      _ = relabel P₃ L₃ (relabel (P₁.trans P₂) (L₁.trans L₂) R) := (relabel_trans _ _ _ _ _).symm
      _ = relabel P₃ L₃ R₂ :=
        congrArg (relabel P₃ L₃) (relabel_trans P₁ P₂ L₁ L₂ R).symm
      _ = anchor := final
  refine ⟨(P₁.trans P₂).trans P₃, (L₁.trans L₂).trans L₃,
    transPreserves (transPreserves pres₁ pres₂) (inversePreserves (wordPreserves w₃)), ?_⟩
  cases flag : entry.2.1
  · exact Or.inr (composed.trans (by simp only [anchor, anchorOf, flag, Bool.false_eq_true, ite_false]))
  · exact Or.inl (composed.trans (by simp only [anchor, anchorOf, flag, ite_true]))

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

def maskCount : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, mask => mask % 2 + maskCount width (mask / 2)

def areaCheck (known : List Nat) (rowCodes : List Nat) (colCode chosen : Nat) : Bool :=
  if (chosen + rowCodes.length) * maskCount 20 colCode < 45 then true
  else match rowCodes with
    | [] => known.contains colCode
    | row :: rest => areaCheck known rest colCode chosen &&
        areaCheck known rest (colCode &&& row) (chosen + 1)

def largeColumnCodes : List Nat := [270371, 264227, 272419, 66691, 70787, 132163, 140355]
def positions5 : List (Fin 25) := [21, 20, 18, 15, 13, 12, 9, 6, 5, 4, 3, 2]
def rowCodes5 : List Nat := [522743, 507643, 783867, 778159, 916335, 901047, 981947, 978671, 980855, 998895, 1007351, 1011579]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem areaCheck5 :
    areaCheck largeColumnCodes rowCodes5 1048575 0 = true := by decide +kernel

def positions10 : List (Fin 25) := [22, 20, 19, 18, 15, 12, 11, 6, 5, 4, 3, 2]
def rowCodes10 : List Nat := [522191, 507643, 782295, 783867, 778159, 901047, 909275, 978671, 980855, 998895, 1007351, 1011579]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem areaCheck10 :
    areaCheck largeColumnCodes rowCodes10 1048575 0 = true := by decide +kernel

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

def bitCode {X : Type} (order : List X) (present : X → Bool) : Nat :=
  match order with
  | [] => 0
  | x :: rest => (if present x then 1 else 0) + 2 * bitCode rest present

theorem digitDiv (b : Bool) (n : Nat) : ((if b then 1 else 0) + 2 * n) / 2 = n := by
  cases b <;> simp <;> omega

theorem digitMod (b : Bool) (n : Nat) : ((if b then 1 else 0) + 2 * n) % 2 =
    (if b then 1 else 0) := by
  cases b <;> simp

theorem bitCode_eq_on {X : Type} (order : List X) (a b : X → Bool)
    (eq : bitCode order a = bitCode order b) : ∀ x ∈ order, a x = b x := by
  induction order with
  | nil => simp
  | cons x rest ih =>
    have low := congrArg (fun n : Nat => n % 2) eq
    have high := congrArg (fun n : Nat => n / 2) eq
    simp only [bitCode, digitMod] at low
    simp only [bitCode, digitDiv] at high
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · cases ha : a y <;> cases hb : b y <;> simp_all
    · exact ih high y hy

theorem bitCode_and {X : Type} (order : List X) (f g : X → Bool) :
    bitCode order f &&& bitCode order g = bitCode order (fun p => f p && g p) := by
  induction order with
  | nil => simp [bitCode]
  | cons p rest ih =>
    simp only [bitCode]
    have hf : (if f p then 1 else 0) < 2 := by cases f p <;> decide
    have hg : (if g p then 1 else 0) < 2 := by cases g p <;> decide
    rw [land_two_digits _ _ _ _ hf hg, ih]
    have digit (x y : Bool) :
        ((if x then 1 else 0) &&& (if y then 1 else 0)) = (if x && y then 1 else 0) := by
      cases x <;> cases y <;> decide
    rw [digit]

theorem maskCount_bitCode {X : Type} (order : List X) (present : X → Bool) :
    maskCount order.length (bitCode order present) = (order.filter present).length := by
  induction order with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, bitCode, maskCount, digitMod, digitDiv, ih]
    cases h : present x <;> simp [h, Nat.add_comm]

def columnOrder : List Line := List.ofFn id

def columnCode (B : Finset Line) : Nat := bitCode columnOrder (fun l => decide (l ∈ B))

theorem columnCode_inj : Function.Injective columnCode := by
  intro A B eq
  ext l
  have mem : l ∈ columnOrder := List.mem_ofFn.mpr ⟨l, rfl⟩
  have same := bitCode_eq_on columnOrder _ _ eq l mem
  simpa only [decide_eq_true_eq] using (congrArg (· = true) same).to_iff

theorem columnCode_card (B : Finset Line) : maskCount 20 (columnCode B) = B.card := by
  have len : columnOrder.length = 20 := by decide
  rw [← len, columnCode, maskCount_bitCode]
  have nodup : columnOrder.Nodup := by decide
  have eq : (columnOrder.filter fun l => decide (l ∈ B)).toFinset = B := by
    ext l
    have mem : l ∈ columnOrder := List.mem_ofFn.mpr ⟨l, rfl⟩
    simp [mem]
  calc
    _ = (columnOrder.filter fun l => decide (l ∈ B)).toFinset.card :=
      (List.toFinset_card_of_nodup (nodup.filter _)).symm
    _ = B.card := congrArg Finset.card eq

def columnsFor (A : Finset Point) : Nat := columnCode (colsAvoiding incidence A)

theorem columnsFor_insert (p : Point) (A : Finset Point) :
    columnsFor (insert p A) = columnsFor A &&& columnsFor {p} := by
  simp only [columnsFor, columnCode, bitCode_and]
  congr 1
  funext l
  have same : l ∈ colsAvoiding incidence (insert p A) ↔
      l ∈ colsAvoiding incidence A ∧ l ∈ colsAvoiding incidence ({p} : Finset Point) := by
    simp only [mem_colsAvoiding, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨fun q hq => h q (Or.inr hq), fun q hq => h q (Or.inl hq)⟩
    · rintro ⟨ha, hp⟩ q (hq | hq)
      · exact hp q hq
      · exact ha q hq
  simp [same]

def rowData (todo : List Point) : List Nat := todo.map fun p => columnsFor {p}

theorem areaCheck_noPrune (todo : List Point) (chosen : Finset Point)
    (unique : todo.Nodup) {R : Rect} (low : chosen ⊆ R.1) (high : R.1 ⊆ chosen ∪ todo.toFinset)
    (closed : colsAvoiding incidence R.1 = R.2) (large : (cells R).card ≥ 45) :
    ¬ (chosen.card + todo.length) * maskCount 20 (columnsFor chosen) < 45 := by
  apply Nat.not_lt_of_ge
  rw [columnsFor, columnCode_card]
  have cb : R.2 ⊆ colsAvoiding incidence chosen := by
    rw [← closed]
    intro l hl
    exact mem_colsAvoiding.mpr (fun p hp => mem_colsAvoiding.mp hl p (low hp))
  have rb : R.1.card ≤ chosen.card + todo.length :=
    (Finset.card_le_card high).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (by simp [List.toFinset_card_of_nodup unique]) _))
  rw [cells, Finset.card_product] at large
  exact large.trans (Nat.mul_le_mul rb (Finset.card_le_card cb))
theorem areaCheck_sound (known : List Nat) (todo : List Point) (chosen : Finset Point)
    (unique : todo.Nodup) (separate : Disjoint chosen todo.toFinset)
    (checked : areaCheck known (rowData todo) (columnsFor chosen) chosen.card = true)
    {R : Rect} (low : chosen ⊆ R.1) (high : R.1 ⊆ chosen ∪ todo.toFinset)
    (closed : colsAvoiding incidence R.1 = R.2) (large : (cells R).card ≥ 45) :
    columnCode R.2 ∈ known := by
  induction todo generalizing chosen with
  | nil =>
    have noPrune := areaCheck_noPrune [] chosen unique low high closed large
    change areaCheck known [] (columnsFor chosen) chosen.card = true at checked
    rw [areaCheck] at checked
    simp only [List.length_nil, Nat.add_zero] at noPrune checked
    simp only [noPrune, ite_false] at checked
    have eq : R.1 = chosen := Finset.Subset.antisymm (by simpa using high) low
    rw [eq] at closed
    simpa [columnsFor, closed] using checked
  | cons p rest ih =>
    have noPrune := areaCheck_noPrune (p :: rest) chosen unique low high closed large
    have fresh : p ∉ chosen := by
      intro mem
      exact Finset.disjoint_left.mp separate mem (by simp)
    have absent : p ∉ rest.toFinset := by
      simpa using (List.nodup_cons.mp unique).1
    have size : (insert p chosen).card = chosen.card + 1 := Finset.card_insert_of_notMem fresh
    have subset : (rest.toFinset : Finset Point) ⊆ (p :: rest).toFinset := by simp
    have dis : Disjoint chosen rest.toFinset := separate.mono_right subset
    have ins : chosen ∪ (p :: rest).toFinset = insert p (chosen ∪ rest.toFinset) := by
      simp [Finset.union_insert]
    change areaCheck known (columnsFor {p} :: rowData rest) (columnsFor chosen) chosen.card = true at checked
    rw [areaCheck] at checked
    simp only [rowData, List.length_cons, List.length_map] at noPrune checked
    simp only [noPrune, ite_false, Bool.and_eq_true] at checked
    by_cases inR : p ∈ R.1
    · have newDis : Disjoint (insert p chosen) rest.toFinset := by
        refine Finset.disjoint_left.mpr fun q hq hr => ?_
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact absent hr
        · exact Finset.disjoint_left.mp dis hq hr
      refine ih (insert p chosen) (List.nodup_cons.mp unique).2 newDis ?_
          (Finset.insert_subset_iff.mpr ⟨inR, low⟩) ?_
      · simpa only [rowData, columnsFor_insert, size] using checked.2
      · simpa only [ins, Finset.insert_union] using high
    · refine ih chosen (List.nodup_cons.mp unique).2 dis checked.1 low ?_
      · rw [ins] at high
        intro q hq
        rcases Finset.mem_insert.mp (high hq) with rfl | other
        · exact (inR hq).elim
        · exact other

end PEqualNP.Outside.L_meta_134757_aux

namespace PEqualNP.Outside.L_meta_134757_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem positions5_verified : positions5.toFinset = rowsAvoiding incidence (seedTriple 5) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem positions10_verified : positions10.toFinset = rowsAvoiding incidence (seedTriple 10) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowCodes5_verified : rowData positions5 = rowCodes5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowCodes10_verified : rowData positions10 = rowCodes10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem largeColumnCodes_verified :
    largeColumnCodes = largeColsTable.map fun entry => columnCode entry.1 := by decide +kernel

theorem empty_columnsFor : columnsFor ∅ = 1048575 := by decide +kernel

theorem restricted_area_of_seed (l : Line) (order : List Point) (unique : order.Nodup)
    (complete : order.toFinset = rowsAvoiding incidence (seedTriple l))
    (checked : areaCheck largeColumnCodes (rowData order) 1048575 0 = true)
    {R : Rect} (big : (cells R).card ≥ 45) (rs : rowsAvoiding incidence R.2 = R.1)
    (cs : colsAvoiding incidence R.1 = R.2) (seed : seedTriple l ⊆ R.2) :
    columnCode R.2 ∈ largeColumnCodes := by
  have high : R.1 ⊆ ∅ ∪ order.toFinset := by
    rw [Finset.empty_union, complete, ← rs]
    intro p hp
    exact mem_rowsAvoiding.mpr (fun c hc => mem_rowsAvoiding.mp hp c (seed hc))
  refine areaCheck_sound largeColumnCodes order ∅ unique (Finset.disjoint_empty_left _) ?_
    (Finset.empty_subset _) high cs big
  simpa only [Finset.card_empty, empty_columnsFor] using checked

theorem verifiedSevenCases : SevenCasesExhaustive := by
  intro R large rs cs seed
  have mem : columnCode R.2 ∈ largeColumnCodes := by
    rcases seed with h | h
    · exact restricted_area_of_seed 5 positions5 (by decide) positions5_verified
        (rowCodes5_verified.symm ▸ areaCheck5) large rs cs h
    · exact restricted_area_of_seed 10 positions10 (by decide) positions10_verified
        (rowCodes10_verified.symm ▸ areaCheck10) large rs cs h
  rw [largeColumnCodes_verified] at mem
  obtain ⟨entry, he, equality⟩ := List.mem_map.mp mem
  exact ⟨entry, he, columnCode_inj equality⟩

theorem verifiedClassification : LargeClassification := restricted_cases_classify verifiedSevenCases

end PEqualNP.Outside.L_meta_134757_aux

theorem PEqualNP.Outside.L_meta_134757 :
    ∀ (d : Fin 4 → Fin 6), (∀ i j, d i = d j → i = j) →
      ∀ (k : Nat) (rows : Fin k → (Fin 5 × Fin 5) → Prop)
        (cols : Fin k → (Fin 4 × Fin 5) → Prop),
        (∀ (p : Fin 5 × Fin 5) (l : Fin 4 × Fin 5),
          (if (d l.1).val = 5 then p.1 ≠ l.2
           else p.2.val ≠ ((d l.1).val * p.1.val + l.2.val) % 5) ↔
          ∃ i : Fin k, rows i p ∧ cols i l) →
        10 ≤ k :=
  PEqualNP.Outside.L_meta_134757_aux.unit_from_finite_certificates
    PEqualNP.Outside.L_meta_134757_aux.certificate48 PEqualNP.Outside.L_meta_134757_aux.certificate45
    PEqualNP.Outside.L_meta_134757_aux.verifiedClassification
