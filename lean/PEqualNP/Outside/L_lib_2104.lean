import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2104_aux

abbrev Tuple := Fin 5 × Fin 5 × Fin 5 × Fin 5
abbrev Table := Fin 4 × Fin 5 → ℂ

def distinct (q : Tuple) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
  q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2

def indices : List Tuple := [
  (0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 2), (0, 1, 3, 4), (0, 1, 4, 2), (0, 1, 4, 3),
  (0, 2, 1, 3), (0, 2, 1, 4), (0, 2, 3, 1), (0, 2, 3, 4), (0, 2, 4, 1), (0, 2, 4, 3),
  (0, 3, 1, 2), (0, 3, 1, 4), (0, 3, 2, 1), (0, 3, 2, 4), (0, 3, 4, 1), (0, 3, 4, 2),
  (0, 4, 1, 2), (0, 4, 1, 3), (0, 4, 2, 1), (0, 4, 2, 3), (0, 4, 3, 1), (0, 4, 3, 2),
  (1, 0, 2, 3), (1, 0, 2, 4), (1, 0, 3, 2), (1, 0, 3, 4), (1, 0, 4, 2), (1, 0, 4, 3),
  (1, 2, 0, 3), (1, 2, 0, 4), (1, 2, 3, 0), (1, 2, 3, 4), (1, 2, 4, 0), (1, 2, 4, 3),
  (1, 3, 0, 2), (1, 3, 0, 4), (1, 3, 2, 0), (1, 3, 2, 4), (1, 3, 4, 0), (1, 3, 4, 2),
  (1, 4, 0, 2), (1, 4, 0, 3), (1, 4, 2, 0), (1, 4, 2, 3), (1, 4, 3, 0), (1, 4, 3, 2),
  (2, 0, 1, 3), (2, 0, 1, 4), (2, 0, 3, 1), (2, 0, 3, 4), (2, 0, 4, 1), (2, 0, 4, 3),
  (2, 1, 0, 3), (2, 1, 0, 4), (2, 1, 3, 0), (2, 1, 3, 4), (2, 1, 4, 0), (2, 1, 4, 3),
  (2, 3, 0, 1), (2, 3, 0, 4), (2, 3, 1, 0), (2, 3, 1, 4), (2, 3, 4, 0), (2, 3, 4, 1),
  (2, 4, 0, 1), (2, 4, 0, 3), (2, 4, 1, 0), (2, 4, 1, 3), (2, 4, 3, 0), (2, 4, 3, 1),
  (3, 0, 1, 2), (3, 0, 1, 4), (3, 0, 2, 1), (3, 0, 2, 4), (3, 0, 4, 1), (3, 0, 4, 2),
  (3, 1, 0, 2), (3, 1, 0, 4), (3, 1, 2, 0), (3, 1, 2, 4), (3, 1, 4, 0), (3, 1, 4, 2),
  (3, 2, 0, 1), (3, 2, 0, 4), (3, 2, 1, 0), (3, 2, 1, 4), (3, 2, 4, 0), (3, 2, 4, 1),
  (3, 4, 0, 1), (3, 4, 0, 2), (3, 4, 1, 0), (3, 4, 1, 2), (3, 4, 2, 0), (3, 4, 2, 1),
  (4, 0, 1, 2), (4, 0, 1, 3), (4, 0, 2, 1), (4, 0, 2, 3), (4, 0, 3, 1), (4, 0, 3, 2),
  (4, 1, 0, 2), (4, 1, 0, 3), (4, 1, 2, 0), (4, 1, 2, 3), (4, 1, 3, 0), (4, 1, 3, 2),
  (4, 2, 0, 1), (4, 2, 0, 3), (4, 2, 1, 0), (4, 2, 1, 3), (4, 2, 3, 0), (4, 2, 3, 1),
  (4, 3, 0, 1), (4, 3, 0, 2), (4, 3, 1, 0), (4, 3, 1, 2), (4, 3, 2, 0), (4, 3, 2, 1)]

lemma indices_nodup : indices.Nodup := by decide +kernel

lemma indices_exact (q : Tuple) : q ∈ indices.toFinset ↔ distinct q := by
  revert q
  unfold distinct
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
lemma sum_injections (h : Tuple → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, h (f 0, f 1, f 2, f 3)) = (indices.map h).sum := by
  classical
  rw [← List.sum_toFinset h indices_nodup]
  refine Finset.sum_bij (fun f _ => (f 0, f 1, f 2, f 3)) ?_ ?_ ?_ ?_
  · intro f _
    apply (indices_exact _).2
    exact ⟨fun e => (by decide : (0 : Fin 4) ≠ 1) (f.injective e),
      fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective e),
      fun e => (by decide : (0 : Fin 4) ≠ 3) (f.injective e),
      fun e => (by decide : (1 : Fin 4) ≠ 2) (f.injective e),
      fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective e),
      fun e => (by decide : (2 : Fin 4) ≠ 3) (f.injective e)⟩
  · intro f _ g _ e
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg (fun q : Tuple => q.2.1) e
    · exact congrArg (fun q : Tuple => q.2.2.1) e
    · exact congrArg (fun q : Tuple => q.2.2.2) e
  · intro q hq
    have d := (indices_exact q).1 hq
    rcases d with ⟨a,b,c,d,e,g⟩
    let fn : Fin 4 → Fin 5 := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    let f : Fin 4 ↪ Fin 5 := ⟨fn, by
      intro i j eij
      fin_cases i <;> fin_cases j <;> simp [fn] at eij ⊢
      all_goals first | contradiction | exact (Ne.symm a eij).elim |
        exact (Ne.symm b eij).elim | exact (Ne.symm c eij).elim |
        exact (Ne.symm d eij).elim | exact (Ne.symm e eij).elim |
        exact (Ne.symm g eij).elim⟩
    exact ⟨f, Finset.mem_univ _, by cases q; rfl⟩
  · intros
    rfl


def quadAt (Z : Table) (q : Tuple) : ℂ :=
  let a := Z (0, q.1)
  let b := Z (1, q.2.1)
  let c := Z (2, q.2.2.1)
  let d := Z (3, q.2.2.2)
  a*b + a*c + a*d + b*c + b*d + c*d

def topAt (Z : Table) (q : Tuple) : ℂ :=
  Z (0,q.1) * Z (1,q.2.1) * Z (2,q.2.2.1) * Z (3,q.2.2.2)

def shiftAt (Z : Table) (t : ℂ) (q : Tuple) : ℂ :=
  (1 + t * Z (0,q.1)) * (1 + t * Z (1,q.2.1)) *
    (1 + t * Z (2,q.2.2.1)) * (1 + t * Z (3,q.2.2.2))

noncomputable def quad (Z : Table) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, quadAt Z (f 0, f 1, f 2, f 3)

noncomputable def top (Z : Table) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, topAt Z (f 0, f 1, f 2, f 3)

noncomputable def shift (Z : Table) (t : ℂ) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, shiftAt Z t (f 0, f 1, f 2, f 3)

lemma shift_correct (Z : Table) (t : ℂ) :
    shift Z t = ∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + (t • Z) (i,f i)) := by
  unfold shift
  apply Finset.sum_congr rfl
  intro f _
  simp only [shiftAt, Fin.prod_univ_succ, Fin.prod_univ_zero, Pi.smul_apply, smul_eq_mul,
    Fin.succ_zero_eq_one, mul_one, mul_assoc]
  rfl

lemma quad_extract (Z : Table) : 24 * quad Z =
    16 * (shift Z 1 + shift Z (-1)) - (shift Z 2 + shift Z (-2)) - 30 * shift Z 0 := by
  simp only [quad, shift, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [quadAt, shiftAt]
  ring

lemma top_extract (Z : Table) : 24 * top Z =
    (shift Z 2 + shift Z (-2)) - 4 * (shift Z 1 + shift Z (-1)) + 6 * shift Z 0 := by
  simp only [top, shift, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [topAt, shiftAt]
  ring

lemma zero_moments (L : Submodule ℂ Table)
    (level : ∀ Z ∈ L, (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Z (i,f i))) = 120)
    {Z : Table} (hZ : Z ∈ L) : quad Z = 0 ∧ top Z = 0 := by
  have h (t : ℂ) : shift Z t = 120 := (shift_correct Z t).trans (level _ (L.smul_mem t hZ))
  have a := quad_extract Z
  have b := top_extract Z
  rw [h 1, h (-1), h 2, h (-2), h 0] at a b
  constructor
  · linear_combination a / 24
  · linear_combination b / 24

def crossAt (A B : Table) (q : Tuple) : ℂ :=
  let a := A (0,q.1)
  let b := A (1,q.2.1)
  let c := A (2,q.2.2.1)
  let d := A (3,q.2.2.2)
  let e := B (0,q.1)
  let h := B (1,q.2.1)
  let i := B (2,q.2.2.1)
  let j := B (3,q.2.2.2)
  a*h + e*b + a*i + e*c + a*j + e*d + b*i + h*c + b*j + h*d + c*j + i*d

noncomputable def cross (A B : Table) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, crossAt A B (f 0, f 1, f 2, f 3)

lemma polar_quad (A B : Table) : quad (A+B) - quad A - quad B = cross A B := by
  simp only [quad, cross, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [quadAt, crossAt, Pi.add_apply]
  ring

def mixedAt (A B : Table) (q : Tuple) : ℂ :=
  let b := A (1,q.2.1)
  let c := A (2,q.2.2.1)
  let d := A (3,q.2.2.2)
  let e := B (0,q.1)
  let h := B (1,q.2.1)
  let i := B (2,q.2.2.1)
  let j := B (3,q.2.2.2)
  e * (h*c*d + b*i*d + b*c*j)

noncomputable def mixed (A B : Table) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, mixedAt A B (f 0, f 1, f 2, f 3)

lemma polar_top (A B : Table) (h : ∀ j, A (0,j) = 0) :
    24 * mixed A B =
      16 * (top (A+(1:ℂ)•B) + top (A+(-1:ℂ)•B)) -
        (top (A+(2:ℂ)•B) + top (A+(-2:ℂ)•B)) := by
  simp only [mixed, top, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [mixedAt, topAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  ring


def direction (ω : ℂ) : Table :=
  let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
  let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
  fun ij => (![a ij.1, -(a ij.1), b ij.1, -(b ij.1), 0] : Fin 5 → ℂ) ij.2

def firstRow : Fin 5 → ℂ := ![1,-1,1,-1,0]

lemma direction_zero (ω : ℂ) (j : Fin 5) : direction ω (0,j) = 0 := by
  fin_cases j <;> simp [direction]

lemma dir00 (ω : ℂ) : direction ω (0,0) = 0 := by simp [direction]

lemma dir01 (ω : ℂ) : direction ω (0,1) = 0 := by simp [direction]

lemma dir02 (ω : ℂ) : direction ω (0,2) = 0 := by simp [direction]

lemma dir03 (ω : ℂ) : direction ω (0,3) = 0 := by simp [direction]

lemma dir04 (ω : ℂ) : direction ω (0,4) = 0 := by simp [direction]

lemma dir10 (ω : ℂ) : direction ω (1,0) = (1 : ℂ) := by simp [direction]

lemma dir11 (ω : ℂ) : direction ω (1,1) = (-1 : ℂ) := by simp [direction]

lemma dir12 (ω : ℂ) : direction ω (1,2) = (1 : ℂ) := by simp [direction]

lemma dir13 (ω : ℂ) : direction ω (1,3) = (-1 : ℂ) := by simp [direction]

lemma dir14 (ω : ℂ) : direction ω (1,4) = 0 := by simp [direction]

lemma dir20 (ω : ℂ) : direction ω (2,0) = ω := by simp [direction]

lemma dir21 (ω : ℂ) : direction ω (2,1) = -(ω) := by simp [direction]

lemma dir22 (ω : ℂ) : direction ω (2,2) = ω^2 := by simp [direction]

lemma dir23 (ω : ℂ) : direction ω (2,3) = -(ω^2) := by simp [direction]

lemma dir24 (ω : ℂ) : direction ω (2,4) = 0 := by simp [direction]

lemma dir30 (ω : ℂ) : direction ω (3,0) = ω^2 := by simp [direction]

lemma dir31 (ω : ℂ) : direction ω (3,1) = -(ω^2) := by simp [direction]

lemma dir32 (ω : ℂ) : direction ω (3,2) = ω := by simp [direction]

lemma dir33 (ω : ℂ) : direction ω (3,3) = -(ω) := by simp [direction]

lemma dir34 (ω : ℂ) : direction ω (3,4) = 0 := by simp [direction]

lemma first0 : firstRow 0 = 1 := rfl

lemma first1 : firstRow 1 = -1 := rfl

lemma first2 : firstRow 2 = 1 := rfl

lemma first3 : firstRow 3 = -1 := rfl

lemma first4 : firstRow 4 = 0 := rfl

def dot (ω : ℂ) (Y : Table) : ℂ :=
  direction ω (1,0) * Y (1,0) +
  direction ω (1,1) * Y (1,1) +
  direction ω (1,2) * Y (1,2) +
  direction ω (1,3) * Y (1,3) +
  direction ω (2,0) * Y (2,0) +
  direction ω (2,1) * Y (2,1) +
  direction ω (2,2) * Y (2,2) +
  direction ω (2,3) * Y (2,3) +
  direction ω (3,0) * Y (3,0) +
  direction ω (3,1) * Y (3,1) +
  direction ω (3,2) * Y (3,2) +
  direction ω (3,3) * Y (3,3)

def lowerRow (Y : Table) : ℂ :=
  (Y (1,0) + Y (2,0) + Y (3,0))
  - (Y (1,1) + Y (2,1) + Y (3,1))
  + (Y (1,2) + Y (2,2) + Y (3,2))
  - (Y (1,3) + Y (2,3) + Y (3,3))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cross_direction (ω : ℂ) (Y : Table) (hw : ω^2 + ω + 1 = 0) :
    cross (direction ω) Y = 6 * dot ω Y := by
  unfold cross
  rw [sum_injections]
  simp only [indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossAt, dot,
    dir00, dir01, dir02, dir03, dir04, dir10, dir11, dir12, dir13, dir14, dir20, dir21, dir22, dir23, dir24, dir30, dir31, dir32, dir33, dir34]
  linear_combination (((-6 : ℂ)) * Y (0,0) +
    ((6 : ℂ)) * Y (0,1) +
    ((-6 : ℂ)) * Y (0,2) +
    ((6 : ℂ)) * Y (0,3) +
    ((-6 : ℂ)) * Y (1,0) +
    ((6 : ℂ)) * Y (1,1) +
    ((-6 : ℂ)) * Y (1,2) +
    ((6 : ℂ)) * Y (1,3) +
    ((-6 : ℂ)) * Y (2,0) +
    ((6 : ℂ)) * Y (2,1) +
    ((-6 : ℂ)) * Y (2,2) +
    ((6 : ℂ)) * Y (2,3) +
    ((-6 : ℂ)) * Y (3,0) +
    ((6 : ℂ)) * Y (3,1) +
    ((-6 : ℂ)) * Y (3,2) +
    ((6 : ℂ)) * Y (3,3)) * hw

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma mixed_direction (ω : ℂ) (Y : Table) (hw : ω^2 + ω + 1 = 0)
    (row : ∀ j, Y (0,j) = firstRow j) :
    mixed (direction ω) Y = 2 * (dot ω Y - lowerRow Y) := by
  unfold mixed
  rw [sum_injections]
  simp only [indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mixedAt,
    dot, lowerRow, row, first0, first1, first2, first3, first4,
    dir10, dir11, dir12, dir13, dir14, dir20, dir21, dir22, dir23, dir24, dir30, dir31, dir32, dir33, dir34]
  linear_combination (((2 : ℂ) * ω^2) * Y (1,0) +
    ((-2 : ℂ) * ω^2) * Y (1,1) +
    ((2 : ℂ) * ω^2) * Y (1,2) +
    ((-2 : ℂ) * ω^2) * Y (1,3) +
    ((2 : ℂ)) * Y (2,0) +
    ((-2 : ℂ)) * Y (2,1) +
    ((2 : ℂ)) * Y (2,2) +
    ((-2 : ℂ)) * Y (2,3) +
    ((2 : ℂ)) * Y (3,0) +
    ((-2 : ℂ)) * Y (3,1) +
    ((2 : ℂ)) * Y (3,2) +
    ((-2 : ℂ)) * Y (3,3)) * hw

lemma lower_row (Y : Table) (row : ∀ j, Y (0,j) = firstRow j)
    (cols : ∀ j, (∑ i, Y (i,j)) = 0) : lowerRow Y = -4 := by
  have c0 := cols 0
  have c1 := cols 1
  have c2 := cols 2
  have c3 := cols 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero,
    row, first0, first1, first2, first3] at c0 c1 c2 c3
  change (1 : ℂ) + (Y (1,0) + (Y (2,0) + Y (3,0))) = 0 at c0
  change (-1 : ℂ) + (Y (1,1) + (Y (2,1) + Y (3,1))) = 0 at c1
  change (1 : ℂ) + (Y (1,2) + (Y (2,2) + Y (3,2))) = 0 at c2
  change (-1 : ℂ) + (Y (1,3) + (Y (2,3) + Y (3,3))) = 0 at c3
  unfold lowerRow
  linear_combination c0 - c1 + c2 - c3

end PEqualNP.Outside.L_lib_2104_aux

open PEqualNP.Outside.L_lib_2104_aux in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem PEqualNP.Outside.L_lib_2104 : (∀ (ω : ℂ), ω^2 + ω + 1 = 0 →
let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
let X := fun ij : Fin 4 × Fin 5 =>
  (![a ij.1, -(a ij.1), b ij.1, -(b ij.1), 0] : Fin 5 → ℂ) ij.2
let z : Fin 5 → ℂ := ![1,-1,1,-1,0]
∀ L : Submodule ℂ (Fin 4 × Fin 5 → ℂ), X ∈ L →
  (∀ Y ∈ L, (∀ i, (∑ j, Y (i,j)) = 0) ∧ (∀ j, (∑ i, Y (i,j)) = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + Y (i,f i))) = 120) →
  ¬ ∃ Y ∈ L, ∀ j, Y (0,j) = z j) := by
  intro ω hw
  dsimp only
  intro L hX level
  rintro ⟨Y,hY,row⟩
  change direction ω ∈ L at hX
  change ∀ j, Y (0,j) = firstRow j at row
  let X := direction ω
  have moments := fun Z (mem : Z ∈ L) => zero_moments L (fun W hW => (level W hW).2.2) mem
  have p := polar_quad X Y
  rw [(moments _ (L.add_mem hX hY)).1, (moments _ hX).1, (moments _ hY).1] at p
  have hCross : cross X Y = 0 := by linear_combination -p
  have hDot : dot ω Y = 0 := by
    have eq := cross_direction ω Y hw
    change cross X Y = _ at eq
    rw [hCross] at eq
    linear_combination -eq / 6
  have mix := polar_top X Y (direction_zero ω)
  have t (a : ℂ) : top (X + a • Y) = 0 :=
    (moments _ (L.add_mem hX (L.smul_mem a hY))).2
  rw [t 1, t (-1), t 2, t (-2)] at mix
  have hMixed : mixed X Y = 0 := by linear_combination mix / 24
  have e := mixed_direction ω Y hw row
  change mixed X Y = _ at e
  rw [hMixed, hDot, lower_row Y row (level Y hY).2.1] at e
  norm_num at e
