import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3286_aux.Upper3286

theorem by_left_word (q k : ℕ) (A : (Fin k → Fin q) → (Fin k → Fin q) → Prop) :
    ∃ L R : Fin (q^k) → (Fin k → Fin q) → Prop,
      (∀ x y, (∃ j, L j x ∧ R j y) ↔ A x y) ∧
      ∀ x y i j, L i x → R i y → L j x → R j y → i = j := by
  classical
  let e : Fin (q^k) ≃ (Fin k → Fin q) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun j x => e j = x, fun j y => A (e j) y, ?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨j, rfl, h⟩
      exact h
    · intro h
      exact ⟨e.symm x, e.apply_symm_apply x, by simpa using h⟩
  · intro x _ i j hi _ hj _
    exact e.injective (hi.trans hj.symm)

end PEqualNP.Outside.L_lib_3286_aux.Upper3286

namespace PEqualNP.Outside.L_lib_3286_aux.Restrict3286

def zeroName {q : ℕ} (hq : 2 ≤ q) : Fin q := ⟨0, by omega⟩

def other {q : ℕ} (j : Fin (q-1)) : Fin q := ⟨j.val+1, by omega⟩

def embLeft {q m : ℕ} (hq : 2 ≤ q) (x : Fin m → Fin q) : Fin (m+(q-1)) → Fin q :=
  Fin.append x (fun _ => zeroName hq)

def embRight {q m : ℕ} (act : Fin q → Fin q → Fin q) (hq : 2 ≤ q)
    (y : Fin m → Fin q) : Fin (m+(q-1)) → Fin q :=
  Fin.append (fun i => act (zeroName hq) (y i)) (fun j => act (other j) (zeroName hq))

theorem restriction (q : ℕ) (act : Fin q → Fin q → Fin q) (hq : 2 ≤ q)
    (hinj_a : ∀ g a b, act g a = act g b → a = b)
    (hinj_g : ∀ x h j, act h x = act j x → h = j) (m : ℕ) :
    ∃ left right : (Fin m → Fin q) → (Fin (m+(q-1)) → Fin q), ∀ x y,
      (∃ g : Fin q, ∀ i, act g (left x i) ≠ right y i) ↔ ∀ i, x i ≠ y i := by
  refine ⟨embLeft hq,embRight act hq,?_⟩
  intro x y
  constructor
  · rintro ⟨g,h⟩
    have forced : g = zeroName hq := by
      by_contra ne
      have nz : g.val ≠ 0 := fun e => ne (Fin.ext e)
      let j : Fin (q-1) := ⟨g.val-1,by omega⟩
      have recover : other j = g := Fin.ext (by change g.val-1+1=g.val; omega)
      have atj := h (Fin.natAdd m j)
      simpa only [embLeft,embRight,Fin.append_right,recover,ne_eq,not_true_eq_false] using atj
    subst g
    intro i hi
    have ati := h (Fin.castAdd (q-1) i)
    simpa only [embLeft,embRight,Fin.append_left,hi,ne_eq,not_true_eq_false] using ati
  · intro diff
    refine ⟨zeroName hq,Fin.addCases (fun i => ?_) (fun j => ?_)⟩
    · simp only [embLeft,embRight,Fin.append_left]
      exact fun eq => diff i (hinj_a _ _ _ eq)
    · simp only [embLeft,embRight,Fin.append_right]
      intro eq
      have impossible := congrArg Fin.val (hinj_g _ _ _ eq)
      change 0=j.val+1 at impossible
      omega

end PEqualNP.Outside.L_lib_3286_aux.Restrict3286

namespace PEqualNP.Outside.L_lib_3286_aux.RectRank3286

theorem rank_le_of_partition {X Y : Type*} [Fintype X] [Fintype Y] (c : ℕ)
    (P : X → Y → Prop) [DecidableRel P]
    (L : Fin c → X → Prop) (R : Fin c → Y → Prop)
    (cover : ∀ x y, (∃ j, L j x ∧ R j y) ↔ P x y)
    (unique : ∀ x y i j, L i x → R i y → L j x → R j y → i = j) :
    Matrix.rank (fun x y => if P x y then (1 : ℚ) else 0) ≤ c := by
  classical
  let U : Matrix X (Fin c) ℚ := fun x j => if L j x then 1 else 0
  let V : Matrix (Fin c) Y ℚ := fun j y => if R j y then 1 else 0
  have factor : U * V = (fun x y => if P x y then (1 : ℚ) else 0) := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases hit : P x y
    · obtain ⟨j, hjL, hjR⟩ := (cover x y).2 hit
      rw [Fintype.sum_eq_single j]
      · simp [U, V, hjL, hjR, hit]
      · intro i hij
        by_cases hiL : L i x
        · have hiR : ¬ R i y := fun h => hij (unique x y i j hiL h hjL hjR)
          simp [V, hiR]
        · simp [U, hiL]
    · simp only [hit, ite_false]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hiL : L i x
      · have hiR : ¬ R i y := fun h => hit ((cover x y).1 ⟨i, hiL, h⟩)
        simp [V, hiR]
      · simp [U, hiL]
  rw [← factor]
  simpa only [Fintype.card_fin] using (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width

end PEqualNP.Outside.L_lib_3286_aux.RectRank3286

namespace PEqualNP.Outside.L_lib_3286_aux.NoCollisionRank3286

open Finset Matrix

abbrev Word (q m : ℕ) := Fin m → Fin q

def M (q m : ℕ) : Matrix (Word q m) (Word q m) ℚ :=
  Matrix.of (fun x y => if ∀ i, x i ≠ y i then 1 else 0)

private def d {q : ℕ} (a b : Fin q) : ℚ := if a=b then 0 else 1
private def w {q : ℕ} (a b : Fin q) : ℚ := 1/((q:ℚ)-1) - (if a=b then 1 else 0)

private theorem orth {q : ℕ} (hq : 2 ≤ q) (a z : Fin q) :
    (∑ b, d a b * w b z) = if a=z then 1 else 0 := by
  classical
  have pos : (q:ℚ) - 1 ≠ 0 := by
    have h : (2:ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have total : (∑ b, w b z) = 1/((q:ℚ)-1) := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    field_simp
    ring
  have rem := Finset.sum_erase_add univ (fun b => w b z) (mem_univ a)
  have off : ∀ b ∈ univ.erase a, d a b * w b z = w b z := by
    intro b hb
    simp [d, Ne.symm (mem_erase.mp hb).1]
  rw [← Finset.sum_erase_add univ (fun b => d a b * w b z) (mem_univ a),
    Finset.sum_congr rfl off]
  have self : d a a = 0 := by simp [d]
  rw [self,zero_mul,add_zero]
  have cut : (∑ b ∈ univ.erase a, w b z) = (∑ b, w b z) - w a z := by linarith only [rem]
  rw [cut,total,w]
  split <;> ring

private theorem prod_d {q m : ℕ} (x y : Word q m) :
    (∏ i, d (x i) (y i)) = M q m x y := by
  classical
  by_cases h : ∀ i, x i ≠ y i
  · simp [M,d,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [d,not_ne_iff.mp hi])]
    simp [M,h]

theorem full_rank {q m : ℕ} (hq : 2 ≤ q) : (M q m).rank = q^m := by
  classical
  let B : Matrix (Word q m) (Word q m) ℚ :=
    Matrix.of (fun y z => ∏ i, w (y i) (z i))
  have right_inverse : M q m * B = 1 := by
    ext x z
    rw [Matrix.mul_apply]
    change (∑ y, M q m x y * ∏ i, w (y i) (z i)) = _
    simp_rw [←prod_d,←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i b => d (x i) b * w b (z i))]
    simp_rw [orth hq]
    by_cases e : x = z
    · subst z
      simp
    · have h : ¬ ∀ i, x i = z i := fun h => e (funext h)
      obtain ⟨i,hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi])]
      simp [e]
  apply le_antisymm
  · simpa [Word] using (M q m).rank_le_card_width
  · have h := Matrix.rank_mul_le_left (M q m) B
    simpa [right_inverse,Word] using h

end PEqualNP.Outside.L_lib_3286_aux.NoCollisionRank3286

theorem PEqualNP.Outside.L_lib_3286 : ∀ (q : Nat) (act : Fin q → Fin q → Fin q), 2 ≤ q →
  (∀ g a b, act g a = act g b → a = b) →
  (∀ x h j, act h x = act j x → h = j) →
  let word := fun n : Nat => Fin n → Fin q
  let accepts := fun (n : Nat) (x y : word n) =>
    ∃ g : Fin q, ∀ i, act g (x i) ≠ y i
  let partition := fun (n c : Nat) =>
    ∃ L R : Fin c → word n → Prop,
      (∀ x y, (∃ j, L j x ∧ R j y) ↔ accepts n x y) ∧
      ∀ x y i j, L i x → R i y → L j x → R j y → i = j
  (∀ m c : Nat, partition (m + (q - 1)) c → q^m ≤ c) ∧
    (∀ k : Nat, partition k (q^k)) := by
  classical
  intro q act hq ha hg
  dsimp only
  constructor
  · intro m c h
    obtain ⟨L, R, cover, unique⟩ := h
    obtain ⟨left, right, hrestrict⟩ := PEqualNP.Outside.L_lib_3286_aux.Restrict3286.restriction q act hq ha hg m
    let P := fun x y : Fin m → Fin q => ∀ i, x i ≠ y i
    have hcover : ∀ x y, (∃ j, L j (left x) ∧ R j (right y)) ↔ P x y :=
      fun x y => (cover (left x) (right y)).trans (hrestrict x y)
    have huniq : ∀ x y i j, L i (left x) → R i (right y) →
        L j (left x) → R j (right y) → i = j :=
      fun x y => unique (left x) (right y)
    have bound := PEqualNP.Outside.L_lib_3286_aux.RectRank3286.rank_le_of_partition c P
      (fun j x => L j (left x)) (fun j y => R j (right y)) hcover huniq
    rw [← PEqualNP.Outside.L_lib_3286_aux.NoCollisionRank3286.full_rank (m := m) hq]
    have same : PEqualNP.Outside.L_lib_3286_aux.NoCollisionRank3286.M q m =
        (fun x y => if P x y then (1 : ℚ) else 0) := by
      ext x y
      by_cases h : ∀ i, x i ≠ y i <;> simp [PEqualNP.Outside.L_lib_3286_aux.NoCollisionRank3286.M, P, h]
    rw [same]
    exact bound
  · intro k
    exact PEqualNP.Outside.L_lib_3286_aux.Upper3286.by_left_word q k _
