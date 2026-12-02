import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7490

open PEqualNP.UniformTemplate

def T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.prev 46, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 4, PEqualNP.UniformTemplate.Rule.or 3 8, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 12 7, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 14 16, PEqualNP.UniformTemplate.Rule.and 4 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 7, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 22, PEqualNP.UniformTemplate.Rule.and 23 10, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 4 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 6 25, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 6 9, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.and 31 33, PEqualNP.UniformTemplate.Rule.ex 3 38, PEqualNP.UniformTemplate.Rule.and 35 37, PEqualNP.UniformTemplate.Rule.and 29 40, PEqualNP.UniformTemplate.Rule.ex 3 41, PEqualNP.UniformTemplate.Rule.and 27 25, PEqualNP.UniformTemplate.Rule.and 43 42, PEqualNP.UniformTemplate.Rule.or 39 44, PEqualNP.UniformTemplate.Rule.or 9 45, PEqualNP.UniformTemplate.Rule.and 31 37, PEqualNP.UniformTemplate.Rule.ex 3 47, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.ex 3 49, PEqualNP.UniformTemplate.Rule.or 48 50, PEqualNP.UniformTemplate.Rule.or 10 51, PEqualNP.UniformTemplate.Rule.and 4 52, PEqualNP.UniformTemplate.Rule.not 53]

theorem formed : WellFormed 3 true T = true := by decide +kernel

theorem iter_add (n r m : Nat) (rs : List Rule) (a : Nat) : ∀ (b : Nat) (s : List Nat),
    iter n r m rs (a + b) s = iter n r m rs a (iter n r m rs b s)
  | 0, s => rfl
  | b + 1, s => by
    show iter n r m rs (a + b + 1) s = iter n r m rs a (iter n r m rs b (round n r m rs s))
    rw [← iter_add n r m rs a b (round n r m rs s)]
    rfl

/-- once the run repeats after A + P rounds, it repeats with period P from round A on -/
theorem periodic (n r m : Nat) (rs : List Rule) (s : List Nat) (A P : Nat)
    (h : iter n r m rs (A + P) s = iter n r m rs A s) :
    ∀ q k : Nat, iter n r m rs (A + (P * q + k)) s = iter n r m rs (A + k) s := by
  intro q
  induction q with
  | zero => intro k; simp
  | succ q ih =>
    intro k
    rw [show A + (P * (q + 1) + k) = (P * q + k) + (A + P) by ring, iter_add, h, ← iter_add,
      show P * q + k + A = A + (P * q + k) by ring, ih]

theorem periodic_mod (n r m : Nat) (rs : List Rule) (s : List Nat) (A P : Nat)
    (h : iter n r m rs (A + P) s = iter n r m rs A s) (k : Nat) :
    iter n r m rs (A + k) s = iter n r m rs (A + k % P) s := by
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact periodic n r m rs s A P h (k / P) (k % P)

/-- the check for one graph: the run repeats after 4 + n rounds, and the answer it settles on
    agrees with three-colourability -/
def okG (n m : Nat) : Bool :=
  (iter n 3 m T (4 + n) (T.map fun _ => 0) == iter n 3 m T 4 (T.map fun _ => 0)) &&
  ((getRel (iter n 3 m T (4 + (T.length * n ^ 3 - 4) % n) (T.map fun _ => 0)) T.length ==
    2 ^ (n ^ 3) - 1) == threeCol n m)

theorem len : T.length = 54 := by decide

theorem key (n m : Nat) (hn : 1 ≤ n) (hok : okG n m = true) :
    (answer n 3 m T == threeCol n m) = true := by
  unfold okG at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  have hrep : iter n 3 m T (4 + n) (T.map fun _ => 0) = iter n 3 m T 4 (T.map fun _ => 0) :=
    beq_iff_eq.mp h1
  have hge : 4 ≤ T.length * n ^ 3 := by
    rw [len]
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  have hrun : iter n 3 m T (T.length * n ^ 3) (T.map fun _ => 0) =
      iter n 3 m T (4 + (T.length * n ^ 3 - 4) % n) (T.map fun _ => 0) := by
    rw [← periodic_mod n 3 m T _ 4 n hrep]
    congr 1
    omega
  show ((getRel (iter n 3 m T (T.length * n ^ 3) (T.map fun _ => 0)) T.length ==
    2 ^ (n ^ 3) - 1) == threeCol n m) = true
  rw [hrun]
  exact h2

def okRange (n a b : Nat) : Bool := (List.range' a b).all (okG n)

theorem ofRange {n a b : Nat} (h : okRange n a b = true) (m : Nat) (h1 : a ≤ m) (h2 : m < a + b) :
    okG n m = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact h m (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem c0 : okRange 1 0 1 = true := by decide +kernel

theorem c1 : okRange 2 0 2 = true := by decide +kernel

theorem c2 : okRange 3 0 8 = true := by decide +kernel

theorem c3 : okRange 4 0 8 = true := by decide +kernel

theorem c4 : okRange 4 8 8 = true := by decide +kernel

theorem c5 : okRange 4 16 8 = true := by decide +kernel

theorem c6 : okRange 4 24 8 = true := by decide +kernel

theorem c7 : okRange 4 32 8 = true := by decide +kernel

theorem c8 : okRange 4 40 8 = true := by decide +kernel

theorem c9 : okRange 4 48 8 = true := by decide +kernel

theorem c10 : okRange 4 56 8 = true := by decide +kernel

theorem okAll (n m : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) (hm : m < 2 ^ (n * (n - 1) / 2)) :
    okG n m = true := by
  interval_cases n
  · exact ofRange c0 m (by omega) (by simpa using hm)
  · exact ofRange c1 m (by omega) (by simpa using hm)
  · exact ofRange c2 m (by omega) (by simpa using hm)
  · have hm' : m < 64 := by simpa using hm
    rcases (show m < 8 ∨ (8 ≤ m ∧ m < 16) ∨ (16 ≤ m ∧ m < 24) ∨ (24 ≤ m ∧ m < 32) ∨ (32 ≤ m ∧ m < 40) ∨ (40 ≤ m ∧ m < 48) ∨ (48 ≤ m ∧ m < 56) ∨ 56 ≤ m by omega) with h | h | h | h | h | h | h | h
    · exact ofRange c3 m (by omega) (by omega)
    · exact ofRange c4 m (by omega) (by omega)
    · exact ofRange c5 m (by omega) (by omega)
    · exact ofRange c6 m (by omega) (by omega)
    · exact ofRange c7 m (by omega) (by omega)
    · exact ofRange c8 m (by omega) (by omega)
    · exact ofRange c9 m (by omega) (by omega)
    · exact ofRange c10 m (by omega) (by omega)

theorem right : rightTo 4 3 T = true := by
  unfold rightTo
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  rw [List.all_eq_true]
  intro m hm
  rw [List.mem_range] at hm
  exact key (k + 1) m (by omega) (okAll (k + 1) m (by omega) (by omega) hm)

end PEqualNP.Outside.L_lib_7490

open PEqualNP.Outside.L_lib_7490 in
theorem PEqualNP.Outside.L_lib_7490 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.prev 46, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 2 4, PEqualNP.UniformTemplate.Rule.or 3 8, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.and 12 7, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 14 16, PEqualNP.UniformTemplate.Rule.and 4 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 7, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 22, PEqualNP.UniformTemplate.Rule.and 23 10, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 4 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 6 25, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.and 6 9, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 32, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.and 31 33, PEqualNP.UniformTemplate.Rule.ex 3 38, PEqualNP.UniformTemplate.Rule.and 35 37, PEqualNP.UniformTemplate.Rule.and 29 40, PEqualNP.UniformTemplate.Rule.ex 3 41, PEqualNP.UniformTemplate.Rule.and 27 25, PEqualNP.UniformTemplate.Rule.and 43 42, PEqualNP.UniformTemplate.Rule.or 39 44, PEqualNP.UniformTemplate.Rule.or 9 45, PEqualNP.UniformTemplate.Rule.and 31 37, PEqualNP.UniformTemplate.Rule.ex 3 47, PEqualNP.UniformTemplate.Rule.and 35 33, PEqualNP.UniformTemplate.Rule.ex 3 49, PEqualNP.UniformTemplate.Rule.or 48 50, PEqualNP.UniformTemplate.Rule.or 10 51, PEqualNP.UniformTemplate.Rule.and 4 52, PEqualNP.UniformTemplate.Rule.not 53]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 4 3 T = true)) := by
  intro T
  exact ⟨formed, right⟩
