import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7431_aux
open PEqualNP.UniformTemplate

def T : List Rule := [.E 1 2, .not 1]

def edges (n m : ℕ) : ℕ := maskOf (n^2) fun t => adj m (dig n t 1) (dig n t 2)

def final (n m : ℕ) : List Nat := [edges n m, (2^(n^2)-1) ^^^ edges n m]

theorem iterate (n m k : ℕ) (s : List Nat) :
    iter n 2 m T (k+1) s = final n m := by
  have h (s : List Nat) : round n 2 m T s = final n m := rfl
  induction k generalizing s with
  | zero => simp [iter, h]
  | succ k ih => rw [iter, ih]

theorem foldZero (p : ℕ → Bool) (ts : List ℕ) (a : ℕ) :
    ts.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) a = 0 ↔
      a = 0 ∧ ∀ t ∈ ts, p t = false := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p t = true
    · have hx : (a ||| (1 <<< t)) ≠ 0 := by
        intro he
        have hb := congrArg (fun w : Nat => w.testBit t) he
        simpa [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] using hb
      simp [h, hx]
    · have hf : p t = false := Bool.eq_false_iff.mpr h
      simp [hf]

theorem edgesZero (n m : ℕ) (hn : 1 ≤ n) :
    edges n m = 0 ↔ ∀ u v : ℕ, u < n → v < n → adj m u v = false := by
  unfold edges maskOf
  rw [foldZero]
  simp only [true_and, List.mem_range]
  constructor
  · intro h u v hu hv
    let t := u + n*v
    have ht : t < n^2 := by
      calc
        _ < n + n*v := Nat.add_lt_add_right hu _
        _ = n*(v+1) := by ring
        _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left n (by omega)
    have h1 : dig n t 1 = u := by simp [dig, t, Nat.mod_eq_of_lt hu]
    have h2 : dig n t 2 = v := by
      have hh : (u + n*v) / n = v := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hu, zero_add]
      simp [dig,t, hh,Nat.mod_eq_of_lt hv]
    simpa [h1,h2] using h t ht
  · intro h t _
    exact h _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

end PEqualNP.Outside.L_lib_7431_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_7431_aux

theorem PEqualNP.Outside.L_lib_7431 : (∀ n m : ℕ, 1 ≤ n →
  (PEqualNP.UniformTemplate.answer n 2 m
      [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1] = true ↔
   ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = false)) := by
  intro n m hn
  change answer n 2 m T = true ↔ _
  have hpos : 0 < 2 * n^2 := by positivity
  obtain ⟨k,hk⟩ : ∃ k, 2 * n^2 = k + 1 := ⟨2 * n^2 - 1, by omega⟩
  unfold answer
  change ((getRel (iter n 2 m T (2*n^2) [0,0]) 2 == 2^(n^2)-1) = true) ↔ _
  rw [hk, iterate]
  change (((2^(n^2)-1) ^^^ edges n m == 2^(n^2)-1) = true) ↔ _
  rw [beq_iff_eq, ← edgesZero n m hn]
  constructor
  · intro h
    have he := congrArg (fun w : ℕ => (2^(n^2)-1) ^^^ w) h
    simpa [← Nat.xor_assoc] using he
  · intro h
    simp [h]
