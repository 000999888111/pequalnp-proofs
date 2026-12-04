import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_18544

def x (a : ZMod 3) : ℤ := if a = 0 then 2 else -1
def y (a : ZMod 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

theorem pairFacts : ∀ a b : ZMod 3, b ≠ a →
    ((b = a + 1 ∧ b ≠ a + 2) ∨ (b ≠ a + 1 ∧ b = a + 2)) ∧
    x a * x b + 3 * y a * y b = -2 ∧
    x a * y b - y a * x b = (if b = a+1 then 2 else -2) := by decide +kernel

theorem moments {α : Type} [DecidableEq α] (a : ZMod 3) (z : α → ZMod 3)
    (s : Finset α) (h : ∀ v ∈ s, z v ≠ a) :
    s.card = (s.filter (fun v => z v = a+1)).card + (s.filter (fun v => z v = a+2)).card ∧
    x a * (s.sum fun v => x (z v)) + 3 * y a * (s.sum fun v => y (z v)) + 2 * (s.card : ℤ) = 0 ∧
    x a * (s.sum fun v => y (z v)) - y a * (s.sum fun v => x (z v)) =
      2 * (((s.filter (fun v => z v = a+1)).card : ℤ) - ((s.filter (fun v => z v = a+2)).card : ℤ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hc,hr,hm⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨hs,er,em⟩ := pairFacts a (z i) (h i (Finset.mem_insert_self i s))
    have hp : i ∉ s.filter (fun v => z v = a+1) := fun e => hi (Finset.mem_filter.mp e).1
    have hn : i ∉ s.filter (fun v => z v = a+2) := fun e => hi (Finset.mem_filter.mp e).1
    simp only [Finset.filter_insert]
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp only [ite_eq_left h1,ite_eq_right h2] at em ⊢
      simp [hi,hp,hn]
      exact ⟨by omega,by linarith only [hr,er],by linarith only [hm,em]⟩
    · simp only [ite_eq_right h1,ite_eq_left h2] at em ⊢
      simp [hi,hp,hn]
      exact ⟨by omega,by linarith only [hr,er],by linarith only [hm,em]⟩

end PEqualNP.Outside.L_lib_18544

theorem PEqualNP.Outside.L_lib_18544 : (
let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v + volt u v ≠ c u) →
  let deg : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).card;
  let dP : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 1)).card;
  let dM : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 2)).card;
  let S1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u1 (c w + volt u w));
  let S2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u2 (c w + volt u w));
  let reDot : Fin n → ℤ := fun u => u1 (c u) * S1 u + 3 * u2 (c u) * S2 u;
  let imDot : Fin n → ℤ := fun u => u1 (c u) * S2 u - u2 (c u) * S1 u;
  (∀ u : Fin n,
    deg u = dP u + dM u ∧
    reDot u + 2 * (deg u : ℤ) = 0 ∧
    imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) ∧
    reDot u * reDot u + 3 * imDot u * imDot u =
      4 * (deg u : ℤ) * (deg u : ℤ) + 12 * ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) ∧
    (deg u % 2 = 1 → imDot u ≠ 0 ∧ 4 ≤ imDot u * imDot u ∧ 12 ≤ 3 * imDot u * imDot u)) ∧
  ((∀ u : Fin n, deg u % 2 = 1) →
    12 * (n : ℤ) ≤ (Finset.univ : Finset (Fin n)).sum (fun u => 3 * imDot u * imDot u))
) := by
  intro u1 u2 n adj volt c valid deg dP dM S1 S2 reDot imDot
  have loc (u : Fin n) :
      deg u = dP u + dM u ∧ reDot u + 2 * (deg u : ℤ) = 0 ∧
      imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) := by
    have h := PEqualNP.Outside.L_lib_18544.moments (c u) (fun w => c w + volt u w)
      (Finset.univ.filter fun w => adj u w = true)
      (fun w hw => valid u w (Finset.mem_filter.mp hw).2)
    simpa only [deg, dP, dM, reDot, imDot, S1, S2, u1, u2,
      PEqualNP.Outside.L_lib_18544.x, PEqualNP.Outside.L_lib_18544.y,
      Finset.filter_filter] using h
  have oddPart (u : Fin n) (odd : deg u % 2 = 1) :
      imDot u ≠ 0 ∧ 4 ≤ imDot u * imDot u ∧ 12 ≤ 3 * imDot u * imDot u := by
    obtain ⟨hc,_,hm⟩ := loc u
    have hn : (dP u : ℤ) ≠ (dM u : ℤ) := by omega
    have ht : imDot u ≤ -2 ∨ 2 ≤ imDot u := by omega
    rcases ht with h | h
    · have hh := mul_nonneg (show 0 ≤ -imDot u - 2 by omega) (show 0 ≤ -imDot u + 2 by omega)
      exact ⟨by omega,by nlinarith,by nlinarith⟩
    · have hh := mul_nonneg (show 0 ≤ imDot u - 2 by omega) (show 0 ≤ imDot u + 2 by omega)
      exact ⟨by omega,by nlinarith,by nlinarith⟩
  constructor
  · intro u
    obtain ⟨hc,hr,hm⟩ := loc u
    refine ⟨hc,hr,hm,?_,oddPart u⟩
    rw [hm, show reDot u = -2 * (deg u : ℤ) by linarith]
    ring
  · intro odd
    simpa [mul_comm 12 (n : ℤ)] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => (12 : ℤ)) (g := fun u => 3 * imDot u * imDot u)
      (fun u _ => (oddPart u (odd u)).2.2))
