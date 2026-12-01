import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.MetaComplexity
import Mathlib.Logic.Equiv.Fin.Basic

namespace NotProfileComposition

abbrev Rule (n : ℕ) := (Fin n → Bool) → Bool

def Proper {n : ℕ} (f : Rule n) : Prop :=
  Monotone f ∧ f (fun _ => false) = false ∧ f (fun _ => true) = true

def Budget {n : ℕ} (f : Rule n) (k s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C ≤ k ∧
    C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x

def compose {a b : ℕ} (h : Rule a) (f : Rule b) : Rule (a * b) :=
  fun x => h (fun i => f (fun j => x (finProdFinEquiv (i, j))))

/-- The one-step row, stated as a proposition awaiting the circuit
    restriction proof. Upper-budget witnesses avoid an infimum convention. -/
def OneStep : Prop :=
  ∀ {a b : ℕ} (h : Rule a) (f : Rule b) (k s : ℕ),
    Proper h → Proper f → Budget (compose h f) (k + 1) s →
    Budget h 0 s ∨ Budget f k s

def width (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => n * width n k

def iterate {n : ℕ} (h : Rule n) : (k : ℕ) → Rule (width n k)
  | 0 => h
  | k + 1 => compose h (iterate h k)

theorem width_eq (n k : ℕ) : width n k = n ^ (k + 1) := by
  induction k with
  | zero => simp [width]
  | succ k ih => simp only [width, ih, pow_succ' n (k+1)]

private theorem proper_compose {a b : ℕ} {h : Rule a} {f : Rule b}
    (oh : Proper h) (ih : Proper f) : Proper (compose h f) := by
  obtain ⟨hm, h0, h1⟩ := oh
  obtain ⟨fm, f0, f1⟩ := ih
  refine ⟨fun _ _ hxy => hm (fun i => fm (fun j => hxy (finProdFinEquiv (i, j)))), ?_, ?_⟩
  · simpa only [compose, f0] using h0
  · simpa only [compose, f1] using h1

theorem proper_iterate {n : ℕ} {h : Rule n} (hp : Proper h) (k : ℕ) :
    Proper (iterate h k) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact proper_compose hp ih

/-- Under the one-step row, any k-NOT budget for k+1 independent layers
    buys an all-monotone circuit of that same size for the base rule. -/
theorem iteration_of_step (step : OneStep) {n : ℕ} (h : Rule n)
    (hp : Proper h) (k s : ℕ) (hb : Budget (iterate h k) k s) : Budget h 0 s := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    obtain outer | inner := step h (iterate h k) k s hp (proper_iterate hp k) hb
    · exact outer
    · exact ih inner

end NotProfileComposition
