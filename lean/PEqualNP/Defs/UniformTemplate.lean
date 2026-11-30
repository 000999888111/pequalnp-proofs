/-!
  The run of a uniform template (notes/strat-eq/contest/uniform-template.md, with the second
  reader's fixings): graphs nonempty, labelled 0..n-1 in order; the clock is the written number of
  rules times n^r rounds; the answer is yes iff the last rule holds of every r-tuple after the last
  round. An r-tuple over n vertices is a number t < n^r (variable a is base-n digit a-1); a relation
  is a bitmask over the n^r tuples; a graph on n vertices is a mask over the pairs u < v, bit
  `pairIdx u v`, so every labelled graph is one mask m < 2^(n(n-1)/2). `rightTo N r T` compares
  T's answer with three-colourability on every graph with 1..N vertices; it is a Bool closed by
  kernel evaluation. `WellFormed r ordered T` is the grammar: variables 1..r, AND/OR/NOT/EXISTS
  of earlier rules, PREV of any rule, the order only when `ordered`, a nonempty list.
-/

namespace PEqualNP.UniformTemplate

inductive Rule where
  | E (a b : Nat)        -- E(x_a, x_b)
  | eq (a b : Nat)       -- x_a = x_b
  | lt (a b : Nat)       -- x_a < x_b   (ordered templates only)
  | and (i k : Nat)      -- W_i AND W_k  (i, k earlier rules of this round, 1-based)
  | or (i k : Nat)       -- W_i OR W_k
  | ex (a i : Nat)       -- EXISTS x_a W_i
  | not (i : Nat)        -- NOT W_i
  | prev (i : Nat)       -- W_i at the end of the previous round (empty before round one)

/-- digit a (1-based) of tuple t in base n -/
def dig (n t a : Nat) : Nat := (t / n ^ (a - 1)) % n

/-- tuple t with digit a replaced by v -/
def setDig (n t a v : Nat) : Nat := t - dig n t a * n ^ (a - 1) + v * n ^ (a - 1)

def pairIdx (u v : Nat) : Nat :=
  let lo := min u v; let hi := max u v; hi * (hi - 1) / 2 + lo

/-- adjacency of the graph with pair mask m (loopless, symmetric by construction) -/
def adj (m u v : Nat) : Bool := u != v && Nat.testBit m (pairIdx u v)

/-- the bitmask of tuples t < N satisfying p -/
def maskOf (N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) 0

def getRel (l : List Nat) (i : Nat) : Nat := l.getD (i - 1) 0

/-- one rule, from this round's earlier relations `cur` and the previous round's `prv` -/
def evalRule (n r m : Nat) (prv cur : List Nat) : Rule → Nat
  | .E a b => maskOf (n ^ r) fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => maskOf (n ^ r) fun t => dig n t a == dig n t b
  | .lt a b => maskOf (n ^ r) fun t => decide (dig n t a < dig n t b)
  | .and i k => getRel cur i &&& getRel cur k
  | .or i k => getRel cur i ||| getRel cur k
  | .not i => (2 ^ (n ^ r) - 1) ^^^ getRel cur i
  | .ex a i => let w := getRel cur i
      maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)
  | .prev i => getRel prv i

/-- one round: the rules in order, each seeing the earlier ones of this round -/
def round (n r m : Nat) (rules : List Rule) (prv : List Nat) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) []

def iter (n r m : Nat) (rules : List Rule) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => iter n r m rules k (round n r m rules s)

/-- the template's answer on the graph with pair mask m on n vertices (the plain run) -/
def answer (n r m : Nat) (rules : List Rule) : Bool :=
  let s := iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)
  getRel s rules.length == 2 ^ (n ^ r) - 1

/-- well formed at width r: variables in 1..r, AND/OR/NOT/EXISTS read earlier rules, PREV any rule;
    `ordered = false` forbids the order -/
def wfAux (r d : Nat) (ordered : Bool) : Nat → List Rule → Bool
  | _, [] => true
  | j, rl :: rest =>
    let v (a : Nat) := decide (1 ≤ a ∧ a ≤ r)
    let e (i : Nat) := decide (1 ≤ i ∧ i ≤ j)
    (match rl with
      | .E a b => v a && v b
      | .eq a b => v a && v b
      | .lt a b => ordered && v a && v b
      | .and i k => e i && e k
      | .or i k => e i && e k
      | .not i => e i
      | .ex a i => v a && e i
      | .prev i => decide (1 ≤ i ∧ i ≤ d)) && wfAux r d ordered (j + 1) rest

def WellFormed (r : Nat) (ordered : Bool) (rules : List Rule) : Bool :=
  !rules.isEmpty && wfAux r rules.length ordered 0 rules

/-- three-colourability of the graph with pair mask m, by all 3^n colourings -/
def threeCol (n m : Nat) : Bool :=
  (List.range (3 ^ n)).any fun c =>
    (List.range n).all fun u => (List.range n).all fun v =>
      !(adj m u v && dig 3 c (u + 1) == dig 3 c (v + 1))

/-- right on every graph with 1..N vertices  -/
def rightTo (N r : Nat) (rules : List Rule) : Bool :=
  (List.range N).all fun k => let n := k + 1
    (List.range (2 ^ (n * (n - 1) / 2))).all fun m => answer n r m rules == threeCol n m

-- sanity: NOT is real at two vertices (no edge: yes; one edge: no)
example : answer 2 2 0 [.E 1 2, .not 1] = true := by decide
example : answer 2 2 1 [.E 1 2, .not 1] = false := by decide
-- sanity: the grammar
example : WellFormed 1 false [.eq 1 2] = false ∧ WellFormed 2 false [.lt 1 2] = false ∧
    WellFormed 2 true [.lt 1 2] = true ∧ WellFormed 2 false [.and 1 1] = false ∧
    WellFormed 2 false [] = false := by decide

end PEqualNP.UniformTemplate
