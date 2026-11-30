import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rank of a three-way tensor, decidable by evaluation (seat-gct-2, for strategy's E13)

A THREE-WAY TENSOR of shape `a × b × c` over a commutative semiring `R` is a function
`Fin a → Fin b → Fin c → R`. It has RANK AT MOST `r` when it is the sum of `r` rank-one tensors
`u t ⊗ v t ⊗ w t`, entry `(i, j, k)` of which is `u t i * v t j * w t k`.

Names:
* `Tensor3 R a b c`: the tensors of shape `a × b × c` over `R`.
* `rankOneSum u v w`: the sum over `t < r` of the rank-one tensors `u t ⊗ v t ⊗ w t`.
* `HasRankLE T r`: some `u, v, w` with `rankOneSum u v w = T`.
* `ofTable p a b c L`: the tensor over `ZMod p` whose entry `(i, j, k)` is entry `i * b * c + j * c + k`
  of the list `L` of naturals, read modulo `p` (0 past the end of `L`).
* `matMulTensor R n`: the tensor of the product of `n × n` matrices, on index sets `Fin (n * n)`, a pair
  `(i, j)` written `i * n + j`: entry `((i, j), (j', k), (k', i'))` is 1 when `j = j'`, `k = k'` and
  `i = i'`, else 0. So its three sides index `A`, `B` and the TRANSPOSE of `C = A B`: the third index is
  `(k, i)` for `C i k`, the usual cyclic convention.

How a statement is proved: a claim `HasRankLE T r` is proved by giving `u, v, w` (for instance read
from lists) and `decide +kernel` on the equality of the two tensors, which is a finite check of
`a * b * c` entries. A claim `¬ HasRankLE T r` over a finite `R` is decidable too, by `decide +kernel`
over all `u, v, w`, but only for very small cases: the search has `|R| ^ (r * (a + b + c))` points.

Caveats a statement must respect:
* The rank depends on `R`: over `ZMod 2` signs disappear, and ranks over different fields differ.
* `ZMod 0` is the integers. `ofTable 0 ...` is therefore a tensor over `ℤ` with nonnegative entries.
* `ofTable` silently reads 0 for indices past the end of `L` and reduces entries modulo `p`, so a
  statement on a table should give a list of length exactly `a * b * c` with entries below `p`.
* `matMulTensor R 0` has shape `0 × 0 × 0` and rank at most 0. For `n ≥ 1` the convention above holds.
-/

namespace PEqualNP.TensorRank

/-- A three-way tensor of shape `a × b × c` with entries in `R`. -/
abbrev Tensor3 (R : Type) (a b c : ℕ) := Fin a → Fin b → Fin c → R

/-- The sum of the `r` rank-one tensors `u t ⊗ v t ⊗ w t`, `t < r`. -/
def rankOneSum {R : Type} [CommSemiring R] {a b c r : ℕ} (u : Fin r → Fin a → R) (v : Fin r → Fin b → R)
    (w : Fin r → Fin c → R) : Tensor3 R a b c :=
  fun i j k => ∑ t : Fin r, u t i * v t j * w t k

/-- `T` is a sum of at most `r` rank-one tensors: its rank over `R` is at most `r`. -/
def HasRankLE {R : Type} [CommSemiring R] {a b c : ℕ} (T : Tensor3 R a b c) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin a → R) (v : Fin r → Fin b → R) (w : Fin r → Fin c → R), rankOneSum u v w = T

/-- The tensor over `ZMod p` whose entry `(i, j, k)` is entry `i * b * c + j * c + k` of `L` (0 past its end). -/
def ofTable (p a b c : ℕ) (L : List ℕ) : Tensor3 (ZMod p) a b c :=
  fun i j k => ((L.getD (i.val * b * c + j.val * c + k.val) 0 : ℕ) : ZMod p)

/-- The `n × n` matrix-product tensor: entry `(i * n + j, j' * n + k, k' * n + i')` is 1 when
`j = j'`, `k = k'`, `i = i'`, else 0. -/
def matMulTensor (R : Type) [CommSemiring R] (n : ℕ) : Tensor3 R (n * n) (n * n) (n * n) :=
  fun x y z => if x.val % n = y.val / n ∧ y.val % n = z.val / n ∧ z.val % n = x.val / n then 1 else 0

end PEqualNP.TensorRank
