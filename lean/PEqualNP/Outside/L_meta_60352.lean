import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60352

open PEqualNP.MetaComplexity

abbrev Perm := Equiv.Perm (Fin 5)
abbrev Instruction (n : ℕ) := Fin n × (Bool → Perm)

def target : Perm :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def first : Perm := Equiv.swap 1 2 * Equiv.swap 3 4
def second : Perm := Equiv.swap 2 3 * Equiv.swap 2 4
def conj (s a : Perm) : Perm := s * a * s⁻¹

set_option maxRecDepth 4000 in
theorem commutator :
    conj first target * conj second target *
      (conj first target)⁻¹ * (conj second target)⁻¹ = target := by
  apply Equiv.Perm.ext
  intro i
  fin_cases i <;> decide +kernel

def run (x : Fin n → Bool) (P : List (Instruction n)) : Perm :=
  (P.map (fun i => i.2 (x i.1))).prod

theorem run_append (x : Fin n → Bool) (P Q : List (Instruction n)) :
    run x (P ++ Q) = run x P * run x Q := by
  simp [run, List.prod_append]

def revalue (s : Perm → Perm) (P : List (Instruction n)) : List (Instruction n) :=
  P.map (fun i => (i.1, s ∘ i.2))

def undo (P : List (Instruction n)) : List (Instruction n) :=
  (revalue Inv.inv P).reverse

theorem run_undo (x : Fin n → Bool) (P : List (Instruction n)) :
    run x (undo P) = (run x P)⁻¹ := by
  induction P with
  | nil => simp [undo, revalue, run]
  | cons i P ih =>
    unfold undo revalue
    rw [List.map_cons, List.reverse_cons]
    change run x (undo P ++ [(i.1, Inv.inv ∘ i.2)]) =
      (i.2 (x i.1) * run x P)⁻¹
    rw [run_append, ih, mul_inv_rev]
    simp [run]

theorem run_conj (x : Fin n → Bool) (s : Perm) (P : List (Instruction n)) :
    run x (revalue (conj s) P) = conj s (run x P) := by
  induction P with
  | nil => simp [run, revalue, conj]
  | cons i P ih =>
    change conj s (i.2 (x i.1)) * run x (revalue (conj s) P) =
      conj s (i.2 (x i.1) * run x P)
    rw [ih]
    unfold conj
    group

def multiplyHead (s : Perm) : List (Instruction n) → List (Instruction n)
  | [] => []
  | i :: P => (i.1, fun b => s * i.2 b) :: P

theorem length_multiplyHead (s : Perm) (P : List (Instruction n)) :
    (multiplyHead s P).length = P.length := by
  cases P <;> rfl

theorem run_multiplyHead (x : Fin n → Bool) (s : Perm) {P : List (Instruction n)}
    (hP : P ≠ []) : run x (multiplyHead s P) = s * run x P := by
  cases P with
  | nil => contradiction
  | cons i P => exact mul_assoc _ _ _

def complement (P : List (Instruction n)) : List (Instruction n) :=
  multiplyHead target (undo P)

theorem length_complement (P : List (Instruction n)) :
    (complement P).length = P.length := by
  simp [complement, length_multiplyHead, undo, revalue]

theorem run_complement (x : Fin n → Bool) {P : List (Instruction n)} (hP : 0 < P.length)
    (b : Bool) (h : run x P = if b then target else 1) :
    run x (complement P) = if !b then target else 1 := by
  have hu : undo P ≠ [] := by
    intro he
    have hl : (undo P).length = 0 := congrArg List.length he
    have hzero : P.length = 0 := by simpa [undo, revalue] using hl
    exact (Nat.ne_of_gt hP) hzero
  rw [complement, run_multiplyHead x target hu, run_undo, h]
  cases b <;> simp

def conjunction (P Q : List (Instruction n)) : List (Instruction n) :=
  let A := revalue (conj first) P
  let B := revalue (conj second) Q
  A ++ B ++ undo A ++ undo B

theorem length_conjunction (P Q : List (Instruction n)) :
    (conjunction P Q).length = 2 * (P.length + Q.length) := by
  simp [conjunction, undo, revalue]
  omega

theorem run_conjunction (x : Fin n → Bool) (P Q : List (Instruction n))
    (a b : Bool) (hP : run x P = if a then target else 1)
    (hQ : run x Q = if b then target else 1) :
    run x (conjunction P Q) = if a && b then target else 1 := by
  simp only [conjunction, run_append, run_undo, run_conj, hP, hQ]
  cases a <;> cases b <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, conj, mul_one, mul_inv_cancel, one_mul, inv_one]
  exact commutator

noncomputable def depth (φ : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ)
    (fun _ _ => 0) (fun _ _ a b => max a b + 1) (fun _ _ a b => max a b + 1) φ

def compile : DMFormula n → List (Instruction n)
  | .lit i b => [(i, fun x => if (if b then x else !x) then target else 1)]
  | .and φ ψ => conjunction (compile φ) (compile ψ)
  | .or φ ψ => complement (conjunction (complement (compile φ)) (complement (compile ψ)))

theorem length_compile_pos (φ : DMFormula n) : 0 < (compile φ).length := by
  induction φ with
  | lit i b => simp [compile]
  | and φ ψ hφ hψ =>
    simp only [compile, length_conjunction]
    omega
  | or φ ψ hφ hψ =>
    simp only [compile, length_complement, length_conjunction]
    omega

theorem length_compile_le (φ : DMFormula n) : (compile φ).length ≤ 4 ^ depth φ := by
  have step (a b u v : ℕ) (ha : a ≤ 4 ^ u) (hb : b ≤ 4 ^ v) :
      2 * (a + b) ≤ 4 ^ (max u v + 1) := by
    have ha' := ha.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (le_max_left u v))
    have hb' := hb.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (le_max_right u v))
    rw [pow_succ]
    omega
  induction φ with
  | lit i b => simp [compile, depth]
  | and φ ψ hφ hψ =>
    simpa only [compile, length_conjunction, depth] using step _ _ _ _ hφ hψ
  | or φ ψ hφ hψ =>
    simpa only [compile, length_complement, length_conjunction, depth] using step _ _ _ _ hφ hψ

theorem run_compile (x : Fin n → Bool) (φ : DMFormula n) :
    run x (compile φ) = if φ.eval x then target else 1 := by
  induction φ with
  | lit i b => simp [compile, run, DMFormula.eval]
  | and φ ψ hφ hψ => exact run_conjunction x _ _ _ _ hφ hψ
  | or φ ψ hφ hψ =>
    have ha := run_complement x (length_compile_pos φ) _ hφ
    have hb := run_complement x (length_compile_pos ψ) _ hψ
    have hc := run_conjunction x _ _ _ _ ha hb
    have hp : 0 < (conjunction (complement (compile φ)) (complement (compile ψ))).length := by
      have hl := length_compile_pos φ
      simp only [length_conjunction, length_complement]
      omega
    change run x (complement _) = if (φ.eval x || ψ.eval x) then target else 1
    rw [run_complement x hp _ hc]
    cases φ.eval x <;> cases ψ.eval x <;> rfl

noncomputable def cycleProgram (φ : DMFormula n) : List (Instruction n) :=
  let P := compile φ
  let i := (P[0]'(length_compile_pos φ)).1
  P ++ List.replicate (4 ^ depth φ - P.length) (i, fun _ => 1) ++
    [(i, fun _ => target⁻¹), (i, fun _ => 1)]

theorem cycleProgram_length (φ : DMFormula n) :
    (cycleProgram φ).length = 4 ^ depth φ + 2 := by
  have h := length_compile_le φ
  simp [cycleProgram]
  omega

theorem run_replicate_one (x : Fin n → Bool) (i : Fin n) (a : ℕ) :
    run x (List.replicate a (i, fun _ => 1)) = 1 := by
  induction a with
  | zero => rfl
  | succ a h =>
    change 1 * run x (List.replicate a (i, fun _ => 1)) = 1
    rw [one_mul, h]

abbrev F := ZMod 2
abbrev Port := Fin 4 → F
abbrev Five := Fin 5 → F

def Q (a : Port) : F := a 0 + a 1 + a 0 * a 1 + a 2 * a 3

def Qpolar (a b : Port) : F := Q (a + b) + Q a + Q b

theorem Q_zero : Q 0 = 0 := by decide

theorem Qpolar_sep : ∀ a : Port, (∀ b : Port, Qpolar a b = 0) → a = 0 := by
  decide +kernel

theorem Qpolar_add : ∀ a b c : Port, Qpolar (a + b) c = Qpolar a c + Qpolar b c := by
  decide +kernel

theorem Qpolar_symm (a b : Port) : Qpolar a b = Qpolar b a := by
  rw [Qpolar, Qpolar, add_comm a b]
  ac_rfl

theorem Qpolar_right_eq {a b : Port} (h : ∀ c : Port, Qpolar c a = Qpolar c b) : a = b := by
  have hadd : a + b = 0 := Qpolar_sep _ (fun c => by
    rw [Qpolar_add, Qpolar_symm a c, Qpolar_symm b c, h, CharTwo.add_self_eq_zero])
  exact (CharTwo.add_eq_zero.mp hadd)

theorem Q_cube_add : ∀ a b c : Port,
    Q (a + b + c) = Q a + Q b + Q c + Q (a + b) + Q (a + c) + Q (b + c) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem Q_cover_zero : ∀ a : Port, Q a = 0 → ∃ b c : Port,
    Q b = 1 ∧ Q c = 1 ∧ Q (a + b + c) = 1 ∧
      Q (b + c) = 1 ∧ Q (a + c) = 1 ∧ Q (a + b) = 1 := by
  decide +kernel

theorem Q_support_max {V : Type*} [AddCommGroup V] [Module F V]
    (P R : V →ₗ[F] Port) (onto : Function.Surjective P)
    (inc : ∀ v, Q (P v) = 1 → Q (R v) = 1) :
    ∀ v, Q (P v) = Q (R v) := by
  intro v
  have casesF : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases casesF (Q (P v)) with h | h
  · obtain ⟨b, c, hb, hc, habc, hbc, hac, hab⟩ := Q_cover_zero _ h
    obtain ⟨u, rfl⟩ := onto b
    obtain ⟨w, rfl⟩ := onto c
    let t := v + u + w
    have twice (a : V) : a + a = 0 := by
      have he : (1 + 1 : F) = 0 := by decide
      simpa [add_smul] using congrArg (fun z : F => z • a) he
    have hsum : u + w + t = v := by
      dsimp [t]
      rw [show u + w + (v + u + w) = v + ((u + u) + (w + w)) by ac_rfl]
      simp [twice]
    have hut : u + t = v + w := by
      dsimp [t]
      rw [show u + (v + u + w) = v + w + (u + u) by ac_rfl]
      simp [twice]
    have hwt : w + t = v + u := by
      dsimp [t]
      rw [show w + (v + u + w) = v + u + (w + w) by ac_rfl]
      simp [twice]
    have hQ := Q_cube_add (R u) (R w) (R t)
    simp only [← map_add, hsum, hut, hwt] at hQ
    rw [inc u hb, inc w hc, inc t (by simpa [t] using habc),
      inc (u+w) (by simpa using hbc), inc (v+w) (by simpa using hac),
      inc (v+u) (by simpa using hab)] at hQ
    have hzero : (1 + 1 + 1 + 1 + 1 + 1 : F) = 0 := by decide
    rw [hzero] at hQ
    exact h.trans hQ.symm
  · exact h.trans (inc v h).symm

def even (x : Five) : Prop := (∑ i, x i) = 0

def toFive (x : Port) : Five := ![x 0 + x 1 + x 2 + x 3, x 0 + x 2 + x 3,
  x 1 + x 2 + x 3, x 3, x 2]

def fromFive (x : Five) : Port := ![x 1 + x 3 + x 4, x 2 + x 3 + x 4, x 4, x 3]

theorem toFive_add (a b : Port) : toFive (a + b) = toFive a + toFive b := by
  ext i
  fin_cases i <;> simp [toFive] <;> ring

theorem fromFive_add (a b : Five) : fromFive (a + b) = fromFive a + fromFive b := by
  ext i
  fin_cases i <;> simp [fromFive] <;> ring

theorem toFive_smul (a : F) (x : Port) : toFive (a • x) = a • toFive x := by
  ext i
  fin_cases i <;> simp [toFive] <;> ring

theorem fromFive_smul (a : F) (x : Five) : fromFive (a • x) = a • fromFive x := by
  ext i
  fin_cases i <;> simp [fromFive] <;> ring

theorem toFive_even : ∀ x : Port, even (toFive x) := by
  unfold even
  decide +kernel

theorem from_to : ∀ x : Port, fromFive (toFive x) = x := by
  decide +kernel

theorem to_from : ∀ x : Five, even x → toFive (fromFive x) = x := by
  unfold even
  decide +kernel

def weight (x : Five) : ℕ := (Finset.univ.filter fun i => x i = 1).card

theorem Q_weight : ∀ x : Port, Q x = if weight (toFive x) = 2 then 1 else 0 := by
  decide +kernel

def shuffle (p : Equiv.Perm (Fin 5)) (x : Five) : Five := fun i => x (p⁻¹ i)

theorem shuffle_mul (p q : Equiv.Perm (Fin 5)) (x : Five) :
    shuffle (p * q) x = shuffle p (shuffle q x) := by
  ext i
  simp [shuffle, mul_inv_rev, Equiv.Perm.mul_apply]

theorem shuffle_even (p : Equiv.Perm (Fin 5)) {x : Five} (h : even x) :
    even (shuffle p x) := by
  unfold even at *
  simpa [shuffle] using (Equiv.sum_comp p⁻¹ x).trans h

theorem shuffle_weight (p : Equiv.Perm (Fin 5)) (x : Five) :
    weight (shuffle p x) = weight x := by
  unfold weight
  apply Finset.card_bij (fun i _ => p⁻¹ i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · simp
  · intro j hj
    refine ⟨p j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [shuffle] using hj

def action (p : Equiv.Perm (Fin 5)) : Port →ₗ[F] Port where
  toFun x := fromFive (shuffle p (toFive x))
  map_add' a b := by rw [toFive_add]; exact fromFive_add _ _
  map_smul' a x := by rw [toFive_smul]; exact fromFive_smul _ _

theorem action_one : action 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact from_to x

theorem action_mul (p q : Equiv.Perm (Fin 5)) :
    action (p*q) = (action p).comp (action q) := by
  apply LinearMap.ext
  intro x
  change fromFive (shuffle (p*q) (toFive x)) =
    fromFive (shuffle p (toFive (fromFive (shuffle q (toFive x)))))
  rw [shuffle_mul, to_from _ (shuffle_even q (toFive_even x))]

theorem action_Q (p : Equiv.Perm (Fin 5)) (x : Port) : Q (action p x) = Q x := by
  rw [Q_weight (action p x), Q_weight x]
  change (if weight (toFive (fromFive (shuffle p (toFive x)))) = 2 then 1 else 0) =
    if weight (toFive x) = 2 then 1 else 0
  rw [to_from _ (shuffle_even p (toFive_even x)), shuffle_weight]

theorem action_surj (p : Equiv.Perm (Fin 5)) : Function.Surjective (action p) := by
  intro x
  refine ⟨action p⁻¹ x, ?_⟩
  change (action p ∘ₗ action p⁻¹) x = x
  rw [← action_mul, mul_inv_cancel, action_one]
  rfl


open Fin.NatCast

def prefixProduct {G : Type*} [Monoid G] (σ : Fin m → G) (i : ℕ) : G :=
  ((List.ofFn σ).take i).prod

theorem prefixProduct_step {G : Type*} [Monoid G] (σ : Fin m → G) (i : Fin m) :
    prefixProduct σ (i.val + 1) = prefixProduct σ i.val * σ i := by
  unfold prefixProduct
  rw [List.take_succ_eq_append_getElem (by simp), List.prod_append]
  simp

theorem prefixProduct_end {G : Type*} [Monoid G] (σ : Fin m → G) :
    prefixProduct σ m = (List.ofFn σ).prod := by
  unfold prefixProduct
  rw [List.take_of_length_le (by simp)]

theorem fin_add_one_val {m : ℕ} [NeZero m] (i : Fin m) :
    (i + 1).val = (i.val + 1) % m := by
  rw [Fin.add_def]
  change (i.val + 1 % m) % m = _
  simp [Nat.add_mod_mod]

theorem walk_product {G : Type*} [Monoid G] [NeZero m] (σ frames : Fin m → G)
    (h : ∀ i, frames (i+1) = frames i * σ i) :
    frames 0 = frames 0 * (List.ofFn σ).prod := by
  have walk (i : ℕ) (hi : i ≤ m) :
      frames (i : Fin m) = frames 0 * prefixProduct σ i := by
    induction i with
    | zero => simp [prefixProduct]
    | succ i ih =>
      have hi' : i < m := by omega
      have ih' := ih (by omega)
      rw [Nat.cast_succ, h, ih', Fin.natCast_eq_mk hi', prefixProduct_step σ ⟨i, hi'⟩, mul_assoc]
  simpa [prefixProduct_end] using walk m le_rfl

theorem frames_closed {G : Type*} [Monoid G] [NeZero m] (σ : Fin m → G)
    (h : (List.ofFn σ).prod = 1) :
    ∃ frames : Fin m → G, ∀ i, frames (i+1) = frames i * σ i := by
  refine ⟨fun i => prefixProduct σ i.val, fun i => ?_⟩
  change prefixProduct σ (i + 1).val = prefixProduct σ i.val * σ i
  rw [fin_add_one_val, ← prefixProduct_step]
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = m := by omega
    rw [he, prefixProduct_end, h, Nat.mod_self]
    simp [prefixProduct]

theorem frames_open {G : Type*} [Monoid G] [NeZero m] (σ : Fin m → G) (missing : Fin m) :
    ∃ frames : Fin m → G, ∀ i, i ≠ missing → frames (i+1) = frames i * σ i := by
  let start := missing + 1
  let shift : Fin m → G := fun i => σ (i + start)
  refine ⟨fun i => prefixProduct shift (i-start).val, fun i hi => ?_⟩
  have hs : (i + 1) - start = (i - start) + 1 := by abel
  have hlt : (i - start).val + 1 < m := by
    by_contra! hge
    have he : (i - start).val + 1 = m := by omega
    have hz : (i - start) + 1 = 0 := by
      apply Fin.ext
      simp [fin_add_one_val, he]
    apply hi
    have hz' : (i + 1) - (missing + 1) = 0 := by
      change (i + 1) - start = 0
      rwa [hs]
    exact add_right_cancel (sub_eq_zero.mp hz')
  change prefixProduct shift ((i + 1) - start).val =
    prefixProduct shift (i - start).val * σ i
  rw [hs, fin_add_one_val, Nat.mod_eq_of_lt hlt, prefixProduct_step]
  simp [shift]


def flattenPorts (m : ℕ) : (Fin m → Port) ≃ₗ[F] (Fin (m*4) → F) where
  toFun v i := v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v i j := v (finProdFinEquiv (i,j))
  left_inv v := by ext i j; simp
  right_inv v := by
    funext i
    change v (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)) = v i
    rw [Prod.eta, Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def placePorts {K : Type*} [AddCommGroup K] [Module F K]
    [FiniteDimensional F K] (m : ℕ) (h : 4 * m ≤ Module.finrank F K) :
    (Fin m → Port) →ₗ[F] K :=
  let h' : m * 4 ≤ Module.finrank F K := by simpa [Nat.mul_comm] using h
  let e := Classical.choose (exists_linearIndependent_of_le_finrank h')
  (Fintype.linearCombination F e).comp (flattenPorts m).toLinearMap

theorem placePorts_injective {K : Type*} [AddCommGroup K] [Module F K]
    [FiniteDimensional F K] (m : ℕ) (h : 4 * m ≤ Module.finrank F K) :
    Function.Injective (placePorts (K := K) m h) := by
  have h' : m * 4 ≤ Module.finrank F K := by simpa [Nat.mul_comm] using h
  unfold placePorts
  exact (Classical.choose_spec (exists_linearIndependent_of_le_finrank h')).fintypeLinearCombination_injective.comp
    (flattenPorts m).injective

def portPut (i : Fin m) : Port →ₗ[F] (Fin m → Port) :=
  LinearMap.single F (fun _ : Fin m => Port) i

theorem portPut_same (i : Fin m) (a : Port) : portPut i a i = a := by
  simp [portPut]

theorem portPut_other (i j : Fin m) (h : j ≠ i) (a : Port) : portPut i a j = 0 := by
  change Pi.single (M := fun _ : Fin m => Port) i a j = 0
  simp [Pi.single, h]

def portMap {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (i : Fin m) : Port →ₗ[F] K :=
  E.comp (portPut i)

def portSpace {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (i : Fin m) : Submodule F K :=
  (portMap E i).range

theorem portSpace_dim {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (inj : Function.Injective E) (i : Fin m) :
    Module.finrank F (portSpace E i) = 4 := by
  have hp : Function.Injective (portPut i) := fun a b h =>
    ((portPut_same i a).symm.trans (congrFun h i)).trans (portPut_same i b)
  unfold portSpace
  rw [LinearMap.finrank_range_of_inj (f := portMap E i) (inj.comp hp)]
  simp [Port, Module.finrank_fintype_fun_eq_card]

theorem portSpace_sup {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) :
    (⨆ i, portSpace E i) = E.range := by
  conv_lhs =>
    congr
    ext i
    rw [portSpace, portMap, LinearMap.range_comp]
  rw [← Submodule.map_iSup]
  change Submodule.map E (⨆ i, (LinearMap.single F (fun _ => Port) i).range) = E.range
  rw [LinearMap.iSup_range_single, Submodule.map_top]

theorem portSpace_total_dim {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (inj : Function.Injective E) :
    Module.finrank F (⨆ i, portSpace E i : Submodule F K) = 4*m := by
  rw [portSpace_sup, LinearMap.finrank_range_of_inj inj, (flattenPorts m).finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card, Nat.mul_comm]

def edgeProfile {K : Type*} [AddCommGroup K] [Module F K]
    (D : K →ₗ[F] (Fin m → Port)) (i j : Fin m) (p : Equiv.Perm (Fin 5)) (w : K) : F :=
  Q (D w i + action p (D w j))

theorem edgeProfile_pair {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (D : K →ₗ[F] (Fin m → Port))
    (hD : Function.LeftInverse D E) {i j : Fin m} (hne : i ≠ j)
    (p : Equiv.Perm (Fin 5)) (a b : Port) :
    edgeProfile D i j p (portMap E i a + portMap E j b) = Q (a + action p b) := by
  unfold edgeProfile
  change Q (D (E (portPut i a) + E (portPut j b)) i +
    action p (D (E (portPut i a) + E (portPut j b)) j)) = _
  rw [← map_add, hD]
  simp [portPut_same, portPut_other, hne, hne.symm]

theorem portIso {L : Port →ₗ[F] Port} (h : ∀ a, Q (L a) = Q a) : Function.Bijective L := by
  have hin : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro a ha
    have hzero := LinearMap.mem_ker.mp ha
    apply Qpolar_sep
    intro b
    rw [← show Qpolar (L a) (L b) = Qpolar a b by
      simp only [Qpolar, ← map_add, h]]
    have twice : Q (L b) + Q (L b) = 0 := CharTwo.add_self_eq_zero _
    simpa [Qpolar, hzero, Q_zero] using twice
  exact ⟨hin, Finite.surjective_of_injective hin⟩

theorem edge_transition
    (U V : Port →ₗ[F] Port) (p : Equiv.Perm (Fin 5))
    (h : ∀ a b, Q (U a + V b) = Q (a + action p b)) :
    Function.Bijective U ∧ V = U ∘ₗ action p := by
  have hU (a) : Q (U a) = Q a := by simpa using h a 0
  have hV (b) : Q (V b) = Q b := by simpa [action_Q] using h 0 b
  have hUi := portIso hU
  refine ⟨hUi, ?_⟩
  apply LinearMap.ext
  intro b
  apply Qpolar_right_eq
  intro w
  obtain ⟨a, rfl⟩ := hUi.2 w
  change Qpolar (U a) (V b) = Qpolar (U a) (U (action p b))
  simp only [Qpolar, h, ← map_add U, hU, hV, action_Q]

theorem profile_for_frames {m : ℕ} {K : Type*} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (D : K →ₗ[F] (Fin m → Port))
    (hD : Function.LeftInverse D E) (frames : Fin m → Equiv.Perm (Fin 5)) :
    ∃ R : K →ₗ[F] Port,
      (∀ i a, R (portMap E i a) = action (frames i) a) ∧
      ∀ i j, i ≠ j → ∀ p, frames j = frames i * p →
      ∀ w ∈ portSpace E i ⊔ portSpace E j, Q (R w) = edgeProfile D i j p w := by
  let R₀ : (Fin m → Port) →ₗ[F] Port :=
    ∑ i, (action (frames i)).comp (LinearMap.proj i)
  let R := R₀.comp D
  have hR (i : Fin m) (a : Port) : R (portMap E i a) = action (frames i) a := by
    change R₀ (D (E (portPut i a))) = _
    rw [hD]
    simp only [R₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · rw [portPut_same]
    · intro j _ hji
      rw [portPut_other i j hji, map_zero]
    · simp
  refine ⟨R, hR, ?_⟩
  intro i j hne p hfr w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  rw [edgeProfile_pair E D hD hne p, map_add, hR, hR, hfr, action_mul]
  change Q (action (frames i) a + action (frames i) (action p b)) = _
  rw [← map_add, action_Q]

private abbrev I := Fin 1 × Fin 2
private def e0 : I := (0, 0)
private def e1 : I := (0, 1)


private def pairEquiv : Fin 2 ≃ ↥({e0, e1} : Finset I) where
  toFun i := ⟨(0, i), by fin_cases i <;> simp [e0, e1]⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (Fin.fin_one_eq_zero x.val.1).symm
    · rfl


private theorem minor_sum_one (H : Matrix I I (ZMod 2)) :
    (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
      H e0 e0 + H e1 e1 + H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0 := by
  have hp : ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) =
      ({ {e0}, {e1}, {e0, e1} } : Finset (Finset I)) := by decide
  rw [hp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (H.submatrix (fun i : ↥({e0} : Finset I) => i.val)
        (fun j : ↥({e0} : Finset I) => j.val)).det = H e0 e0 := by
    have hdef : (default : ↥({e0} : Finset I)).val = e0 := by
      exact Finset.mem_singleton.mp (default : ↥({e0} : Finset I)).property
    rw [Matrix.det_unique]
    simp [hdef]
  have h1 : (H.submatrix (fun i : ↥({e1} : Finset I) => i.val)
        (fun j : ↥({e1} : Finset I) => j.val)).det = H e1 e1 := by
    have hdef : (default : ↥({e1} : Finset I)).val = e1 := by
      exact Finset.mem_singleton.mp (default : ↥({e1} : Finset I)).property
    rw [Matrix.det_unique]
    simp [hdef]
  have h2 : (H.submatrix (fun i : ↥({e0, e1} : Finset I) => i.val)
        (fun j : ↥({e0, e1} : Finset I) => j.val)).det =
      H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0 := by
    rw [← Matrix.det_submatrix_equiv_self pairEquiv]
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    change H e0 e0 * H e1 e1 - H e0 e1 * H e1 e0 = _
    have hz : ∀ a : ZMod 2, -a = a := by intro a; revert a; decide
    rw [sub_eq_add_neg, hz]
  rw [h0, h1, h2]
  ring

private def qMat (H : Matrix I I (ZMod 2)) : ZMod 2 :=
  H e0 e0 + H e1 e1 + H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0


private def Fits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

private def Serves {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) : Prop :=
  let k := Module.finrank (ZMod 2) K
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    Fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      Fits n n 1 (fun _ => residual T S z) (k/2)

private theorem donor_s1_bridge (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1) (Y : Finset K) (hY : (0 : K) ∉ Y) :
    Serves basis bit Y ↔ ∃ (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Y, qMat (fun i j => f i (z⁻¹ * u j)) = 1 := by
  have hd := PEqualNP.Outside.L_meta_29768 K (Module.finrank (ZMod 2) K)
    basis bit hbit odd 1 Y hY
  have hbit_ne : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by
    intro a; revert a; decide
  constructor
  · intro hs
    obtain ⟨u, f, huf⟩ := hd.mp hs
    refine ⟨u, f, ?_⟩
    intro z hz
    obtain ⟨U, hUn, hnz⟩ := huf z hz
    have hU : U = ({0} : Finset (Fin 1)) := by
      obtain ⟨i, hi⟩ := hUn
      have h0 : 0 ∈ U := by simpa [Fin.fin_one_eq_zero i] using hi
      ext j
      fin_cases j
      simp [h0]
    subst U
    change (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (Matrix.of fun i j => f i (z⁻¹ * u j))
        (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0 at hnz
    rw [minor_sum_one] at hnz
    exact (hbit_ne _).mp hnz
  · rintro ⟨u, f, huf⟩
    apply hd.mpr
    refine ⟨u, f, ?_⟩
    intro z hz
    refine ⟨{0}, by simp, ?_⟩
    change (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (Matrix.of fun i j => f i (z⁻¹ * u j))
        (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0
    rw [minor_sum_one]
    exact (hbit_ne _).mpr (huf z hz)

private def Maximal {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (S : Finset K) : Prop :=
  (0 : K) ∉ S ∧ Serves basis bit S ∧
    ∀ z : K, z ≠ 0 → z ∉ S → ¬ Serves basis bit (insert z S)

private def Labels {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (S : Finset K) : Prop :=
  ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S


private def quad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)) (w : K) : ZMod 2 :=
  qMat (Matrix.of fun i j => f i (w * u j))

private theorem quad_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)) : quad u f 0 = 0 := by
  simp [quad, qMat, e0, e1]

private theorem maximal_support {K : Type} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1) (S : Finset K)
    (hmax : Maximal basis bit S)
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2))
    (hwit : ∀ z ∈ S, quad u f z⁻¹ = 1) :
    ∀ z : K, z ∈ S ↔ z ≠ 0 ∧ quad u f z⁻¹ = 1 := by
  intro z
  constructor
  · intro hz
    exact ⟨fun heq => hmax.1 (heq ▸ hz), hwit z hz⟩
  · rintro ⟨hz0, hzq⟩
    by_contra hn
    have hzero : (0 : K) ∉ insert z S := by
      intro h0
      rcases Finset.mem_insert.mp h0 with heq | hs
      · exact hz0 heq.symm
      · exact hmax.1 hs
    have hnew : Serves basis bit (insert z S) :=
      (donor_s1_bridge K basis bit hbit odd (insert z S) hzero).mpr
        ⟨u, f, by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact hzq
          · exact hwit y hyS⟩
    exact (hmax.2.2 z hz0 hn) hnew


private theorem card_bound (d k : ℕ) (hd : 2 * d + 4 ≤ k) :
    2 ^ (2 * d) + 2 < 2 ^ k := by
  have hp : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have hstep : 2 ^ (2 * d + 4) = (2 ^ (2 * d)) * 16 := by
    rw [pow_add]
    norm_num
  have hmono : 2 ^ (2 * d + 4) ≤ 2 ^ k :=
    pow_le_pow_right₀ (by norm_num) hd
  rw [hstep] at hmono
  omega

private theorem ratio_avoidance (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (hdim : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧
      ∀ (x y : V), x.val = t * y.val → x = 0 ∧ y = 0 := by
  let : Finite K := Module.finite_of_finite (ZMod 2)
  let : Fintype K := Fintype.ofFinite K
  let : Fintype V := Fintype.ofFinite V
  let T : Finset K := (Finset.univ : Finset (V × V)).image
    (fun xy => xy.1.val / xy.2.val)
  let bad : Finset K := T ∪ {0, 1}
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := V))
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := K))
  have hT : T.card ≤ (Fintype.card V) ^ 2 := by
    calc T.card ≤ (Finset.univ : Finset (V × V)).card := Finset.card_image_le
      _ = (Fintype.card V) ^ 2 := by simp [Fintype.card_prod, pow_two]
  have hbad : bad.card ≤ (Fintype.card V) ^ 2 + 2 := by
    calc bad.card ≤ T.card + ({0, 1} : Finset K).card := Finset.card_union_le _ _
      _ ≤ (Fintype.card V) ^ 2 + 2 := Nat.add_le_add hT (by simp)
  have hstrict : bad.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hcardK]
    calc bad.card ≤ (Fintype.card V) ^ 2 + 2 := hbad
      _ = 2 ^ (2 * Module.finrank (ZMod 2) V) + 2 := by
        rw [hcardV, ← pow_mul]
        rw [Nat.mul_comm (Module.finrank (ZMod 2) V) 2]
      _ < 2 ^ Module.finrank (ZMod 2) K := card_bound _ _ hdim
  obtain ⟨t, _, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  have htT : t ∉ T := fun h => htnot (Finset.mem_union.mpr (Or.inl h))
  have htzero : t ≠ 0 := by
    intro heq
    exact htnot (Finset.mem_union.mpr (Or.inr (by simp [heq])))
  have htone : t ≠ 1 := by
    intro heq
    exact htnot (Finset.mem_union.mpr (Or.inr (by simp [heq])))
  refine ⟨t, htzero, htone, ?_⟩
  intro x y hxy
  by_cases hy : y = 0
  · refine ⟨?_, hy⟩
    apply Subtype.ext
    simpa [hy] using hxy
  · have hyval : y.val ≠ 0 := fun h => hy (Subtype.ext h)
    have heq : x.val / y.val = t := by
      rw [hxy]
      simp [div_eq_mul_inv, hyval]
    have hmem : t ∈ T := Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, heq⟩
    exact False.elim (htT hmem)

private theorem extend_pair (K : Type) [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (t : K)
    (ht : ∀ (x y : V), x.val = t * y.val → x = 0 ∧ y = 0)
    (A B : V →ₗ[ZMod 2] ZMod 2) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2,
      ∀ x y : V, f (x.val + t * y.val) = A x + B y := by
  let emb : V × V →ₗ[ZMod 2] K :=
    LinearMap.coprod V.subtype ((LinearMap.mulLeft (ZMod 2) t).comp V.subtype)
  have hemb (x y : V) : emb (x, y) = x.val + t * y.val := by
    simp [emb, LinearMap.coprod_apply]
  have hinj : Function.Injective emb := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro xy hxy
    have hzero : emb xy = 0 := LinearMap.mem_ker.mp hxy
    rcases xy with ⟨x, y⟩
    rw [hemb] at hzero
    have hneg : x.val = -(t * y.val) := eq_neg_of_add_eq_zero_left hzero
    have hrel : x.val = t * (-y).val := by simpa [mul_neg] using hneg
    obtain ⟨hx, hny⟩ := ht x (-y) hrel
    have hy : y = 0 := by simpa using hny
    simp [hx, hy]
  obtain ⟨g, hg⟩ := emb.exists_leftInverse_of_injective ((LinearMap.ker_eq_bot).mpr hinj)
  refine ⟨(LinearMap.coprod A B).comp g, ?_⟩
  intro x y
  have hcomp : g (emb (x, y)) = (x, y) := by
    have hh := LinearMap.congr_fun hg (x, y)
    simpa using hh
  calc
    ((LinearMap.coprod A B).comp g) (x.val + t * y.val) =
        (LinearMap.coprod A B) (g (emb (x, y))) := by rw [hemb]; rfl
    _ = A x + B y := by rw [hcomp]; rfl



def physicalProfile {K : Type} [Field K] [Algebra F K]
    (u : I → K) (f : I → (K →ₗ[F] F)) : K →ₗ[F] Port :=
  LinearMap.pi ![
    (f e0).comp (LinearMap.mulLeft F (u e0)),
    (f e1).comp (LinearMap.mulLeft F (u e1)),
    (f e0).comp (LinearMap.mulLeft F (u e1)),
    (f e1).comp (LinearMap.mulLeft F (u e0))]

theorem physical_q {K : Type} [Field K] [Algebra F K]
    (u : I → K) (f : I → (K →ₗ[F] F)) (w : K) :
    Q (physicalProfile u f w) = quad u f w := by
  simp [physicalProfile, Q, quad, qMat, mul_comm w]

theorem physical_on {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] (V : Submodule F K)
    (hdim : 2 * Module.finrank F V + 4 ≤ Module.finrank F K) (R : K →ₗ[F] Port) :
    ∃ (u : I → K) (f : I → (K →ₗ[F] F)),
      ∀ w ∈ V, physicalProfile u f w = R w := by
  obtain ⟨t, _, _, ht⟩ := ratio_avoidance K V hdim
  let A (i : Fin 4) : V →ₗ[F] F :=
    (LinearMap.proj i).comp (R.comp V.subtype)
  obtain ⟨f₀, h₀⟩ := extend_pair K V t ht (A 0) (A 2)
  obtain ⟨f₁, h₁⟩ := extend_pair K V t ht (A 3) (A 1)
  let u : I → K := fun i => ![1,t] i.2
  let f : I → (K →ₗ[F] F) := fun i => ![f₀,f₁] i.2
  refine ⟨u, f, fun w hw => ?_⟩
  let v : V := ⟨w, hw⟩
  have h00 := h₀ v 0
  have h02 := h₀ 0 v
  have h13 := h₁ v 0
  have h11 := h₁ 0 v
  funext i
  fin_cases i
  · simpa [physicalProfile, u, f, e0, e1, A, v] using h00
  · simpa [physicalProfile, u, f, e0, e1, A, v] using h11
  · simpa [physicalProfile, u, f, e0, e1, A, v] using h02
  · simpa [physicalProfile, u, f, e0, e1, A, v] using h13

theorem profile_of_maximal {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (S : Finset K) (hmax : Maximal basis bit S) :
    ∃ R : K →ₗ[F] Port, ∀ w : K, Q (R w) = 1 ↔ w⁻¹ ∈ S := by
  obtain ⟨u, f, huf⟩ := (donor_s1_bridge K basis bit hbit odd S hmax.1).mp hmax.2.1
  have hmem := maximal_support basis bit hbit odd S hmax u f huf
  refine ⟨physicalProfile u f, fun w => ?_⟩
  rw [physical_q, hmem, inv_inv]
  simp only [ne_eq, inv_eq_zero]
  exact ⟨fun h => ⟨fun hz => by simp [hz, quad_zero] at h, h⟩, And.right⟩

theorem maximal_of_profile {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (u : I → K) (f : I → (K →ₗ[F] F)) (honto : Function.Surjective (physicalProfile u f)) :
    ∃ S : Finset K, Maximal basis bit S ∧ ∀ w : K, Q (physicalProfile u f w) = 1 ↔ w⁻¹ ∈ S := by
  let : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let R := physicalProfile u f
  let S : Finset K := Finset.univ.filter (fun z => Q (R z⁻¹) = 1)
  have memS (z : K) : z ∈ S ↔ Q (R z⁻¹) = 1 := by simp [S]
  have h0 : (0 : K) ∉ S := by simp [memS, Q_zero]
  refine ⟨S, ⟨h0, ?_, ?_⟩, fun w => by simp [memS, R]⟩
  · apply (donor_s1_bridge K basis bit hbit odd S h0).mpr
    exact ⟨u, f, fun z hz => (physical_q u f z⁻¹).symm.trans ((memS z).mp hz)⟩
  intro z hz hnot hex
  have h0' : (0 : K) ∉ insert z S := by simp [hz.symm, h0]
  obtain ⟨u', f', hp⟩ := (donor_s1_bridge K basis bit hbit odd (insert z S) h0').mp hex
  let R' := physicalProfile u' f'
  have inc (w : K) (hw : Q (R w) = 1) : Q (R' w) = 1 := by
    have hmem : w⁻¹ ∈ S := (memS _).mpr (by simpa using hw)
    have he := hp w⁻¹ (Finset.mem_insert_of_mem hmem)
    rw [inv_inv] at he
    exact (physical_q _ _ _).trans he
  have he := Q_support_max R R' honto inc z⁻¹
  apply hnot
  apply (memS z).mpr
  exact he.trans ((physical_q u' f' z⁻¹).trans (hp z (Finset.mem_insert_self _ _)))


def actionHom : Perm →* Module.End F Port where
  toFun := action
  map_one' := action_one
  map_mul' := action_mul

theorem target_inv_action_ne_one : action target⁻¹ ≠ 1 := by
  intro he
  have h := congrArg (fun f : Module.End F Port => f ![1,0,0,0] 1) he
  have hn : action target⁻¹ ![1,0,0,0] 1 ≠ (1 : Module.End F Port) ![1,0,0,0] 1 := by
    decide +kernel
  exact hn h

noncomputable def instructionAt (φ : DMFormula n) (i : Fin (4 ^ depth φ + 2)) : Instruction n :=
  (cycleProgram φ)[i.val]'(by rw [cycleProgram_length]; exact i.isLt)

def programPerm {n m : ℕ} (I : Fin m → Instruction n) (x : Fin n → Bool) (i : Fin m) : Perm :=
  (I i).2 (x (I i).1)

theorem product_instructionAt (φ : DMFormula n) (x : Fin n → Bool) :
    (List.ofFn (programPerm (instructionAt φ) x)).prod =
      (if φ.eval x then target else 1) * target⁻¹ := by
  have he : List.ofFn (programPerm (instructionAt φ) x) =
      (cycleProgram φ).map (fun i => i.2 (x i.1)) := by
    apply List.ext_getElem
    · simp [cycleProgram_length]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
  rw [he]
  change run x (cycleProgram φ) = _
  simp only [cycleProgram, run_append, run_replicate_one, mul_one, run_compile]
  rfl

theorem cycle_indices_ne {m : ℕ} [NeZero m] (hm : 1 < m) (i : Fin m) : i ≠ i+1 := by
  intro h
  have he : 0 = (1 : Fin m) := add_left_cancel (show i + 0 = i + 1 by simpa using h)
  have hv := congrArg Fin.val he
  simp [Nat.mod_eq_of_lt hm] at hv

theorem realize_frames {m : ℕ} [NeZero m]
    {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (E : (Fin m → Port) →ₗ[F] K) (D : K →ₗ[F] (Fin m → Port))
    (inj : Function.Injective E) (hD : Function.LeftInverse D E)
    (hdim : 8*m+4 ≤ Module.finrank F K) (hm : 1 < m)
    (σ frames : Fin m → Perm) (good : Fin m → Prop)
    (hframes : ∀ i, good i → frames (i+1) = frames i * σ i) :
    ∃ S : Finset K, Maximal basis bit S ∧ ∀ i, good i →
      Labels (portSpace E i ⊔ portSpace E (i+1)) (edgeProfile D i (i+1) (σ i)) S := by
  obtain ⟨R, hR, hedge⟩ := profile_for_frames E D hD frames
  let W := E.range
  have hW : 2 * Module.finrank F W + 4 ≤ Module.finrank F K := by
    change 2 * Module.finrank F E.range + 4 ≤ _
    rw [← portSpace_sup, portSpace_total_dim E inj]
    omega
  have eachPort (i : Fin m) : portSpace E i ≤ W := by
    rintro _ ⟨a, rfl⟩
    exact ⟨portPut i a, rfl⟩
  obtain ⟨u, f, hphysical⟩ := physical_on W hW R
  have honto : Function.Surjective (physicalProfile u f) := by
    intro b
    obtain ⟨a, ha⟩ := action_surj (frames 0) b
    refine ⟨portMap E 0 a, ?_⟩
    rw [hphysical _ (eachPort 0 ⟨a, rfl⟩), hR, ha]
  obtain ⟨S, hmax, hmem⟩ := maximal_of_profile basis bit hbit odd u f honto
  refine ⟨S, hmax, fun i hi w hw => ?_⟩
  have hwW : w ∈ W := (sup_le (eachPort i) (eachPort (i+1))) hw
  have hq := hedge i (i+1) (cycle_indices_ne hm i) (σ i) (hframes i hi) w hw
  rw [← hq, ← hphysical w hwW, hmem]

theorem force_cycle {m : ℕ} [NeZero m]
    {K : Type} [AddCommGroup K] [Module F K]
    (E : (Fin m → Port) →ₗ[F] K) (D : K →ₗ[F] (Fin m → Port))
    (hD : Function.LeftInverse D E) (hm : 1 < m) (σ : Fin m → Perm) (R : K →ₗ[F] Port)
    (hR : ∀ i, ∀ w ∈ portSpace E i ⊔ portSpace E (i+1),
      Q (R w) = edgeProfile D i (i+1) (σ i) w) :
    action ((List.ofFn σ).prod) = 1 := by
  let frames (i : Fin m) : Module.End F Port := R.comp (portMap E i)
  have step (i : Fin m) :
      Function.Bijective (frames i) ∧ frames (i+1) = frames i * actionHom (σ i) := by
    apply edge_transition (frames i) (frames (i+1)) (σ i)
    intro a b
    have hmem : portMap E i a + portMap E (i+1) b ∈ portSpace E i ⊔ portSpace E (i+1) :=
      Submodule.mem_sup.mpr ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have h := hR i _ hmem
    rw [edgeProfile_pair E D hD (cycle_indices_ne hm i), map_add] at h
    exact h
  have he := walk_product (fun i => actionHom (σ i)) frames (fun i => (step i).2)
  have hprod : (List.ofFn (fun i => actionHom (σ i))).prod = actionHom ((List.ofFn σ).prod) := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [hprod] at he
  apply LinearMap.ext
  intro a
  apply (step 0).1.1
  exact (LinearMap.congr_fun he a).symm

theorem cycle_fragments {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1) (φ : DMFormula n) :
    let m := 4 ^ depth φ + 2
    8*m+4 ≤ Module.finrank F K →
    ∃ (P : Fin m → Submodule F K) (readBit : Fin m → Fin n) (h : Fin m → Bool → K → F),
      (∀ i, Module.finrank F (P i) = 4) ∧ Module.finrank F (⨆ i, P i : Submodule F K) = 4*m ∧
      ∀ x : Fin n → Bool,
        ((∃ S : Finset K, Maximal basis bit S ∧
          ∀ i, Labels (P i ⊔ P (i+1)) (h i (x (readBit i))) S) ↔ φ.eval x = true) ∧
        ∀ missing : Fin m, ∃ S : Finset K, Maximal basis bit S ∧
          ∀ i, i ≠ missing → Labels (P i ⊔ P (i+1)) (h i (x (readBit i))) S := by
  intro m hdim
  have hm : 1 < m := Nat.lt_of_succ_le (Nat.le_add_left 2 _)
  let : NeZero m := ⟨by omega⟩
  have hdim' : 4*m ≤ Module.finrank F K := by omega
  let E := placePorts (K := K) m hdim'
  have inj : Function.Injective E := placePorts_injective m hdim'
  obtain ⟨D, hD⟩ := E.exists_leftInverse_of_injective ((LinearMap.ker_eq_bot).mpr inj)
  have inv : Function.LeftInverse D E := fun a => LinearMap.congr_fun hD a
  let I : Fin m → Instruction n := instructionAt φ
  refine ⟨portSpace E, fun i => (I i).1, fun i b => edgeProfile D i (i+1) ((I i).2 b),
    portSpace_dim E inj, portSpace_total_dim E inj, fun x => ?_⟩
  let σ := programPerm I x
  have hprod := product_instructionAt φ x
  change (List.ofFn σ).prod = _ at hprod
  constructor
  · constructor
    · rintro ⟨S, hmax, hlabels⟩
      obtain ⟨R, hmem⟩ := profile_of_maximal basis bit hbit odd S hmax
      have hQ (i) (w) (hw : w ∈ portSpace E i ⊔ portSpace E (i+1)) :
          Q (R w) = edgeProfile D i (i+1) (σ i) w := by
        have he : ∀ a b : F, (a = 1 ↔ b = 1) → a = b := by decide
        exact he _ _ ((hmem w).trans (hlabels i w hw).symm)
      have hact := force_cycle E D inv hm σ R hQ
      cases hx : φ.eval x
      · rw [hprod, hx] at hact
        exact (target_inv_action_ne_one (by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hact)).elim
      · rfl
    · intro hx
      have he : (List.ofFn σ).prod = 1 := by rw [hprod, hx]; simp
      obtain ⟨frames, hf⟩ := frames_closed σ he
      obtain ⟨S, hmax, labels⟩ := realize_frames basis bit hbit odd E D inj inv hdim hm σ frames
        (fun _ => True) (fun i _ => hf i)
      exact ⟨S, hmax, fun i => labels i trivial⟩
  · intro missing
    obtain ⟨frames, hf⟩ := frames_open σ missing
    exact realize_frames basis bit hbit odd E D inj inv hdim hm σ frames (fun i => i ≠ missing) hf


end PEqualNP.Outside.L_meta_60352

theorem PEqualNP.Outside.L_meta_60352 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
    let labels := fun (W : Submodule F K) (h : K → F) (S : Finset K) =>
      ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
    ∀ (n : ℕ) (φ : PEqualNP.MetaComplexity.DMFormula n),
    let d := PEqualNP.MetaComplexity.DMFormula.rec (motive := fun _ => ℕ)
      (fun _ _ => 0) (fun _ _ a b => max a b + 1) (fun _ _ a b => max a b + 1) φ
    let m := 4^d+2
    8*m+4 ≤ k →
    ∃ (P : Fin m → Submodule F K) (readBit : Fin m → Fin n) (h : Fin m → Bool → K → F),
      (∀ i, Module.finrank F (P i) = 4) ∧ Module.finrank F (⨆ i, P i : Submodule F K) = 4*m ∧
      let edge := fun i : Fin m => P i ⊔ P (i+1)
      ∀ x : Fin n → Bool,
        ((∃ S : Finset K, maximal basis bit S ∧
          ∀ i, labels (edge i) (h i (x (readBit i))) S) ↔ φ.eval x = true) ∧
        ∀ missing : Fin m, ∃ S : Finset K, maximal basis bit S ∧
          ∀ i, i ≠ missing → labels (edge i) (h i (x (readBit i))) S) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit labels n φ d m hdim
  exact PEqualNP.Outside.L_meta_60352.cycle_fragments basis bit hbit odd φ hdim
