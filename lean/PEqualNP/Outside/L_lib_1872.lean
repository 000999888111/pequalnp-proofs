import PEqualNP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Index

namespace PEqualNP.Outside.L_lib_1872.Compile

open PEqualNP.CircuitLowerBounds

section CircuitUtils

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWires x

lemma evalGates_nil (x : List Bool) : evalGates [] x = x := rfl

lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalGates (gs1 ++ gs2) x = evalGates gs2 (evalGates gs1 x) := by
  simp [evalGates, List.foldl_append]

lemma evalGates_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    evalGates (gs ++ [g]) x = stepWires (evalGates gs x) g := by
  simp [evalGates, List.foldl_append]

lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih, stepWires, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma evalGates_getD_prefix (gs1 gs2 : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs1.length) :
    (evalGates (gs1 ++ gs2) x).getD i false = (evalGates gs1 x).getD i false := by
  rw [evalGates_append]
  have hlen : (evalGates gs1 x).length = x.length + gs1.length := evalGates_length gs1 x
  generalize evalGates gs1 x = w at hlen ⊢
  have hi' : i < w.length := by omega
  clear hlen hi
  induction gs2 generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hstep : (stepWires w g).getD i false = w.getD i false := by
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    have hlen' : i < (stepWires w g).length := by
      simp only [stepWires, List.length_append, List.length_singleton]; omega
    change (evalGates gs (stepWires w g)).getD i false = w.getD i false
    rw [ih (stepWires w g) hlen', hstep]

lemma evalGates_getD_init (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalGates gs x).getD i false = x.getD i false := by
  have := evalGates_getD_prefix [] gs x i (by simpa using hi)
  simpa [evalGates] using this

lemma evalGates_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalGates (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (evalGates gs x).getD i false) := by
  rw [evalGates_snoc, stepWires]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp

def ValidGate (n len : ℕ) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧
  ∀ i ∈ g.inputs, i < n + len

def ValidGates (n : ℕ) (gs : List Gate) : Prop :=
  PEqualNP.MetaComplexity.FanInTwo ⟨gs, 0⟩ ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨gs, 0⟩

lemma validGates_nil (n : ℕ) : ValidGates n [] := by
  refine ⟨?_, ?_⟩
  · intro g hg; cases hg
  · intro j hj; cases hj

lemma validGates_snoc {n : ℕ} {gs : List Gate} {g : Gate}
    (hgs : ValidGates n gs) (hg : ValidGate n gs.length g) :
    ValidGates n (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hgs.1 g' h1
    · rw [List.mem_singleton.mp h2]; exact ⟨hg.1, hg.2.1⟩
  · intro j hj i hi
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs ++ [g], 0⟩ j =
          PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j := by
        simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
      rw [hget] at hi
      exact hgs.2 j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hget : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        simp
      rw [hget] at hi
      exact hg.2.2 i hi

lemma eval_and2 (w : List Bool) (a b : ℕ) :
    GateOp.and.eval ([a, b].map fun i => w.getD i false) =
      (w.getD a false && w.getD b false) := by
  simp [GateOp.eval]

lemma eval_or2 (w : List Bool) (a b : ℕ) :
    GateOp.or.eval ([a, b].map fun i => w.getD i false) =
      (w.getD a false || w.getD b false) := by
  simp [GateOp.eval]

lemma eval_not1 (w : List Bool) (a : ℕ) :
    GateOp.not.eval ([a].map fun i => w.getD i false) = !(w.getD a false) := by
  simp [GateOp.eval]

lemma validGate_and {n len a b : ℕ} (ha : a < n + len) (hb : b < n + len) :
    ValidGate n len ⟨GateOp.and, [a, b]⟩ := by
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> assumption

lemma validGate_or {n len a b : ℕ} (ha : a < n + len) (hb : b < n + len) :
    ValidGate n len ⟨GateOp.or, [a, b]⟩ := by
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> assumption

lemma validGate_not {n len a : ℕ} (ha : a < n + len) :
    ValidGate n len ⟨GateOp.not, [a]⟩ := by
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rw [hi]; exact ha

lemma addOrList (n wireFalse : ℕ) (gs : List Gate) (hgs : ValidGates n gs)
    (hwf : wireFalse < n)
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < n + gs.length) :
    ∃ (gs' : List Gate) (out : ℕ),
      ValidGates n (gs ++ gs') ∧
      gs'.length ≤ ws.length - 1 ∧
      out < n + (gs ++ gs').length ∧
      ∀ x : List Bool, x.length = n → x.getD wireFalse false = false →
        (evalGates (gs ++ gs') x).getD out false =
          ws.any (fun w => (evalGates gs x).getD w false) := by
  induction ws with
  | nil =>
    refine ⟨[], wireFalse, by simpa using hgs, by simp, by simp; omega, ?_⟩
    intro x hx hxf
    simp only [List.append_nil, List.any_nil]
    rw [evalGates_getD_init gs x wireFalse (by omega), hxf]
  | cons w rest ih =>
    cases rest with
    | nil =>
      refine ⟨[], w, by simpa using hgs, by simp, by simpa using hws w (by simp), ?_⟩
      intro x _ _
      simp
    | cons w2 rest2 =>
      have hws' : ∀ u ∈ w2 :: rest2, u < n + gs.length := fun u hu =>
        hws u (List.mem_cons_of_mem w hu)
      obtain ⟨gs1, out1, hval1, hlen1, hout1, heval1⟩ := ih hws'
      have hw1 : w < n + (gs ++ gs1).length := by
        have := hws w (by simp)
        rw [List.length_append]; omega
      let g : Gate := ⟨GateOp.or, [w, out1]⟩
      refine ⟨gs1 ++ [g], n + (gs ++ gs1).length, ?_, ?_, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact validGates_snoc hval1 (validGate_or hw1 hout1)
      · rw [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hlen1 ⊢
        omega
      · simp only [List.length_append, List.length_singleton]; omega
      · intro x hx hxf
        rw [← List.append_assoc]
        have hlast := evalGates_snoc_last (gs ++ gs1) g x
        rw [hx] at hlast
        rw [hlast, eval_or2, heval1 x hx hxf]
        have hpref := evalGates_getD_prefix gs gs1 x w (by rw [hx]; exact hws w (by simp))
        rw [hpref]
        simp

end CircuitUtils

section HittingFamily

lemma pow_succ_ge_lin (b n : ℕ) (hn : 1 ≤ n) :
    b ^ n + n * b ^ (n - 1) ≤ (b + 1) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have h1 : 1 ≤ k + 1 := by omega
      have ihm := ih h1
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at ihm
      have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub2]
      calc b ^ (k + 1 + 1) + (k + 1 + 1) * b ^ (k + 1)
          ≤ (b ^ (k + 1) + (k + 1) * b ^ k) * (b + 1) := by
            have : (b ^ (k + 1) + (k + 1) * b ^ k) * (b + 1) =
                b ^ (k + 1 + 1) + (k + 1 + 1) * b ^ (k + 1) + (k + 1) * b ^ k := by
              rw [pow_succ]; ring
            omega
        _ ≤ (b + 1) ^ (k + 1) * (b + 1) := Nat.mul_le_mul_right (b + 1) ihm
        _ = (b + 1) ^ (k + 1 + 1) := rfl

lemma two_mul_pred_pow_lt (d : ℕ) (hd : 0 < d) :
    2 * (2 ^ d - 1) ^ (2 ^ d) < (2 ^ d) ^ (2 ^ d) := by
  have ha2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  set b := 2 ^ d - 1
  have hb1 : 1 ≤ b := by omega
  have hba : b + 1 = 2 ^ d := by omega
  have hlin := pow_succ_ge_lin b (2 ^ d) (by omega)
  rw [hba] at hlin
  have hpos : 0 < b ^ (2 ^ d - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hlt : 2 * b ^ (2 ^ d) < b ^ (2 ^ d) + 2 ^ d * b ^ (2 ^ d - 1) := by
    have hsplit : b ^ (2 ^ d) = b ^ (2 ^ d - 1) * b := by
      conv_lhs => rw [show 2 ^ d = (2 ^ d - 1) + 1 by omega, pow_succ]
    rw [hsplit]
    have h1 : b ^ (2 ^ d - 1) * b < b ^ (2 ^ d - 1) * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    linarith
  exact lt_of_lt_of_le hlt hlin

lemma affine_sol_card (W d : ℕ) (c : Fin d → Fin W → ZMod 2) (rhs : Fin d → ZMod 2)
    (hcons : ∃ x : Fin W → ZMod 2, ∀ r : Fin d, ∑ b : Fin W, c r b * x b = rhs r) :
    2 ^ W ≤ 2 ^ d * (Finset.univ.filter (fun x : Fin W → ZMod 2 =>
      ∀ r : Fin d, ∑ b : Fin W, c r b * x b = rhs r)).card := by
  rcases hcons with ⟨x0, hx0⟩
  let L : (Fin W → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun x r => ∑ b : Fin W, c r b * x b
      map_add' := fun x y => by ext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by ext r; simp [mul_left_comm, ← Finset.mul_sum] }
  let S := Finset.univ.filter (fun x : Fin W → ZMod 2 => L x = rhs)
  let K := Finset.univ.filter (fun x : Fin W → ZMod 2 => L x = 0)
  have hSK : S.card = K.card := by
    have himg : S = K.image (fun y => x0 + y) := by
      ext x
      simp only [S, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨x - x0, ?_, by abel⟩
        rw [map_sub, hx]
        have hx0' : L x0 = rhs := by ext r; exact hx0 r
        rw [hx0', sub_self]
      · rintro ⟨y, hy, rfl⟩
        rw [map_add, hy, add_zero]
        ext r; exact hx0 r
    rw [himg, Finset.card_image_of_injective]
    intro y1 y2 heq
    exact add_left_cancel heq
  have hfib : ∀ y ∈ Finset.univ.image L,
      (Finset.univ.filter (fun x : Fin W → ZMod 2 => L x = y)).card = K.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x1, _, rfl⟩
    have himg : Finset.univ.filter (fun x : Fin W → ZMod 2 => L x = L x1) =
        K.image (fun z => x1 + z) := by
      ext x
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨x - x1, ?_, by abel⟩
        rw [map_sub, hx, sub_self]
      · rintro ⟨z, hz, rfl⟩
        rw [map_add, hz, add_zero]
    rw [himg, Finset.card_image_of_injective]
    intro z1 z2 heq
    exact add_left_cancel heq
  have hpart : (Finset.univ : Finset (Fin W → ZMod 2)) =
      (Finset.univ.image L).biUnion (fun y => Finset.univ.filter (fun x => L x = y)) := by
    ext x; simp
  have hpw : ((Finset.univ.image L : Finset (Fin d → ZMod 2)) : Set (Fin d → ZMod 2)).PairwiseDisjoint
      (fun y => Finset.univ.filter (fun x : Fin W → ZMod 2 => L x = y)) := by
    intro y1 _ y2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have htot : (Finset.univ : Finset (Fin W → ZMod 2)).card =
      (Finset.univ.image L).card * K.card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion hpw, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hcardW : (Finset.univ : Finset (Fin W → ZMod 2)).card = 2 ^ W := by
    simp [Fintype.card_pi, ZMod.card]
  have him_le : (Finset.univ.image L).card ≤ 2 ^ d := by
    calc (Finset.univ.image L).card
        ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ d := by simp [Fintype.card_pi, ZMod.card]
  have hSeq : S = Finset.univ.filter (fun x : Fin W → ZMod 2 =>
      ∀ r : Fin d, ∑ b : Fin W, c r b * x b = rhs r) := by
    ext x
    simp [S, L, funext_iff]
  rw [← hSeq, hSK, ← hcardW, htot]
  exact Nat.mul_le_mul_right K.card him_le

lemma exists_hitting_family (W d : ℕ) (hd : 0 < d) :
    let M := (d * (W + 1) + 1) * 2 ^ d
    ∃ words : Fin M → Fin W → ZMod 2,
      ∀ (c : Fin d → Fin W → ZMod 2) (rhs : Fin d → ZMod 2),
        (∃ x : Fin W → ZMod 2, ∀ r : Fin d, ∑ b : Fin W, c r b * x b = rhs r) →
        ∃ m : Fin M, ∀ r : Fin d, ∑ b : Fin W, c r b * words m b = rhs r := by
  intro M
  let Sys := (Fin d → Fin W → ZMod 2) × (Fin d → ZMod 2)
  let Cons : Finset Sys := Finset.univ.filter (fun p : Sys =>
    ∃ x : Fin W → ZMod 2, ∀ r : Fin d, ∑ b : Fin W, p.1 r b * x b = p.2 r)
  let BadOf : Sys → Finset (Fin M → Fin W → ZMod 2) := fun p =>
    Finset.univ.filter (fun f : Fin M → Fin W → ZMod 2 =>
      ∀ m : Fin M, ¬ ∀ r : Fin d, ∑ b : Fin W, p.1 r b * f m b = p.2 r)
  let Bad : Finset (Fin M → Fin W → ZMod 2) := Cons.biUnion BadOf
  have hBadOf_le : ∀ p ∈ Cons,
      (2 ^ d) ^ M * (BadOf p).card ≤ (2 ^ d - 1) ^ M * (2 ^ W) ^ M := by
    intro p hp
    have hcons : ∃ x : Fin W → ZMod 2, ∀ r : Fin d, ∑ b : Fin W, p.1 r b * x b = p.2 r :=
      (Finset.mem_filter.mp hp).2
    let Sol : Finset (Fin W → ZMod 2) := Finset.univ.filter (fun x =>
      ∀ r : Fin d, ∑ b : Fin W, p.1 r b * x b = p.2 r)
    let Miss : Finset (Fin W → ZMod 2) := Finset.univ.filter (fun x =>
      ¬ ∀ r : Fin d, ∑ b : Fin W, p.1 r b * x b = p.2 r)
    have hSol_ge : 2 ^ W ≤ 2 ^ d * Sol.card := affine_sol_card W d p.1 p.2 hcons
    have hSM : Sol.card + Miss.card = 2 ^ W := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin W → ZMod 2)))
        (p := fun x => ∀ r : Fin d, ∑ b : Fin W, p.1 r b * x b = p.2 r)
      have hcardW : (Finset.univ : Finset (Fin W → ZMod 2)).card = 2 ^ W := by
        simp [Fintype.card_pi, ZMod.card]
      simpa [Sol, Miss, hcardW] using h1
    have hMiss_le : 2 ^ d * Miss.card ≤ (2 ^ d - 1) * 2 ^ W := by
      have h1 : 2 ^ d * (Sol.card + Miss.card) = 2 ^ d * 2 ^ W := congrArg (2 ^ d * ·) hSM
      have ha1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have h2 : (2 ^ d - 1) * 2 ^ W + 2 ^ W = 2 ^ d * 2 ^ W := by
        cases h2d : 2 ^ d with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      rw [mul_add] at h1
      omega
    have hBadCard : (BadOf p).card = Miss.card ^ M := by
      have heq : BadOf p = Fintype.piFinset (fun _ : Fin M => Miss) := by
        ext f
        simp [BadOf, Miss, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hBadCard, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hMiss_le M
  have hCons_le : Cons.card ≤ 2 ^ (d * (W + 1)) := by
    calc Cons.card
        ≤ (Finset.univ : Finset Sys).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (d * (W + 1)) := by
          simp only [Sys, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, ZMod.card,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← pow_mul, ← pow_add]
          congr 1; ring
  have hBad_bound : (2 ^ d) ^ M * Bad.card ≤ Cons.card * ((2 ^ d - 1) ^ M * (2 ^ W) ^ M) := by
    calc (2 ^ d) ^ M * Bad.card
        ≤ (2 ^ d) ^ M * ∑ p ∈ Cons, (BadOf p).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ Cons, (2 ^ d) ^ M * (BadOf p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ Cons, ((2 ^ d - 1) ^ M * (2 ^ W) ^ M) := Finset.sum_le_sum hBadOf_le
      _ = Cons.card * ((2 ^ d - 1) ^ M * (2 ^ W) ^ M) := by rw [Finset.sum_const, smul_eq_mul]
  have hstrict : 2 ^ (d * (W + 1)) * (2 ^ d - 1) ^ M < (2 ^ d) ^ M := by
    have hstep := two_mul_pred_pow_lt d hd
    have hpow := Nat.pow_lt_pow_left hstep (show d * (W + 1) + 1 ≠ 0 by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
    have hMeq : 2 ^ d * (d * (W + 1) + 1) = M := by dsimp only [M]; ring
    rw [hMeq] at hpow
    have h2le : 2 ^ (d * (W + 1)) ≤ 2 ^ (d * (W + 1) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h2le) hpow
  have hBad_lt : Bad.card < (2 ^ W) ^ M := by
    have h1 : (2 ^ d) ^ M * Bad.card < (2 ^ d) ^ M * (2 ^ W) ^ M := by
      calc (2 ^ d) ^ M * Bad.card
          ≤ Cons.card * ((2 ^ d - 1) ^ M * (2 ^ W) ^ M) := hBad_bound
        _ ≤ 2 ^ (d * (W + 1)) * ((2 ^ d - 1) ^ M * (2 ^ W) ^ M) :=
          Nat.mul_le_mul_right _ hCons_le
        _ = (2 ^ (d * (W + 1)) * (2 ^ d - 1) ^ M) * (2 ^ W) ^ M := by ring
        _ < (2 ^ d) ^ M * (2 ^ W) ^ M :=
          Nat.mul_lt_mul_of_pos_right hstrict (Nat.pos_of_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num))))
    exact Nat.lt_of_mul_lt_mul_left h1
  have huniv_card : (Finset.univ : Finset (Fin M → Fin W → ZMod 2)).card = (2 ^ W) ^ M := by
    simp [Fintype.card_pi, ZMod.card]
  have hne : ((Finset.univ : Finset (Fin M → Fin W → ZMod 2)) \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin M → Fin W → ZMod 2)) ⊆ Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [huniv_card] at hle
    omega
  rcases hne with ⟨words, hwords⟩
  have hnotBad : words ∉ Bad := (Finset.mem_sdiff.mp hwords).2
  refine ⟨words, ?_⟩
  intro c rhs hcons
  by_contra hnone
  have hnone' : ∀ m : Fin M, ¬ ∀ r : Fin d, ∑ b : Fin W, c r b * words m b = rhs r :=
    fun m hm => hnone ⟨m, hm⟩
  have hmemCons : (c, rhs) ∈ Cons := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons⟩
  have hmemBadOf : words ∈ BadOf (c, rhs) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone'⟩
  exact hnotBad (Finset.mem_biUnion.mpr ⟨(c, rhs), hmemCons, hmemBadOf⟩)

end HittingFamily

section BaseCircuit

lemma testBit_eq_iff_lt_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (∀ l : Fin n, a.testBit l.val = b.testBit l.val) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact h ⟨i, hi⟩
    · have ha0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hb0 : b.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [ha0, hb0]
  · intro heq l; rw [heq]

lemma buildNegs (t : ℕ) :
    ∃ (gs : List Gate) (lit : Fin t → Bool → ℕ),
      ValidGates (t + 2) gs ∧
      gs.length = t ∧
      (∀ l b, lit l b < (t + 2) + gs.length) ∧
      ∀ (x : List Bool), x.length = t + 2 →
        ∀ l b, (evalGates gs x).getD (lit l b) false = (x.getD l.val false == b) := by
  let gs : List Gate := List.ofFn (fun l : Fin t => ⟨GateOp.not, [l.val]⟩)
  let lit : Fin t → Bool → ℕ := fun l b => if b then l.val else (t + 2) + l.val
  have hlen : gs.length = t := by simp [gs]
  refine ⟨gs, lit, ?_, hlen, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_ofFn.mp hg with ⟨l, rfl⟩
      simp
    · intro j hj i hi
      rw [hlen] at hj
      have hget : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j = ⟨GateOp.not, [j]⟩ := by
        simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, gs, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, dif_pos hj]
        simp
      rw [hget] at hi
      simp only [List.mem_singleton] at hi
      omega
  · intro l b
    dsimp only [lit]
    rw [hlen]
    cases b <;> simp <;> omega
  · intro x hx l b
    cases b
    · simp only [lit, Bool.false_eq_true, ↓reduceIte, beq_false]
      have hsplit : gs = (gs.take l.val ++ [⟨GateOp.not, [l.val]⟩]) ++ gs.drop (l.val + 1) := by
        have hlt : l.val < gs.length := by rw [hlen]; exact l.isLt
        have hget : gs[l.val] = ⟨GateOp.not, [l.val]⟩ := by simp [gs]
        rw [← hget]
        simp [List.append_assoc]
      have htakelen : (gs.take l.val).length = l.val := by
        rw [List.length_take, hlen]; exact Nat.min_eq_left (by omega)
      conv_lhs => rw [hsplit]
      have hp := evalGates_getD_prefix (gs.take l.val ++ [⟨GateOp.not, [l.val]⟩]) (gs.drop (l.val + 1)) x
        ((t + 2) + l.val) (by rw [hx, List.length_append, List.length_singleton, htakelen]; omega)
      rw [hp]
      have hlast := evalGates_snoc_last (gs.take l.val) ⟨GateOp.not, [l.val]⟩ x
      rw [hx, htakelen] at hlast
      rw [hlast, eval_not1, evalGates_getD_init (gs.take l.val) x l.val (by omega)]
    · simp only [lit, ↓reduceIte, beq_true]
      exact evalGates_getD_init gs x l.val (by omega)

lemma buildMinterms (base wireTrue n : ℕ) (gs : List Gate)
    (hgs : ValidGates base gs) (hwt : wireTrue < base + gs.length)
    (lits : Fin n → Bool → ℕ) (hlits : ∀ i b, lits i b < base + gs.length) :
    ∃ (gs' : List Gate) (mt : Fin (2 ^ n) → ℕ),
      ValidGates base (gs ++ gs') ∧
      gs'.length ≤ 2 * 2 ^ n ∧
      (∀ a, mt a < base + (gs ++ gs').length) ∧
      ∀ (x : List Bool), x.length = base →
        (evalGates gs x).getD wireTrue false = true →
        ∀ a : Fin (2 ^ n),
          (evalGates (gs ++ gs') x).getD (mt a) false =
            decide (∀ l : Fin n, (evalGates gs x).getD (lits l (a.val.testBit l.val)) false = true) := by
  induction n with
  | zero =>
    refine ⟨[], fun _ => wireTrue, by simpa using hgs, by norm_num, fun _ => by simpa using hwt, ?_⟩
    intro x _ htrue a
    rw [List.append_nil, htrue]
    simp
  | succ m ih =>
    obtain ⟨gs1, mt1, hval1, hlen1, hmt1, heval1⟩ :=
      ih (fun i b => lits i.castSucc b) (fun i b => hlits i.castSucc b)
    let newGates : List Gate :=
      List.ofFn (fun a : Fin (2 ^ (m + 1)) =>
        ⟨GateOp.and, [mt1 ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩,
          lits (Fin.last m) (a.val.testBit m)]⟩)
    let mt : Fin (2 ^ (m + 1)) → ℕ := fun a => base + (gs ++ gs1).length + a.val
    have hnewlen : newGates.length = 2 ^ (m + 1) := by simp [newGates]
    have hval2 : ValidGates base ((gs ++ gs1) ++ newGates) := by
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hval1.1 g h1
        · rcases List.mem_ofFn.mp h2 with ⟨a, rfl⟩
          simp
      · intro j hj i hi
        rw [List.length_append] at hj
        by_cases hlt : j < (gs ++ gs1).length
        · have hget : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨(gs ++ gs1) ++ newGates, 0⟩ j =
              PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs ++ gs1, 0⟩ j := by
            simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt]
          rw [hget] at hi
          exact hval1.2 j hlt i hi
        · have hj' : j - (gs ++ gs1).length < newGates.length := by omega
          have hjm : j - (gs ++ gs1).length < 2 ^ (m + 1) := by rw [hnewlen] at hj'; exact hj'
          have hget : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨(gs ++ gs1) ++ newGates, 0⟩ j =
              newGates[j - (gs ++ gs1).length] := by
            simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (gs ++ gs1).length ≤ j),
              List.getElem?_eq_getElem hj']
            rfl
          rw [hget] at hi
          simp only [newGates, List.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · have := hmt1 ⟨(j - (gs ++ gs1).length) % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩
            omega
          · have := hlits (Fin.last m) ((j - (gs ++ gs1).length).testBit m)
            rw [List.length_append] at *; omega
    refine ⟨gs1 ++ newGates, mt, by rwa [← List.append_assoc], ?_, ?_, ?_⟩
    · rw [List.length_append, hnewlen, pow_succ]
      omega
    · intro a
      dsimp only [mt]
      simp only [List.length_append, hnewlen]
      omega
    · intro x hx htrue a
      rw [← List.append_assoc]
      have hsplit : newGates = (newGates.take a.val ++
          [⟨GateOp.and, [mt1 ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩,
            lits (Fin.last m) (a.val.testBit m)]⟩]) ++ newGates.drop (a.val + 1) := by
        have hlt : a.val < newGates.length := by rw [hnewlen]; exact a.isLt
        have hget : newGates[a.val] =
            ⟨GateOp.and, [mt1 ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩,
              lits (Fin.last m) (a.val.testBit m)]⟩ := by simp [newGates]
        rw [← hget]
        simp [List.append_assoc]
      have htakelen : (newGates.take a.val).length = a.val := by
        rw [List.length_take, hnewlen]; exact Nat.min_eq_left (by omega)
      conv_lhs => rw [hsplit, ← List.append_assoc, ← List.append_assoc]
      rw [evalGates_getD_prefix (((gs ++ gs1) ++ newGates.take a.val) ++ _) (newGates.drop (a.val + 1)) x (mt a)
        (by dsimp only [mt]; simp only [hx, List.length_append, List.length_singleton, htakelen]; omega)]
      have hlast := evalGates_snoc_last ((gs ++ gs1) ++ newGates.take a.val)
        ⟨GateOp.and, [mt1 ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩,
          lits (Fin.last m) (a.val.testBit m)]⟩ x
      rw [hx, List.length_append, htakelen] at hlast
      have hmteq : base + ((gs ++ gs1).length + a.val) = mt a := by dsimp only [mt]; omega
      rw [hmteq] at hlast
      rw [hlast, eval_and2]
      have hp1 := evalGates_getD_prefix (gs ++ gs1) (newGates.take a.val) x
        (mt1 ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩)
        (by rw [hx]; exact hmt1 _)
      have hp2 := evalGates_getD_prefix gs (gs1 ++ newGates.take a.val) x
        (lits (Fin.last m) (a.val.testBit m))
        (by rw [hx]; exact hlits _ _)
      rw [← List.append_assoc] at hp2
      rw [hp1, hp2, heval1 x hx htrue]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ l
        refine Fin.lastCases ?_ ?_ l
        · exact h2
        · intro l'
          have hbit : (a.val % 2 ^ m).testBit l'.val = a.val.testBit l'.val := by
            rw [Nat.testBit_mod_two_pow]; simp [l'.isLt]
          simpa [hbit] using h1 l'
      · intro hall
        refine ⟨?_, hall (Fin.last m)⟩
        intro l'
        have hbit : (a.val % 2 ^ m).testBit l'.val = a.val.testBit l'.val := by
          rw [Nat.testBit_mod_two_pow]; simp [l'.isLt]
        simpa [hbit] using hall l'.castSucc

lemma buildClipsOne (base wireFalse W : ℕ) (gs : List Gate)
    (hgs : ValidGates base gs) (hwf : wireFalse < base + gs.length)
    (lowEq : Fin W → ℕ) (hlow : ∀ a, lowEq a < base + gs.length)
    (word : Fin W → ZMod 2) :
    ∃ (gs' : List Gate) (clip : ℕ → ℕ → ℕ),
      ValidGates base (gs ++ gs') ∧
      gs'.length ≤ (W + 1) ^ 3 ∧
      (∀ l r, l ≤ r → r ≤ W → clip l r < base + (gs ++ gs').length) ∧
      ∀ (x : List Bool), x.length = base →
        (evalGates gs x).getD wireFalse false = false →
        ∀ l r, l ≤ r → r ≤ W →
          (evalGates (gs ++ gs') x).getD (clip l r) false =
            decide (∃ a : Fin W, l ≤ a.val ∧ a.val < r ∧ word a = 1 ∧
              (evalGates gs x).getD (lowEq a) false = true) := by
  have hfixedL : ∀ (l : ℕ) (gs0 : List Gate), ValidGates base (gs ++ gs0) →
      ∃ (gs1 : List Gate) (f : ℕ → ℕ),
        ValidGates base ((gs ++ gs0) ++ gs1) ∧
        gs1.length ≤ W ∧
        (∀ r, l ≤ r → r ≤ W → f r < base + ((gs ++ gs0) ++ gs1).length) ∧
        ∀ (x : List Bool), x.length = base →
          (evalGates gs x).getD wireFalse false = false →
          ∀ r, l ≤ r → r ≤ W →
            (evalGates ((gs ++ gs0) ++ gs1) x).getD (f r) false =
              decide (∃ a : Fin W, l ≤ a.val ∧ a.val < r ∧ word a = 1 ∧
                (evalGates gs x).getD (lowEq a) false = true) := by
    intro l gs0 hgs0
    have hrec : ∀ (k : ℕ), k ≤ W →
        ∃ (gs1 : List Gate) (f : ℕ → ℕ),
          ValidGates base ((gs ++ gs0) ++ gs1) ∧
          gs1.length ≤ k ∧
          (∀ r, l ≤ r → r ≤ k → f r < base + ((gs ++ gs0) ++ gs1).length) ∧
          ∀ (x : List Bool), x.length = base →
            (evalGates gs x).getD wireFalse false = false →
            ∀ r, l ≤ r → r ≤ k →
              (evalGates ((gs ++ gs0) ++ gs1) x).getD (f r) false =
                decide (∃ a : Fin W, l ≤ a.val ∧ a.val < r ∧ word a = 1 ∧
                  (evalGates gs x).getD (lowEq a) false = true) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨[], fun _ => wireFalse, by simpa using hgs0, by simp, ?_, ?_⟩
        · intro r _ _
          simp only [List.append_nil, List.length_append]; omega
        · intro x hx hwf0 r hlr hr0
          have hr : r = 0 := by omega
          have hl : l = 0 := by omega
          subst hr; subst hl
          simp only [List.append_nil]
          rw [evalGates_getD_prefix gs gs0 x wireFalse (by rw [hx]; exact hwf), hwf0]
          simp
      | succ m ih =>
        obtain ⟨gs1, f1, hval1, hlen1, hf1, heval1⟩ := ih (by omega)
        by_cases hlm : l ≤ m
        · by_cases hw1 : word ⟨m, by omega⟩ = 1
          · let g : Gate := ⟨GateOp.or, [f1 m, lowEq ⟨m, by omega⟩]⟩
            let wNew := base + ((gs ++ gs0) ++ gs1).length
            let f2 : ℕ → ℕ := fun r => if r = m + 1 then wNew else f1 r
            have hfm : f1 m < base + ((gs ++ gs0) ++ gs1).length := hf1 m hlm (le_refl m)
            have hlm' : lowEq ⟨m, by omega⟩ < base + ((gs ++ gs0) ++ gs1).length := by
              have := hlow ⟨m, by omega⟩
              simp only [List.length_append]; omega
            refine ⟨gs1 ++ [g], f2, by rw [← List.append_assoc]; exact validGates_snoc hval1 (validGate_or hfm hlm'),
              by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
            · intro r hlr hrle
              dsimp only [f2]
              split_ifs with hrm
              · dsimp only [wNew]; simp only [List.length_append, List.length_singleton]; omega
              · have := hf1 r hlr (by omega)
                simp only [List.length_append, List.length_singleton] at this ⊢; omega
            · intro x hx hwf0 r hlr hrle
              rw [← List.append_assoc]
              dsimp only [f2]
              split_ifs with hrm
              · subst hrm
                have hlast := evalGates_snoc_last ((gs ++ gs0) ++ gs1) g x
                rw [hx] at hlast
                dsimp only [wNew]
                rw [hlast, eval_or2, heval1 x hx hwf0 m hlm (le_refl m)]
                have hp := evalGates_getD_prefix gs (gs0 ++ gs1) x (lowEq ⟨m, by omega⟩)
                  (by rw [hx]; exact hlow _)
                rw [← List.append_assoc] at hp
                rw [hp]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                constructor
                · rintro (⟨a, hla, ham, hwa, haeq⟩ | hmeq)
                  · exact ⟨a, hla, by omega, hwa, haeq⟩
                  · exact ⟨⟨m, by omega⟩, hlm, Nat.lt_succ_self m, hw1, hmeq⟩
                · rintro ⟨a, hla, ham1, hwa, haeq⟩
                  by_cases ham : a.val < m
                  · left; exact ⟨a, hla, ham, hwa, haeq⟩
                  · right
                    have haeqm : a = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rwa [← haeqm]
              · have hpref := evalGates_getD_prefix ((gs ++ gs0) ++ gs1) [g] x (f1 r)
                  (by rw [hx]; exact hf1 r hlr (by omega))
                rw [hpref, heval1 x hx hwf0 r hlr (by omega)]
          · let f2 : ℕ → ℕ := fun r => if r = m + 1 then f1 m else f1 r
            refine ⟨gs1, f2, hval1, by omega, ?_, ?_⟩
            · intro r hlr hrle
              dsimp only [f2]
              split_ifs with hrm
              · exact hf1 m hlm (le_refl m)
              · exact hf1 r hlr (by omega)
            · intro x hx hwf0 r hlr hrle
              dsimp only [f2]
              split_ifs with hrm
              · subst hrm
                rw [heval1 x hx hwf0 m hlm (le_refl m)]
                apply Bool.eq_iff_iff.mpr
                simp only [decide_eq_true_eq]
                constructor
                · rintro ⟨a, hla, ham, hwa, haeq⟩; exact ⟨a, hla, by omega, hwa, haeq⟩
                · rintro ⟨a, hla, ham1, hwa, haeq⟩
                  have ham : a.val < m := by
                    by_contra hge
                    have haeqm : a = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                    exact hw1 (haeqm ▸ hwa)
                  exact ⟨a, hla, ham, hwa, haeq⟩
              · exact heval1 x hx hwf0 r hlr (by omega)
        · let f2 : ℕ → ℕ := fun r => if r = m + 1 then wireFalse else f1 r
          refine ⟨gs1, f2, hval1, by omega, ?_, ?_⟩
          · intro r hlr hrle
            dsimp only [f2]
            split_ifs with hrm
            · simp only [List.length_append]; omega
            · exact hf1 r hlr (by omega)
          · intro x hx hwf0 r hlr hrle
            dsimp only [f2]
            split_ifs with hrm
            · subst hrm
              have hp := evalGates_getD_prefix gs (gs0 ++ gs1) x wireFalse (by rw [hx]; exact hwf)
              rw [← List.append_assoc] at hp
              rw [hp, hwf0]
              symm
              simp only [decide_eq_false_iff_not]
              rintro ⟨a, hla, ham1, _, _⟩
              omega
            · exact heval1 x hx hwf0 r hlr (by omega)
    exact hrec W (le_refl W)
  have hallL : ∀ (L : ℕ), L ≤ W + 1 →
      ∃ (gs' : List Gate) (clip : ℕ → ℕ → ℕ),
        ValidGates base (gs ++ gs') ∧
        gs'.length ≤ L * W ∧
        (∀ l r, l < L → l ≤ r → r ≤ W → clip l r < base + (gs ++ gs').length) ∧
        ∀ (x : List Bool), x.length = base →
          (evalGates gs x).getD wireFalse false = false →
          ∀ l r, l < L → l ≤ r → r ≤ W →
            (evalGates (gs ++ gs') x).getD (clip l r) false =
              decide (∃ a : Fin W, l ≤ a.val ∧ a.val < r ∧ word a = 1 ∧
                (evalGates gs x).getD (lowEq a) false = true) := by
    intro L hL
    induction L with
    | zero =>
      refine ⟨[], fun _ _ => wireFalse, by simpa using hgs, by simp, ?_, ?_⟩
      · intro l _ hl; omega
      · intro _ _ _ l _ hl; omega
    | succ L ih =>
      obtain ⟨gs1, clip1, hval1, hlen1, hcl1, heval1⟩ := ih (by omega)
      obtain ⟨gs2, fL, hval2, hlen2, hfL, hevalL⟩ := hfixedL L gs1 hval1
      let clip2 : ℕ → ℕ → ℕ := fun l r => if l = L then fL r else clip1 l r
      refine ⟨gs1 ++ gs2, clip2, by rwa [← List.append_assoc], ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · intro l r hl hlr hrW
        dsimp only [clip2]
        split_ifs with hlL
        · subst hlL; rw [← List.append_assoc]; exact hfL r hlr hrW
        · have := hcl1 l r (by omega) hlr hrW
          rw [← List.append_assoc, List.length_append]; omega
      · intro x hx hwf0 l r hl hlr hrW
        rw [← List.append_assoc]
        dsimp only [clip2]
        split_ifs with hlL
        · subst hlL; exact hevalL x hx hwf0 r hlr hrW
        · have hpref := evalGates_getD_prefix (gs ++ gs1) gs2 x (clip1 l r)
            (by rw [hx]; exact hcl1 l r (by omega) hlr hrW)
          rw [hpref, heval1 x hx hwf0 l r (by omega) hlr hrW]
  obtain ⟨gs', clip, hval, hlen, hcl, heval⟩ := hallL (W + 1) (le_refl _)
  refine ⟨gs', clip, hval, ?_, fun l r hlr hrW => hcl l r (by omega) hlr hrW,
    fun x hx hwf0 l r hlr hrW => heval x hx hwf0 l r (by omega) hlr hrW⟩
  calc gs'.length ≤ (W + 1) * W := hlen
    _ ≤ (W + 1) * ((W + 1) * (W + 1)) := by
      apply Nat.mul_le_mul_left
      calc W ≤ W + 1 := by omega
        _ = (W + 1) * 1 := by ring
        _ ≤ (W + 1) * (W + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = (W + 1) ^ 3 := by ring

lemma buildClipsAll (base wireFalse W M : ℕ) (gs : List Gate)
    (hgs : ValidGates base gs) (hwf : wireFalse < base + gs.length)
    (lowEq : Fin W → ℕ) (hlow : ∀ a, lowEq a < base + gs.length)
    (words : Fin M → Fin W → ZMod 2) :
    ∃ (gs' : List Gate) (clip : Fin M → ℕ → ℕ → ℕ),
      ValidGates base (gs ++ gs') ∧
      gs'.length ≤ M * (W + 1) ^ 3 ∧
      (∀ m l r, l ≤ r → r ≤ W → clip m l r < base + (gs ++ gs').length) ∧
      ∀ (x : List Bool), x.length = base →
        (evalGates gs x).getD wireFalse false = false →
        ∀ m l r, l ≤ r → r ≤ W →
          (evalGates (gs ++ gs') x).getD (clip m l r) false =
            decide (∃ a : Fin W, l ≤ a.val ∧ a.val < r ∧ words m a = 1 ∧
              (evalGates gs x).getD (lowEq a) false = true) := by
  induction M with
  | zero =>
    refine ⟨[], fun m => Fin.elim0 m, by simpa using hgs, by simp, fun m => Fin.elim0 m,
      fun _ _ _ m => Fin.elim0 m⟩
  | succ m ih =>
    obtain ⟨gs1, clip1, hval1, hlen1, hcl1, heval1⟩ := ih (fun i => words i.castSucc)
    have hwf1 : wireFalse < base + (gs ++ gs1).length := by rw [List.length_append]; omega
    have hlow1 : ∀ a, lowEq a < base + (gs ++ gs1).length := fun a => by
      have := hlow a; rw [List.length_append]; omega
    obtain ⟨gs2, clipLast, hval2, hlen2, hclLast, hevalLast⟩ :=
      buildClipsOne base wireFalse W (gs ++ gs1) hval1 hwf1 lowEq hlow1 (words (Fin.last m))
    let clip2 : Fin (m + 1) → ℕ → ℕ → ℕ := fun i l r =>
      if hi : i.val < m then clip1 ⟨i.val, hi⟩ l r else clipLast l r
    refine ⟨gs1 ++ gs2, clip2, by rwa [← List.append_assoc], ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.succ_mul]; omega
    · intro i l r hlr hrW
      dsimp only [clip2]
      split_ifs with hi
      · have := hcl1 ⟨i.val, hi⟩ l r hlr hrW
        rw [← List.append_assoc, List.length_append]; omega
      · rw [← List.append_assoc]; exact hclLast l r hlr hrW
    · intro x hx hwf0 i l r hlr hrW
      rw [← List.append_assoc]
      dsimp only [clip2]
      split_ifs with hi
      · have hpref := evalGates_getD_prefix (gs ++ gs1) gs2 x (clip1 ⟨i.val, hi⟩ l r)
          (by rw [hx]; exact hcl1 ⟨i.val, hi⟩ l r hlr hrW)
        rw [hpref, heval1 x hx hwf0 ⟨i.val, hi⟩ l r hlr hrW]
        rfl
      · have hieq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hieq
        have hwf1_eval : (evalGates (gs ++ gs1) x).getD wireFalse false = false := by
          rw [evalGates_getD_prefix gs gs1 x wireFalse (by rw [hx]; exact hwf), hwf0]
        rw [hevalLast x hx hwf1_eval l r hlr hrW]
        congr 1
        apply propext
        constructor
        · rintro ⟨a, h1, h2, h3, h4⟩
          rw [evalGates_getD_prefix gs gs1 x (lowEq a) (by rw [hx]; exact hlow a)] at h4
          exact ⟨a, h1, h2, h3, h4⟩
        · rintro ⟨a, h1, h2, h3, h4⟩
          refine ⟨a, h1, h2, h3, ?_⟩
          rwa [evalGates_getD_prefix gs gs1 x (lowEq a) (by rw [hx]; exact hlow a)]

end BaseCircuit

section Decomposition

lemma exists_step_hit (r : ℕ → ℕ) (hmono : ∀ p, r p ≤ r (p + 1))
    (hstep : ∀ p, r (p + 1) ≤ r p + 1) (p len d : ℕ) (hd : 0 < d) (hgt : d < r (p + len) - r p) :
    ∃ m : ℕ, 0 < m ∧ m < len ∧ r (p + m) - r p = d := by
  induction len with
  | zero => simp at hgt
  | succ k ih =>
    by_cases hdk : d < r (p + k) - r p
    · obtain ⟨m, hm0, hmk, hm⟩ := ih hdk
      exact ⟨m, hm0, by omega, hm⟩
    · have h1 := hstep (p + k)
      have h2 := hmono (p + k)
      have hpk : p + (k + 1) = p + k + 1 := by omega
      rw [hpk] at hgt
      have heq : r (p + k) - r p = d := by
        have hle : r p ≤ r (p + k) := by
          clear hgt hdk h1 h2 ih hpk
          induction k with
          | zero => exact le_refl _
          | succ s ihs => exact le_trans ihs (hmono (p + s))
        omega
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp at heq
        omega
      exact ⟨k, hkpos, by omega, heq⟩

lemma cutBlock (r : ℕ → ℕ) (hmono : ∀ p, r p ≤ r (p + 1))
    (hstep : ∀ p, r (p + 1) ≤ r p + 1) (d : ℕ) (hd : 0 < d) :
    ∀ (len p : ℕ), 0 < len →
      ∃ ivs : List (ℕ × ℕ),
        ivs ≠ [] ∧
        (∀ iv ∈ ivs, iv.1 < iv.2 ∧ iv.2 ≤ len ∧ r (p + iv.2) - r (p + iv.1) ≤ d) ∧
        (∀ b : ℕ, b < len → (ivs.filter (fun iv => decide (iv.1 ≤ b ∧ b < iv.2))).length = 1) ∧
        (∀ idx (hidx : idx < ivs.length) jdx (hjdx : jdx < ivs.length), idx < jdx →
          (ivs[idx]'hidx).2 ≤ (ivs[jdx]'hjdx).1) ∧
        d * (ivs.length - 1) ≤ r (p + len) - r p := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro p hlen
    by_cases hle : r (p + len) - r p ≤ d
    · refine ⟨[(0, len)], by simp, ?_, ?_, ?_, by simp⟩
      · intro iv hiv
        rw [List.mem_singleton.mp hiv]
        exact ⟨hlen, le_refl _, by simpa using hle⟩
      · intro b hb
        simp [hb]
      · intro idx hidx jdx hjdx hij
        simp at hidx hjdx; omega
    · have hgt : d < r (p + len) - r p := by omega
      obtain ⟨m, hm0, hmlen, hrm⟩ := exists_step_hit r hmono hstep p len d hd hgt
      obtain ⟨rest, hrest_ne, hrest_mem, hrest_cov, hrest_ord, hrest_cost⟩ :=
        ih (len - m) (by omega) (p + m) (by omega)
      let shifted : List (ℕ × ℕ) := rest.map (fun iv => (iv.1 + m, iv.2 + m))
      refine ⟨(0, m) :: shifted, by simp, ?_, ?_, ?_, ?_⟩
      · intro iv hiv
        rcases List.mem_cons.mp hiv with rfl | hmem
        · exact ⟨hm0, by omega, by simpa using le_of_eq hrm⟩
        · rcases List.mem_map.mp hmem with ⟨iv', hiv', rfl⟩
          obtain ⟨h1, h2, h3⟩ := hrest_mem iv' hiv'
          refine ⟨by omega, by omega, ?_⟩
          have ha1 : p + (iv'.1 + m) = (p + m) + iv'.1 := by omega
          have ha2 : p + (iv'.2 + m) = (p + m) + iv'.2 := by omega
          rw [ha1, ha2]; exact h3
      · intro b hb
        by_cases hbm : b < m
        · have hflt : shifted.filter (fun iv => decide (iv.1 ≤ b ∧ b < iv.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro iv hiv
            rcases List.mem_map.mp hiv with ⟨iv', _, rfl⟩
            simp; omega
          rw [List.filter_cons, if_pos (by simp [hbm]), hflt]
          rfl
        · have hflt : shifted.filter (fun iv => decide (iv.1 ≤ b ∧ b < iv.2)) =
              (rest.filter (fun iv => decide (iv.1 ≤ b - m ∧ b - m < iv.2))).map
                (fun iv => (iv.1 + m, iv.2 + m)) := by
            dsimp only [shifted]
            rw [List.filter_map]
            congr 1
            apply List.filter_congr
            intro iv _
            simp only [Function.comp_apply, decide_eq_decide]
            omega
          simp only [List.filter_cons, Nat.zero_le, true_and, decide_eq_true_eq, hbm, ↓reduceIte]
          rw [hflt, List.length_map, hrest_cov (b - m) (by omega)]
      · intro idx hidx jdx hjdx hij
        cases idx with
        | zero =>
          cases jdx with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, shifted, List.getElem_map]
            omega
        | succ i' =>
          cases jdx with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ, shifted, List.getElem_map]
            have hi' : i' < rest.length := by simp [shifted] at hidx; omega
            have hj' : j' < rest.length := by simp [shifted] at hjdx; omega
            have := hrest_ord i' hi' j' hj' (by omega)
            omega
      · have hrest_pos : 1 ≤ rest.length := List.length_pos_of_ne_nil hrest_ne
        have hlen_eq : ((0, m) :: shifted).length - 1 = 1 + (rest.length - 1) := by
          simp only [List.length_cons, shifted, List.length_map]; omega
        rw [hlen_eq, mul_add, mul_one]
        have hpm_eq : p + m + (len - m) = p + len := by omega
        rw [hpm_eq] at hrest_cost
        have hmono_le : ∀ a b, a ≤ b → r a ≤ r b := by
          intro a b hab
          obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab hle hgt hrm hrest_ne hrest_mem hrest_cov hrest_cost ih
          induction c with
          | zero => exact le_refl _
          | succ s ihs => exact le_trans ihs (hmono (a + s))
        have h1 := hmono_le p (p + m) (by omega)
        have h2 := hmono_le (p + m) (p + len) (by omega)
        omega

lemma match_one_interval {e W d M : ℕ}
    (words : Fin M → Fin W → ZMod 2)
    (hhit : ∀ (c : Fin d → Fin W → ZMod 2) (rhs : Fin d → ZMod 2),
      (∃ x : Fin W → ZMod 2, ∀ r : Fin d, ∑ b : Fin W, c r b * x b = rhs r) →
      ∃ m : Fin M, ∀ r : Fin d, ∑ b : Fin W, c r b * words m b = rhs r)
    (S0 : Submodule (ZMod 2) (Fin e → ZMod 2))
    (l r : ℕ) (hlr : l ≤ r) (hrW : r ≤ W)
    (col : ℕ → (Fin e → ZMod 2))
    (S1 : Submodule (ZMod 2) (Fin e → ZMod 2))
    (hS1 : S1 = S0 ⊔ Submodule.span (ZMod 2) (Set.image col {b : ℕ | l ≤ b ∧ b < r}))
    (hdim : Module.finrank (ZMod 2) S1 - Module.finrank (ZMod 2) S0 ≤ d)
    (res : Fin e → ZMod 2) (hres : res ∈ S1) :
    ∃ m : Fin M,
      res - ∑ b : Fin W, (if l ≤ b.val ∧ b.val < r then words m b else 0) • col b.val ∈ S0 := by
  have hS0le : S0 ≤ S1 := by rw [hS1]; exact le_sup_left
  let S0sub : Submodule (ZMod 2) S1 := S0.comap S1.subtype
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl S0sub
  have hfinS0sub : Module.finrank (ZMod 2) S0sub = Module.finrank (ZMod 2) S0 := by
    let eS0 : S0 ≃ₗ[ZMod 2] S0sub :=
      { toFun := fun x => ⟨⟨x.1, hS0le x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eS0.finrank_eq.symm
  have hfinN_add : Module.finrank (ZMod 2) S0sub + Module.finrank (ZMod 2) N =
      Module.finrank (ZMod 2) S1 := Submodule.finrank_add_eq_of_isCompl hN
  have hfinN : Module.finrank (ZMod 2) N ≤ d := by omega
  let eSN : (S0sub × N) ≃ₗ[ZMod 2] S1 := Submodule.prodEquivOfIsCompl S0sub N hN
  let projN : S1 →ₗ[ZMod 2] N := (LinearMap.snd (ZMod 2) S0sub N).comp eSN.symm.toLinearMap
  have hprojN_ker : ∀ z : S1, projN z = 0 ↔ z ∈ S0sub := by
    intro z
    constructor
    · intro hz
      have h1 : eSN (eSN.symm z) = z := eSN.apply_symm_apply z
      have h2 : (eSN.symm z).2 = 0 := hz
      have h3 : (eSN.symm z).1.1 = z := by
        have : eSN (eSN.symm z) = (eSN.symm z).1.1 + (eSN.symm z).2.1 := rfl
        rw [h1, h2] at this
        simpa using this.symm
      rw [← h3]
      exact (eSN.symm z).1.2
    · intro hz
      have he : eSN (⟨z, hz⟩, 0) = z := by
        change z + 0 = z; exact add_zero z
      dsimp only [projN]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he,
        LinearEquiv.symm_apply_apply, LinearMap.snd_apply]
  letI : Module.Free (ZMod 2) N := Module.Free.of_divisionRing (ZMod 2) N
  let bN : Module.Basis (Fin (Module.finrank (ZMod 2) N)) (ZMod 2) N := Module.finBasis (ZMod 2) N
  have hcol_mem : ∀ b : Fin W, l ≤ b.val ∧ b.val < r → col b.val ∈ S1 := by
    intro b hb
    rw [hS1]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨b.val, hb, rfl⟩)
  let colS1 : Fin W → S1 := fun b =>
    if hb : l ≤ b.val ∧ b.val < r then ⟨col b.val, hcol_mem b hb⟩ else 0
  let c : Fin d → Fin W → ZMod 2 := fun j b =>
    if hj : j.val < Module.finrank (ZMod 2) N then bN.coord ⟨j.val, hj⟩ (projN (colS1 b)) else 0
  let rhs : Fin d → ZMod 2 := fun j =>
    if hj : j.val < Module.finrank (ZMod 2) N then bN.coord ⟨j.val, hj⟩ (projN ⟨res, hres⟩) else 0
  have hcons : ∃ x : Fin W → ZMod 2, ∀ j : Fin d, ∑ b : Fin W, c j b * x b = rhs j := by
    have hres_sup : res ∈ S0 ⊔ Submodule.span (ZMod 2) (Set.image col {b : ℕ | l ≤ b ∧ b < r}) :=
      hS1 ▸ hres
    rcases Submodule.mem_sup.mp hres_sup with ⟨y, hyS0, z, hzSpan, hyz⟩
    have hz_comb : ∃ x : Fin W → ZMod 2, z = ∑ b : Fin W, x b • (colS1 b : Fin e → ZMod 2) := by
      have hsub : Set.image col {b : ℕ | l ≤ b ∧ b < r} ⊆
          Set.range (fun b : Fin W => (colS1 b : Fin e → ZMod 2)) := by
        rintro _ ⟨b, ⟨hlb, hbr⟩, rfl⟩
        refine ⟨⟨b, by omega⟩, ?_⟩
        simp [colS1, hlb, hbr]
      have hz' : z ∈ Submodule.span (ZMod 2) (Set.range (fun b : Fin W => (colS1 b : Fin e → ZMod 2))) :=
        Submodule.span_mono hsub hzSpan
      rw [Submodule.mem_span_range_iff_exists_fun] at hz'
      rcases hz' with ⟨x, hx⟩
      exact ⟨x, hx.symm⟩
    rcases hz_comb with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro j
    dsimp only [c, rhs]
    split_ifs with hj
    · have hsum_eq : (⟨res, hres⟩ : S1) - ∑ b : Fin W, x b • colS1 b ∈ S0sub := by
        change res - (∑ b : Fin W, x b • colS1 b : S1).1 ∈ S0
        have hcoe : (∑ b : Fin W, x b • colS1 b : S1).1 = z := by
          rw [hx, show (∑ b : Fin W, x b • colS1 b : S1).1 =
            S1.subtype (∑ b : Fin W, x b • colS1 b) from rfl, map_sum]
          apply Finset.sum_congr rfl; intro b _; simp
        rw [hcoe, ← hyz]
        simpa using hyS0
      have hproj_eq : projN (∑ b : Fin W, x b • colS1 b) = projN ⟨res, hres⟩ := by
        have h0 : projN (⟨res, hres⟩ - ∑ b : Fin W, x b • colS1 b) = 0 :=
          (hprojN_ker _).mpr hsum_eq
        rw [map_sub, sub_eq_zero] at h0
        exact h0.symm
      rw [← hproj_eq, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    · simp
  obtain ⟨m, hm⟩ := hhit c rhs hcons
  refine ⟨m, ?_⟩
  have hdiff_mem : (⟨res, hres⟩ : S1) - ∑ b : Fin W, words m b • colS1 b ∈ S0sub := by
    rw [← hprojN_ker, map_sub, sub_eq_zero]
    apply bN.repr.injective
    ext idx
    change bN.coord idx (projN ⟨res, hres⟩) = bN.coord idx (projN (∑ b : Fin W, words m b • colS1 b))
    have hidx : idx.val < d := lt_of_lt_of_le idx.isLt hfinN
    have hj := hm ⟨idx.val, hidx⟩
    dsimp only [c, rhs] at hj
    rw [dif_pos idx.isLt] at hj
    have hidx_eq : (⟨idx.val, idx.isLt⟩ : Fin (Module.finrank (ZMod 2) N)) = idx := Fin.ext rfl
    rw [hidx_eq] at hj
    rw [← hj, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [dif_pos idx.isLt, hidx_eq, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hcoe_eq : (∑ b : Fin W, words m b • colS1 b : S1).1 =
      ∑ b : Fin W, (if l ≤ b.val ∧ b.val < r then words m b else 0) • col b.val := by
    rw [show (∑ b : Fin W, words m b • colS1 b : S1).1 =
      S1.subtype (∑ b : Fin W, words m b • colS1 b) from rfl, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul]
    dsimp only [colS1]
    split_ifs <;> simp
  change res - (∑ b : Fin W, words m b • colS1 b : S1).1 ∈ S0 at hdiff_mem
  rwa [hcoe_eq] at hdiff_mem

end Decomposition

end PEqualNP.Outside.L_lib_1872.Compile

namespace PEqualNP.Outside.L_lib_1872

set_option maxHeartbeats 0 in
lemma parity_compile : (
∀ (t u d : Nat), u ≤ t → 0 < d →
  let W := 2^u
  let M := (d*(W+1)+1)*2^d
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  ∃ B : PEqualNP.CircuitLowerBounds.Circuit, legal B ∧
    B.size ≤ t+2*(W+2^(t-u))+M*(W+1)^3 ∧
    ∀ (k q e : Nat), k ≤ 2^t →
      let V := Fin q → Fin k → ZMod 2
      ∀ (A : V →ₗ[ZMod 2] (Fin e → ZMod 2)) (v : V),
        let D := Module.finrank (ZMod 2) (LinearMap.range A)
        let H := (k+W-1)/W
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.gates.take B.size = B.gates ∧
          C.size ≤ B.size+(D+d-1)/d+2*q*H ∧ ∃ out : Fin q → Fin (t+2+C.size),
            A (fun i j =>
              let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false,true]
              if (C.wires raw).getD (out i).val false then (1 : ZMod 2) else 0) = A v) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_lib_1872.Compile in
  intro t u d hut hd W M legal
  obtain ⟨words, hhit⟩ := exists_hitting_family W d hd
  obtain ⟨gsNeg, lit, hvalNeg, hlenNeg, hlitLt, hevalNeg⟩ := buildNegs t
  have hwtNeg : t + 1 < (t + 2) + gsNeg.length := by omega
  have hwfNeg : t < (t + 2) + gsNeg.length := by omega
  obtain ⟨gsLow, lowEq, hvalLow, hlenLow, hlowLt, hevalLow⟩ :=
    buildMinterms (t + 2) (t + 1) u gsNeg hvalNeg hwtNeg
      (fun l b => lit ⟨l.val, by omega⟩ b) (fun l b => hlitLt ⟨l.val, by omega⟩ b)
  have hwtLow : t + 1 < (t + 2) + (gsNeg ++ gsLow).length := by rw [List.length_append]; omega
  obtain ⟨gsHigh, highEq, hvalHigh, hlenHigh, hhighLt, hevalHigh⟩ :=
    buildMinterms (t + 2) (t + 1) (t - u) (gsNeg ++ gsLow) hvalLow hwtLow
      (fun l b => lit ⟨u + l.val, by omega⟩ b)
      (fun l b => by have := hlitLt ⟨u + l.val, by omega⟩ b; rw [List.length_append]; omega)
  let gsLH := (gsNeg ++ gsLow) ++ gsHigh
  have hwfLH : t < (t + 2) + gsLH.length := by simp only [gsLH, List.length_append]; omega
  have hlowLH : ∀ a : Fin W, lowEq a < (t + 2) + gsLH.length := fun a => by
    have := hlowLt a; simp only [gsLH, List.length_append] at this ⊢; omega
  obtain ⟨gsClip, clip, hvalB, hlenClip, hclipLt, hevalClip⟩ :=
    buildClipsAll (t + 2) t W M gsLH hvalHigh hwfLH lowEq hlowLH words
  let B : Circuit := ⟨gsLH ++ gsClip, 0⟩
  have hBsize : B.size ≤ t + 2 * (W + 2 ^ (t - u)) + M * (W + 1) ^ 3 := by
    simp only [B, Circuit.size, gsLH, List.length_append]
    have hW : 2 ^ u = W := rfl
    omega
  have hraw_len : ∀ j : ℕ, (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]).length = t + 2 := by
    intro j; simp
  have hraw_bit : ∀ (j : ℕ) (l : Fin t),
      (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]).getD l.val false = j.testBit l.val := by
    intro j l
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos l.isLt]
    simp
  have hraw_false : ∀ j : ℕ,
      (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]).getD t false = false := by
    intro j
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp
  have hraw_true : ∀ j : ℕ,
      (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]).getD (t + 1) false = true := by
    intro j
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp
  have hB_low : ∀ (j : ℕ) (a : Fin W),
      (evalGates gsLH (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true])).getD (lowEq a) false =
        decide (j % W = a.val) := by
    intro j a
    let raw := List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]
    have hp := evalGates_getD_prefix (gsNeg ++ gsLow) gsHigh raw (lowEq a)
      (by rw [hraw_len]; exact hlowLt a)
    dsimp only [gsLH]
    rw [hp, hevalLow raw (hraw_len j) (by rw [evalGates_getD_init gsNeg raw (t + 1) (by rw [hraw_len]; omega)]; exact hraw_true j)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hiff : (∀ l : Fin u, (evalGates gsNeg raw).getD (lit ⟨l.val, by omega⟩ (a.val.testBit l.val)) false = true) ↔
        ∀ l : Fin u, (j % W).testBit l.val = a.val.testBit l.val := by
      constructor <;> intro h l
      · have hl := h l
        rw [hevalNeg raw (hraw_len j), hraw_bit j ⟨l.val, by omega⟩] at hl
        simp only [beq_iff_eq] at hl
        rw [Nat.testBit_mod_two_pow, decide_eq_true l.isLt, Bool.true_and]
        exact hl
      · rw [hevalNeg raw (hraw_len j), hraw_bit j ⟨l.val, by omega⟩, beq_iff_eq]
        have hl := h l
        rw [Nat.testBit_mod_two_pow, decide_eq_true l.isLt, Bool.true_and] at hl
        exact hl
    rw [hiff]
    exact testBit_eq_iff_lt_two_pow (Nat.mod_lt j (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))) a.isLt
  have hB_high : ∀ (j : ℕ), j < 2 ^ t → ∀ (h : Fin (2 ^ (t - u))),
      (evalGates B.gates (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true])).getD (highEq h) false =
        decide (j / W = h.val) := by
    intro j hj h
    let raw := List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]
    have hp := evalGates_getD_prefix gsLH gsClip raw (highEq h) (by rw [hraw_len]; exact hhighLt h)
    change (evalGates (gsLH ++ gsClip) raw).getD (highEq h) false = _
    rw [hp]
    dsimp only [gsLH]
    rw [hevalHigh raw (hraw_len j) (by rw [evalGates_getD_init (gsNeg ++ gsLow) raw (t + 1) (by rw [hraw_len]; omega)]; exact hraw_true j)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hiff : (∀ l : Fin (t - u), (evalGates (gsNeg ++ gsLow) raw).getD
          (lit ⟨u + l.val, by omega⟩ (h.val.testBit l.val)) false = true) ↔
        ∀ l : Fin (t - u), (j / W).testBit l.val = h.val.testBit l.val := by
      constructor <;> intro h' l
      · have hl := h' l
        rw [evalGates_getD_prefix gsNeg gsLow raw _ (by rw [hraw_len]; exact hlitLt _ _),
          hevalNeg raw (hraw_len j), hraw_bit j ⟨u + l.val, by omega⟩, beq_iff_eq] at hl
        rw [Nat.testBit_div_two_pow, add_comm]; exact hl
      · rw [evalGates_getD_prefix gsNeg gsLow raw _ (by rw [hraw_len]; exact hlitLt _ _),
          hevalNeg raw (hraw_len j), hraw_bit j ⟨u + l.val, by omega⟩, beq_iff_eq]
        have hl := h' l
        rw [Nat.testBit_div_two_pow, add_comm] at hl; exact hl
    rw [hiff]
    have hjdiv : j / W < 2 ^ (t - u) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))]
      calc j < 2 ^ t := hj
        _ = 2 ^ (t - u) * W := by dsimp only [W]; rw [← pow_add, Nat.sub_add_cancel hut]
    exact testBit_eq_iff_lt_two_pow hjdiv h.isLt
  have hB_clip : ∀ (j : ℕ) (m : Fin M) (l r : ℕ), l ≤ r → r ≤ W →
      (evalGates B.gates (List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true])).getD (clip m l r) false =
        decide (l ≤ j % W ∧ j % W < r ∧ words m ⟨j % W, Nat.mod_lt j (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩ = 1) := by
    intro j m l r hlr hrW
    let raw := List.ofFn (fun l : Fin t => j.testBit l.val) ++ [false, true]
    change (evalGates (gsLH ++ gsClip) raw).getD (clip m l r) false = _
    rw [hevalClip raw (hraw_len j) (by rw [evalGates_getD_init gsLH raw t (by rw [hraw_len]; omega)]; exact hraw_false j) m l r hlr hrW]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, hla, har, hwa, haeq⟩
      rw [hB_low j a, decide_eq_true_eq] at haeq
      have ha_eq : a = ⟨j % W, Nat.mod_lt j (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩ :=
        Fin.ext haeq.symm
      subst ha_eq
      exact ⟨hla, har, hwa⟩
    · rintro ⟨hlj, hjr, hwj⟩
      refine ⟨⟨j % W, Nat.mod_lt j (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))⟩, hlj, hjr, hwj, ?_⟩
      rw [hB_low j]; simp
  refine ⟨B, hvalB, hBsize, ?_⟩
  intro k q e hk V A v D H
  by_cases hkq : k = 0 ∨ q = 0
  · refine ⟨B, hvalB, by simp [B, Circuit.size], le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      fun _ => ⟨t, by simp only [B, Circuit.size]; omega⟩, ?_⟩
    congr 1
    ext i j
    rcases hkq with rfl | rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
  · have hkpos : 0 < k := by omega
    have hqpos : 0 < q := by omega
    have hWpos : 0 < W := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
    have hHpos : 0 < H := by
      dsimp only [H]
      exact Nat.div_pos (by omega) hWpos
    have hk_le_HW : k ≤ H * W := by
      dsimp only [H]
      have h1 := Nat.div_add_mod (k + W - 1) W
      have h2 := Nat.mod_lt (k + W - 1) hWpos
      rw [mul_comm] at h1
      omega
    have hH_le_high : H ≤ 2 ^ (t - u) := by
      dsimp only [H]
      rw [Nat.div_le_iff_le_mul_add_pred hWpos]
      have hpow : 2 ^ t = W * 2 ^ (t - u) := by dsimp only [W]; rw [← pow_add, Nat.add_sub_cancel' hut]
      omega
    let col : ℕ → (Fin e → ZMod 2) := fun idx =>
      if hidx : idx < q * k then
        let i : Fin q := ⟨idx / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let j : Fin k := ⟨idx % k, Nat.mod_lt idx hkpos⟩
        A (fun i' j' => if i' = i ∧ j' = j then 1 else 0)
      else 0
    let S : ℕ → Submodule (ZMod 2) (Fin e → ZMod 2) := fun p =>
      Submodule.span (ZMod 2) (Set.image col {idx : ℕ | idx < p})
    let r : ℕ → ℕ := fun p => Module.finrank (ZMod 2) (S p)
    have hS_mono : ∀ p, S p ≤ S (p + 1) := fun p =>
      Submodule.span_mono (Set.image_mono (fun _ hx => Nat.lt_succ_of_lt hx))
    have hr_mono : ∀ p, r p ≤ r (p + 1) := fun p => Submodule.finrank_mono (hS_mono p)
    have hr_step : ∀ p, r (p + 1) ≤ r p + 1 := by
      intro p
      have hSp1 : S (p + 1) = S p ⊔ Submodule.span (ZMod 2) {col p} := by
        dsimp only [S]
        rw [← Submodule.span_union]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨idx, hlt, rfl⟩
          by_cases hlt' : idx < p
          · left; exact ⟨idx, hlt', rfl⟩
          · right; have : idx = p := by omega
            rw [this]
        · rintro (⟨idx, hlt, rfl⟩ | rfl)
          · exact ⟨idx, Nat.lt_succ_of_lt hlt, rfl⟩
          · exact ⟨p, Nat.lt_succ_self p, rfl⟩
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S p) (Submodule.span (ZMod 2) {col p})
      rw [← hSp1] at h1
      have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({col p} : Set (Fin e → ZMod 2))) ≤ 1 := by
        by_cases h0 : col p = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]
      dsimp only [r]
      omega
    have hS0 : S 0 = ⊥ := by
      dsimp only [S]
      have : Set.image col {idx : ℕ | idx < 0} = ∅ := by ext x; simp
      rw [this, Submodule.span_empty]
    have hSqk : S (q * k) = LinearMap.range A := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨idx, hidx, rfl⟩
        have hidx' : idx < q * k := hidx
        dsimp only [col]
        rw [dif_pos hidx']
        exact LinearMap.mem_range_self A _
      · rintro _ ⟨w, rfl⟩
        have hw_exp : w = ∑ i : Fin q, ∑ j : Fin k, w i j • (fun i' j' => if i' = i ∧ j' = j then (1 : ZMod 2) else 0) := by
          ext i j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne; simp [Ne.symm hne]
            · intro h'; exact absurd (Finset.mem_univ j) h'
          · intro i' _ hne
            apply Finset.sum_eq_zero; intro j' _; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ i) h'
        rw [hw_exp, map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_sum]
        apply Submodule.sum_mem
        intro j _
        rw [map_smul]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨i.val * k + j.val, ?_, ?_⟩
        · have : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right k i.isLt)
        · have hidx : i.val * k + j.val < q * k := by
            have : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.succ_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right k i.isLt)
          dsimp only [col]
          rw [dif_pos hidx]
          have hdiv : (i.val * k + j.val) / k = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j.isLt, add_zero]
          have hmod : (i.val * k + j.val) % k = j.val := by
            rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hi_eq : (⟨(i.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm k q]; exact hidx)⟩ : Fin q) = i :=
            Fin.ext hdiv
          have hj_eq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = j :=
            Fin.ext hmod
          rw [hi_eq, hj_eq]
    let blkLen : Fin H → ℕ := fun h => min W (k - h.val * W)
    have hblkLen_pos : ∀ h : Fin H, 0 < blkLen h := by
      intro h
      dsimp only [blkLen]
      have hlt : h.val * W < k := by
        have h1 : h.val + 1 ≤ H := h.isLt
        dsimp only [H] at h1
        have h2 := Nat.div_mul_le_self (k + W - 1) W
        have h3 : (h.val + 1) * W ≤ (k + W - 1) / W * W := Nat.mul_le_mul_right W h1
        rw [Nat.succ_mul] at h3
        omega
      omega
    have hblkLen_le : ∀ h : Fin H, blkLen h ≤ W := fun h => Nat.min_le_left _ _
    let blkStart : Fin q → Fin H → ℕ := fun i h => i.val * k + h.val * W
    have hcut : ∀ (i : Fin q) (h : Fin H),
        ∃ ivs : List (ℕ × ℕ),
          ivs ≠ [] ∧
          (∀ iv ∈ ivs, iv.1 < iv.2 ∧ iv.2 ≤ blkLen h ∧
            r (blkStart i h + iv.2) - r (blkStart i h + iv.1) ≤ d) ∧
          (∀ b : ℕ, b < blkLen h → (ivs.filter (fun iv => decide (iv.1 ≤ b ∧ b < iv.2))).length = 1) ∧
          (∀ idx (hidx : idx < ivs.length) jdx (hjdx : jdx < ivs.length), idx < jdx →
            (ivs[idx]'hidx).2 ≤ (ivs[jdx]'hjdx).1) ∧
          d * (ivs.length - 1) ≤ r (blkStart i h + blkLen h) - r (blkStart i h) :=
      fun i h => cutBlock r hr_mono hr_step d hd (blkLen h) (blkStart i h) (hblkLen_pos h)
    choose ivs hivs_ne hivs_mem hivs_cov hivs_ord hivs_cost using hcut
    have hblk_end : ∀ (i : Fin q) (h : Fin H),
        blkStart i h + blkLen h =
          if hlast : h.val + 1 < H then blkStart i ⟨h.val + 1, hlast⟩ else (i.val + 1) * k := by
      intro i h
      dsimp only [blkStart, blkLen]
      split_ifs with hlast
      · have hle : W ≤ k - h.val * W := by
          have h1 : h.val + 1 < H := hlast
          dsimp only [H] at h1
          have h2 : (h.val + 2) * W ≤ (k + W - 1) / W * W := Nat.mul_le_mul_right W h1
          have h3 := Nat.div_mul_le_self (k + W - 1) W
          rw [show h.val + 2 = h.val + 1 + 1 by omega, Nat.succ_mul, Nat.succ_mul] at h2
          omega
        rw [Nat.min_eq_left hle, Nat.succ_mul]
        omega
      · have hheq : h.val + 1 = H := by omega
        have hle : k - h.val * W ≤ W := by
          have : k ≤ (h.val + 1) * W := by rw [hheq]; exact hk_le_HW
          rw [Nat.succ_mul] at this
          omega
        have hlt : h.val * W < k := by
          have := hblkLen_pos h
          dsimp only [blkLen] at this
          omega
        rw [Nat.min_eq_right hle, Nat.succ_mul]
        omega
    have hsum_blk : ∑ i : Fin q, ∑ h : Fin H, (r (blkStart i h + blkLen h) - r (blkStart i h)) = D := by
      have hinner : ∀ i : Fin q,
          ∑ h : Fin H, (r (blkStart i h + blkLen h) - r (blkStart i h)) =
            r ((i.val + 1) * k) - r (i.val * k) := by
        intro i
        have htel : ∀ (n : ℕ) (hn : n ≤ H),
            ∑ h : Fin n, (r (blkStart i ⟨h.val, by omega⟩ + blkLen ⟨h.val, by omega⟩) -
              r (blkStart i ⟨h.val, by omega⟩)) =
              (if hlt : n < H then r (blkStart i ⟨n, hlt⟩) else r ((i.val + 1) * k)) - r (i.val * k) := by
          intro n hn
          induction n with
          | zero =>
            simp [hHpos, blkStart]
          | succ m ihm =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm (by omega)]
            rw [dif_pos (by omega : m < H)]
            have hend := hblk_end i ⟨m, by omega⟩
            dsimp only at hend
            have hmono_le : ∀ a b, a ≤ b → r a ≤ r b := by
              intro a b hab
              obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
              clear hab ihm hend
              induction c with
              | zero => exact le_refl _
              | succ s ihs => exact le_trans ihs (hr_mono (a + s))
            have h1 : r (i.val * k) ≤ r (blkStart i ⟨m, by omega⟩) :=
              hmono_le _ _ (by dsimp only [blkStart]; omega)
            have h2 : r (blkStart i ⟨m, by omega⟩) ≤ r (blkStart i ⟨m, by omega⟩ + blkLen ⟨m, by omega⟩) :=
              hmono_le _ _ (by omega)
            split_ifs at hend ⊢ with hm1
            · rw [hend] at h2 ⊢; omega
            · rw [hend] at h2 ⊢; omega
        have := htel H (le_refl H)
        rw [dif_neg (lt_irrefl H)] at this
        exact this
      simp_rw [hinner]
      have houter : ∀ (n : ℕ) (hn : n ≤ q),
          ∑ i : Fin n, (r ((i.val + 1) * k) - r (i.val * k)) = r (n * k) - r 0 := by
        intro n hn
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm (by omega)]
          have hmono_le : ∀ a b, a ≤ b → r a ≤ r b := by
            intro a b hab
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
            clear hab ihm
            induction c with
            | zero => exact le_refl _
            | succ s ihs => exact le_trans ihs (hr_mono (a + s))
          have h1 : r 0 ≤ r (m * k) := hmono_le 0 (m * k) (Nat.zero_le _)
          have h2 : r (m * k) ≤ r ((m + 1) * k) := hmono_le _ _ (by rw [Nat.succ_mul]; omega)
          omega
      rw [houter q (le_refl q)]
      have hr0 : r 0 = 0 := by dsimp only [r]; rw [hS0]; exact finrank_bot (ZMod 2) (Fin e → ZMod 2)
      have hrqk : r (q * k) = D := by dsimp only [r, D]; rw [hSqk]
      rw [hr0, hrqk, Nat.sub_zero]
    have hcost_total : (∑ i : Fin q, ∑ h : Fin H, ((ivs i h).length - 1)) ≤ (D + d - 1) / d := by
      have hmul : d * ∑ i : Fin q, ∑ h : Fin H, ((ivs i h).length - 1) ≤ D := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin q, d * ∑ h : Fin H, ((ivs i h).length - 1)
            = ∑ i : Fin q, ∑ h : Fin H, d * ((ivs i h).length - 1) := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin q, ∑ h : Fin H, (r (blkStart i h + blkLen h) - r (blkStart i h)) := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro h _
              exact hivs_cost i h
          _ = D := hsum_blk
      calc ∑ i : Fin q, ∑ h : Fin H, ((ivs i h).length - 1)
          ≤ D / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmul)
        _ ≤ (D + d - 1) / d := Nat.div_le_div_right (by omega)
    have hmatch_blk : ∀ (i : Fin q) (h : Fin H) (res : Fin e → ZMod 2),
        res ∈ S (blkStart i h + blkLen h) →
        ∃ ms : List (Fin M),
          ms.length = (ivs i h).length ∧
          res - ∑ b : Fin W,
            (if hb : b.val < blkLen h then
              if ((ivs i h).zip ms).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
              then (1 : ZMod 2) else 0
            else 0) • col (blkStart i h + b.val) ∈ S (blkStart i h) := by
      intro i h
      have hlist : ∀ (L : List (ℕ × ℕ)) (p0 p1 : ℕ),
          (∀ iv ∈ L, iv.1 < iv.2 ∧ iv.2 ≤ blkLen h ∧ r (blkStart i h + iv.2) - r (blkStart i h + iv.1) ≤ d) →
          (∀ b : ℕ, p0 ≤ b → b < p1 → (L.filter (fun iv => decide (iv.1 ≤ b ∧ b < iv.2))).length = 1) →
          (∀ iv ∈ L, p0 ≤ iv.1 ∧ iv.2 ≤ p1) →
          (∀ idx (hidx : idx < L.length) jdx (hjdx : jdx < L.length), idx < jdx → (L[idx]'hidx).2 ≤ (L[jdx]'hjdx).1) →
          p0 ≤ p1 → p1 ≤ blkLen h →
          ∀ (res : Fin e → ZMod 2), res ∈ S (blkStart i h + p1) →
          ∃ ms : List (Fin M),
            ms.length = L.length ∧
            res - ∑ b : Fin W,
              (if p0 ≤ b.val ∧ b.val < p1 then
                if (L.zip ms).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                then (1 : ZMod 2) else 0
              else 0) • col (blkStart i h + b.val) ∈ S (blkStart i h + p0) := by
        intro L
        induction L using List.reverseRecOn with
        | nil =>
          intro p0 p1 _ hcov _ _ hp01 _ res hres
          have hp0eq : p0 = p1 := by
            by_contra hne
            have := hcov p0 (le_refl _) (by omega)
            simp at this
          subst hp0eq
          refine ⟨[], rfl, ?_⟩
          have h0 : (∑ b : Fin W, (if p0 ≤ b.val ∧ b.val < p0 then
              if (([] : List (ℕ × ℕ)).zip ([] : List (Fin M))).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
              then (1 : ZMod 2) else 0 else 0) • col (blkStart i h + b.val)) = 0 := by
            apply Finset.sum_eq_zero; intro b _; simp
          rw [h0, sub_zero]
          exact hres
        | append_singleton L0 iv ih =>
          intro p0 p1 hmem hcov hbounds hord hp01 hp1 res hres
          have hiv_mem := hmem iv (by simp)
          have hiv_bnd := hbounds iv (by simp)
          have hiv_r : iv.2 = p1 := by
            by_contra hne
            have hlt : iv.2 < p1 := by omega
            have h1 := hcov iv.2 (by omega) hlt
            rw [List.filter_append, List.length_append] at h1
            have h2 : ([iv].filter (fun x => decide (x.1 ≤ iv.2 ∧ iv.2 < x.2))).length = 0 := by simp
            rw [h2, add_zero] at h1
            have hne0 : (L0.filter (fun x => decide (x.1 ≤ iv.2 ∧ iv.2 < x.2))) ≠ [] :=
              List.ne_nil_of_length_pos (by omega)
            rcases List.exists_mem_of_ne_nil _ hne0 with ⟨iv', hiv'⟩
            rcases List.mem_filter.mp hiv' with ⟨hiv'L0, hiv'c⟩
            simp only [decide_eq_true_eq] at hiv'c
            rcases List.mem_iff_getElem.mp hiv'L0 with ⟨idx, hidx, rfl⟩
            have hord' := hord idx (by rw [List.length_append]; omega) L0.length
              (by rw [List.length_append, List.length_singleton]; omega) hidx
            simp only [List.getElem_append_left hidx, List.getElem_append_right (le_refl L0.length),
              Nat.sub_self, List.getElem_singleton] at hord'
            omega
          have hS1_eq : S (blkStart i h + p1) =
              S (blkStart i h + iv.1) ⊔ Submodule.span (ZMod 2)
                (Set.image (fun b => col (blkStart i h + b)) {b : ℕ | iv.1 ≤ b ∧ b < iv.2}) := by
            rw [← hiv_r]
            dsimp only [S]
            rw [← Submodule.span_union]
            congr 1
            ext y
            simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union]
            constructor
            · rintro ⟨idx, hlt, rfl⟩
              by_cases h1 : idx < blkStart i h + iv.1
              · left; exact ⟨idx, h1, rfl⟩
              · right; refine ⟨idx - blkStart i h, ⟨by omega, by omega⟩, ?_⟩
                congr 1; omega
            · rintro (⟨idx, hlt, rfl⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩)
              · exact ⟨idx, by omega, rfl⟩
              · exact ⟨blkStart i h + b, by omega, rfl⟩
          obtain ⟨mLast, hmLast⟩ := match_one_interval words hhit
            (S (blkStart i h + iv.1)) iv.1 iv.2 (by omega) (le_trans hiv_mem.2.1 (hblkLen_le h))
            (fun b => col (blkStart i h + b)) (S (blkStart i h + p1)) hS1_eq
            (by rw [← hiv_r]; exact hiv_mem.2.2) res hres
          have hL0_bounds : ∀ iv' ∈ L0, p0 ≤ iv'.1 ∧ iv'.2 ≤ iv.1 := by
            intro iv' hiv'
            refine ⟨(hbounds iv' (List.mem_append_left _ hiv')).1, ?_⟩
            rcases List.mem_iff_getElem.mp hiv' with ⟨idx, hidx, rfl⟩
            have hord' := hord idx (by rw [List.length_append]; omega) L0.length
              (by rw [List.length_append, List.length_singleton]; omega) hidx
            simp only [List.getElem_append_left hidx, List.getElem_append_right (le_refl L0.length),
              Nat.sub_self, List.getElem_singleton] at hord'
            exact hord'
          have hL0_cov : ∀ b : ℕ, p0 ≤ b → b < iv.1 →
              (L0.filter (fun x => decide (x.1 ≤ b ∧ b < x.2))).length = 1 := by
            intro b h1 h2
            have hc := hcov b h1 (by omega)
            rw [List.filter_append, List.length_append] at hc
            have h0 : ([iv].filter (fun x => decide (x.1 ≤ b ∧ b < x.2))).length = 0 := by
              simp; omega
            omega
          have hL0_ord : ∀ idx (hidx : idx < L0.length) jdx (hjdx : jdx < L0.length), idx < jdx →
              (L0[idx]'hidx).2 ≤ (L0[jdx]'hjdx).1 := by
            intro idx hidx jdx hjdx hij
            have hord' := hord idx (by rw [List.length_append]; omega) jdx (by rw [List.length_append]; omega) hij
            simpa [List.getElem_append_left hidx, List.getElem_append_left hjdx] using hord'
          obtain ⟨ms0, hms0_len, hms0⟩ := ih p0 iv.1
            (fun x hx => hmem x (List.mem_append_left _ hx))
            hL0_cov hL0_bounds hL0_ord hiv_bnd.1 (by omega) _ hmLast
          refine ⟨ms0 ++ [mLast], by simp [hms0_len], ?_⟩
          have hsum_eq :
              (∑ b : Fin W, (if p0 ≤ b.val ∧ b.val < p1 then
                if ((L0 ++ [iv]).zip (ms0 ++ [mLast])).any
                    (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                then (1 : ZMod 2) else 0 else 0) • col (blkStart i h + b.val)) =
              (∑ b : Fin W, (if iv.1 ≤ b.val ∧ b.val < iv.2 then words mLast b else 0) • col (blkStart i h + b.val)) +
              (∑ b : Fin W, (if p0 ≤ b.val ∧ b.val < iv.1 then
                if (L0.zip ms0).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                then (1 : ZMod 2) else 0 else 0) • col (blkStart i h + b.val)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            rw [← add_smul]
            congr 1
            rw [List.zip_append hms0_len.symm, List.any_append]
            by_cases hb1 : iv.1 ≤ b.val ∧ b.val < iv.2
            · have hL0_false : (L0.zip ms0).any
                  (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1)) = false := by
                rw [List.any_eq_false]
                intro p hp
                have hp1 : p.1 ∈ L0 := (List.of_mem_zip hp).1
                have hle := (hL0_bounds p.1 hp1).2
                simp; omega
              have hlt1 : ¬ (p0 ≤ b.val ∧ b.val < iv.1) := by omega
              have hlt2 : p0 ≤ b.val ∧ b.val < p1 := by omega
              simp only [hlt2, hlt1, hb1, ↓reduceIte, hL0_false, Bool.false_or, add_zero,
                List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false,
                true_and, decide_eq_true_eq]
              have h01 : words mLast b = 0 ∨ words mLast b = 1 := by
                have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide +kernel
                exact this (words mLast b)
              rcases h01 with h0 | h1
              · simp [h0]
              · simp [h1]
            · by_cases hb0 : p0 ≤ b.val ∧ b.val < iv.1
              · have hlt2 : p0 ≤ b.val ∧ b.val < p1 := by omega
                have hiv_false : ([iv].zip [mLast]).any
                    (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1)) = false := by
                  simp; omega
                simp only [hlt2, hb0, hb1, ↓reduceIte, zero_add]
                rw [hiv_false, Bool.or_false]
              · have hlt2 : ¬ (p0 ≤ b.val ∧ b.val < p1) := by omega
                simp [hlt2, hb0, hb1]
          rw [hsum_eq, ← sub_sub]
          exact hms0
      have hres_ex := hlist (ivs i h) 0 (blkLen h) (hivs_mem i h)
        (fun b _ hb => hivs_cov i h b hb)
        (fun iv hiv => ⟨Nat.zero_le _, (hivs_mem i h iv hiv).2.1⟩)
        (hivs_ord i h) (Nat.zero_le _) (le_refl _)
      intro res hres
      obtain ⟨ms, hms_len, hms⟩ := hres_ex res hres
      refine ⟨ms, hms_len, ?_⟩
      simpa using hms
    have hmatch_all : ∃ ms : Fin q → Fin H → List (Fin M),
        (∀ i h, (ms i h).length = (ivs i h).length) ∧
        A (fun i j =>
          let h : Fin H := ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩
          let b : Fin W := ⟨j.val % W, Nat.mod_lt j.val hWpos⟩
          if ((ivs i h).zip (ms i h)).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
          then (1 : ZMod 2) else 0) = A v := by
      let blkVec : (Fin q → Fin H → List (Fin M)) → Fin q → Fin H → (Fin e → ZMod 2) :=
        fun ms i h => ∑ b : Fin W,
          (if hb : b.val < blkLen h then
            if ((ivs i h).zip (ms i h)).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
            then (1 : ZMod 2) else 0
          else 0) • col (blkStart i h + b.val)
      have hrow : ∀ (i : Fin q) (res : Fin e → ZMod 2), res ∈ S ((i.val + 1) * k) →
          ∃ msRow : Fin H → List (Fin M),
            (∀ h, (msRow h).length = (ivs i h).length) ∧
            res - ∑ h : Fin H, (∑ b : Fin W,
              (if hb : b.val < blkLen h then
                if ((ivs i h).zip (msRow h)).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                then (1 : ZMod 2) else 0
              else 0) • col (blkStart i h + b.val)) ∈ S (i.val * k) := by
        intro i
        have hstepH : ∀ (n : ℕ) (hn : n ≤ H) (res : Fin e → ZMod 2),
            res ∈ S (if hlt : n < H then blkStart i ⟨n, hlt⟩ else (i.val + 1) * k) →
            ∃ msPart : Fin n → List (Fin M),
              (∀ h : Fin n, (msPart h).length = (ivs i ⟨h.val, by omega⟩).length) ∧
              res - ∑ h : Fin n, (∑ b : Fin W,
                (if hb : b.val < blkLen ⟨h.val, by omega⟩ then
                  if ((ivs i ⟨h.val, by omega⟩).zip (msPart h)).any
                      (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                  then (1 : ZMod 2) else 0
                else 0) • col (blkStart i ⟨h.val, by omega⟩ + b.val)) ∈ S (i.val * k) := by
          intro n hn
          induction n with
          | zero =>
            intro res hres
            refine ⟨fun h => Fin.elim0 h, fun h => Fin.elim0 h, ?_⟩
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
            simpa [hHpos, blkStart] using hres
          | succ m ihm =>
            intro res hres
            have hmH : m < H := by omega
            have hend := hblk_end i ⟨m, hmH⟩
            have hres' : res ∈ S (blkStart i ⟨m, hmH⟩ + blkLen ⟨m, hmH⟩) := by
              rw [hend]; exact hres
            obtain ⟨msLast, hlenLast, hremLast⟩ := hmatch_blk i ⟨m, hmH⟩ res hres'
            obtain ⟨msPrev, hlenPrev, hremPrev⟩ := ihm (by omega) _ (by rw [dif_pos hmH]; exact hremLast)
            let msNew : Fin (m + 1) → List (Fin M) := fun h =>
              if hh : h.val < m then msPrev ⟨h.val, hh⟩ else msLast
            refine ⟨msNew, ?_, ?_⟩
            · intro h
              dsimp only [msNew]
              split_ifs with hh
              · exact hlenPrev ⟨h.val, hh⟩
              · have heq : (⟨h.val, by omega⟩ : Fin H) = ⟨m, hmH⟩ := Fin.ext (by dsimp only; omega)
                rw [heq]; exact hlenLast
            · rw [Fin.sum_univ_castSucc, sub_add_eq_sub_sub, sub_right_comm]
              have hlast_eq : msNew (Fin.last m) = msLast := by simp [msNew]
              have hcast_eq : ∀ h : Fin m, msNew h.castSucc = msPrev h := fun h => by
                simp [msNew, h.isLt]
              rw [hlast_eq]
              simp_rw [hcast_eq]
              simp only [Fin.val_castSucc, Fin.val_last]
              exact hremPrev
        intro res hres
        exact hstepH H (le_refl H) res (by simpa [lt_irrefl H] using hres)
      have hfull : ∀ (n : ℕ) (hn : n ≤ q) (res : Fin e → ZMod 2),
          res ∈ S (n * k) →
          ∃ msPart : Fin n → Fin H → List (Fin M),
            (∀ i h, (msPart i h).length = (ivs ⟨i.val, by omega⟩ h).length) ∧
            res - ∑ i : Fin n, ∑ h : Fin H, (∑ b : Fin W,
              (if hb : b.val < blkLen h then
                if ((ivs ⟨i.val, by omega⟩ h).zip (msPart i h)).any
                    (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
                then (1 : ZMod 2) else 0
              else 0) • col (blkStart ⟨i.val, by omega⟩ h + b.val)) ∈ S 0 := by
        intro n hn
        induction n with
        | zero =>
          intro res hres
          refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
          simpa using hres
        | succ m ihm =>
          intro res hres
          obtain ⟨msLast, hlenLast, hremLast⟩ := hrow ⟨m, by omega⟩ res hres
          obtain ⟨msPrev, hlenPrev, hremPrev⟩ := ihm (by omega) _ hremLast
          let msNew : Fin (m + 1) → Fin H → List (Fin M) := fun i h =>
            if hi : i.val < m then msPrev ⟨i.val, hi⟩ h else msLast h
          refine ⟨msNew, ?_, ?_⟩
          · intro i h
            dsimp only [msNew]
            split_ifs with hi
            · exact hlenPrev ⟨i.val, hi⟩ h
            · have heq : (⟨i.val, by omega⟩ : Fin q) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq]; exact hlenLast h
          · rw [Fin.sum_univ_castSucc, sub_add_eq_sub_sub, sub_right_comm]
            have hlast_eq : ∀ h, msNew (Fin.last m) h = msLast h := fun h => by simp [msNew]
            have hcast_eq : ∀ (i : Fin m) h, msNew i.castSucc h = msPrev i h := fun i h => by
              simp [msNew, i.isLt]
            simp_rw [hlast_eq, hcast_eq]
            simp only [Fin.val_castSucc, Fin.val_last]
            exact hremPrev
      have hAv_mem : A v ∈ S (q * k) := by rw [hSqk]; exact LinearMap.mem_range_self A v
      obtain ⟨ms, hms_len, hrem0⟩ := hfull q (le_refl q) (A v) hAv_mem
      rw [hS0, Submodule.mem_bot, sub_eq_zero] at hrem0
      refine ⟨ms, hms_len, ?_⟩
      rw [hrem0]
      let wSol : V := fun i j =>
        let h : Fin H := ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩
        let b : Fin W := ⟨j.val % W, Nat.mod_lt j.val hWpos⟩
        if ((ivs i h).zip (ms i h)).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
        then (1 : ZMod 2) else 0
      have hw_exp : wSol = ∑ i : Fin q, ∑ j : Fin k,
          wSol i j • (fun i' j' => if i' = i ∧ j' = j then (1 : ZMod 2) else 0) := by
        ext i j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [Ne.symm hne]
          · intro h'; exact absurd (Finset.mem_univ j) h'
        · intro i' _ hne
          apply Finset.sum_eq_zero; intro j' _; simp [Ne.symm hne]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      change A wSol = _
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      have hbij : ∑ j : Fin k, wSol i j • A (fun i' j' => if i' = i ∧ j' = j then 1 else 0) =
          ∑ h : Fin H, ∑ b : Fin W,
            (if hb : b.val < blkLen h then
              if ((ivs i h).zip (ms i h)).any (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1))
              then (1 : ZMod 2) else 0
            else 0) • col (blkStart i h + b.val) := by
        rw [← Finset.sum_product', Finset.univ_product_univ]
        have hflt : (∑ p : Fin H × Fin W,
            (if hb : p.2.val < blkLen p.1 then
              if ((ivs i p.1).zip (ms i p.1)).any (fun x => decide (x.1.1 ≤ p.2.val ∧ p.2.val < x.1.2 ∧ words x.2 p.2 = 1))
              then (1 : ZMod 2) else 0
            else 0) • col (blkStart i p.1 + p.2.val)) =
            ∑ p ∈ (Finset.univ : Finset (Fin H × Fin W)).filter (fun p => p.2.val < blkLen p.1),
              (if ((ivs i p.1).zip (ms i p.1)).any (fun x => decide (x.1.1 ≤ p.2.val ∧ p.2.val < x.1.2 ∧ words x.2 p.2 = 1))
              then (1 : ZMod 2) else 0) • col (blkStart i p.1 + p.2.val) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          split_ifs <;> simp
        rw [hflt]
        refine Finset.sum_nbij (fun j : Fin k =>
          (⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩,
           ⟨j.val % W, Nat.mod_lt j.val hWpos⟩)) ?_ ?_ ?_ ?_
        · intro j _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [blkLen]
          have hdiv := Nat.div_add_mod j.val W
          rw [mul_comm] at hdiv
          have hmod := Nat.mod_lt j.val hWpos
          omega
        · intro j1 _ j2 _ heq
          have h1 := congrArg (fun p : Fin H × Fin W => p.1.val) heq
          have h2 := congrArg (fun p : Fin H × Fin W => p.2.val) heq
          dsimp only at h1 h2
          apply Fin.ext
          have hd1 := Nat.div_add_mod j1.val W
          have hd2 := Nat.div_add_mod j2.val W
          rw [← hd1, ← hd2, h1, h2]
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hlt⟩
          have hjk : p.1.val * W + p.2.val < k := by
            have := hblkLen_pos p.1
            dsimp only [blkLen] at hlt this
            omega
          refine ⟨⟨p.1.val * W + p.2.val, hjk⟩, Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · apply Fin.ext
            dsimp only
            rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
          · apply Fin.ext
            dsimp only
            rw [Nat.mul_comm p.1.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        · intro j _
          congr 1
          have hidx_eq : blkStart i ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩ +
              j.val % W = i.val * k + j.val := by
            dsimp only [blkStart]
            have := Nat.div_add_mod j.val W
            rw [mul_comm] at this
            omega
          rw [hidx_eq]
          have hidx_lt : i.val * k + j.val < q * k := by
            have : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.succ_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right k i.isLt)
          dsimp only [col]
          rw [dif_pos hidx_lt]
          have hdiv : (i.val * k + j.val) / k = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j.isLt, add_zero]
          have hmod : (i.val * k + j.val) % k = j.val := by
            rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hi_eq : (⟨(i.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm k q]; exact hidx_lt)⟩ : Fin q) = i :=
            Fin.ext hdiv
          have hj_eq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = j :=
            Fin.ext hmod
          rw [hi_eq, hj_eq]
      simp_rw [map_smul]
      exact hbij
    obtain ⟨ms, hms_len, hAw⟩ := hmatch_all
    let buildOut : ∀ (gs0 : List Gate), ValidGates (t + 2) (B.gates ++ gs0) →
        ∀ (i : Fin q),
        ∃ (gs1 : List Gate) (outW : ℕ),
          ValidGates (t + 2) ((B.gates ++ gs0) ++ gs1) ∧
          gs1.length ≤ (∑ h : Fin H, ((ivs i h).length - 1)) + 2 * H ∧
          outW < (t + 2) + ((B.gates ++ gs0) ++ gs1).length ∧
          ∀ j : Fin k,
            let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
            (evalGates ((B.gates ++ gs0) ++ gs1) raw).getD outW false =
              let h : Fin H := ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩
              let b : Fin W := ⟨j.val % W, Nat.mod_lt j.val hWpos⟩
              ((ivs i h).zip (ms i h)).any
                (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1)) := by
      intro gs0 hval0 i
      have hbuildBlocks : ∀ (n : ℕ) (hn : n ≤ H),
          ∃ (gs1 : List Gate) (blkW : Fin n → ℕ),
            ValidGates (t + 2) ((B.gates ++ gs0) ++ gs1) ∧
            gs1.length ≤ (∑ h : Fin n, ((ivs i ⟨h.val, by omega⟩).length - 1)) + n ∧
            (∀ h : Fin n, blkW h < (t + 2) + ((B.gates ++ gs0) ++ gs1).length) ∧
            ∀ (j : Fin k) (h : Fin n),
              let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
              (evalGates ((B.gates ++ gs0) ++ gs1) raw).getD (blkW h) false =
                (decide (j.val / W = h.val) &&
                  ((ivs i ⟨h.val, by omega⟩).zip (ms i ⟨h.val, by omega⟩)).any
                    (fun p => decide (p.1.1 ≤ j.val % W ∧ j.val % W < p.1.2 ∧
                      words p.2 ⟨j.val % W, Nat.mod_lt j.val hWpos⟩ = 1))) := by
        intro n hn
        induction n with
        | zero =>
          refine ⟨[], fun h => Fin.elim0 h, by simpa using hval0, by simp,
            fun h => Fin.elim0 h, fun _ h => Fin.elim0 h⟩
        | succ m ihm =>
          obtain ⟨gs1, blkW1, hval1, hlen1, hlt1, heval1⟩ := ihm (by omega)
          let hM : Fin H := ⟨m, by omega⟩
          let clipWires : List ℕ := ((ivs i hM).zip (ms i hM)).map (fun p => clip p.2 p.1.1 p.1.2)
          have hcw_lt : ∀ w ∈ clipWires, w < (t + 2) + ((B.gates ++ gs0) ++ gs1).length := by
            intro w hw
            rcases List.mem_map.mp hw with ⟨⟨iv, mp⟩, hzip, rfl⟩
            have hiv := hivs_mem i hM iv (List.of_mem_zip hzip).1
            have := hclipLt mp iv.1 iv.2 (by omega) (le_trans hiv.2.1 (hblkLen_le hM))
            simp only [B, List.length_append] at this ⊢
            omega
          have hwf1 : t < t + 2 := by omega
          obtain ⟨gsOr, orW, hvalOr, hlenOr, horLt, hevalOr⟩ :=
            addOrList (t + 2) t ((B.gates ++ gs0) ++ gs1) hval1 hwf1 clipWires hcw_lt
          let hEqW := highEq ⟨m, lt_of_lt_of_le (by omega : m < H) hH_le_high⟩
          have hhEqLt : hEqW < (t + 2) + (((B.gates ++ gs0) ++ gs1) ++ gsOr).length := by
            have := hhighLt ⟨m, lt_of_lt_of_le (by omega : m < H) hH_le_high⟩
            simp only [B, gsLH, List.length_append] at this ⊢
            omega
          let gAnd : Gate := ⟨GateOp.and, [hEqW, orW]⟩
          let newW := (t + 2) + (((B.gates ++ gs0) ++ gs1) ++ gsOr).length
          let blkW2 : Fin (m + 1) → ℕ := fun h => if hh : h.val < m then blkW1 ⟨h.val, hh⟩ else newW
          refine ⟨gs1 ++ gsOr ++ [gAnd], blkW2, ?_, ?_, ?_, ?_⟩
          · rw [← List.append_assoc, ← List.append_assoc]
            exact validGates_snoc hvalOr (validGate_and hhEqLt horLt)
          · have hcw_len : clipWires.length = (ivs i hM).length := by
              simp [clipWires, List.length_zip, hms_len i hM]
            rw [hcw_len] at hlenOr
            dsimp only [hM] at hlenOr
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, List.length_append, List.length_singleton]
            omega
          · intro h
            dsimp only [blkW2]
            split_ifs with hh
            · have := hlt1 ⟨h.val, hh⟩
              simp only [List.length_append, List.length_singleton] at this ⊢; omega
            · dsimp only [newW]
              simp only [List.length_append, List.length_singleton]; omega
          · intro j h
            let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
            dsimp only [blkW2]
            split_ifs with hh
            · rw [← List.append_assoc, ← List.append_assoc]
              have hp := evalGates_getD_prefix ((B.gates ++ gs0) ++ gs1) (gsOr ++ [gAnd]) raw
                (blkW1 ⟨h.val, hh⟩) (by rw [hraw_len]; exact hlt1 ⟨h.val, hh⟩)
              rw [← List.append_assoc] at hp
              rw [hp, heval1 j ⟨h.val, hh⟩]
            · have hheq : h.val = m := by omega
              rw [← List.append_assoc, ← List.append_assoc]
              have hlast := evalGates_snoc_last (((B.gates ++ gs0) ++ gs1) ++ gsOr) gAnd raw
              rw [hraw_len] at hlast
              dsimp only [newW]
              rw [hlast, eval_and2, hevalOr raw (hraw_len j) (hraw_false j)]
              have hpH := evalGates_getD_prefix B.gates ((gs0 ++ gs1) ++ gsOr) raw hEqW
                (by have := hhighLt ⟨m, lt_of_lt_of_le (by omega : m < H) hH_le_high⟩
                    rw [hraw_len]; simp only [B, gsLH, List.length_append] at this ⊢; omega)
              have hpH' : (evalGates (((B.gates ++ gs0) ++ gs1) ++ gsOr) raw).getD hEqW false =
                  (evalGates B.gates raw).getD hEqW false := by
                simpa [List.append_assoc] using hpH
              rw [hpH', hB_high j.val (lt_of_lt_of_le j.isLt hk)]
              simp only [hheq]
              congr 1
              rw [List.any_map]
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true, Function.comp_apply]
              apply exists_congr
              intro p
              apply and_congr_right
              intro hp
              have hiv := hivs_mem i hM p.1 (List.of_mem_zip hp).1
              have hpC := evalGates_getD_prefix B.gates (gs0 ++ gs1) raw (clip p.2 p.1.1 p.1.2)
                (by have := hclipLt p.2 p.1.1 p.1.2 (by omega) (le_trans hiv.2.1 (hblkLen_le hM))
                    rw [hraw_len]; simp only [B, List.length_append] at this ⊢; omega)
              have hpC' : (evalGates ((B.gates ++ gs0) ++ gs1) raw).getD (clip p.2 p.1.1 p.1.2) false =
                  (evalGates B.gates raw).getD (clip p.2 p.1.1 p.1.2) false := by
                simpa [List.append_assoc] using hpC
              rw [hpC', hB_clip j.val p.2 p.1.1 p.1.2 (by omega) (le_trans hiv.2.1 (hblkLen_le hM))]
      obtain ⟨gs1, blkW, hval1, hlen1, hlt1, heval1⟩ := hbuildBlocks H (le_refl H)
      have hwf1 : t < t + 2 := by omega
      obtain ⟨gsOr, outW, hvalOr, hlenOr, houtLt, hevalOr⟩ :=
        addOrList (t + 2) t ((B.gates ++ gs0) ++ gs1) hval1 hwf1 (List.ofFn blkW)
          (fun w hw => by rcases List.mem_ofFn.mp hw with ⟨h, rfl⟩; exact hlt1 h)
      refine ⟨gs1 ++ gsOr, outW, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc], ?_⟩
      · simp only [List.length_ofFn] at hlenOr
        simp only [Fin.eta] at hlen1
        rw [List.length_append]
        omega
      · intro j
        dsimp only
        let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
        rw [← List.append_assoc, hevalOr raw (hraw_len j) (hraw_false j)]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        let hjH : Fin H := ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩
        constructor
        · rintro ⟨w, hw, htrue⟩
          rcases List.mem_ofFn.mp hw with ⟨h, rfl⟩
          rw [heval1 j h, Bool.and_eq_true, decide_eq_true_eq] at htrue
          have hheq : h = hjH := Fin.ext htrue.1.symm
          subst hheq
          exact htrue.2
        · intro htrue
          refine ⟨blkW hjH, List.mem_ofFn.mpr ⟨hjH, rfl⟩, ?_⟩
          rw [heval1 j hjH, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨rfl, htrue⟩
    have hbuildAll : ∀ (n : ℕ) (hn : n ≤ q),
        ∃ (gsAll : List Gate) (outs : Fin n → ℕ),
          ValidGates (t + 2) (B.gates ++ gsAll) ∧
          gsAll.length ≤ (∑ i : Fin n, ∑ h : Fin H, ((ivs ⟨i.val, by omega⟩ h).length - 1)) + 2 * n * H ∧
          (∀ i : Fin n, outs i < (t + 2) + (B.gates ++ gsAll).length) ∧
          ∀ (i : Fin n) (j : Fin k),
            let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
            (evalGates (B.gates ++ gsAll) raw).getD (outs i) false =
              let h : Fin H := ⟨j.val / W, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le j.isLt hk_le_HW)⟩
              let b : Fin W := ⟨j.val % W, Nat.mod_lt j.val hWpos⟩
              ((ivs ⟨i.val, by omega⟩ h).zip (ms ⟨i.val, by omega⟩ h)).any
                (fun p => decide (p.1.1 ≤ b.val ∧ b.val < p.1.2 ∧ words p.2 b = 1)) := by
      intro n hn
      induction n with
      | zero =>
        refine ⟨[], fun i => Fin.elim0 i, by simpa using hvalB, by simp,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ m ihm =>
        obtain ⟨gs1, outs1, hval1, hlen1, hlt1, heval1⟩ := ihm (by omega)
        obtain ⟨gs2, outM, hval2, hlen2, hltM, hevalM⟩ := buildOut gs1 hval1 ⟨m, by omega⟩
        let outs2 : Fin (m + 1) → ℕ := fun i => if hi : i.val < m then outs1 ⟨i.val, hi⟩ else outM
        refine ⟨gs1 ++ gs2, outs2, by rwa [← List.append_assoc], ?_, ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, List.length_append]
          have : 2 * (m + 1) * H = 2 * m * H + 2 * H := by ring
          omega
        · intro i
          dsimp only [outs2]
          split_ifs with hi
          · have := hlt1 ⟨i.val, hi⟩
            simp only [List.length_append] at this ⊢; omega
          · rwa [← List.append_assoc]
        · intro i j
          let raw := List.ofFn (fun l : Fin t => j.val.testBit l.val) ++ [false, true]
          dsimp only [outs2]
          split_ifs with hi
          · rw [← List.append_assoc, evalGates_getD_prefix (B.gates ++ gs1) gs2 raw
              (outs1 ⟨i.val, hi⟩) (by rw [hraw_len]; exact hlt1 ⟨i.val, hi⟩)]
            exact heval1 ⟨i.val, hi⟩ j
          · have hieq : (⟨i.val, by omega⟩ : Fin q) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← List.append_assoc, hieq]
            exact hevalM j
    obtain ⟨gsAll, outs, hvalC, hlenC, houtLt, hevalC⟩ := hbuildAll q (le_refl q)
    let C : Circuit := ⟨B.gates ++ gsAll, 0⟩
    refine ⟨C, hvalC, by simp [C, Circuit.size], ?_,
      fun i => ⟨outs i, by simpa [C, Circuit.size] using houtLt i⟩, ?_⟩
    · simp only [Fin.eta] at hlenC
      simp only [C, Circuit.size, List.length_append]
      omega
    · rw [← hAw]
      congr 1
      ext i j
      change (if (evalGates (B.gates ++ gsAll) _).getD (outs i) false then (1 : ZMod 2) else 0) = _
      rw [hevalC i j]

end PEqualNP.Outside.L_lib_1872

namespace PEqualNP.Outside.L_lib_1872.Count

inductive Tree (A O : Type) where
  | ref : A → Tree A O
  | gate : O → Tree A O → Tree A O → Tree A O
  deriving DecidableEq

namespace Tree
variable {A O : Type}
def gates : Tree A O → ℕ
  | .ref _ => 0
  | .gate _ l r => l.gates + r.gates + 1

def refs : Tree A O → List A
  | .ref a => [a]
  | .gate _ l r => l.refs ++ r.refs

def shape : Tree A O → List (Option O)
  | .ref _ => [none]
  | .gate op l r => some op :: (l.shape ++ r.shape)

@[simp] theorem refs_length (t : Tree A O) : t.refs.length = t.gates + 1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [refs, gates, ha, hb]; omega

@[simp] theorem shape_length (t : Tree A O) : t.shape.length = 2*t.gates+1 := by
  induction t with
  | ref => rfl
  | gate op a b ha hb => simp [shape,gates,ha,hb]; omega

def parse : ℕ → List (Option O) → List A → Option (Tree A O × List (Option O) × List A)
  | 0, _, _ => none
  | _+1, none :: s, a :: r => some (.ref a, s, r)
  | n+1, some op :: s, r => do
    let (l,s,r) ← parse n s r
    let (h,s,r) ← parse n s r
    pure (.gate op l h, s, r)
  | _+1, _, _ => none

theorem parse_shape (t : Tree A O) (n : ℕ) (hn : t.gates < n)
    (s : List (Option O)) (r : List A) :
    parse n (t.shape ++ s) (t.refs ++ r) = some (t,s,r) := by
  induction t generalizing n s r with
  | ref a =>
    cases n with
    | zero => omega
    | succ n => rfl
  | gate op l h hl hh =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [gates] at hn
      simp [shape,refs,List.append_assoc,parse,hl n (by omega),hh n (by omega)]

end Tree

abbrev Forest (A O : Type) := Tree A O × Tree A O
def size {A O : Type} (p : Forest A O) := p.1.gates+p.2.gates

abbrev Code (A O : Type) (b : ℕ) := (Fin (2*b+2) → Option O) × (Fin (b+2) → A)

def encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) : Code A O b :=
  (fun i => (p.1.shape++p.2.shape).getD i.val none,
   fun i => (p.1.refs++p.2.refs).getD i.val default)

theorem ofFn_getD_pad {A : Type} (l : List A) (d : A) (n : ℕ) (h : l.length ≤ n) :
    List.ofFn (fun i : Fin n => l.getD i.val d) = l ++ List.replicate (n-l.length) d := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    by_cases hl : i < l.length
    · simp [List.getElem_ofFn, hl,List.getD_eq_getElem?_getD]
    · simp [List.getElem_ofFn, List.getElem_append, hl,List.getD_eq_getElem?_getD]

def decode {A O : Type} (b : ℕ) (code : Code A O b) : Option (Forest A O) := do
  let (l,s,r) ← Tree.parse (b+1) (List.ofFn code.1) (List.ofFn code.2)
  let (h,_,_) ← Tree.parse (b+1) s r
  pure (l,h)

theorem decode_encode {A O : Type} [Inhabited A] (b : ℕ) (p : Forest A O) (hp : size p ≤ b) :
    decode b (encode b p) = some p := by
  rcases p with ⟨l,h⟩
  change l.gates + h.gates ≤ b at hp
  simp only [decode,encode]
  rw [ofFn_getD_pad _ _ _ (by simp; omega), ofFn_getD_pad _ _ _ (by simp; omega)]
  simp [List.append_assoc,Tree.parse_shape l (b+1) (by omega),Tree.parse_shape h (b+1) (by omega)]

theorem card_bounded_forests {A O : Type} [Fintype A] [Fintype O] [Inhabited A] (b : ℕ) :
    Nat.card {p : Forest A O // size p ≤ b} ≤
      (Fintype.card O + 1)^(2*b+2) * (Fintype.card A)^(b+2) := by
  let f (p : {p : Forest A O // size p ≤ b}) := encode b p.val
  have inj : Function.Injective f := by
    intro x y e
    have ee := congrArg (decode b) e
    change decode b (encode b x.val) = decode b (encode b y.val) at ee
    rw [decode_encode _ _ x.property,decode_encode _ _ y.property] at ee
    exact Subtype.ext (Option.some.inj ee)
  simpa [Code, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj
end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872.Count
namespace Tree
variable {A O : Type} [DecidableEq A] [DecidableEq O]

def nodes : Tree A O → Finset (Tree A O)
  | .ref _ => ∅
  | .gate op l r => insert (.gate op l r) (l.nodes ∪ r.nodes)

def expand {b : ℕ} : Tree (A ⊕ Fin b) O → List (Tree A O) → Option (Tree A O × List (Tree A O))
  | .ref (.inl a), h => some (.ref a,h)
  | .ref (.inr j), h => do
      let t ← h[j.val]?
      pure (t,h)
  | .gate op l r, h => do
      let (x,h) ← expand l h
      let (y,h) ← expand r h
      let t := gate op x y
      pure (t,t::h)

private theorem pack_aux (t : Tree A O) (S : Finset (Tree A O)) (b : ℕ) (hs : S.card ≤ b)
    (ht : t.nodes ⊆ S) (h : List (Tree A O)) (hd : h.Nodup) (hin : ∀ x ∈ h, x ∈ S) :
    ∃ (p : Tree (A ⊕ Fin b) O) (g : List (Tree A O)),
      expand p h = some (t,g) ∧ g.Nodup ∧ (∀ x ∈ g, x ∈ S) ∧
      g.length = h.length + p.gates ∧ (∀ x ∈ g, x ∈ h ∨ x.gates ≤ t.gates) := by
  induction t generalizing h with
  | ref a =>
    exact ⟨.ref (.inl a),h,rfl,hd,hin,by simp [gates], fun x hx => Or.inl hx⟩
  | gate op l r il ir =>
    let t := gate op l r
    have hm : t ∈ S := ht (by simp [t,nodes])
    by_cases seen : t ∈ h
    · have idx := List.idxOf_lt_length_iff.mpr seen
      have hlen : h.length ≤ b := calc
        h.length = h.toFinset.card := (List.toFinset_card_of_nodup hd).symm
        _ ≤ S.card := Finset.card_le_card (fun x hx => hin x (List.mem_toFinset.mp hx))
        _ ≤ b := hs
      let j : Fin b := ⟨h.idxOf t,by omega⟩
      refine ⟨.ref (.inr j),h,?_,hd,hin,by simp [gates],fun x hx => Or.inl hx⟩
      have hj : h[j.val]? = some t := by
        change h[h.idxOf t]? = some t
        rw [List.getElem?_eq_getElem idx]
        exact congrArg some (List.getElem_idxOf idx)
      simp [expand,hj,t]
    · have left : l.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      have right : r.nodes ⊆ S := fun _ hx => ht (by simp [nodes,hx])
      obtain ⟨pl,hl,el,dl,sl,nl,smallL⟩ := il left h hd hin
      obtain ⟨pr,hr,er,dr,sr,nr,smallR⟩ := ir right hl dl sl
      have ltL : l.gates < t.gates := by simp [t,gates]
      have ltR : r.gates < t.gates := by simp [t,gates]
      have fresh : t ∉ hr := by
        intro hx
        rcases smallR t hx with hy|hy
        · rcases smallL t hy with hz|hz
          · exact seen hz
          · omega
        · omega
      refine ⟨.gate op pl pr,t::hr,?_,List.nodup_cons.mpr ⟨fresh,dr⟩,?_,?_,?_⟩
      · simp [expand,el,er,t]
      · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hm (sr)
      · simp [gates,nl,nr]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inr le_rfl
        · rcases smallR x hx with hy|hy
          · exact (smallL x hy).imp_right (fun hz => hz.trans ltL.le)
          · exact Or.inr (hy.trans ltR.le)

theorem pack_forest (p : Forest A O) (b : ℕ) (hp : (p.1.nodes ∪ p.2.nodes).card ≤ b) :
    ∃ q : Forest (A ⊕ Fin b) O, size q ≤ b ∧
      (do let (l,h) ← expand q.1 []
          let (r,_) ← expand q.2 h
          pure (l,r)) = some p := by
  let S := p.1.nodes ∪ p.2.nodes
  obtain ⟨l,h,el,dh,sh,nh,_⟩ := pack_aux p.1 S b hp Finset.subset_union_left [] (by simp) (by simp)
  obtain ⟨r,g,er,dg,sg,ng,_⟩ := pack_aux p.2 S b hp Finset.subset_union_right h dh sh
  refine ⟨(l,r),?_,by simp [el,er]⟩
  have bound : g.toFinset.card ≤ S.card := Finset.card_le_card (fun x hx => sg x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup dg] at bound
  simp only [List.length_nil,zero_add] at nh
  change l.gates+r.gates ≤ b
  change S.card ≤ b at hp
  omega
end Tree
end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872.Count
open PEqualNP.CircuitLowerBounds
abbrev Op := Bool → Bool → Bool
abbrev Expr (A : Type) := Tree A Op

def eval {A : Type} (env : A → Bool) : Expr A → Bool
  | .ref a => env a
  | .gate o x y => o (eval env x) (eval env y)

def next {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) : Expr A :=
  match g.inputs with
  | [] => .gate (fun _ _ => g.op.eval []) (.ref d) (.ref d)
  | [i] => .gate (fun x _ => g.op.eval [x]) (ws.getD i (.ref d)) (.ref d)
  | i::j::_ => .gate (fun x y => g.op.eval [x,y]) (ws.getD i (.ref d)) (ws.getD j (.ref d))

theorem eval_read {A : Type} (env : A → Bool) (d : A) (hd : env d = false) (ws : List (Expr A)) (i : ℕ) :
    eval env (ws.getD i (.ref d)) = (ws.map (eval env)).getD i false := by
  have h : eval env (.ref d) = false := hd
  rw [← h, List.getD_map]

theorem eval_next {A : Type} (env : A → Bool) (d : A) (hd : env d=false) (ws : List (Expr A)) (g : Gate)
    (hg : g.inputs.length ≤ 2) :
    eval env (next d ws g) = g.op.eval (g.inputs.map (fun i => (ws.map (eval env)).getD i false)) := by
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
    | cons j rest =>
      cases rest with
      | nil => simp only [next,eval,List.map_cons,List.map_nil,eval_read env d hd]
      | cons k rest => simp at hg

def bankNodes {A : Type} [DecidableEq A] (ws : List (Expr A)) : Finset (Expr A) :=
  ws.toFinset.biUnion Tree.nodes

theorem read_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (i : ℕ) :
    (ws.getD i (.ref d)).nodes ⊆ bankNodes ws := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.getElem_mem hi),hx⟩
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Tree.nodes]

theorem next_nodes {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (next d ws g).nodes ⊆ insert (next d ws g) (bankNodes ws) := by
  have merge (op : Op) (x y : Expr A) (hx : x.nodes ⊆ bankNodes ws) (hy : y.nodes ⊆ bankNodes ws) :
      (.gate op x y : Expr A).nodes ⊆ insert (.gate op x y) (bankNodes ws) :=
    Finset.insert_subset_insert _ (Finset.union_subset hx hy)
  obtain ⟨op,ins⟩ := g
  cases ins with
  | nil => exact merge _ _ _ (by simp [Tree.nodes]) (by simp [Tree.nodes])
  | cons i tail =>
    cases tail with
    | nil => exact merge _ _ _ (read_nodes d ws i) (by simp [Tree.nodes])
    | cons j rest => exact merge _ _ _ (read_nodes d ws i) (read_nodes d ws j)

def emit {A : Type} (d : A) (ws : List (Expr A)) (g : Gate) := ws ++ [next d ws g]

theorem emit_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (g : Gate) :
    (bankNodes (emit d ws g)).card ≤ (bankNodes ws).card+1 := by
  refine (Finset.card_le_card (t := insert (next d ws g) (bankNodes ws)) ?_).trans
    (Finset.card_insert_le _ _)
  intro x hx
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
  simp [emit] at hy
  rcases hy with rfl|hy
  · exact next_nodes d ws g hx
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr hy,hx⟩)

theorem fold_card {A : Type} [DecidableEq A] (d : A) (ws : List (Expr A)) (gs : List Gate) :
    (bankNodes (gs.foldl (emit d) ws)).card ≤ (bankNodes ws).card + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    have a := ih (emit d ws g)
    have b := emit_card d ws g
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem fold_eval {A : Type} (env : A → Bool) (d : A) (hd : env d=false)
    (ws : List (Expr A)) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gs.foldl (emit d) ws).map (eval env) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map (eval env)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    simp [emit,eval_next env d hd ws g (hg g (by simp))]

end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872.Count
open PEqualNP.CircuitLowerBounds
variable {X : Type} {n : ℕ}

def start (n : ℕ) : List (Expr (Fin n)) := List.ofFn fun i : Fin n => Tree.ref i

theorem start_empty (n : ℕ) : bankNodes (start n) = ∅ := by
  ext e
  simp [bankNodes,start,Tree.nodes]

def pairOut (env : X → Fin n → Bool) (p : Forest (Fin n) Op) : (X → Bool) × (X → Bool) :=
  (fun x => eval (env x) p.1, fun x => eval (env x) p.2)

def decodePair (env : X → Fin n → Bool) {b : ℕ} (p : Forest (Fin n ⊕ Fin b) Op) :
    Option ((X → Bool) × (X → Bool)) := do
  let (t,h) ← Tree.expand p.1 []
  let (u,_) ← Tree.expand p.2 h
  pure (pairOut env (t,u))

theorem physical_pack (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C) (b : ℕ) (hb : C.size ≤ b) (i j : ℕ) :
    ∃ p : Forest (Fin n ⊕ Fin b) Op, size p ≤ b ∧ decodePair env p = some
      ((fun x => (C.wires (List.ofFn (env x))).getD i false),
       (fun x => (C.wires (List.ofFn (env x))).getD j false)) := by
  let ws := C.gates.foldl (emit d) (start n)
  let p : Forest (Fin n) Op := (ws.getD i (.ref d),ws.getD j (.ref d))
  have bound : (bankNodes ws).card ≤ b := by
    have h := fold_card d (start n) C.gates
    rw [start_empty,Finset.card_empty,zero_add] at h
    exact h.trans hb
  have sub : (p.1.nodes ∪ p.2.nodes) ⊆ bankNodes ws :=
    Finset.union_subset (read_nodes d ws i) (read_nodes d ws j)
  obtain ⟨q,hq,he⟩ := Tree.pack_forest p b ((Finset.card_le_card sub).trans bound)
  have eqWire (v : ℕ) (x : X) : eval (env x) (ws.getD v (.ref d)) =
      (C.wires (List.ofFn (env x))).getD v false := by
    rw [eval_read (env x) d (hd x)]
    have h := fold_eval (env x) d (hd x) (start n) C.gates (fun g hg => (hc g hg).2)
    change (ws.map _).getD v false = _
    rw [show ws.map (eval (env x)) = C.wires (List.ofFn (env x)) by
      simpa [ws,start,Circuit.wires,List.map_ofFn,Function.comp_def,eval] using h]
  have he' : decodePair env q = some (pairOut env p) := by
    unfold decodePair
    have h := congrArg (Option.map (pairOut env)) he
    cases el : Tree.expand q.1 [] with
    | none => simp [el] at h
    | some pair =>
      obtain ⟨l,hp⟩ := pair
      cases er : Tree.expand q.2 hp with
      | none => simp [el,er] at h
      | some pp => obtain ⟨r,hr⟩ := pp; simpa [el,er] using h
  refine ⟨q,hq,he'.trans ?_⟩
  congr 1
  exact Prod.ext (funext (eqWire i)) (funext (eqWire j))

theorem count_pairs [Fintype X] (env : X → Fin n → Bool) (d : Fin n) (hd : ∀ x, env x d=false)
    (b : ℕ) (E : Finset ((X → Bool) × (X → Bool)))
    (covers : ∀ e ∈ E, ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ b ∧
      ∃ i j : ℕ, (fun x => (C.wires (List.ofFn (env x))).getD i false) = e.1 ∧
        (fun x => (C.wires (List.ofFn (env x))).getD j false) = e.2) :
    E.card ≤ 17^(2*b+2)*(n+b)^(b+2) := by
  classical
  let : Inhabited (Fin n ⊕ Fin b) := ⟨.inl d⟩
  have pick (e : ↥E) : ∃ p : {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b},
      decodePair env p.val = some e.val := by
    obtain ⟨C,hc,hb,i,j,hi,hj⟩ := covers e.val e.property
    obtain ⟨p,hp,he⟩ := physical_pack env d hd C hc b hb i j
    exact ⟨⟨p,hp⟩,by rw [hi,hj] at he; exact he⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro x y h
    have := (hf x).symm.trans ((congrArg (fun p => decodePair env (Subtype.val p)) h).trans (hf y))
    exact Subtype.ext (Option.some.inj this)
  have fixed := card_bounded_forests (A := Fin n ⊕ Fin b) (O := Op) b
  let : Finite {p : Forest (Fin n ⊕ Fin b) Op // size p ≤ b} :=
    Finite.of_injective (fun p => encode b p.val) (by
      intro x y e
      exact Subtype.ext (Option.some.inj ((decode_encode b x.val x.property).symm.trans
        ((congrArg (decode b) e).trans (decode_encode b y.val y.property)))))
  have h := (Nat.card_le_card_of_injective f inj).trans fixed
  simpa [Nat.card_eq_fintype_card,Op] using h

end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872.Count

theorem quadratic_le_pow (t : ℕ) (ht : 8 ≤ t) : t*t ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have e : t+1-1 = (t-1)+1 := by omega
    rw [e,pow_succ]
    nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ t by omega)]

theorem power_count (n b t : ℕ) (h : n+b ≤ 2^t) :
    17^(2*b+2)*(n+b)^(b+2) ≤ 2^(10*(b+1)+t*(b+2)) := by
  calc
    _ ≤ (2^5)^(2*b+2) * (2^t)^(b+2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _) (Nat.pow_le_pow_left h _)
    _ = _ := by simp only [←pow_mul,←pow_add]; congr 1; omega

theorem threshold (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k →
    2^(t-1) < k → k ≤ 2^t →
    let s := 3*k/(2*t)
    let count := fun b => 17^(2*b+2)*(t+2+b)^(b+2)
    8 ≤ k ∧ count s ^ 2 ≤ 2^(3*k+k/d) ∧ count (s/2) ≤ 2^(k-2) := by
  refine ⟨2^(256*d),?_⟩
  intro k t hK hlow hhigh s count
  have ht : 256*d ≤ t := (Nat.pow_le_pow_iff_right (by decide +kernel : 1<2)).mp (hK.trans hhigh)
  have h8 : 8 ≤ t := by omega
  have hquad := (quadratic_le_pow t h8).trans hlow.le
  have kt : 128*d*(t+1) ≤ k := by
    have aux := Nat.mul_le_mul_right t ht
    nlinarith [Nat.mul_le_mul_right (128*d) (show 1 ≤ t by omega)]
  have hs : s*(2*t) ≤ 3*k := Nat.div_mul_le_self _ _
  have hsmall : 128*d*s ≤ k := by
    have z := Nat.mul_le_mul_left s ht
    nlinarith
  have sl : 4*s ≤ k := by nlinarith [Nat.mul_le_mul_left s hd]
  have scale : t+2+s ≤ 2^t := by
    refine le_trans ?_ hhigh
    nlinarith [Nat.mul_le_mul_right (t+1) hd]
  refine ⟨by nlinarith [Nat.mul_le_mul_right (t+1) hd],?_,?_⟩
  · have hpow := Nat.pow_le_pow_left (power_count (t+2) s t scale) 2
    apply hpow.trans
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide +kernel)
    have err : (20*(s+1)+4*t)*d ≤ k := by nlinarith
    have frac := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr err
    nlinarith
  · have half := Nat.div_mul_le_self s 2
    apply (power_count (t+2) (s/2) t (le_trans (by omega) scale)).trans
    apply Nat.pow_le_pow_right (by decide +kernel)
    have mult := Nat.mul_le_mul_right t half
    have norm : 10 * (s+1) + 2*t ≤ k/8 := by
      apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
      nlinarith [Nat.mul_le_mul_left s hd,Nat.mul_le_mul_right (t+1) hd]
    nlinarith [Nat.div_mul_le_self k 8, Nat.sub_add_cancel (show 2 ≤ k by nlinarith)]
end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872.Count
open PEqualNP.CircuitLowerBounds
open Finset

abbrev Table (k : ℕ) := Fin k → Bool
def rawBits {k t : ℕ} (a : Fin k) := List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
def bitEnv {k t : ℕ} (a : Fin k) (i : Fin (t+2)) := (rawBits (t:=t) a).getD i.val false

theorem bitEnv_false {k t : ℕ} (a : Fin k) :
    bitEnv (t:=t) a ⟨t,by omega⟩ = false := by simp [bitEnv,rawBits]

theorem bitEnv_raw {k t : ℕ} (a : Fin k) : List.ofFn (bitEnv (t:=t) a) = rawBits (t:=t) a := by
  unfold bitEnv
  rw [ofFn_getD_pad _ _ _ (by simp [rawBits])]
  simp [rawBits]

end PEqualNP.Outside.L_lib_1872.Count

namespace PEqualNP.Outside.L_lib_1872
open Finset
abbrev V (k : ℕ) := Fin 2 → Fin k → ZMod 2
abbrev MapSpace (k d : ℕ) := V k →ₗ[ZMod 2] (Fin d → ZMod 2)

lemma collision {k D : ℕ} [Fintype (MapSpace k D)] {x y : V k} (hn : x ≠ y) :
    (univ.filter (fun f : MapSpace k D => f x = f y)).card * 2^D = Fintype.card (MapSpace k D) := by
  classical
  let e : MapSpace k D →+ (Fin D → ZMod 2) := { toFun := fun f => f (x-y), map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.mpr hn)
  have sur : Function.Surjective e := fun v => ⟨l.smulRight v, by change l (x-y) • v = v; rw [hl,one_smul]⟩
  letI : Fintype (↥e.ker) := Fintype.ofFinite _
  have H := AddSubgroup.card_ker_mul_card_of_surjective sur
  have K : Fintype.card (↥e.ker) = (univ.filter (fun f : MapSpace k D => f x = f y)).card := by
    apply Fintype.card_of_subtype; intro f; simp only [mem_filter,mem_univ,true_and]
    change (f x = f y) ↔ f (x-y) = 0; rw [map_sub,sub_eq_zero]
  simpa only [Nat.card_eq_fintype_card,K,Fintype.card_fun,ZMod.card,Fintype.card_fin] using H

lemma separator {k D m : ℕ} (S : Finset (V k)) (room : 2^(2*k)*S.card^m < (2^D)^m) :
    ∃ F : Fin m → MapSpace k D, ∀ z, z∈S ↔ ∀ i, ∃ y∈S, F i y = F i z := by
  classical
  letI : Finite (MapSpace k D) := Finite.of_injective (fun f : MapSpace k D => (f : V k → Fin D → ZMod 2)) DFunLike.coe_injective
  letI : Fintype (MapSpace k D) := Fintype.ofFinite _
  let N := Fintype.card (MapSpace k D)
  let q := 2^D
  let coll (y z : V k) := univ.filter (fun f : MapSpace k D => f y = f z)
  let bad (z : V k) := S.biUnion fun y => coll y z
  have bound (z : V k) (hz : z∉S) : (bad z).card*q ≤ S.card*N := by
    calc (bad z).card*q ≤ (∑ y∈S, (coll y z).card)*q := Nat.mul_le_mul_right q card_biUnion_le
         _ = ∑ y∈S, (coll y z).card*q := sum_mul ..
         _ = ∑ _y∈S,N := sum_congr rfl fun y hy => collision (k:=k) (D:=D) (x:=y) (y:=z) (fun e => hz (e ▸ hy))
         _ = _ := by simp
  let U := Sᶜ.biUnion (fun z => Fintype.piFinset (fun _ : Fin m => bad z))
  have boundU : U.card*q^m ≤ (Sᶜ.card)*(S.card*N)^m := by
    calc U.card*q^m ≤ (∑ z∈Sᶜ,(Fintype.piFinset (fun _ : Fin m => bad z)).card)*q^m := Nat.mul_le_mul_right _ card_biUnion_le
         _ = ∑ z∈Sᶜ, (bad z).card^m*q^m := by rw [sum_mul]; simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
         _ ≤ ∑ _z∈Sᶜ,(S.card*N)^m := sum_le_sum fun z hz => by rw [← mul_pow]; exact Nat.pow_le_pow_left (bound z (mem_compl.mp hz)) m
         _ = _ := by simp
  have vcard : Fintype.card (V k) = 2^(2*k) := by simp [V,Fintype.card_fun,ZMod.card,←pow_mul,Nat.mul_comm]
  have hlt : U.card < (univ : Finset (Fin m → MapSpace k D)).card := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q^m)
    calc U.card*q^m ≤ _ := boundU
         _ ≤ 2^(2*k)*(S.card*N)^m := Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq vcard)
         _ = (2^(2*k)*S.card^m)*N^m := by rw [mul_pow,mul_assoc]
         _ < (q^m)*N^m := Nat.mul_lt_mul_of_pos_right room (pow_pos (Fintype.card_pos (α:=MapSpace k D)) _)
         _ = _ := by simp [Fintype.card_fun,N,Nat.mul_comm]
  obtain ⟨F,_,hF⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨F,fun z => ⟨fun hz _ => ⟨z,hz,rfl⟩,fun hyp => ?_⟩⟩
  by_contra hz; apply hF; apply mem_biUnion.mpr ⟨z,mem_compl.mpr hz,?_⟩
  apply Fintype.mem_piFinset.mpr; intro i; obtain ⟨y,hy,he⟩ := hyp i
  exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,he⟩⟩

end PEqualNP.Outside.L_lib_1872

namespace PEqualNP.Outside.L_lib_1872

lemma cubic_pow {u : ℕ} (h : 16 ≤ u) : u^3 ≤ 2^u := by
  induction u,h using Nat.le_induction with
  | base => decide +kernel
  | succ u hu ih =>
    rw [pow_succ 2 u]
    have e (x : ℕ) : (x+16+1)^3 ≤ 2*(x+16)^3 := by nlinarith only [Nat.zero_le (x^3),Nat.zero_le (x^2),Nat.zero_le x]
    have H := e (u-16); rw [Nat.sub_add_cancel hu] at H; omega

lemma width_choice (a : ℕ) (ha : 3 ≤ a) : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → k ≤ 2^t →
    ∃ u : ℕ, 1 ≤ u ∧ 100*a*u ≤ t ∧ 256*a*(t+1)^2 ≤ 2^u := by
  let c := 100*a; let U := 1024*a*c^2+16
  refine ⟨2^(c*U),fun k t HK Hk => ?_⟩
  have hT := (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < 2)).mp (HK.trans Hk)
  let u := t/c
  have cp : 0 < c := by dsimp [c]; omega
  have hu : U ≤ u := (Nat.le_div_iff_mul_le cp).mpr (by simpa [Nat.mul_comm] using hT)
  have hu16 : 16 ≤ u := by dsimp [U] at hu; omega
  have hcu : u*c ≤ t := Nat.div_mul_le_self t c
  have hct : t+1 ≤ 2*c*u := by
    have H := Nat.mod_add_div t c; have R := Nat.mod_lt t cp
    have hc : c ≤ c*u := by simpa using Nat.mul_le_mul_left c (by omega : 1 ≤ u)
    change t % c + c*u = t at H
    nlinarith only [H,R,hc]
  refine ⟨u,by omega,by simpa [c,mul_comm,mul_left_comm,mul_assoc] using hcu,?_⟩
  calc 256*a*(t+1)^2 ≤ 256*a*(2*c*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hct 2)
       _ = (1024*a*c^2)*u^2 := by ring
       _ ≤ u*u^2 := Nat.mul_le_mul_right _ (by dsimp only [U] at hu; omega)
       _ = u^3 := by ring
       _ ≤ 2^u := cubic_pow hu16

lemma compile_price {a k t u h : ℕ} (ha : 3 ≤ a) (hu : 1 ≤ u) (hs : 100*a*u ≤ t)
    (wp : 256*a*(t+1)^2 ≤ 2^u) (low : 2^(t-1) < k) (high : k ≤ 2^t) (hh : 2*h+k/a ≤ 3*k) :
    let d := t-6*u
    let W := 2^u
    let M := (d*(W+1)+1)*2^d
    let H := (k+W-1)/W
    t+2*(W+2^(t-u))+M*(W+1)^3+(h+d-1)/d+4*H ≤ 3*k/(2*t) := by
  intro d W M H
  have au : u ≤ a*u := by simpa using Nat.mul_le_mul_right u (show 1 ≤ a by omega)
  have h₀ : 6*u < t := by nlinarith only [hs,au,hu]
  have hd : 0 < d := by dsimp [d]; omega
  have dt : d+6*u=t := by dsimp [d]; omega
  let v := 2^(t-u)
  have hW : 1 ≤ W := Nat.one_le_two_pow
  have vpos : 1 ≤ v := Nat.one_le_two_pow
  have wv : W*v = 2^t := by rw [←pow_add]; congr 1; omega
  have small : 2^t ≤ 2*k := by
    have he : t=(t-1)+1 := by omega
    calc 2^t = 2^(t-1)*2 := congrArg (2^·) he
         _ ≤ _ := by omega
  have Wv : W ≤ v := Nat.pow_le_pow_right (by decide +kernel) (by omega)
  have hv : H ≤ v := by
    apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul (by omega : 0 < W)).mpr
    rw [Nat.succ_mul, Nat.mul_comm v W,wv]; omega
  let B := t+2*(W+v)+M*(W+1)^3+4*H+1
  have Mbound : M*(W+1)^3 ≤ 16*(t+1)*v := by
    have hmul : d*(W+1)+1 ≤ (t+1)*(2*W) := by
      have qa := Nat.mul_le_mul (by omega : d ≤ t) (by omega : W+1 ≤ 2*W)
      nlinarith only [qa,hW]
    have ex : 2^d * W^4 ≤ v := by
      dsimp only [W,v]; rw [←pow_mul,←pow_add]; apply Nat.pow_le_pow_right (by decide +kernel); omega
    calc M*(W+1)^3 ≤ ((t+1)*(2*W)*2^d)*(2*W)^3 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hmul) (Nat.pow_le_pow_left (by omega) _)
         _ = (16*(t+1))*(2^d*W^4) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ ex
  have BB : B ≤ 32*(t+1)*v := by
    have tv := Nat.mul_le_mul_left t vpos
    dsimp only [B]; nlinarith only [tv,vpos,hv,Wv,Mbound]
  have Bt : 4*t*B ≤ k/a := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have A := Nat.mul_le_mul_left (8*a*t) BB
    have E : 8*a*t*(32*(t+1)*v) ≤ (256*a*(t+1)^2)*v := by
      nlinarith only [Nat.zero_le (a*v),Nat.zero_le (a*t*v)]
    have Z := (A.trans (E.trans (Nat.mul_le_mul_right v wp)))
    change 8*a*t*B ≤ W*v at Z
    rw [wv] at Z; nlinarith only [Z,small]
  have atle : a ≤ t := by have H := Nat.mul_le_mul_left a hu; nlinarith only [H,hs]
  have tk : t ≤ k := by have hx : t-1 < 2^(t-1) := Nat.lt_two_pow_self; omega
  have aq : 1 ≤ k/a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have kb : k ≤ 2*a*(k/a) := by
    have hz := Nat.mod_add_div k a; have hr := Nat.mod_lt k (by omega : 0 < a)
    have b := Nat.mul_le_mul_left a aq; nlinarith only [hz,hr,b]
  have loss : 36*k*u ≤ (k/a)*t := by
    have zz := Nat.mul_le_mul_right (36*u) kb
    have xx := Nat.mul_le_mul_left (k/a) hs
    nlinarith only [zz,xx,Nat.zero_le (a*u*(k/a))]
  let z := (h+d-1)/d
  have zd : z*d ≤ h+d := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*t)).mpr
  refine Nat.le_of_mul_le_mul_right ?_ hd
  have bterm := Nat.mul_le_mul_right d Bt
  have qterm := Nat.mul_le_mul_left (k/a) (by omega : d ≤ t)
  have rterm := Nat.mul_le_mul_left t hh
  have zterm := Nat.mul_le_mul_left (2*t) zd
  have tfix := congrArg (fun x => 3*k*x) dt
  change (t+2*(W+v)+M*(W+1)^3+z+4*H)*(2*t)*d ≤ 3*k*d
  dsimp only [B] at bterm
  nlinarith only [bterm,qterm,rterm,zterm,loss,tfix]

end PEqualNP.Outside.L_lib_1872

namespace PEqualNP.Outside.L_lib_1872
open Finset PEqualNP.CircuitLowerBounds

def Accept {k : ℕ} (t : ℕ) (y : V k) := ∃ C : Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i j,
      (C.wires (Count.rawBits (t:=t) j)).getD (out i).val false = decide (y i j = 1)

def tablePair {k : ℕ} (y : V k) : Count.Table k × Count.Table k :=
  (fun j => decide (y 0 j=1),fun j => decide (y 1 j=1))
lemma table_inj {k : ℕ} : Function.Injective (tablePair (k:=k)) := by
  have bit : ∀ x y : ZMod 2, decide (x=1) = decide (y=1) → x=y := by decide +kernel
  intro x y he; funext i j
  have e : i = 0 ∨ i = 1 := (by decide +kernel : ∀ z : Fin 2, z=0 ∨ z=1) i
  rcases e with rfl|rfl
  · exact bit _ _ (congrFun (congrArg Prod.fst he) j)
  · exact bit _ _ (congrFun (congrArg Prod.snd he) j)
lemma table_count (k t : ℕ) [DecidablePred (@Accept k t)] :
    (univ.filter (Accept (k:=k) t)).card ≤ 17^(2*(3*k/(2*t))+2)*(t+2+(3*k/(2*t)))^(3*k/(2*t)+2) := by
  classical
  let S := univ.filter (Accept (k:=k) t)
  have H := Count.count_pairs (Count.bitEnv (k:=k) (t:=t)) ⟨t,by omega⟩ Count.bitEnv_false
    (3*k/(2*t)) (S.image tablePair) (by
      intro z hz; obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨C,hf,_,hb,out,he⟩ := (mem_filter.mp hy).2
      refine ⟨C,hf,hb,(out 0).val,(out 1).val,?_,?_⟩
      · funext j; rw [Count.bitEnv_raw]; exact he 0 j
      · funext j; rw [Count.bitEnv_raw]; exact he 1 j)
  rwa [card_image_of_injective _ table_inj] at H

lemma space_room {a k E : ℕ} (ha : 3 ≤ a) (ee : E^2 ≤ 2^(3*k+k/(4*a))) :
    2^(2*k)*E^(4*a) < (2^((3*k+1)/2+k/a+1))^(4*a) := by
  have E' := Nat.pow_le_pow_left ee (2*a)
  rw [←pow_mul,←pow_mul,show 2*(2*a)=4*a by ring] at E'
  have high := Nat.mul_le_mul_right (2*a) (by omega : 3*k ≤ 2*((3*k+1)/2))
  have low := Nat.div_mul_le_self k (4*a)
  have remn := Nat.mod_add_div k a; have rlt := Nat.mod_lt k (by omega : 0 < a)
  calc 2^(2*k)*E^(4*a) ≤ 2^(2*k)*2^((3*k+k/(4*a))*(2*a)) := Nat.mul_le_mul_left _ E'
       _ < _ := by
         rw [←pow_add,←pow_mul]; apply Nat.pow_lt_pow_right (by decide +kernel : 1 < 2)
         nlinarith only [high,low,remn,rlt,Nat.zero_le k]

lemma witness {a k t u h : ℕ} (ha : 3 ≤ a) (hu : 1 ≤ u) (hs : 100*a*u ≤ t)
    (wp : 256*a*(t+1)^2 ≤ 2^u) (low : 2^(t-1) < k) (high : k ≤ 2^t)
    (A : MapSpace k h) (z : V k) (hh : 2*h+k/a ≤ 3*k) : ∃ y, Accept t y ∧ A y=A z := by
  let d := t-6*u
  have au : u ≤ a*u := by simpa using Nat.mul_le_mul_right u (show 1 ≤ a by omega)
  have ht : 6*u < t := by nlinarith only [au,hu,hs]
  obtain ⟨B,hB,len,build⟩ := parity_compile t u d (by omega) (by dsimp [d]; omega)
  obtain ⟨C,legal,_,cost,out,he⟩ := build k 2 h high A z
  let y (i : Fin 2) (j : Fin k) := if (C.wires (Count.rawBits (t:=t) j)).getD (out i).val false then (1 : ZMod 2) else 0
  refine ⟨y,⟨C,legal.1,legal.2,?_,out,?_⟩,he⟩
  · have rank : Module.finrank (ZMod 2) (LinearMap.range A) ≤ h := by simpa only [Module.finrank_pi,Fintype.card_fin] using (LinearMap.range A).finrank_le
    have divle : (Module.finrank (ZMod 2) (LinearMap.range A)+d-1)/d ≤ (h+d-1)/d :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right rank d) 1)
    have hp := compile_price ha hu hs wp low high hh
    dsimp only at len cost hp
    change C.size ≤ B.size+_+4*_ at cost
    dsimp only [d] at divle
    dsimp only [d] at cost len
    omega
  · intro i j
    have readout : ∀ b : Bool, b = decide ((if b then (1 : ZMod 2) else 0) = 1) := by decide +kernel
    exact readout _

lemma answer (a : ℕ) (ha : 3 ≤ a) : ∃ K : ℕ, ∀ k t : ℕ, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
    (∀ (h : ℕ) (A : MapSpace k h) (z : V k), 2*h+k/a ≤ 3*k → ∃ y, Accept t y ∧ A y=A z) ∧
    ∃ F : Fin (4*a) → MapSpace k ((3*k+1)/2+k/a+1), ∀ z : V k, Accept t z ↔ ∀ i, ∃ y : V k, Accept t y ∧ F i y=F i z := by
  classical
  obtain ⟨K₁,h₁⟩ := width_choice a ha
  obtain ⟨K₂,h₂⟩ := Count.threshold (4*a) (by omega)
  refine ⟨max K₁ K₂,fun k t HK hl hh => ?_⟩
  obtain ⟨u,hu,hs,wp⟩ := h₁ k t (le_trans (le_max_left ..) HK) hh
  refine ⟨fun _ A z cap => witness ha hu hs wp hl hh A z cap,?_⟩
  let S := univ.filter (Accept (k:=k) t)
  have ec : S.card^2 ≤ 2^(3*k+k/(4*a)) := (Nat.pow_le_pow_left (table_count k t) 2).trans (h₂ k t (le_trans (le_max_right ..) HK) hl hh).2.1
  obtain ⟨F,H⟩ := separator S (space_room ha ec)
  exact ⟨F,fun z => by simpa only [S,mem_filter,mem_univ,true_and] using H z⟩

end PEqualNP.Outside.L_lib_1872

theorem PEqualNP.Outside.L_lib_1872 : (∀ a : Nat, 3 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let V := Fin 2 → Fin k → ZMod 2
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let accepts := fun y : V => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i j,
      (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)
  let D := (3*k+1)/2+k/a+1
  (∀ (h : Nat) (A : V →ₗ[ZMod 2] (Fin h → ZMod 2)) (z : V),
    2*h+k/a ≤ 3*k → ∃ y : V, accepts y ∧ A y = A z) ∧
  ∃ F : Fin (4*a) → (V →ₗ[ZMod 2] (Fin D → ZMod 2)), ∀ z : V,
    accepts z ↔ ∀ i, ∃ y : V, accepts y ∧ F i y = F i z) :=
  PEqualNP.Outside.L_lib_1872.answer
