import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1828

open PEqualNP.CircuitLowerBounds

def evalGates (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma evalGates_nil (x : List Bool) : evalGates [] x = x := rfl

lemma evalGates_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    evalGates (g :: gs) x = evalGates gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) := rfl

lemma evalGates_append (g1 g2 : List Gate) (x : List Bool) :
    evalGates (g1 ++ g2) x = evalGates g2 (evalGates g1 x) :=
  List.foldl_append

lemma evalGates_length (gates : List Gate) (x : List Bool) :
    (evalGates gates x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma evalGates_prefix (g1 g2 : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + g1.length) :
    (evalGates (g1 ++ g2) x).getD i false = (evalGates g1 x).getD i false := by
  rw [evalGates_append]
  have hlen : i < (evalGates g1 x).length := by rwa [evalGates_length]
  generalize evalGates g1 x = w at hlen ⊢
  induction g2 generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons]
    have hlen' : i < (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hlen']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma evalGates_snoc_last (gates : List Gate) (g : Gate) (x : List Bool) :
    (evalGates (gates ++ [g]) x).getD (x.length + gates.length) false =
      g.op.eval (g.inputs.map fun i => (evalGates gates x).getD i false) := by
  rw [evalGates_append, evalGates_cons, evalGates_nil]
  have hlen : (evalGates gates x).length = x.length + gates.length := evalGates_length gates x
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

def legalGates (n : ℕ) (gates : List Gate) : Prop :=
  (∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gates.length, ∀ i ∈ (gates.getD j ⟨GateOp.or, []⟩).inputs, i < n + j)

lemma legalGates_to_legal (n : ℕ) (gates : List Gate) (out : ℕ) (h : legalGates n gates) :
    PEqualNP.MetaComplexity.FanInTwo ⟨gates, out⟩ ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n ⟨gates, out⟩ :=
  ⟨h.1, h.2⟩

lemma legalGates_append (n : ℕ) (g1 g2 : List Gate)
    (h1 : legalGates n g1) (h2 : legalGates (n + g1.length) g2) :
    legalGates n (g1 ++ g2) := by
  refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
  · rcases List.mem_append.mp hg with hg1 | hg2
    · exact h1.1 g hg1
    · exact h2.1 g hg2
  · by_cases hj1 : j < g1.length
    · have hget : (g1 ++ g2).getD j ⟨GateOp.or, []⟩ = g1.getD j ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
      rw [hget] at hi
      exact h1.2 j hj1 i hi
    · have hj2 : j - g1.length < g2.length := by
        rw [List.length_append] at hj; omega
      have hget : (g1 ++ g2).getD j ⟨GateOp.or, []⟩ = g2.getD (j - g1.length) ⟨GateOp.or, []⟩ := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj1)]
      rw [hget] at hi
      have := h2.2 (j - g1.length) hj2 i hi
      omega

lemma legalGates_snoc (n : ℕ) (gates : List Gate) (g : Gate)
    (h1 : legalGates n gates)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hread : ∀ i ∈ g.inputs, i < n + gates.length) :
    legalGates n (gates ++ [g]) := by
  refine legalGates_append n gates [g] h1 ⟨?_, ?_⟩
  · intro g' hg'
    rw [List.mem_singleton.mp hg']
    exact ⟨hop, hlen⟩
  · intro j hj i hi
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa using hread i (by simpa using hi)

def buildOrChainAux (base : ℕ) (acc : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], acc)
  | w :: ws =>
    let g : Gate := ⟨GateOp.or, [acc, w]⟩
    let res := buildOrChainAux (base + 1) base ws
    (g :: res.1, res.2)

def buildOrChain (base : ℕ) (falseWire : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], falseWire)
  | w :: ws => buildOrChainAux base w ws

lemma buildOrChainAux_len (base acc : ℕ) (ws : List ℕ) :
    (buildOrChainAux base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons w ws ih => simp [buildOrChainAux, ih]

lemma buildOrChainAux_out_lt (base acc : ℕ) (ws : List ℕ) (hacc : acc < base) :
    (buildOrChainAux base acc ws).2 < base + ws.length := by
  induction ws generalizing base acc with
  | nil => simpa [buildOrChainAux] using hacc
  | cons w ws ih =>
    simp only [buildOrChainAux, List.length_cons]
    have := ih (base + 1) base (by omega)
    omega

lemma buildOrChainAux_legal (base acc : ℕ) (ws : List ℕ)
    (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    legalGates base (buildOrChainAux base acc ws).1 := by
  induction ws generalizing base acc with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by simp [buildOrChainAux] at h)⟩
  | cons w ws ih =>
    simp only [buildOrChainAux]
    have hhead : legalGates base [⟨GateOp.or, [acc, w]⟩] := by
      refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
      · rw [List.mem_singleton.mp hg]; exact ⟨by simp, by simp⟩
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · omega
        · have := hws _ List.mem_cons_self; omega
    have htail := ih (base + 1) base (by omega) (fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega)
    have happ := legalGates_append base [⟨GateOp.or, [acc, w]⟩] (buildOrChainAux (base + 1) base ws).1 hhead htail
    simpa using happ

lemma buildOrChainAux_eval (base acc : ℕ) (ws : List ℕ) (x : List Bool)
    (hx : x.length = base) (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    (evalGates (buildOrChainAux base acc ws).1 x).getD (buildOrChainAux base acc ws).2 false =
      (x.getD acc false || ws.any (fun w => x.getD w false)) := by
  induction ws generalizing base acc x with
  | nil =>
    simp [buildOrChainAux, evalGates]
  | cons w ws ih =>
    simp only [buildOrChainAux, List.any_cons]
    rw [evalGates_cons]
    let x1 := x ++ [GateOp.or.eval ([acc, w].map fun i => x.getD i false)]
    have hx1_len : x1.length = base + 1 := by simp [x1, hx]
    have hx1_base : x1.getD base false = (x.getD acc false || x.getD w false) := by
      simp [x1, ← hx, List.getD_eq_getElem?_getD, GateOp.eval]
    have hx1_old : ∀ u < base, x1.getD u false = x.getD u false := fun u hu => by
      simp [x1, List.getD_eq_getElem?_getD, List.getElem?_append_left (hx.symm ▸ hu)]
    have hrec := ih (base + 1) base x1 hx1_len (by omega)
      (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)
    rw [hrec, hx1_base]
    have hany : ws.any (fun u => x1.getD u false) = ws.any (fun u => x.getD u false) := by
      have hall : ∀ u ∈ ws, x1.getD u false = x.getD u false := fun u hu =>
        hx1_old u (hws u (List.mem_cons_of_mem _ hu))
      clear hws ih hrec
      induction ws with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.any_cons]
        rw [hall u List.mem_cons_self, ihu (fun v hv => hall v (List.mem_cons_of_mem _ hv))]
    rw [hany, Bool.or_assoc]

lemma buildOrChain_len (base falseWire : ℕ) (ws : List ℕ) :
    (buildOrChain base falseWire ws).1.length = if ws = [] then 0 else ws.length - 1 := by
  cases ws with
  | nil => simp [buildOrChain]
  | cons w ws => simp [buildOrChain, buildOrChainAux_len]

lemma buildOrChain_out_lt (base falseWire : ℕ) (ws : List ℕ)
    (hf : falseWire < base) (hws : ∀ w ∈ ws, w < base) :
    (buildOrChain base falseWire ws).2 < base + (buildOrChain base falseWire ws).1.length := by
  cases ws with
  | nil => simpa [buildOrChain] using hf
  | cons w ws =>
    simp only [buildOrChain, buildOrChainAux_len]
    exact buildOrChainAux_out_lt base w ws (hws w (List.mem_cons_self))

lemma buildOrChain_legal (base falseWire : ℕ) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < base) :
    legalGates base (buildOrChain base falseWire ws).1 := by
  cases ws with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by simp [buildOrChain] at h)⟩
  | cons w ws =>
    exact buildOrChainAux_legal base w ws (hws w (List.mem_cons_self))
      (fun u hu => hws u (List.mem_cons_of_mem _ hu))

lemma buildOrChain_eval (base falseWire : ℕ) (ws : List ℕ) (x : List Bool)
    (hx : x.length = base) (hfalse : x.getD falseWire false = false)
    (hws : ∀ w ∈ ws, w < base) :
    (evalGates (buildOrChain base falseWire ws).1 x).getD (buildOrChain base falseWire ws).2 false =
      ws.any (fun w => x.getD w false) := by
  cases ws with
  | nil =>
    simp only [buildOrChain, evalGates_nil, List.any_nil]
    exact hfalse
  | cons w ws =>
    simp only [buildOrChain, List.any_cons]
    exact buildOrChainAux_eval base w ws x hx (hws w (List.mem_cons_self))
      (fun u hu => hws u (List.mem_cons_of_mem _ hu))

def covering_array_exists (W d : ℕ) (hd : 0 < d) :
    ∃ bank : Fin ((2 * W + 1) * 2 ^ d) → Fin W → Bool,
      ∀ (P : Finset (Fin W)) (val : Fin W → Bool), P.card ≤ d →
        ∃ m, ∀ x ∈ P, bank m x = val x := by
  classical
  let M := (2 * W + 1) * 2 ^ d
  let All := (Finset.univ : Finset (Fin M → Fin W → Bool))
  let Pres := (Finset.univ : Finset (Fin W → Option Bool)).filter fun f =>
    (Finset.univ.filter fun x => (f x).isSome).card ≤ d
  let bad (f : Fin W → Option Bool) : Finset (Fin M → Fin W → Bool) :=
    All.filter fun bank => ∀ m : Fin M, ∃ x : Fin W, ∃ b : Bool, f x = some b ∧ bank m x ≠ b
  have hPres_card : Pres.card ≤ 3 ^ W := by
    calc Pres.card
        ≤ (Finset.univ : Finset (Fin W → Option Bool)).card := Finset.card_le_univ _
      _ = 3 ^ W := by simp [Fintype.card_fun, Fintype.card_option, Fintype.card_bool]
  have hbad_card : ∀ f ∈ Pres, ((bad f).card : ℝ) ≤
      Real.exp (-(2 * (W : ℝ) + 1)) * ((2 : ℝ) ^ W) ^ M := by
    intro f hf
    let P := Finset.univ.filter fun x : Fin W => (f x).isSome
    have hPd : P.card ≤ d := (Finset.mem_filter.mp hf).2
    let goodOne : Finset (Fin W → Bool) := Finset.univ.filter fun w =>
      ∃ x : Fin W, ∃ b : Bool, f x = some b ∧ w x ≠ b
    have hgoodOne_card : goodOne.card = 2 ^ W - 2 ^ (W - P.card) := by
      let comp := Finset.univ.filter fun w : Fin W → Bool =>
        ∀ x : Fin W, ∀ b : Bool, f x = some b → w x = b
      have hdisj : Disjoint goodOne comp := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, b, hfx, hne⟩ := (Finset.mem_filter.mp h1).2
        exact hne ((Finset.mem_filter.mp h2).2 x b hfx)
      have hunion : goodOne ∪ comp = Finset.univ := by
        ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, goodOne, comp,
          Finset.mem_filter, true_and]
        by_cases h : ∀ x b, f x = some b → w x = b
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      have hcomp_card : comp.card = 2 ^ (W - P.card) := by
        let U := (Finset.univ : Finset (Fin W)) \ P
        have hUcard : U.card = W - P.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hbij : comp.card = (Finset.univ : Finset (U → Bool)).card := by
          refine Finset.card_bij (fun w _ u => w u.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro w1 h1 w2 h2 heq
            funext x
            by_cases hxP : x ∈ P
            · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hxP).2
              rw [(Finset.mem_filter.mp h1).2 x b hb, (Finset.mem_filter.mp h2).2 x b hb]
            · exact congrFun heq ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩⟩
          · intro g _
            let w : Fin W → Bool := fun x =>
              match hx : f x with
              | some b => b
              | none => g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [P, hx]⟩⟩
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x b hb => by
              dsimp only [w]; split <;> simp_all⟩, ?_⟩
            funext ⟨x, hxU⟩
            have hnone : f x = none := by
              have hns := (Finset.mem_sdiff.mp hxU).2
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hns
              cases hfx : f x with
              | none => rfl
              | some b => simp [hfx] at hns
            dsimp only [w]; split <;> simp_all
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hUcard]
      have htot : goodOne.card + comp.card = 2 ^ W := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      omega
    have hbad_eq : bad f = Fintype.piFinset fun _ : Fin M => goodOne := by
      ext bank
      simp only [bad, All, goodOne, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    have hbad_c : (bad f).card = (2 ^ W - 2 ^ (W - P.card)) ^ M := by
      rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgoodOne_card]
    rw [hbad_c, Nat.cast_pow]
    have hsub_le : ((2 ^ W - 2 ^ (W - P.card) : ℕ) : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ W := by
      have hleW : P.card ≤ W := by simpa using Finset.card_le_univ P
      have hcast : ((2 ^ W - 2 ^ (W - P.card) : ℕ) : ℝ) = (2 : ℝ) ^ W - (2 : ℝ) ^ (W - P.card) := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le W P.card)),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast]
      have hpow : (2 : ℝ) ^ W / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (W - P.card) := by
        rw [div_le_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 - 1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ W = (2 : ℝ) ^ W - (2 : ℝ) ^ W / (2 : ℝ) ^ d by ring]
    have h1_exp : (1 - 1 / (2 : ℝ) ^ d) ^ M ≤ Real.exp (-(2 * (W : ℝ) + 1)) := by
      have h1 : 1 - 1 / (2 : ℝ) ^ d ≤ Real.exp (-(1 / (2 : ℝ) ^ d)) := by
        linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ d))]
      have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ d := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact this
      calc (1 - 1 / (2 : ℝ) ^ d) ^ M
          ≤ (Real.exp (-(1 / (2 : ℝ) ^ d))) ^ M := pow_le_pow_left₀ hnn h1 M
        _ = Real.exp ((M : ℝ) * (-(1 / (2 : ℝ) ^ d))) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp (-(2 * (W : ℝ) + 1)) := by
            congr 1
            simp only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one]
            have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
            field_simp
    calc ((2 ^ W - 2 ^ (W - P.card) : ℕ) : ℝ) ^ M
        ≤ ((1 - 1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ W) ^ M :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le M
      _ = (1 - 1 / (2 : ℝ) ^ d) ^ M * ((2 : ℝ) ^ W) ^ M := mul_pow _ _ M
      _ ≤ Real.exp (-(2 * (W : ℝ) + 1)) * ((2 : ℝ) ^ W) ^ M :=
          mul_le_mul_of_nonneg_right h1_exp (by positivity)
  have hunion_lt : ((Pres.biUnion bad).card : ℝ) < ((2 : ℝ) ^ W) ^ M := by
    have h1 : ((Pres.biUnion bad).card : ℝ) ≤ ∑ f ∈ Pres, ((bad f).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3exp : (3 : ℝ) ^ W * Real.exp (-(2 * (W : ℝ) + 1)) < 1 := by
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have hgt := Real.exp_one_gt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h3W : (3 : ℝ) ^ W ≤ Real.exp (2 * (W : ℝ)) := by
        calc (3 : ℝ) ^ W
            ≤ (Real.exp 2) ^ W := pow_le_pow_left₀ (by norm_num) he2 W
          _ = Real.exp ((W : ℝ) * 2) := (Real.exp_nat_mul 2 W).symm
          _ = Real.exp (2 * (W : ℝ)) := by ring_nf
      calc (3 : ℝ) ^ W * Real.exp (-(2 * (W : ℝ) + 1))
          ≤ Real.exp (2 * (W : ℝ)) * Real.exp (-(2 * (W : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right h3W (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        _ = 1 := Real.exp_zero
    calc ((Pres.biUnion bad).card : ℝ)
        ≤ ∑ f ∈ Pres, ((bad f).card : ℝ) := h1
      _ ≤ ∑ _f ∈ Pres, (Real.exp (-(2 * (W : ℝ) + 1)) * ((2 : ℝ) ^ W) ^ M) :=
          Finset.sum_le_sum hbad_card
      _ = (Pres.card : ℝ) * (Real.exp (-(2 * (W : ℝ) + 1)) * ((2 : ℝ) ^ W) ^ M) := by
          simp
      _ ≤ (3 : ℝ) ^ W * (Real.exp (-(2 * (W : ℝ) + 1)) * ((2 : ℝ) ^ W) ^ M) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hPres_card) (by positivity)
      _ = ((3 : ℝ) ^ W * Real.exp (-(2 * (W : ℝ) + 1))) * ((2 : ℝ) ^ W) ^ M := by ring
      _ < 1 * ((2 : ℝ) ^ W) ^ M := mul_lt_mul_of_pos_right h3exp (by positivity)
      _ = ((2 : ℝ) ^ W) ^ M := one_mul _
  have hlt_nat : (Pres.biUnion bad).card < All.card := by
    have hAll : (All.card : ℝ) = ((2 : ℝ) ^ W) ^ M := by
      simp [All, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow]
    exact_mod_cast (hAll.symm ▸ hunion_lt)
  have hne : (All \ Pres.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : All ⊆ Pres.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt_nat)
  obtain ⟨bank, hbank⟩ := hne
  refine ⟨bank, fun P val hPd => ?_⟩
  let f : Fin W → Option Bool := fun x => if x ∈ P then some (val x) else none
  have hfPres : f ∈ Pres := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have heq : (Finset.univ.filter fun x : Fin W => (f x).isSome) = P := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases hx : x ∈ P <;> simp [hx]
    rwa [heq]
  have hnotbad : bank ∉ bad f := fun hb => (Finset.mem_sdiff.mp hbank).2 (Finset.mem_biUnion.mpr ⟨f, hfPres, hb⟩)
  simp only [bad, All, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists, not_and,
    not_not] at hnotbad
  obtain ⟨m, hm⟩ := hnotbad
  exact ⟨m, fun x hx => hm x (val x) (by simp [f, hx])⟩

def buildDecoder (base trueWire : ℕ) (pos neg : List ℕ) : List Gate × List ℕ :=
  match pos, neg with
  | [], _ => ([], [trueWire])
  | _, [] => ([], [trueWire])
  | p :: ps, n :: ns =>
    let recRes := buildDecoder base trueWire ps ns
    let g1 := recRes.1
    let ws := recRes.2
    let b1 := base + g1.length
    let gFalse := ws.map fun w => ⟨GateOp.and, [w, n]⟩
    let gTrue := ws.map fun w => ⟨GateOp.and, [w, p]⟩
    let outFalse := List.ofFn (fun i : Fin ws.length => b1 + i.val)
    let outTrue := List.ofFn (fun i : Fin ws.length => b1 + ws.length + i.val)
    (g1 ++ gFalse ++ gTrue, outFalse ++ outTrue)

lemma buildDecoder_out_len (base trueWire : ℕ) (pos neg : List ℕ) (heq : pos.length = neg.length) :
    (buildDecoder base trueWire pos neg).2.length = 2 ^ pos.length := by
  induction pos generalizing neg with
  | nil => cases neg <;> simp [buildDecoder] at heq ⊢
  | cons p ps ih =>
    cases neg with
    | nil => simp at heq
    | cons n ns =>
      simp only [buildDecoder, List.length_append, List.length_ofFn, List.length_cons, pow_succ]
      have h := ih ns (by simpa using heq)
      omega

lemma buildDecoder_size (base trueWire : ℕ) (pos neg : List ℕ) (heq : pos.length = neg.length) :
    (buildDecoder base trueWire pos neg).1.length ≤ 2 * 2 ^ pos.length := by
  induction pos generalizing neg with
  | nil => cases neg <;> simp [buildDecoder] at heq ⊢
  | cons p ps ih =>
    cases neg with
    | nil => simp at heq
    | cons n ns =>
      simp only [buildDecoder, List.length_append, List.length_map, List.length_cons, pow_succ]
      have h1 := ih ns (by simpa using heq)
      have h2 := buildDecoder_out_len base trueWire ps ns (by simpa using heq)
      omega

lemma buildDecoder_out_lt (base trueWire : ℕ) (pos neg : List ℕ) (heq : pos.length = neg.length)
    (htrue : trueWire < base) :
    ∀ w ∈ (buildDecoder base trueWire pos neg).2, w < base + (buildDecoder base trueWire pos neg).1.length := by
  induction pos generalizing neg with
  | nil =>
    cases neg with
    | nil => intro w hw; simp [buildDecoder] at hw; subst hw; simpa [buildDecoder] using htrue
    | cons _ _ => simp at heq
  | cons p ps ih =>
    cases neg with
    | nil => simp at heq
    | cons n ns =>
      intro w hw
      simp only [buildDecoder, List.mem_append, List.mem_ofFn, List.length_append, List.length_map] at hw ⊢
      rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> omega

lemma buildDecoder_legal (base trueWire : ℕ) (pos neg : List ℕ) (heq : pos.length = neg.length)
    (htrue : trueWire < base) (hpos : ∀ w ∈ pos, w < base) (hneg : ∀ w ∈ neg, w < base) :
    legalGates base (buildDecoder base trueWire pos neg).1 := by
  induction pos generalizing neg with
  | nil =>
    cases neg with
    | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by simp [buildDecoder] at h)⟩
    | cons _ _ => simp at heq
  | cons p ps ih =>
    cases neg with
    | nil => simp at heq
    | cons n ns =>
      simp only [buildDecoder]
      have hrec := ih ns (by simpa using heq)
        (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
        (fun w hw => hneg w (List.mem_cons_of_mem _ hw))
      have hout := buildDecoder_out_lt base trueWire ps ns (by simpa using heq) htrue
      have hp : p < base := hpos p (List.mem_cons_self)
      have hn : n < base := hneg n (List.mem_cons_self)
      let g1 := (buildDecoder base trueWire ps ns).1
      let ws := (buildDecoder base trueWire ps ns).2
      have hgF : legalGates (base + g1.length) (ws.map fun w => Gate.mk GateOp.and [w, n]) := by
        refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by simp, by simp⟩
        · rw [List.length_map] at hj
          have hget : (ws.map fun w => Gate.mk GateOp.and [w, n]).getD j (Gate.mk GateOp.or []) =
              Gate.mk GateOp.and [ws[j], n] := by
            simp [List.getD_eq_getElem?_getD, hj]
          rw [hget] at hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · have := hout ws[j] (List.getElem_mem hj); dsimp only [g1]; omega
          · omega
      have hgT : legalGates (base + (g1 ++ ws.map fun w => Gate.mk GateOp.and [w, n]).length)
          (ws.map fun w => Gate.mk GateOp.and [w, p]) := by
        refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; exact ⟨by simp, by simp⟩
        · rw [List.length_map] at hj
          have hget : (ws.map fun w => Gate.mk GateOp.and [w, p]).getD j (Gate.mk GateOp.or []) =
              Gate.mk GateOp.and [ws[j], p] := by
            simp [List.getD_eq_getElem?_getD, hj]
          rw [hget] at hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · have := hout ws[j] (List.getElem_mem hj); rw [List.length_append]; dsimp only [g1]; omega
          · omega
      exact legalGates_append base _ _ (legalGates_append base _ _ hrec hgF) hgT

lemma evalGates_map_and (ws : List ℕ) (c : ℕ) (x : List Bool) (hws : ∀ w ∈ ws, w < x.length)
    (hc : c < x.length) (i : ℕ) (hi : i < ws.length) :
    (evalGates (ws.map fun w => Gate.mk GateOp.and [w, c]) x).getD (x.length + i) false =
      (x.getD ws[i] false && x.getD c false) := by
  have htake : ws.map (fun w => Gate.mk GateOp.and [w, c]) =
      (ws.take i).map (fun w => Gate.mk GateOp.and [w, c]) ++
      [Gate.mk GateOp.and [ws[i], c]] ++
      (ws.drop (i + 1)).map (fun w => Gate.mk GateOp.and [w, c]) := by
    have hws_eq : ws = ws.take i ++ [ws[i]] ++ ws.drop (i + 1) := by
      simp [List.take_append_getElem, List.take_append_drop]
    conv_lhs => rw [hws_eq]
    simp only [List.map_append, List.map_cons, List.map_nil]
  rw [htake]
  have hlen1 : ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]).length = i := by
    simp [Nat.min_eq_left (le_of_lt hi)]
  rw [evalGates_prefix _ _ x (x.length + i) (by rw [List.length_append, hlen1]; simp)]
  have hlast := evalGates_snoc_last ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]) (Gate.mk GateOp.and [ws[i], c]) x
  rw [hlen1] at hlast
  rw [hlast]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  have h1 : (evalGates ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]) x).getD ws[i] false = x.getD ws[i] false := by
    have := evalGates_prefix [] ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]) x ws[i]
      (by simpa using hws ws[i] (List.getElem_mem hi))
    simpa [evalGates] using this
  have h2 : (evalGates ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]) x).getD c false = x.getD c false := by
    have := evalGates_prefix [] ((ws.take i).map fun w => Gate.mk GateOp.and [w, c]) x c (by simpa using hc)
    simpa [evalGates] using this
  rw [h1, h2]
  rfl

lemma buildDecoder_eval (base trueWire : ℕ) (pos neg : List ℕ) (heq : pos.length = neg.length)
    (htrue : trueWire < base) (hpos : ∀ w ∈ pos, w < base) (hneg : ∀ w ∈ neg, w < base)
    (x : List Bool) (hx : x.length = base) (hxtrue : x.getD trueWire false = true)
    (hxneg : ∀ j (hj : j < pos.length), x.getD (neg.getD j 0) false = !(x.getD (pos.getD j 0) false))
    (idx : ℕ) (hidx : idx < 2 ^ pos.length) :
    (evalGates (buildDecoder base trueWire pos neg).1 x).getD
      ((buildDecoder base trueWire pos neg).2.getD idx 0) false =
      decide (∀ j : Fin pos.length, x.getD (pos.getD j.val 0) false = idx.testBit (pos.length - 1 - j.val)) := by
  induction pos generalizing neg idx with
  | nil =>
    cases neg with
    | nil =>
      have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      simpa [buildDecoder, evalGates] using hxtrue
    | cons _ _ => simp at heq
  | cons p ps ih =>
    cases neg with
    | nil => simp at heq
    | cons n ns =>
      simp only [buildDecoder]
      let g1 := (buildDecoder base trueWire ps ns).1
      let ws := (buildDecoder base trueWire ps ns).2
      have hps_len : ps.length = ns.length := by simpa using heq
      have hws_len : ws.length = 2 ^ ps.length := buildDecoder_out_len base trueWire ps ns hps_len
      have hout := buildDecoder_out_lt base trueWire ps ns hps_len htrue
      have hx1_len : (evalGates g1 x).length = base + g1.length := by rw [evalGates_length, hx]
      have hp : p < base := hpos p (List.mem_cons_self)
      have hn : n < base := hneg n (List.mem_cons_self)
      have hneg_tail : ∀ j (hj : j < ps.length), x.getD (ns.getD j 0) false = !(x.getD (ps.getD j 0) false) :=
        fun j hj => hxneg (j + 1) (by simpa using Nat.succ_lt_succ hj)
      have hx1_p : (evalGates g1 x).getD p false = x.getD p false := by
        have := evalGates_prefix [] g1 x p (by simpa [hx] using hp)
        simpa [evalGates] using this
      have hx1_n : (evalGates g1 x).getD n false = !(x.getD p false) := by
        have := evalGates_prefix [] g1 x n (by simpa [hx] using hn)
        have h0 := hxneg 0 (by simp)
        simpa [evalGates] using this.trans h0
      by_cases hlow : idx < 2 ^ ps.length
      · have hlow' : idx < ws.length := hws_len.symm ▸ hlow
        have hidx_get : (List.ofFn (fun i : Fin ws.length => base + g1.length + i.val) ++
            List.ofFn (fun i : Fin ws.length => base + g1.length + ws.length + i.val)).getD idx 0 =
            base + g1.length + idx := by
          have hlt : idx < (List.ofFn (fun i : Fin ws.length => base + g1.length + i.val)).length := by
            simpa [hws_len] using hlow
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, hlow']
        rw [hidx_get]
        rw [evalGates_prefix _ _ x (base + g1.length + idx)
          (by rw [hx, List.length_append, List.length_map, hws_len]; dsimp only [g1]; omega)]
        rw [evalGates_append, ← hx1_len]
        rw [evalGates_map_and ws n (evalGates g1 x) (fun w hw => by rw [hx1_len]; exact hout w hw)
          (by rw [hx1_len]; omega) idx (by rwa [hws_len])]
        have hws_idx : ws[idx]'(by rwa [hws_len]) = ws.getD idx 0 := by
          simp [List.getD_eq_getElem?_getD, hws_len, hlow]
        rw [hws_idx, hx1_n]
        have hrec := ih ns hps_len (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
          (fun w hw => hneg w (List.mem_cons_of_mem _ hw)) hneg_tail idx hlow
        rw [hrec]
        have htop_bit : idx.testBit ps.length = false := Nat.testBit_lt_two_pow hlow
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · rintro ⟨hall, hxp⟩ ⟨j, hj⟩
          cases j with
          | zero => simpa [htop_bit] using hxp
          | succ j =>
            have := hall ⟨j, by simpa using hj⟩
            simpa [Nat.sub_sub, add_comm] using this
        · intro hall
          refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
          · have := hall ⟨j + 1, by simpa using hj⟩
            simpa [Nat.sub_sub, add_comm] using this
          · have := hall ⟨0, by simp⟩
            simpa [htop_bit] using this
      · have hidx_ge : 2 ^ ps.length ≤ idx := Nat.le_of_not_lt hlow
        let idx' := idx - 2 ^ ps.length
        have hidx'_lt : idx' < 2 ^ ps.length := by simp only [List.length_cons, pow_succ] at hidx; omega
        have hidx_get : (List.ofFn (fun i : Fin ws.length => base + g1.length + i.val) ++
            List.ofFn (fun i : Fin ws.length => base + g1.length + ws.length + i.val)).getD idx 0 =
            base + g1.length + ws.length + idx' := by
          have hge : (List.ofFn (fun i : Fin ws.length => base + g1.length + i.val)).length ≤ idx := by
            simpa [hws_len] using hidx_ge
          have hidx'_lt' : idx - ws.length < ws.length := by rw [hws_len]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
          simp only [List.length_ofFn, List.getElem?_ofFn, hidx'_lt', dite_true, Option.getD_some]
          rw [hws_len]
        rw [hidx_get, evalGates_append]
        have hx2_len : (evalGates (g1 ++ ws.map fun w => ⟨GateOp.and, [w, n]⟩) x).length =
            base + g1.length + ws.length := by
          rw [evalGates_length, hx, List.length_append, List.length_map, add_assoc]
        rw [← hx2_len]
        rw [evalGates_map_and ws p _
          (fun w hw => by rw [hx2_len]; have := hout w hw; dsimp only [g1] at *; omega)
          (by rw [hx2_len]; omega) idx' (by rwa [hws_len])]
        have hws_idx : ws[idx']'(by rwa [hws_len]) = ws.getD idx' 0 := by
          simp [List.getD_eq_getElem?_getD, hws_len, hidx'_lt]
        rw [hws_idx]
        have hpref1 : (evalGates (g1 ++ ws.map fun w => ⟨GateOp.and, [w, n]⟩) x).getD (ws.getD idx' 0) false =
            (evalGates g1 x).getD (ws.getD idx' 0) false :=
          evalGates_prefix g1 _ x _ (by rw [hx]; exact hout _ (by rw [← hws_idx]; exact List.getElem_mem _))
        have hpref2 : (evalGates (g1 ++ ws.map fun w => ⟨GateOp.and, [w, n]⟩) x).getD p false = x.getD p false := by
          rw [evalGates_prefix g1 _ x p (by rw [hx]; omega), hx1_p]
        rw [hpref1, hpref2]
        have hrec := ih ns hps_len (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
          (fun w hw => hneg w (List.mem_cons_of_mem _ hw)) hneg_tail idx' hidx'_lt
        rw [hrec]
        have htop_bit : idx.testBit ps.length = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : idx / 2 ^ ps.length = 1 := by
            have h1 : 2 ^ ps.length ≤ idx := hidx_ge
            have h2 : idx < 2 * 2 ^ ps.length := by simp only [List.length_cons, pow_succ] at hidx; omega
            exact Nat.div_eq_of_lt_le (by omega) (by omega)
          simp [this]
        have hlow_bits : ∀ j < ps.length, idx.testBit j = idx'.testBit j := fun j hj => by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ ps.length = 2 ^ j * 2 ^ (ps.length - j) := by rw [← pow_add]; congr 1; omega
          have heven : 2 ∣ 2 ^ (ps.length - j) := dvd_pow_self 2 (by omega)
          have hidx_eq : idx = idx' + 2 ^ j * 2 ^ (ps.length - j) := by omega
          rw [hidx_eq, Nat.add_mul_div_left _ _ (by positivity)]
          obtain ⟨c, hc⟩ := heven
          rw [hc]
          simp [Nat.add_mul_mod_self_left]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hall, hxp⟩ ⟨j, hj⟩
          cases j with
          | zero => simpa [htop_bit] using hxp
          | succ j =>
            have h1 := hall ⟨j, by simpa using hj⟩
            have hlt_j : ps.length - 1 - j < ps.length := by
              have : j < ps.length := by simpa using hj
              omega
            have hsub_eq : (p :: ps).length - 1 - (j + 1) = ps.length - 1 - j := by
              simp only [List.length_cons]; omega
            rw [hsub_eq, hlow_bits _ hlt_j]
            exact h1
        · intro hall
          refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
          · have h1 := hall ⟨j + 1, by simpa using hj⟩
            have hlt_j : ps.length - 1 - j < ps.length := by omega
            have hsub_eq : (p :: ps).length - 1 - (j + 1) = ps.length - 1 - j := by
              simp only [List.length_cons]; omega
            rw [hsub_eq, hlow_bits _ hlt_j] at h1
            exact h1
          · have := hall ⟨0, by simp⟩
            simpa [htop_bit] using this

def buildOrList (base falseWire : ℕ) : List (List ℕ) → List Gate × List ℕ
  | [] => ([], [])
  | ws :: rest =>
    let r1 := buildOrChain base falseWire ws
    let r2 := buildOrList (base + r1.1.length) falseWire rest
    (r1.1 ++ r2.1, r1.2 :: r2.2)

lemma buildOrList_out_len (base falseWire : ℕ) (wss : List (List ℕ)) :
    (buildOrList base falseWire wss).2.length = wss.length := by
  induction wss generalizing base with
  | nil => rfl
  | cons ws rest ih => simp [buildOrList, ih]

lemma buildOrList_size (base falseWire : ℕ) (wss : List (List ℕ)) :
    (buildOrList base falseWire wss).1.length =
      (wss.map fun ws => if ws = [] then 0 else ws.length - 1).sum := by
  induction wss generalizing base with
  | nil => rfl
  | cons ws rest ih =>
    simp only [buildOrList, List.length_append, buildOrChain_len, ih, List.map_cons, List.sum_cons]

lemma buildOrList_out_lt (base falseWire : ℕ) (wss : List (List ℕ))
    (hf : falseWire < base) (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < base) :
    ∀ o ∈ (buildOrList base falseWire wss).2, o < base + (buildOrList base falseWire wss).1.length := by
  induction wss generalizing base with
  | nil => intro o ho; cases ho
  | cons ws rest ih =>
    intro o ho
    simp only [buildOrList, List.mem_cons, List.length_append] at ho ⊢
    rcases ho with rfl | ho
    · have := buildOrChain_out_lt base falseWire ws hf (hwss ws List.mem_cons_self)
      omega
    · have := ih (base + (buildOrChain base falseWire ws).1.length) (by omega)
        (fun ws' hws' w hw => by have := hwss ws' (List.mem_cons_of_mem _ hws') w hw; omega) o ho
      omega

lemma buildOrList_legal (base falseWire : ℕ) (wss : List (List ℕ))
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < base) :
    legalGates base (buildOrList base falseWire wss).1 := by
  induction wss generalizing base with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by simp [buildOrList] at h)⟩
  | cons ws rest ih =>
    simp only [buildOrList]
    have h1 := buildOrChain_legal base falseWire ws (hwss ws List.mem_cons_self)
    have h2 := ih (base + (buildOrChain base falseWire ws).1.length)
      (fun ws' hws' w hw => by have := hwss ws' (List.mem_cons_of_mem _ hws') w hw; omega)
    exact legalGates_append base _ _ h1 h2

lemma buildOrList_eval (base falseWire : ℕ) (wss : List (List ℕ)) (x : List Bool)
    (hx : x.length = base) (hf : falseWire < base) (hfalse : x.getD falseWire false = false)
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < base) (i : ℕ) (hi : i < wss.length) :
    (evalGates (buildOrList base falseWire wss).1 x).getD
      ((buildOrList base falseWire wss).2.getD i 0) false =
      (wss.getD i []).any (fun w => x.getD w false) := by
  induction wss generalizing base x i with
  | nil => simp at hi
  | cons ws rest ih =>
    simp only [buildOrList]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have hout := buildOrChain_out_lt base falseWire ws hf (hwss ws List.mem_cons_self)
      rw [evalGates_prefix _ _ x _ (by rw [hx]; exact hout)]
      exact buildOrChain_eval base falseWire ws x hx hfalse (hwss ws List.mem_cons_self)
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [evalGates_append]
      let g1 := (buildOrChain base falseWire ws).1
      let x1 := evalGates g1 x
      have hx1_len : x1.length = base + g1.length := by rw [evalGates_length, hx]
      have hx1_old : ∀ u < base, x1.getD u false = x.getD u false := fun u hu => by
        have := evalGates_prefix [] g1 x u (by rw [hx]; exact hu)
        simpa [evalGates_nil] using this
      have hrec := ih (base + g1.length) x1 hx1_len (by omega)
        (by rw [hx1_old falseWire hf]; exact hfalse)
        (fun ws' hws' w hw => by have := hwss ws' (List.mem_cons_of_mem _ hws') w hw; omega)
        i (by simpa using hi)
      rw [hrec]
      have hws_mem : rest.getD i [] ∈ rest := by
        have hi' : i < rest.length := by simpa using hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact List.getElem_mem hi'
      have hany : (rest.getD i []).any (fun w => x1.getD w false) =
          (rest.getD i []).any (fun w => x.getD w false) := by
        have hgen : ∀ L : List ℕ, (∀ w ∈ L, x1.getD w false = x.getD w false) →
            L.any (fun w => x1.getD w false) = L.any (fun w => x.getD w false) := by
          intro L hall
          induction L with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.any_cons]
            rw [hall u List.mem_cons_self, ihu (fun v hv => hall v (List.mem_cons_of_mem _ hv))]
        exact hgen (rest.getD i []) (fun w hw => hx1_old w (hwss _ (List.mem_cons_of_mem _ hws_mem) w hw))
      exact hany

def chunksOf (d : ℕ) (hd : 0 < d) : List ℕ → List (List ℕ)
  | [] => []
  | a :: as =>
    have : ((a :: as).drop d).length < (a :: as).length := by simp; omega
    (a :: as).take d :: chunksOf d hd ((a :: as).drop d)
termination_by xs => xs.length

lemma chunksOf_len (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    (chunksOf d hd xs).length = (xs.length + d - 1) / d := by
  induction xs using chunksOf.induct d hd with
  | case1 => simp [chunksOf]; exact (Nat.div_eq_of_lt (by omega)).symm
  | case2 a as _ ih =>
    rw [chunksOf, List.length_cons, ih]
    simp only [List.length_drop, List.length_cons]
    by_cases h : (a :: as).length ≤ d
    · simp only [List.length_cons] at h
      have h1 : as.length + 1 - d = 0 := by omega
      rw [h1]
      have h2 : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
      have h3 : (as.length + 1 + d - 1) / d = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      omega
    · simp only [List.length_cons] at h
      have h1 : as.length + 1 + d - 1 = (as.length + 1 - d + d - 1) + d := by omega
      rw [h1, Nat.add_div_right _ hd]

lemma chunksOf_nonempty (d : ℕ) (hd : 0 < d) (xs : List ℕ) :
    ∀ ch ∈ chunksOf d hd xs, ch ≠ [] ∧ ch.length ≤ d := by
  induction xs using chunksOf.induct d hd with
  | case1 => intro ch h; simp [chunksOf] at h
  | case2 a as _ ih =>
    intro ch h
    rw [chunksOf] at h
    rcases List.mem_cons.mp h with rfl | hrest
    · constructor
      · intro hemp
        have hlen := congrArg List.length hemp
        simp at hlen
        omega
      · exact List.length_take_le d (a :: as)
    · exact ih ch hrest

lemma chunksOf_mem_iff (d : ℕ) (hd : 0 < d) (xs : List ℕ) (x : ℕ) :
    (∃ ch ∈ chunksOf d hd xs, x ∈ ch) ↔ x ∈ xs := by
  induction xs using chunksOf.induct d hd with
  | case1 => simp [chunksOf]
  | case2 a as _ ih =>
    rw [chunksOf]
    conv_lhs => simp only [List.mem_cons, exists_eq_or_imp, ih]
    constructor
    · rintro (h | h)
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · intro hx
      have heq : a :: as = (a :: as).take d ++ (a :: as).drop d := (List.take_append_drop d (a :: as)).symm
      rw [heq] at hx
      exact List.mem_append.mp hx

lemma chunksOf_disjoint_range (d : ℕ) (hd : 0 < d) (xs : List ℕ) (hsort : xs.Pairwise (· < ·)) :
    ∀ ch1 ∈ chunksOf d hd xs, ∀ ch2 ∈ chunksOf d hd xs, ch1 ≠ ch2 →
      (∀ x ∈ ch1, ∀ y ∈ ch2, x < y) ∨ (∀ x ∈ ch1, ∀ y ∈ ch2, y < x) := by
  induction xs using chunksOf.induct d hd with
  | case1 => intro ch1 h; simp [chunksOf] at h
  | case2 a as _ ih =>
    intro ch1 h1 ch2 h2 hne
    rw [chunksOf] at h1 h2
    have hsort_drop : ((a :: as).drop d).Pairwise (· < ·) := hsort.sublist (List.drop_sublist d _)
    have hlt_take_drop : ∀ x ∈ (a :: as).take d, ∀ y ∈ (a :: as).drop d, x < y := by
      have happ := List.pairwise_append.mp (by rwa [List.take_append_drop] : ((a :: as).take d ++ (a :: as).drop d).Pairwise (· < ·))
      exact happ.2.2
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · left; intro x hx y hy
        exact hlt_take_drop x hx y ((chunksOf_mem_iff d hd _ y).mp ⟨ch2, h2', hy⟩)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · right; intro x hx y hy
        exact hlt_take_drop y hy x ((chunksOf_mem_iff d hd _ x).mp ⟨ch1, h1', hx⟩)
      · exact ih hsort_drop ch1 h1' ch2 h2' hne

end PEqualNP.Outside.L_lib_1828

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_1828 : ∀ (t u d : Nat), u ≤ t → 0 < d →
  let W := 2^u
  let M := (2*W+1)*2^d
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  ∃ B : PEqualNP.CircuitLowerBounds.Circuit, legal B ∧
    B.size ≤ t + 2*(W+2^(t-u)) + M*(W+1)^3 ∧
    ∀ (k q : Nat), k ≤ 2^t → ∀ (S : Finset (Fin q × Fin k)) (v : Fin q → Fin k → Bool),
      let H := (k+W-1)/W
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.gates.take B.size = B.gates ∧
        C.size ≤ B.size + (S.card+d-1)/d + 2*q*H ∧
        ∃ out : Fin q → Fin (t+2+C.size), ∀ z ∈ S,
          let raw := List.ofFn (fun i : Fin t => z.2.val.testBit i.val) ++ [false,true]
          (C.wires raw).getD (out z.1).val false = v z.1 z.2 := by
  classical
  intro t u d hut hd
  dsimp only
  let W := 2 ^ u
  let M := (2 * W + 1) * 2 ^ d
  have hWpos : 0 < W := by positivity
  obtain ⟨bank, hbank⟩ := PEqualNP.Outside.L_lib_1828.covering_array_exists W d hd
  let gNot : List PEqualNP.CircuitLowerBounds.Gate :=
    List.ofFn fun i : Fin t => ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [i.val]⟩
  have hgNot_len : gNot.length = t := List.length_ofFn
  have hgNot_legal : PEqualNP.Outside.L_lib_1828.legalGates (t + 2) gNot := by
    refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
    · obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hg; exact ⟨by simp, by simp⟩
    · rw [hgNot_len] at hj
      have hget : gNot.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ =
          ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [j]⟩ := by
        simp [gNot, List.getD_eq_getElem?_getD, hj]
      rw [hget] at hi
      simp only [List.mem_singleton] at hi
      omega
  let posLow : List ℕ := List.ofFn fun i : Fin u => u - 1 - i.val
  let negLow : List ℕ := List.ofFn fun i : Fin u => (t + 2) + (u - 1 - i.val)
  let posHigh : List ℕ := List.ofFn fun i : Fin (t - u) => t - 1 - i.val
  let negHigh : List ℕ := List.ofFn fun i : Fin (t - u) => (t + 2) + (t - 1 - i.val)
  let base1 := t + 2 + gNot.length
  let decLow := PEqualNP.Outside.L_lib_1828.buildDecoder base1 (t + 1) posLow negLow
  let base2 := base1 + decLow.1.length
  let decHigh := PEqualNP.Outside.L_lib_1828.buildDecoder base2 (t + 1) posHigh negHigh
  let base3 := base2 + decHigh.1.length
  let triples : List (Fin M × Fin W × Fin W) :=
    (List.finRange M).flatMap fun m =>
      (List.finRange W).flatMap fun a =>
        (List.finRange W).map fun b => (m, a, b)
  let clipInputs (p : Fin M × Fin W × Fin W) : List ℕ :=
    ((List.finRange W).filter fun r =>
      decide (p.2.1.val ≤ r.val ∧ r.val ≤ p.2.2.val ∧ bank p.1 r = true)).map
      fun r => decLow.2.getD r.val 0
  let clipRes := PEqualNP.Outside.L_lib_1828.buildOrList base3 t (triples.map clipInputs)
  let gB := gNot ++ decLow.1 ++ decHigh.1 ++ clipRes.1
  let B : PEqualNP.CircuitLowerBounds.Circuit := ⟨gB, 0⟩
  have hdecLow_len : decLow.1.length ≤ 2 * W := by
    have := PEqualNP.Outside.L_lib_1828.buildDecoder_size base1 (t + 1) posLow negLow (by simp [posLow, negLow])
    simpa [posLow, W] using this
  have hdecLow_out_len : decLow.2.length = W := by
    have := PEqualNP.Outside.L_lib_1828.buildDecoder_out_len base1 (t + 1) posLow negLow (by simp [posLow, negLow])
    simpa [posLow, W] using this
  have hdecHigh_len : decHigh.1.length ≤ 2 * 2 ^ (t - u) := by
    have := PEqualNP.Outside.L_lib_1828.buildDecoder_size base2 (t + 1) posHigh negHigh (by simp [posHigh, negHigh])
    simpa [posHigh] using this
  have hdecHigh_out_len : decHigh.2.length = 2 ^ (t - u) := by
    have := PEqualNP.Outside.L_lib_1828.buildDecoder_out_len base2 (t + 1) posHigh negHigh (by simp [posHigh, negHigh])
    simpa [posHigh] using this
  have htriples_len : triples.length = M * W * W := by
    simp [triples, List.length_flatMap, List.length_map, List.length_finRange, mul_assoc]
  have hclipRes_len : clipRes.1.length ≤ M * (W + 1) ^ 3 := by
    rw [PEqualNP.Outside.L_lib_1828.buildOrList_size]
    have hle : ∀ p ∈ triples, (if clipInputs p = [] then 0 else (clipInputs p).length - 1) ≤ W := by
      intro p _
      split_ifs
      · exact Nat.zero_le _
      · have h1 : (clipInputs p).length ≤ W := by
          simp only [clipInputs, List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
        omega
    have hsum : ((triples.map clipInputs).map fun ws => if ws = [] then 0 else ws.length - 1).sum ≤
        triples.length * W := by
      rw [List.map_map]
      have hgen : ∀ (L : List (Fin M × Fin W × Fin W)),
          (∀ p ∈ L, (if clipInputs p = [] then 0 else (clipInputs p).length - 1) ≤ W) →
          (L.map ((fun ws : List ℕ => if ws = [] then 0 else ws.length - 1) ∘ clipInputs)).sum ≤ L.length * W := by
        intro L hL
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
          have h1 := hL p List.mem_cons_self
          have h2 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          nlinarith
      exact hgen triples hle
    calc _ ≤ triples.length * W := hsum
      _ = M * W * W * W := by rw [htriples_len]
      _ ≤ M * (W + 1) ^ 3 := by
          have : W * W * W ≤ (W + 1) ^ 3 := by nlinarith
          nlinarith
  have hB_size : B.size ≤ t + 2 * (W + 2 ^ (t - u)) + M * (W + 1) ^ 3 := by
    show gB.length ≤ _
    simp only [gB, List.length_append, hgNot_len]
    omega
  have hdecLow_out_lt : ∀ w ∈ decLow.2, w < base2 :=
    PEqualNP.Outside.L_lib_1828.buildDecoder_out_lt base1 (t + 1) posLow negLow
      (by simp [posLow, negLow]) (by omega)
  have hdecHigh_out_lt : ∀ w ∈ decHigh.2, w < base3 :=
    PEqualNP.Outside.L_lib_1828.buildDecoder_out_lt base2 (t + 1) posHigh negHigh
      (by simp [posHigh, negHigh]) (by omega)
  have hB_legal : PEqualNP.Outside.L_lib_1828.legalGates (t + 2) gB := by
    have hL1 := PEqualNP.Outside.L_lib_1828.buildDecoder_legal base1 (t + 1) posLow negLow
      (by simp [posLow, negLow]) (by omega)
      (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; omega)
      (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; simp only [base1, hgNot_len]; omega)
    have hL2 := PEqualNP.Outside.L_lib_1828.buildDecoder_legal base2 (t + 1) posHigh negHigh
      (by simp [posHigh, negHigh]) (by omega)
      (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; omega)
      (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; simp only [base2, base1, hgNot_len]; omega)
    have hL3 := PEqualNP.Outside.L_lib_1828.buildOrList_legal base3 t (triples.map clipInputs)
      (fun ws hws w hw => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
        have hlt : r.val < decLow.2.length := by rw [hdecLow_out_len]; exact r.isLt
        have hmem : decLow.2.getD r.val 0 ∈ decLow.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have := hdecLow_out_lt _ hmem
        omega)
    have h12 := PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) gNot decLow.1 hgNot_legal hL1
    have h123 := PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) (gNot ++ decLow.1) decHigh.1 h12
      (by convert hL2 using 1; simp only [base2, base1, hgNot_len, List.length_append]; omega)
    exact PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) (gNot ++ decLow.1 ++ decHigh.1) clipRes.1 h123
      (by convert hL3 using 1; simp only [base3, base2, base1, hgNot_len, List.length_append]; omega)
  have hB_eval_raw : ∀ (xval : ℕ), xval < 2 ^ t →
      let raw := List.ofFn (fun i : Fin t => xval.testBit i.val) ++ [false, true]
      (PEqualNP.Outside.L_lib_1828.evalGates gB raw).getD t false = false ∧
      (∀ r : Fin W, (PEqualNP.Outside.L_lib_1828.evalGates gB raw).getD (decLow.2.getD r.val 0) false =
        decide (xval % W = r.val)) ∧
      (∀ hi : Fin (2 ^ (t - u)), (PEqualNP.Outside.L_lib_1828.evalGates gB raw).getD (decHigh.2.getD hi.val 0) false =
        decide (xval / W = hi.val)) ∧
      (∀ (m : Fin M) (a b : Fin W),
        let idx := (m.val * W + a.val) * W + b.val
        (PEqualNP.Outside.L_lib_1828.evalGates gB raw).getD (clipRes.2.getD idx 0) false =
          decide (a.val ≤ xval % W ∧ xval % W ≤ b.val ∧ bank m ⟨xval % W, Nat.mod_lt _ hWpos⟩ = true)) := by
    intro xval hxval raw
    have hraw_len : raw.length = t + 2 := by simp [raw]
    have hraw_bit : ∀ i < t, raw.getD i false = xval.testBit i := fun i hi => by
      have hlt : i < (List.ofFn (fun i : Fin t => xval.testBit i.val)).length := by simp [hi]
      rw [List.getD_eq_getElem?_getD, show raw = _ from rfl, List.getElem?_append_left hlt]
      simp [hi]
    have hraw_f : raw.getD t false = false := by
      simp [raw, List.getD_eq_getElem?_getD]
    have hraw_t : raw.getD (t + 1) false = true := by
      simp [raw, List.getD_eq_getElem?_getD]
    let w1 := PEqualNP.Outside.L_lib_1828.evalGates gNot raw
    have hw1_len : w1.length = base1 := by rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len]
    have hw1_old : ∀ i < t + 2, w1.getD i false = raw.getD i false := fun i hi => by
      have := PEqualNP.Outside.L_lib_1828.evalGates_prefix [] gNot raw i (by rw [hraw_len]; exact hi)
      simpa [w1, PEqualNP.Outside.L_lib_1828.evalGates_nil, List.nil_append] using this
    have hw1_neg : ∀ i < t, w1.getD (t + 2 + i) false = !(xval.testBit i) := fun i hi => by
      have htake : gNot = gNot.take i ++ [⟨PEqualNP.CircuitLowerBounds.GateOp.not, [i]⟩] ++ gNot.drop (i + 1) := by
        have hget : gNot[i]'(by rw [hgNot_len]; exact hi) = ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [i]⟩ := by
          simp [gNot]
        rw [← hget]
        simp [List.take_append_getElem, List.take_append_drop]
      have hlen1 : (gNot.take i).length = i := by simp [hgNot_len, Nat.min_eq_left (le_of_lt hi)]
      have h1 : (PEqualNP.Outside.L_lib_1828.evalGates gNot raw).getD (t + 2 + i) false =
          (PEqualNP.Outside.L_lib_1828.evalGates (gNot.take i ++ [⟨PEqualNP.CircuitLowerBounds.GateOp.not, [i]⟩]) raw).getD (t + 2 + i) false := by
        conv_lhs => rw [htake]
        exact PEqualNP.Outside.L_lib_1828.evalGates_prefix _ _ raw _ (by rw [hraw_len, List.length_append, hlen1]; simp)
      rw [show w1 = PEqualNP.Outside.L_lib_1828.evalGates gNot raw from rfl, h1]
      have hlast := PEqualNP.Outside.L_lib_1828.evalGates_snoc_last (gNot.take i) ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [i]⟩ raw
      rw [hraw_len, hlen1] at hlast
      rw [hlast]
      dsimp only
      simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil]
      have hpref : (PEqualNP.Outside.L_lib_1828.evalGates (gNot.take i) raw).getD i false = raw.getD i false := by
        have := PEqualNP.Outside.L_lib_1828.evalGates_prefix [] (gNot.take i) raw i (by rw [hraw_len]; omega)
        simpa [PEqualNP.Outside.L_lib_1828.evalGates_nil, List.nil_append] using this
      rw [hpref, hraw_bit i hi]
      rfl
    let w2 := PEqualNP.Outside.L_lib_1828.evalGates (gNot ++ decLow.1) raw
    have hw2_len : w2.length = base2 := by
      rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len, List.length_append]; omega
    have hw2_low : ∀ r : Fin W, w2.getD (decLow.2.getD r.val 0) false = decide (xval % W = r.val) := by
      intro r
      rw [show w2 = PEqualNP.Outside.L_lib_1828.evalGates decLow.1 w1 from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
      rw [PEqualNP.Outside.L_lib_1828.buildDecoder_eval base1 (t + 1) posLow negLow
        (by simp [posLow, negLow]) (by omega)
        (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; omega)
        (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; simp only [base1, hgNot_len]; omega)
        w1 hw1_len (by rw [hw1_old (t + 1) (by omega), hraw_t])
        (fun j hj => by
          have hj' : j < u := by simpa [posLow] using hj
          have hpj : posLow.getD j 0 = u - 1 - j := by simp [posLow, List.getD_eq_getElem?_getD, hj']
          have hnj : negLow.getD j 0 = t + 2 + (u - 1 - j) := by simp [negLow, List.getD_eq_getElem?_getD, hj']
          rw [hpj, hnj, hw1_neg (u - 1 - j) (by omega), hw1_old (u - 1 - j) (by omega), hraw_bit (u - 1 - j) (by omega)])
        r.val (by simpa [posLow, W] using r.isLt)]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hju : j < u
        · have hj1 : u - 1 - j < u := by omega
          have h1 := hall ⟨u - 1 - j, by simpa [posLow] using hj1⟩
          have hpj : posLow.getD (u - 1 - j) 0 = j := by
            simp only [posLow, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj1, dite_true, Option.getD_some]
            omega
          rw [hpj, hw1_old j (by omega), hraw_bit j (by omega)] at h1
          have hsub : posLow.length - 1 - (u - 1 - j) = j := by simp only [posLow, List.length_ofFn]; omega
          rw [hsub] at h1
          rw [Nat.testBit_mod_two_pow]
          simp [hju, h1]
        · rw [Nat.testBit_lt_two_pow (Nat.mod_lt _ hWpos |>.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hju))),
            Nat.testBit_lt_two_pow (r.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hju)))]
      · intro hmod ⟨j, hj⟩
        have hj' : j < u := by simpa [posLow] using hj
        have hpj : posLow.getD j 0 = u - 1 - j := by simp [posLow, List.getD_eq_getElem?_getD, hj']
        rw [hpj, hw1_old (u - 1 - j) (by omega), hraw_bit (u - 1 - j) (by omega)]
        have hsub : posLow.length - 1 - j = u - 1 - j := by simp [posLow]
        rw [hsub, ← hmod, Nat.testBit_mod_two_pow]
        have : u - 1 - j < u := by omega
        simp [this]
    let w3 := PEqualNP.Outside.L_lib_1828.evalGates (gNot ++ decLow.1 ++ decHigh.1) raw
    have hw3_len : w3.length = base3 := by
      rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len, List.length_append, List.length_append]; omega
    have hw3_old : ∀ i < base2, w3.getD i false = w2.getD i false := fun i hi =>
      PEqualNP.Outside.L_lib_1828.evalGates_prefix (gNot ++ decLow.1) decHigh.1 raw i
        (by rw [hraw_len, List.length_append]; omega)
    have hw3_high : ∀ hi : Fin (2 ^ (t - u)), w3.getD (decHigh.2.getD hi.val 0) false = decide (xval / W = hi.val) := by
      intro hi
      rw [show w3 = PEqualNP.Outside.L_lib_1828.evalGates decHigh.1 w2 from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
      have hw2_old1 : ∀ i < base1, w2.getD i false = w1.getD i false := fun i hi =>
        PEqualNP.Outside.L_lib_1828.evalGates_prefix gNot decLow.1 raw i (by rw [hraw_len]; exact hi)
      rw [PEqualNP.Outside.L_lib_1828.buildDecoder_eval base2 (t + 1) posHigh negHigh
        (by simp [posHigh, negHigh]) (by omega)
        (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; omega)
        (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; simp only [base2, base1, hgNot_len]; omega)
        w2 hw2_len (by rw [hw2_old1 (t + 1) (by omega), hw1_old (t + 1) (by omega), hraw_t])
        (fun j hj => by
          have hj' : j < t - u := by simpa [posHigh] using hj
          have hpj : posHigh.getD j 0 = t - 1 - j := by simp [posHigh, List.getD_eq_getElem?_getD, hj']
          have hnj : negHigh.getD j 0 = t + 2 + (t - 1 - j) := by simp [negHigh, List.getD_eq_getElem?_getD, hj']
          rw [hpj, hnj, hw2_old1 (t + 2 + (t - 1 - j)) (by simp only [base1, hgNot_len]; omega),
            hw2_old1 (t - 1 - j) (by omega), hw1_neg (t - 1 - j) (by omega),
            hw1_old (t - 1 - j) (by omega), hraw_bit (t - 1 - j) (by omega)])
        hi.val (by simpa [posHigh] using hi.isLt)]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hjtu : j < t - u
        · have hj1 : t - u - 1 - j < t - u := by omega
          have h1 := hall ⟨t - u - 1 - j, by simpa [posHigh] using hj1⟩
          have hpj : posHigh.getD (t - u - 1 - j) 0 = u + j := by
            simp only [posHigh, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj1, dite_true, Option.getD_some]
            omega
          rw [hpj, hw2_old1 (u + j) (by omega), hw1_old (u + j) (by omega), hraw_bit (u + j) (by omega)] at h1
          have hsub : posHigh.length - 1 - (t - u - 1 - j) = j := by simp only [posHigh, List.length_ofFn]; omega
          rw [hsub] at h1
          dsimp only [W]
          rw [Nat.testBit_div_two_pow, add_comm, ← h1]
        · have hdiv_lt : xval / W < 2 ^ (t - u) := by
            rw [Nat.div_lt_iff_lt_mul hWpos, ← pow_add, Nat.sub_add_cancel hut]; exact hxval
          rw [Nat.testBit_lt_two_pow (hdiv_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hjtu))),
            Nat.testBit_lt_two_pow (hi.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hjtu)))]
      · intro hdiv ⟨j, hj⟩
        have hj' : j < t - u := by simpa [posHigh] using hj
        have hpj : posHigh.getD j 0 = t - 1 - j := by simp [posHigh, List.getD_eq_getElem?_getD, hj']
        rw [hpj, hw2_old1 (t - 1 - j) (by omega), hw1_old (t - 1 - j) (by omega), hraw_bit (t - 1 - j) (by omega)]
        have hsub : posHigh.length - 1 - j = t - u - 1 - j := by simp [posHigh]
        rw [hsub, ← hdiv, Nat.testBit_div_two_pow]
        congr 1; omega
    have hwB_old : ∀ i < base3, (PEqualNP.Outside.L_lib_1828.evalGates gB raw).getD i false = w3.getD i false :=
      fun i hi => PEqualNP.Outside.L_lib_1828.evalGates_prefix (gNot ++ decLow.1 ++ decHigh.1) clipRes.1 raw i
        (by rw [hraw_len, List.length_append, List.length_append]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwB_old t (by omega), hw3_old t (by omega),
        PEqualNP.Outside.L_lib_1828.evalGates_prefix gNot decLow.1 raw t (by rw [hraw_len]; omega),
        hw1_old t (by omega), hraw_f]
    · intro r
      have hlt : r.val < decLow.2.length := by rw [hdecLow_out_len]; exact r.isLt
      have hmem : decLow.2.getD r.val 0 ∈ decLow.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rw [hwB_old _ (by have := hdecLow_out_lt _ hmem; omega), hw3_old _ (hdecLow_out_lt _ hmem), hw2_low r]
    · intro hi
      have hlt : hi.val < decHigh.2.length := by rw [hdecHigh_out_len]; exact hi.isLt
      have hmem : decHigh.2.getD hi.val 0 ∈ decHigh.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rw [hwB_old _ (hdecHigh_out_lt _ hmem), hw3_high hi]
    · intro m a b idx
      rw [show PEqualNP.Outside.L_lib_1828.evalGates gB raw =
        PEqualNP.Outside.L_lib_1828.evalGates clipRes.1 w3 from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
      have hidx_lt : idx < triples.length := by
        rw [htriples_len]
        dsimp only [idx]
        have hm := m.isLt; have ha := a.isLt; have hb := b.isLt
        have h1 : m.val * W + a.val < M * W := by nlinarith
        nlinarith
      have hget_triples : triples.getD idx (m, a, b) = (m, a, b) := by
        have h1 : ∀ (L1 : List (Fin M)) (L2 L3 : List (Fin W)) (i1 i2 i3 : ℕ),
            i1 < L1.length → i2 < L2.length → i3 < L3.length →
            (L1.flatMap fun x => L2.flatMap fun y => L3.map fun z => (x, y, z)).getD
              ((i1 * L2.length + i2) * L3.length + i3) (m, a, b) =
            (L1.getD i1 m, L2.getD i2 a, L3.getD i3 b) := by
          intro L1
          induction L1 with
          | nil => intro _ _ i1 _ _ h; simp at h
          | cons x xs ih1 =>
            intro L2 L3 i1 i2 i3 h1 h2 h3
            simp only [List.flatMap_cons]
            cases i1 with
            | zero =>
              simp only [zero_mul, zero_add]
              have hlt1 : i2 * L3.length + i3 < (L2.flatMap fun y => L3.map fun z => (x, y, z)).length := by
                simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
                nlinarith
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, ← List.getD_eq_getElem?_getD]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
              clear ih1 h1 hlt1
              induction L2 generalizing i2 with
              | nil => simp at h2
              | cons y ys ih2 =>
                simp only [List.flatMap_cons]
                cases i2 with
                | zero =>
                  simp only [zero_mul, zero_add]
                  have hlt2 : i3 < (L3.map fun z => (x, y, z)).length := by simpa using h3
                  rw [List.getElem?_append_left hlt2]
                  simp [h3]
                | succ i2 =>
                  have hge2 : (L3.map fun z => (x, y, z)).length ≤ (i2 + 1) * L3.length + i3 := by
                    simp [add_mul]; omega
                  rw [List.getElem?_append_right hge2]
                  have hsub2 : (i2 + 1) * L3.length + i3 - (L3.map fun z => (x, y, z)).length = i2 * L3.length + i3 := by
                    simp [add_mul]; omega
                  rw [hsub2]
                  exact ih2 i2 (by simpa using h2)
            | succ i1 =>
              have hlen_head : (L2.flatMap fun y => L3.map fun z => (x, y, z)).length = L2.length * L3.length := by
                simp [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate]
              have hge1 : (L2.flatMap fun y => L3.map fun z => (x, y, z)).length ≤ ((i1 + 1) * L2.length + i2) * L3.length + i3 := by
                rw [hlen_head]
                have : ((i1 + 1) * L2.length + i2) * L3.length + i3 =
                    (i1 * L2.length + i2) * L3.length + i3 + L2.length * L3.length := by ring
                omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, ← List.getD_eq_getElem?_getD]
              have hsub1 : ((i1 + 1) * L2.length + i2) * L3.length + i3 - (L2.flatMap fun y => L3.map fun z => (x, y, z)).length =
                  (i1 * L2.length + i2) * L3.length + i3 := by
                rw [hlen_head]
                have : ((i1 + 1) * L2.length + i2) * L3.length + i3 =
                    (i1 * L2.length + i2) * L3.length + i3 + L2.length * L3.length := by ring
                omega
              rw [hsub1]
              simpa using ih1 L2 L3 i1 i2 i3 (by simpa using h1) h2 h3
        have := h1 (List.finRange M) (List.finRange W) (List.finRange W) m.val a.val b.val
          (by simpa using m.isLt) (by simpa using a.isLt) (by simpa using b.isLt)
        simpa [triples, idx, List.getD_eq_getElem?_getD] using this
      rw [PEqualNP.Outside.L_lib_1828.buildOrList_eval base3 t (triples.map clipInputs) w3 hw3_len (by omega)
        (by rw [hw3_old t (by omega), PEqualNP.Outside.L_lib_1828.evalGates_prefix gNot decLow.1 raw t (by rw [hraw_len]; omega), hw1_old t (by omega), hraw_f])
        (fun ws hws w hw => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
          have hlt : r.val < decLow.2.length := by rw [hdecLow_out_len]; exact r.isLt
          have hmem : decLow.2.getD r.val 0 ∈ decLow.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have := hdecLow_out_lt _ hmem
          omega)
        idx (by simpa using hidx_lt)]
      have hget_map : (triples.map clipInputs).getD idx [] = clipInputs (m, a, b) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        have : triples[idx]? = some (m, a, b) := by
          have := hget_triples
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at this
          rw [List.getElem?_eq_getElem hidx_lt, this]
        rw [this]; rfl
      rw [hget_map]
      apply Bool.eq_iff_iff.mpr
      simp only [clipInputs, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨har, hrb, hbm⟩, hrw⟩
        have hlt : r.val < decLow.2.length := by rw [hdecLow_out_len]; exact r.isLt
        have hmem : decLow.2.getD r.val 0 ∈ decLow.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [hw3_old _ (hdecLow_out_lt _ hmem), hw2_low r, decide_eq_true_eq] at hrw
        have hreq : r = ⟨xval % W, Nat.mod_lt _ hWpos⟩ := Fin.ext hrw.symm
        subst hreq
        exact ⟨har, hrb, hbm⟩
      · rintro ⟨ha, hb, hbm⟩
        refine ⟨⟨xval % W, Nat.mod_lt _ hWpos⟩, ⟨ha, hb, hbm⟩, ?_⟩
        have hlt : (xval % W) < decLow.2.length := by rw [hdecLow_out_len]; exact Nat.mod_lt _ hWpos
        have hmem : decLow.2.getD (xval % W) 0 ∈ decLow.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [hw3_old _ (hdecLow_out_lt _ hmem), hw2_low ⟨xval % W, Nat.mod_lt _ hWpos⟩]
        simp
  refine ⟨B, PEqualNP.Outside.L_lib_1828.legalGates_to_legal (t + 2) gB 0 hB_legal, hB_size, ?_⟩
  intro k q hk S v
  let H := (k + W - 1) / W
  have hH_le : H ≤ 2 ^ (t - u) := by
    have h1 : k + W - 1 < 2 ^ (t - u) * W + W := by
      have : 2 ^ (t - u) * W = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel hut]
      omega
    exact Nat.div_lt_of_lt_mul (by nlinarith) |> Nat.le_of_lt_succ
  let siteList (j : Fin q) (hi : Fin H) : List ℕ :=
    (List.range W).filter fun r =>
      decide (∃ x : Fin k, (j, x) ∈ S ∧ x.val / W = hi.val ∧ x.val % W = r)
  have hsite_sorted : ∀ j hi, (siteList j hi).Pairwise (· < ·) := fun j hi =>
    List.pairwise_lt_range.filter _
  have hsite_lt : ∀ j hi, ∀ r ∈ siteList j hi, r < W := fun j hi r hr =>
    List.mem_range.mp (List.mem_filter.mp hr).1
  let chunkWire (j : Fin q) (hi : Fin H) (ch : List ℕ) : ℕ :=
    if hne : ch ≠ [] ∧ ch.length ≤ d ∧ ∀ r ∈ ch, r < W then
      let P : Finset (Fin W) := Finset.univ.filter fun r => r.val ∈ ch
      let val : Fin W → Bool := fun r =>
        if hx : ∃ x : Fin k, x.val / W = hi.val ∧ x.val % W = r.val then
          v j (Classical.choose hx)
        else false
      have hPd : P.card ≤ d := by
        have hle : P.card ≤ ch.length := by
          have hsub : P ⊆ (ch.pmap (fun r hr => ⟨r, hr⟩) hne.2.2).toFinset := by
            intro r hr
            have hmem : r.val ∈ ch := (Finset.mem_filter.mp hr).2
            rw [List.mem_toFinset, List.mem_pmap]
            exact ⟨r.val, hmem, rfl⟩
          exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (by simp))
        exact le_trans hle hne.2.1
      let m := Classical.choose (hbank P val hPd)
      let a := ch.head hne.1
      let b := ch.getLast hne.1
      clipRes.2.getD ((m.val * W + a) * W + b) 0
    else t
  let blockChunks (j : Fin q) (hi : Fin H) : List ℕ :=
    (PEqualNP.Outside.L_lib_1828.chunksOf d hd (siteList j hi)).map (chunkWire j hi)
  let pairsQH : List (Fin q × Fin H) := (List.finRange q).flatMap fun j => (List.finRange H).map fun hi => (j, hi)
  let base4 := t + 2 + gB.length
  let orChunksRes := PEqualNP.Outside.L_lib_1828.buildOrList base4 t (pairsQH.map fun p => blockChunks p.1 p.2)
  let base5 := base4 + orChunksRes.1.length
  let gAndHi : List PEqualNP.CircuitLowerBounds.Gate :=
    List.ofFn fun idx : Fin (q * H) =>
      let hiVal := idx.val % H
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [orChunksRes.2.getD idx.val 0, decHigh.2.getD hiVal 0]⟩
  let base6 := base5 + gAndHi.length
  let outInputs (j : Fin q) : List ℕ :=
    List.ofFn fun hi : Fin H => base5 + (j.val * H + hi.val)
  let orOutRes := PEqualNP.Outside.L_lib_1828.buildOrList base6 t ((List.finRange q).map outInputs)
  let gC := gB ++ orChunksRes.1 ++ gAndHi ++ orOutRes.1
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gC, 0⟩
  have htake : C.gates.take B.size = B.gates := by
    show (gB ++ orChunksRes.1 ++ gAndHi ++ orOutRes.1).take gB.length = gB
    rw [List.append_assoc, List.append_assoc, List.take_left]
  have hchunkWire_lt : ∀ j hi ch, chunkWire j hi ch < base4 := by
    have hclip_lt : ∀ idx < clipRes.2.length, clipRes.2.getD idx 0 < base4 := by
      intro idx hidx_lt
      have hmem : clipRes.2.getD idx 0 ∈ clipRes.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        exact List.getElem_mem hidx_lt
      have := PEqualNP.Outside.L_lib_1828.buildOrList_out_lt base3 t (triples.map clipInputs) (by omega)
        (fun ws hws w hw => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
          have hlt : r.val < decLow.2.length := by rw [hdecLow_out_len]; exact r.isLt
          have hmem2 : decLow.2.getD r.val 0 ∈ decLow.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have := hdecLow_out_lt _ hmem2; omega) _ hmem
      change clipRes.2.getD idx 0 < base3 + clipRes.1.length at this
      exact lt_of_lt_of_eq this (by simp only [base4, base3, base2, base1, gB, List.length_append]; omega)
    intro j hi ch
    simp only [chunkWire]
    split_ifs with hne
    · apply hclip_lt
      rw [PEqualNP.Outside.L_lib_1828.buildOrList_out_len, List.length_map, htriples_len]
      have ha : ch.head hne.1 < W := hne.2.2 _ (List.head_mem hne.1)
      have hb : ch.getLast hne.1 < W := hne.2.2 _ (List.getLast_mem hne.1)
      have hmul : ∀ m : Fin M, (m.val * W + ch.head hne.1) * W + ch.getLast hne.1 < M * W * W :=
        fun m => by
          have hm := m.isLt
          have h1 : m.val * W + ch.head hne.1 < M * W := by nlinarith
          nlinarith
      exact hmul _
    · omega
  have hC_legal : PEqualNP.Outside.L_lib_1828.legalGates (t + 2) gC := by
    have hL4 := PEqualNP.Outside.L_lib_1828.buildOrList_legal base4 t (pairsQH.map fun p => blockChunks p.1 p.2)
      (fun ws hws w hw => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
        obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hw
        exact hchunkWire_lt p.1 p.2 ch)
    have hL5 : PEqualNP.Outside.L_lib_1828.legalGates base5 gAndHi := by
      refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
      · obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hg; exact ⟨by simp, by simp⟩
      · simp only [gAndHi, List.length_ofFn] at hj
        have hget : gAndHi.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩ =
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [orChunksRes.2.getD j 0, decHigh.2.getD (j % H) 0]⟩ := by
          simp [gAndHi, List.getD_eq_getElem?_getD, hj]
        rw [hget] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · have hlen_pairs : pairsQH.length = q * H := by
            simp [pairsQH, List.length_flatMap, List.length_map, List.length_finRange]
          have hlt : j < orChunksRes.2.length := by
            rw [PEqualNP.Outside.L_lib_1828.buildOrList_out_len, List.length_map, hlen_pairs]; exact hj
          have hmem : orChunksRes.2.getD j 0 ∈ orChunksRes.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have := PEqualNP.Outside.L_lib_1828.buildOrList_out_lt base4 t _ (by omega)
            (fun ws hws w hw => by
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
              obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hw
              exact hchunkWire_lt p.1 p.2 ch) _ hmem
          exact lt_of_lt_of_le this (Nat.le_add_right _ _)
        · have hHpos : 0 < H := Nat.pos_of_ne_zero fun hHz => by rw [hHz, mul_zero] at hj; omega
          have hlt : j % H < decHigh.2.length := by
            rw [hdecHigh_out_len]; exact lt_of_lt_of_le (Nat.mod_lt j hHpos) hH_le
          have hmem : decHigh.2.getD (j % H) 0 ∈ decHigh.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have := hdecHigh_out_lt _ hmem
          simp only [base5, base4, gB, List.length_append]
          simp only [base3, base2, base1] at this
          omega
    have hL6 := PEqualNP.Outside.L_lib_1828.buildOrList_legal base6 t ((List.finRange q).map outInputs)
      (fun ws hws w hw => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hws
        obtain ⟨hi, rfl⟩ := List.mem_ofFn.mp hw
        have hlt : j.val * H + hi.val < q * H := by
          have := j.isLt; have := hi.isLt; nlinarith
        simp only [base6, gAndHi, List.length_ofFn]; omega)
    have h1 := PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) gB orChunksRes.1 hB_legal hL4
    have h2 := PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) (gB ++ orChunksRes.1) gAndHi h1
      (by convert hL5 using 1; simp only [base5, base4, List.length_append]; omega)
    exact PEqualNP.Outside.L_lib_1828.legalGates_append (t + 2) (gB ++ orChunksRes.1 ++ gAndHi) orOutRes.1 h2
      (by convert hL6 using 1; simp only [base6, base5, base4, List.length_append]; omega)
  have hC_size : C.size ≤ B.size + (S.card + d - 1) / d + 2 * q * H := by
    show gC.length ≤ gB.length + (S.card + d - 1) / d + 2 * q * H
    simp only [gC, List.length_append]
    have hAnd_len : gAndHi.length = q * H := List.length_ofFn
    have horOut_len : orOutRes.1.length ≤ q * H := by
      rw [PEqualNP.Outside.L_lib_1828.buildOrList_size]
      have h1 : ∀ j : Fin q, (if outInputs j = [] then 0 else (outInputs j).length - 1) ≤ H := by
        intro j; split_ifs
        · exact Nat.zero_le _
        · simp [outInputs]
      rw [List.map_map]
      have hgen : ∀ (L : List (Fin q)),
          (L.map ((fun ws : List ℕ => if ws = [] then 0 else ws.length - 1) ∘ outInputs)).sum ≤ L.length * H := by
        intro L
        induction L with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
          have a1 := h1 j
          nlinarith
      simpa using hgen (List.finRange q)
    have horChunks_len : orChunksRes.1.length ≤ (S.card + d - 1) / d := by
      rw [PEqualNP.Outside.L_lib_1828.buildOrList_size, List.map_map]
      have hterm : ∀ p : Fin q × Fin H,
          (if blockChunks p.1 p.2 = [] then 0 else (blockChunks p.1 p.2).length - 1) ≤
          (siteList p.1 p.2).length / d := by
        intro p
        simp only [blockChunks, List.map_eq_nil_iff, List.length_map,
          PEqualNP.Outside.L_lib_1828.chunksOf_len]
        split_ifs with hemp
        · exact Nat.zero_le _
        · have hpos : 0 < (siteList p.1 p.2).length := by
            by_contra h0
            have hnil : siteList p.1 p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil] at hemp
            simp [PEqualNP.Outside.L_lib_1828.chunksOf] at hemp
          have h1 : ((siteList p.1 p.2).length + d - 1) / d - 1 = ((siteList p.1 p.2).length - 1) / d := by
            have : (siteList p.1 p.2).length + d - 1 = ((siteList p.1 p.2).length - 1) + d := by omega
            rw [this, Nat.add_div_right _ hd]; simp
          rw [h1]
          exact Nat.div_le_div_right (by omega)
      have hsum_div : ∀ (L : List (Fin q × Fin H)),
          (L.map fun p => (siteList p.1 p.2).length / d).sum ≤ (L.map fun p => (siteList p.1 p.2).length).sum / d := by
        intro L
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          exact le_trans (Nat.add_le_add_left ih _) (Nat.add_div_le_add_div _ _ _)
      have hsum_le_S : (pairsQH.map fun p => (siteList p.1 p.2).length).sum ≤ S.card := by
        have hlist_eq : (pairsQH.map fun p => (siteList p.1 p.2).length).sum =
            ∑ p : Fin q × Fin H, (siteList p.1 p.2).length := by
          have hnodup : pairsQH.Nodup := by
            simp only [pairsQH]
            refine List.nodup_flatMap.mpr ⟨fun j _ => (List.nodup_finRange H).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
            exact (List.nodup_finRange q).pairwise_of_forall_ne fun j1 _ j2 _ hne => by
              intro p hp1 hp2
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
              obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
              exact hne (Prod.mk.inj heq).1.symm
          have hmem_all : ∀ p : Fin q × Fin H, p ∈ pairsQH := fun ⟨j, hi⟩ =>
            List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨hi, List.mem_finRange hi, rfl⟩⟩
          have hto : pairsQH.toFinset = Finset.univ := by ext p; simp [hmem_all]
          rw [← hto, List.sum_toFinset _ hnodup]
        rw [hlist_eq]
        have hcard_site : ∀ p : Fin q × Fin H, (siteList p.1 p.2).length =
            (S.filter fun z => z.1 = p.1 ∧ z.2.val / W = p.2.val).card := by
          intro ⟨j, hi⟩
          have hnodup : (siteList j hi).Nodup := (List.nodup_range).filter _
          rw [← List.toFinset_card_of_nodup hnodup]
          refine Finset.card_bij (fun r _ => (j, ⟨hi.val * W + r, ?_⟩)) ?_ ?_ ?_
          · have hr : r ∈ siteList j hi := List.mem_toFinset.mp (by assumption)
            obtain ⟨x, _, hdiv, hmod⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hr).2
            have hdm := Nat.div_add_mod x.val W
            rw [hdiv, hmod, mul_comm] at hdm
            have := x.isLt; omega
          · intro r hr
            have hr' := List.mem_toFinset.mp hr
            obtain ⟨x, hxS, hdiv, hmod⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hr').2
            have hdm := Nat.div_add_mod x.val W
            rw [hdiv, hmod, mul_comm] at hdm
            have hxeq : (⟨hi.val * W + r, by have := x.isLt; omega⟩ : Fin k) = x := Fin.ext (by omega)
            rw [hxeq]; exact Finset.mem_filter.mpr ⟨hxS, rfl, hdiv⟩
          · intro r1 _ r2 _ heq
            have hv := congrArg (fun z : Fin q × Fin k => z.2.val) heq
            dsimp only at hv; omega
          · intro z hz
            obtain ⟨hzS, hzj, hzdiv⟩ := Finset.mem_filter.mp hz
            subst hzj
            refine ⟨z.2.val % W, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hWpos),
              decide_eq_true_eq.mpr ⟨z.2, hzS, hzdiv, rfl⟩⟩),
              Prod.ext rfl (Fin.ext (by have := Nat.div_add_mod z.2.val W; rw [hzdiv, mul_comm] at this; omega))⟩
        simp_rw [hcard_site]
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card fun z hz => by
            obtain ⟨_, _, hz'⟩ := Finset.mem_biUnion.mp hz
            exact (Finset.mem_filter.mp hz').1
        · intro p1 _ p2 _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro z h1 h2
          obtain ⟨_, hj1, hd1⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, hj2, hd2⟩ := Finset.mem_filter.mp h2
          exact hne (Prod.ext (hj1.symm.trans hj2) (Fin.ext (hd1.symm.trans hd2)))
      have h1 : (pairsQH.map fun p => if blockChunks p.1 p.2 = [] then 0 else (blockChunks p.1 p.2).length - 1).sum ≤
          (pairsQH.map fun p => (siteList p.1 p.2).length / d).sum := by
        induction pairsQH with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hterm p) ih
      calc _ ≤ (pairsQH.map fun p => (siteList p.1 p.2).length / d).sum := h1
        _ ≤ (pairsQH.map fun p => (siteList p.1 p.2).length).sum / d := hsum_div pairsQH
        _ ≤ S.card / d := Nat.div_le_div_right hsum_le_S
        _ ≤ (S.card + d - 1) / d := Nat.div_le_div_right (by omega)
    linarith
  have hout_lt : ∀ j : Fin q, orOutRes.2.getD j.val 0 < t + 2 + C.size := by
    intro j
    have hlt : j.val < orOutRes.2.length := by
      rw [PEqualNP.Outside.L_lib_1828.buildOrList_out_len, List.length_map, List.length_finRange]; exact j.isLt
    have hmem : orOutRes.2.getD j.val 0 ∈ orOutRes.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have := PEqualNP.Outside.L_lib_1828.buildOrList_out_lt base6 t ((List.finRange q).map outInputs) (by omega)
      (fun ws hws w hw => by
        obtain ⟨j', _, rfl⟩ := List.mem_map.mp hws
        obtain ⟨hi, rfl⟩ := List.mem_ofFn.mp hw
        have hlt2 : j'.val * H + hi.val < q * H := by
          have := j'.isLt; have := hi.isLt; nlinarith
        simp only [base6, gAndHi, List.length_ofFn]; omega) _ hmem
    exact lt_of_lt_of_eq this (by show base6 + orOutRes.1.length = t + 2 + gC.length; simp only [base6, base5, base4, gC, List.length_append]; omega)
  refine ⟨C, PEqualNP.Outside.L_lib_1828.legalGates_to_legal (t + 2) gC 0 hC_legal, htake, hC_size,
    fun j => ⟨orOutRes.2.getD j.val 0, hout_lt j⟩, ?_⟩
  intro ⟨j0, x0⟩ hzS
  let raw := List.ofFn (fun i : Fin t => x0.val.testBit i.val) ++ [false, true]
  have hx0_lt : x0.val < 2 ^ t := lt_of_lt_of_le x0.isLt hk
  have hraw_len : raw.length = t + 2 := by simp [raw]
  obtain ⟨hBf, hBlow, hBhigh, hBclip⟩ := hB_eval_raw x0.val hx0_lt
  let wB := PEqualNP.Outside.L_lib_1828.evalGates gB raw
  have hwB_len : wB.length = base4 := by rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len]
  let w4 := PEqualNP.Outside.L_lib_1828.evalGates (gB ++ orChunksRes.1) raw
  have hw4_len : w4.length = base5 := by
    rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len, List.length_append]; omega
  let w5 := PEqualNP.Outside.L_lib_1828.evalGates (gB ++ orChunksRes.1 ++ gAndHi) raw
  have hw5_len : w5.length = base6 := by
    rw [PEqualNP.Outside.L_lib_1828.evalGates_length, hraw_len, List.length_append, List.length_append]; omega
  have hw5_old4 : ∀ i < base5, w5.getD i false = w4.getD i false := fun i hi =>
    PEqualNP.Outside.L_lib_1828.evalGates_prefix (gB ++ orChunksRes.1) gAndHi raw i
      (by rw [hraw_len, List.length_append]; omega)
  have hw4_oldB : ∀ i < base4, w4.getD i false = wB.getD i false := fun i hi =>
    PEqualNP.Outside.L_lib_1828.evalGates_prefix gB orChunksRes.1 raw i (by rw [hraw_len]; exact hi)
  show (PEqualNP.Outside.L_lib_1828.evalGates gC raw).getD (orOutRes.2.getD j0.val 0) false = v j0 x0
  rw [show PEqualNP.Outside.L_lib_1828.evalGates gC raw =
    PEqualNP.Outside.L_lib_1828.evalGates orOutRes.1 w5 from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
  rw [PEqualNP.Outside.L_lib_1828.buildOrList_eval base6 t ((List.finRange q).map outInputs) w5 hw5_len (by omega)
    (by rw [hw5_old4 t (by omega), hw4_oldB t (by omega)]; exact hBf)
    (fun ws hws w hw => by
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hws
      obtain ⟨hi, rfl⟩ := List.mem_ofFn.mp hw
      have hlt2 : j'.val * H + hi.val < q * H := by
        have := j'.isLt; have := hi.isLt; nlinarith
      simp only [base6, gAndHi, List.length_ofFn]; omega)
    j0.val (by simp)]
  have hget_out : ((List.finRange q).map outInputs).getD j0.val [] = outInputs j0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [hget_out]
  have hhi0_lt : x0.val / W < H := by
    have : x0.val < k := x0.isLt
    have h1 : k ≤ H * W := by
      have h2 := Nat.div_add_mod (k + W - 1) W
      have h3 : (k + W - 1) % W < W := Nat.mod_lt _ hWpos
      dsimp only [H]
      rw [mul_comm] at h2
      omega
    rw [Nat.div_lt_iff_lt_mul hWpos]
    exact lt_of_lt_of_le this h1
  let hi0 : Fin H := ⟨x0.val / W, hhi0_lt⟩
  have hAnd_eval : ∀ hi : Fin H,
      w5.getD (base5 + (j0.val * H + hi.val)) false =
        (w4.getD (orChunksRes.2.getD (j0.val * H + hi.val) 0) false && decide (x0.val / W = hi.val)) := by
    intro hi
    have hidx_lt : j0.val * H + hi.val < q * H := by
      have := j0.isLt; have := hi.isLt; nlinarith
    have htake_and : gAndHi = gAndHi.take (j0.val * H + hi.val) ++
        [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [orChunksRes.2.getD (j0.val * H + hi.val) 0, decHigh.2.getD hi.val 0]⟩] ++
        gAndHi.drop (j0.val * H + hi.val + 1) := by
      have hget : gAndHi[j0.val * H + hi.val]'(by simpa [gAndHi] using hidx_lt) =
          ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [orChunksRes.2.getD (j0.val * H + hi.val) 0, decHigh.2.getD hi.val 0]⟩ := by
        simp only [gAndHi, List.getElem_ofFn]
        have hmod : (j0.val * H + hi.val) % H = hi.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi.isLt]
        simp [hmod]
      rw [← hget]; simp [List.take_append_getElem, List.take_append_drop]
    have hlen1 : (gAndHi.take (j0.val * H + hi.val)).length = j0.val * H + hi.val := by
      simp [gAndHi, Nat.min_eq_left (le_of_lt hidx_lt)]
    rw [show w5 = PEqualNP.Outside.L_lib_1828.evalGates gAndHi w4 from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
    conv_lhs => rw [htake_and]
    rw [PEqualNP.Outside.L_lib_1828.evalGates_prefix _ _ w4 _ (by rw [hw4_len, List.length_append, hlen1]; simp)]
    have hlast := PEqualNP.Outside.L_lib_1828.evalGates_snoc_last (gAndHi.take (j0.val * H + hi.val))
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [orChunksRes.2.getD (j0.val * H + hi.val) 0, decHigh.2.getD hi.val 0]⟩ w4
    rw [hw4_len, hlen1] at hlast
    rw [hlast]
    simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
    have hlt_or : orChunksRes.2.getD (j0.val * H + hi.val) 0 < base5 := by
      have hlen_p : pairsQH.length = q * H := by
        simp [pairsQH, List.length_flatMap, List.length_map, List.length_finRange]
      have hlt2 : j0.val * H + hi.val < orChunksRes.2.length := by
        rw [PEqualNP.Outside.L_lib_1828.buildOrList_out_len, List.length_map, hlen_p]; exact hidx_lt
      have hmem : orChunksRes.2.getD (j0.val * H + hi.val) 0 ∈ orChunksRes.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
        exact List.getElem_mem hlt2
      exact PEqualNP.Outside.L_lib_1828.buildOrList_out_lt base4 t _ (by omega)
        (fun ws hws w hw => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
          obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hw
          exact hchunkWire_lt p.1 p.2 ch) _ hmem
    have hlt_hi : decHigh.2.getD hi.val 0 < base4 := by
      have hlt2 : hi.val < decHigh.2.length := by rw [hdecHigh_out_len]; exact lt_of_lt_of_le hi.isLt hH_le
      have hmem : decHigh.2.getD hi.val 0 ∈ decHigh.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
        exact List.getElem_mem hlt2
      have := hdecHigh_out_lt _ hmem
      simp only [base4, gB, List.length_append]
      simp only [base3, base2, base1] at this
      omega
    have hp1 : (PEqualNP.Outside.L_lib_1828.evalGates (gAndHi.take (j0.val * H + hi.val)) w4).getD
        (orChunksRes.2.getD (j0.val * H + hi.val) 0) false = w4.getD (orChunksRes.2.getD (j0.val * H + hi.val) 0) false := by
      have := PEqualNP.Outside.L_lib_1828.evalGates_prefix [] (gAndHi.take (j0.val * H + hi.val)) w4
        (orChunksRes.2.getD (j0.val * H + hi.val) 0) (by simpa [hw4_len] using hlt_or)
      simpa [PEqualNP.Outside.L_lib_1828.evalGates_nil, List.nil_append] using this
    have hp2 : (PEqualNP.Outside.L_lib_1828.evalGates (gAndHi.take (j0.val * H + hi.val)) w4).getD
        (decHigh.2.getD hi.val 0) false = decide (x0.val / W = hi.val) := by
      have := PEqualNP.Outside.L_lib_1828.evalGates_prefix [] (gAndHi.take (j0.val * H + hi.val)) w4
        (decHigh.2.getD hi.val 0) (by simpa [hw4_len] using Nat.lt_of_lt_of_le hlt_hi (by omega))
      rw [List.nil_append, PEqualNP.Outside.L_lib_1828.evalGates_nil] at this
      rw [this, hw4_oldB _ hlt_hi, hBhigh ⟨hi.val, lt_of_lt_of_le hi.isLt hH_le⟩]
    rw [hp1, hp2]
    rfl
  have hblock_eval : w4.getD (orChunksRes.2.getD (j0.val * H + hi0.val) 0) false = v j0 x0 := by
    rw [show w4 = PEqualNP.Outside.L_lib_1828.evalGates orChunksRes.1 wB from PEqualNP.Outside.L_lib_1828.evalGates_append _ _ _]
    have hlen_p : pairsQH.length = q * H := by
      simp [pairsQH, List.length_flatMap, List.length_map, List.length_finRange]
    have hidx_lt : j0.val * H + hi0.val < q * H := by
      have := j0.isLt; have := hi0.isLt; nlinarith
    rw [PEqualNP.Outside.L_lib_1828.buildOrList_eval base4 t (pairsQH.map fun p => blockChunks p.1 p.2) wB hwB_len (by omega) hBf
      (fun ws hws w hw => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hws
        obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hw
        exact hchunkWire_lt p.1 p.2 ch)
      (j0.val * H + hi0.val) (by rw [List.length_map, hlen_p]; exact hidx_lt)]
    have hget_p : pairsQH.getD (j0.val * H + hi0.val) (j0, hi0) = (j0, hi0) := by
      have h1 : ∀ (L1 : List (Fin q)) (L2 : List (Fin H)) (i1 i2 : ℕ),
          i1 < L1.length → i2 < L2.length →
          (L1.flatMap fun j => L2.map fun hi => (j, hi)).getD (i1 * L2.length + i2) (j0, hi0) =
          (L1.getD i1 j0, L2.getD i2 hi0) := by
        intro L1
        induction L1 with
        | nil => intro _ i1 _ h; simp at h
        | cons j js ih =>
          intro L2 i1 i2 h1 h2
          simp only [List.flatMap_cons]
          cases i1 with
          | zero =>
            simp only [zero_mul, zero_add]
            have hlt : i2 < (L2.map fun hi => (j, hi)).length := by simpa using h2
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            simp [List.getD_eq_getElem?_getD, h2]
          | succ i1 =>
            have hge : (L2.map fun hi => (j, hi)).length ≤ (i1 + 1) * L2.length + i2 := by
              simp [add_mul]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD]
            have hsub : (i1 + 1) * L2.length + i2 - (L2.map fun hi => (j, hi)).length = i1 * L2.length + i2 := by
              simp [add_mul]; omega
            rw [hsub]
            simpa using ih L2 i1 i2 (by simpa using h1) h2
      have := h1 (List.finRange q) (List.finRange H) j0.val hi0.val (by simpa using j0.isLt) (by simpa using hi0.isLt)
      simpa [pairsQH, List.getD_eq_getElem?_getD] using this
    have hget_map : (pairsQH.map fun p => blockChunks p.1 p.2).getD (j0.val * H + hi0.val) [] = blockChunks j0 hi0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      have : pairsQH[j0.val * H + hi0.val]? = some (j0, hi0) := by
        have := hget_p
        have hlt2 : j0.val * H + hi0.val < pairsQH.length := by rw [hlen_p]; exact hidx_lt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at this
        rw [List.getElem?_eq_getElem hlt2, this]
      rw [this]; rfl
    rw [hget_map]
    have hmem_site : x0.val % W ∈ siteList j0 hi0 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hWpos), decide_eq_true_eq.mpr ⟨x0, hzS, rfl, rfl⟩⟩
    obtain ⟨ch0, hch0_mem, hch0_in⟩ := (PEqualNP.Outside.L_lib_1828.chunksOf_mem_iff d hd (siteList j0 hi0) (x0.val % W)).mpr hmem_site
    apply Bool.eq_iff_iff.mpr
    simp only [blockChunks, List.any_map, List.any_eq_true, Function.comp_apply]
    constructor
    · rintro ⟨ch, hch_mem, hch_true⟩
      obtain ⟨hne, hlen_d⟩ := PEqualNP.Outside.L_lib_1828.chunksOf_nonempty d hd (siteList j0 hi0) ch hch_mem
      have hlt_ch : ∀ r ∈ ch, r < W := fun r hr =>
        hsite_lt j0 hi0 r ((PEqualNP.Outside.L_lib_1828.chunksOf_mem_iff d hd _ r).mp ⟨ch, hch_mem, hr⟩)
      have hcond : ch ≠ [] ∧ ch.length ≤ d ∧ ∀ r ∈ ch, r < W := ⟨hne, hlen_d, hlt_ch⟩
      dsimp only [chunkWire, wB] at hch_true
      rw [dif_pos hcond] at hch_true
      let a : Fin W := ⟨ch.head hne, hlt_ch _ (List.head_mem hne)⟩
      let b : Fin W := ⟨ch.getLast hne, hlt_ch _ (List.getLast_mem hne)⟩
      rw [hBclip _ a b, decide_eq_true_eq] at hch_true
      obtain ⟨ha_le, hb_le, hbm⟩ := hch_true
      dsimp only [a, b] at ha_le hb_le
      have hcheq : ch = ch0 := by
        by_contra hne_ch
        rcases PEqualNP.Outside.L_lib_1828.chunksOf_disjoint_range d hd (siteList j0 hi0) (hsite_sorted j0 hi0)
          ch hch_mem ch0 hch0_mem hne_ch with hlt1 | hlt2
        · have := hlt1 (ch.getLast hne) (List.getLast_mem hne) (x0.val % W) hch0_in
          omega
        · have := hlt2 (ch.head hne) (List.head_mem hne) (x0.val % W) hch0_in
          omega
      subst hcheq
      have hspec := Classical.choose_spec (hbank (Finset.univ.filter fun r : Fin W => r.val ∈ ch)
        (fun r => if hx : ∃ x : Fin k, x.val / W = hi0.val ∧ x.val % W = r.val then v j0 (Classical.choose hx) else false)
        (by
          have hle : (Finset.univ.filter fun r : Fin W => r.val ∈ ch).card ≤ ch.length := by
            have hsub : (Finset.univ.filter fun r : Fin W => r.val ∈ ch) ⊆
                (ch.pmap (fun r hr => ⟨r, hr⟩) hlt_ch).toFinset := by
              intro r hr
              rw [List.mem_toFinset, List.mem_pmap]
              exact ⟨r.val, (Finset.mem_filter.mp hr).2, rfl⟩
            exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (by simp))
          exact le_trans hle hlen_d))
      have hbank_x0 := hspec ⟨x0.val % W, Nat.mod_lt _ hWpos⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch0_in⟩)
      have hex_x0 : ∃ x : Fin k, x.val / W = hi0.val ∧ x.val % W = x0.val % W := ⟨x0, rfl, rfl⟩
      simp only [hex_x0, dite_true] at hbank_x0
      have hchoose_eq : Classical.choose hex_x0 = x0 := by
        obtain ⟨h1, h2⟩ := Classical.choose_spec hex_x0
        have hdm1 := Nat.div_add_mod (Classical.choose hex_x0).val W
        have hdm2 := Nat.div_add_mod x0.val W
        dsimp only [hi0] at h1
        rw [h1, h2] at hdm1
        exact Fin.ext (by omega)
      rw [hchoose_eq] at hbank_x0
      rw [← hbank_x0, hbm]
    · intro hv_true
      refine ⟨ch0, hch0_mem, ?_⟩
      obtain ⟨hne, hlen_d⟩ := PEqualNP.Outside.L_lib_1828.chunksOf_nonempty d hd (siteList j0 hi0) ch0 hch0_mem
      have hlt_ch : ∀ r ∈ ch0, r < W := fun r hr =>
        hsite_lt j0 hi0 r ((PEqualNP.Outside.L_lib_1828.chunksOf_mem_iff d hd _ r).mp ⟨ch0, hch0_mem, hr⟩)
      have hcond : ch0 ≠ [] ∧ ch0.length ≤ d ∧ ∀ r ∈ ch0, r < W := ⟨hne, hlen_d, hlt_ch⟩
      dsimp only [chunkWire, wB]
      rw [dif_pos hcond]
      let a : Fin W := ⟨ch0.head hne, hlt_ch _ (List.head_mem hne)⟩
      let b : Fin W := ⟨ch0.getLast hne, hlt_ch _ (List.getLast_mem hne)⟩
      rw [hBclip _ a b, decide_eq_true_eq]
      have hch0_sorted : ch0.Pairwise (· < ·) := by
        have hsub : ch0.Sublist (siteList j0 hi0) := by
          clear hch0_in hlt_ch hcond a b
          generalize hL : siteList j0 hi0 = L at hch0_mem
          clear hL
          induction L using PEqualNP.Outside.L_lib_1828.chunksOf.induct d hd with
          | case1 => simp [PEqualNP.Outside.L_lib_1828.chunksOf] at hch0_mem
          | case2 a as _ ih =>
            rw [PEqualNP.Outside.L_lib_1828.chunksOf] at hch0_mem
            rcases List.mem_cons.mp hch0_mem with rfl | hrest
            · exact List.take_sublist d (a :: as)
            · exact (ih hrest).trans (List.drop_sublist d (a :: as))
        exact (hsite_sorted j0 hi0).sublist hsub
      have ha_le : ch0.head hne ≤ x0.val % W := by
        cases ch0 with
        | nil => exact (hne rfl).elim
        | cons x xs =>
          simp only [List.head_cons]
          rcases List.mem_cons.mp hch0_in with rfl | hxs
          · exact le_refl _
          · exact le_of_lt ((List.pairwise_cons.mp hch0_sorted).1 _ hxs)
      have hb_le : x0.val % W ≤ ch0.getLast hne := by
        have hrev := hch0_sorted
        cases hch0 : ch0.reverse with
        | nil => exact (hne (List.reverse_eq_nil_iff.mp hch0)).elim
        | cons y ys =>
          have hlast : ch0.getLast hne = y := by
            rw [List.getLast_eq_head_reverse hne]
            simp [hch0]
          rw [hlast]
          have hmem_rev : x0.val % W ∈ y :: ys := by rw [← hch0, List.mem_reverse]; exact hch0_in
          rcases List.mem_cons.mp hmem_rev with rfl | hys
          · exact le_refl _
          · have hrev_p : (y :: ys).Pairwise (· > ·) := by
              rw [← hch0]; exact List.pairwise_reverse.mpr hrev
            exact le_of_lt ((List.pairwise_cons.mp hrev_p).1 _ hys)
      have hspec := Classical.choose_spec (hbank (Finset.univ.filter fun r : Fin W => r.val ∈ ch0)
        (fun r => if hx : ∃ x : Fin k, x.val / W = hi0.val ∧ x.val % W = r.val then v j0 (Classical.choose hx) else false)
        (by
          have hle : (Finset.univ.filter fun r : Fin W => r.val ∈ ch0).card ≤ ch0.length := by
            have hsub : (Finset.univ.filter fun r : Fin W => r.val ∈ ch0) ⊆
                (ch0.pmap (fun r hr => ⟨r, hr⟩) hlt_ch).toFinset := by
              intro r hr
              rw [List.mem_toFinset, List.mem_pmap]
              exact ⟨r.val, (Finset.mem_filter.mp hr).2, rfl⟩
            exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (by simp))
          exact le_trans hle hlen_d))
      have hbank_x0 := hspec ⟨x0.val % W, Nat.mod_lt _ hWpos⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch0_in⟩)
      have hex_x0 : ∃ x : Fin k, x.val / W = hi0.val ∧ x.val % W = x0.val % W := ⟨x0, rfl, rfl⟩
      simp only [hex_x0, dite_true] at hbank_x0
      have hchoose_eq : Classical.choose hex_x0 = x0 := by
        obtain ⟨h1, h2⟩ := Classical.choose_spec hex_x0
        have hdm1 := Nat.div_add_mod (Classical.choose hex_x0).val W
        have hdm2 := Nat.div_add_mod x0.val W
        dsimp only [hi0] at h1
        rw [h1, h2] at hdm1
        exact Fin.ext (by omega)
      rw [hchoose_eq] at hbank_x0
      exact ⟨ha_le, hb_le, hbank_x0.trans hv_true⟩
  apply Bool.eq_iff_iff.mpr
  simp only [outInputs, List.any_eq_true, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨hi, rfl⟩, htrue⟩
    rw [hAnd_eval hi, Bool.and_eq_true, decide_eq_true_eq] at htrue
    have hhi_eq : hi = hi0 := Fin.ext htrue.2.symm
    subst hhi_eq
    rw [← hblock_eval, htrue.1]
  · intro hv_true
    refine ⟨base5 + (j0.val * H + hi0.val), ⟨hi0, rfl⟩, ?_⟩
    rw [hAnd_eval hi0, hblock_eval, hv_true]
    simp [hi0]

