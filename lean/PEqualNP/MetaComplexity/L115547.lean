import PEqualNP.Library.L3442
import PEqualNP.MetaComplexity.L115544
import PEqualNP.MetaComplexity.L115546
import Mathlib

/-!
# L-meta-115547: T NOT gates cost a halving each (a reduction, no floor claimed)

Induction on `T`. A circuit with exactly `T + 1` NOT gates is split by `L3442` into a NOT-free
`B` (increasing, `mono_eval`) and circuits for `f AND B`, `f OR B` with `T` NOTs. `L115544` with
`S` the first `v / 2` vertices fixes pairs so that one of them computes clique inside one half;
`restrict` (built on `L115546`) renames that half onto `Fin (v / 2)` at a cost of two gates. With
at most `T` NOTs already, the induction hypothesis and one more `restrict` (shrink) are used.
`k ≤ 1` is closed by a constant one-gate circuit (or `C` itself when `T = 0`).
-/

namespace PEqualNP.MetaComplexity.TRed115547

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.Star115530

/-- `k`-clique on `v` vertices, edge `{i, j}` (`i < j`) at input `j (j - 1) / 2 + i`. -/
abbrev CL (v k : ℕ) (x : Fin (v * (v - 1) / 2) → Bool) : Prop :=
  ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true

/-- The number of NOT gates. -/
abbrev nots (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

/-! ## A NOT-free circuit computes an increasing function -/

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Le (w1 w2 : List Bool) : Prop :=
  w1.length = w2.length ∧ ∀ i, w1.getD i false = true → w2.getD i false = true

theorem op_le (o : GateOp) (ho : o ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (l : List ℕ)
    (w1 w2 : List Bool) (h : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    o.eval (l.map fun i => w1.getD i false) = true →
      o.eval (l.map fun i => w2.getD i false) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl
  · simp only [GateOp.eval]
    rw [List.all_eq_true, List.all_eq_true]
    intro H b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h i (H _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · simp only [GateOp.eval]
    rw [List.any_eq_true, List.any_eq_true]
    rintro ⟨b, hb, hbt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, h i hbt⟩

theorem step_le (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (w1 w2 : List Bool) (h : Le w1 w2) : Le (step w1 g) (step w2 g) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [step, hl], ?_⟩
  intro i hi
  unfold step at hi ⊢
  rcases lt_trichotomy i w1.length with hlt | heq | hgt
  · rw [List.getD_append _ _ _ _ hlt] at hi
    rw [List.getD_append _ _ _ _ (by omega)]
    exact h i hi
  · subst heq
    rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero] at hi
    rw [hl, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
    exact op_le g.op hg g.inputs w1 w2 h hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi Bool.false_ne_true

theorem fold_le : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) →
    ∀ w1 w2, Le w1 w2 → Le (gs.foldl step w1) (gs.foldl step w2)
  | [], _, _, _, h => h
  | g :: gs, hg, w1, w2, h => by
      rw [List.foldl_cons, List.foldl_cons]
      exact fold_le gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _ _
        (step_le g (hg g (by simp)) w1 w2 h)

theorem mono_eval (n : ℕ) (D : Circuit) (hD : Monotone2 D) (x y : Fin n → Bool)
    (hxy : ∀ e, x e = true → y e = true) :
    D.eval (List.ofFn x) = true → D.eval (List.ofFn y) = true := by
  have h0 : Le (List.ofFn x) (List.ofFn y) := by
    refine ⟨by simp, ?_⟩
    intro i hi
    by_cases hin : i < n
    · rw [getD_ofFn x i hin] at hi
      rw [getD_ofFn y i hin]
      exact hxy _ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact absurd hi Bool.false_ne_true
  have := fold_le D.gates (fun g hg => (hD g hg).1) _ _ h0
  exact this.2 D.output

/-! ## Gate-kind bookkeeping -/

theorem m2_fan (D : Circuit) (h : Monotone2 D) : FanInTwo D := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  refine ⟨?_, h2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
  tauto

theorem nots_m2 (D : Circuit) (h : Monotone2 D) : nots D = 0 := by
  have h0 : D.gates.filter (fun g => g.op.eval [true] = false) = [] :=
    List.filter_eq_nil_iff.mpr (fun g hg => by
      obtain ⟨h1, -⟩ := h g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 <;> simp [h1, GateOp.eval])
  show (D.gates.filter (fun g => g.op.eval [true] = false)).length = 0
  rw [h0]
  rfl

theorem base (C : Circuit) (hF : FanInTwo C) (ht : nots C ≤ 0) : Monotone2 C := by
  have h0 : C.gates.filter (fun g => g.op.eval [true] = false) = [] :=
    List.eq_nil_of_length_eq_zero (show nots C = 0 by omega)
  intro g hg
  have hfg := hF g hg
  refine ⟨PEqualNP.Library.OneNotFewer3442.op_mono g.op hfg.1 ?_, hfg.2⟩
  have := List.filter_eq_nil_iff.mp h0 g hg
  simpa using this

/-- A one-gate constant circuit. -/
theorem const_circ (n : ℕ) (c : Bool) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 1 ∧ ∀ y : Fin n → Bool, D.eval (List.ofFn y) = c := by
  refine ⟨⟨[⟨if c then GateOp.and else GateOp.or, []⟩], n⟩, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    simp at hg
    subst hg
    cases c <;> simp
  · intro y
    show (List.ofFn y ++ [(if c then GateOp.and else GateOp.or).eval
      (([] : List ℕ).map fun i => (List.ofFn y).getD i false)]).getD n false = c
    rw [List.getD_append_right _ _ _ _ (by simp)]
    cases c <;> simp [GateOp.eval]

theorem cl_one (w : ℕ) (y : Fin (w * (w - 1) / 2) → Bool) : CL w 1 y ↔ 0 < w := by
  constructor
  · rintro ⟨K, hK, -⟩
    obtain ⟨a, -⟩ := Finset.card_eq_one.mp hK
    exact lt_of_le_of_lt (Nat.zero_le _) a.isLt
  · intro h
    refine ⟨{⟨0, h⟩}, Finset.card_singleton _, ?_⟩
    intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    subst hi
    subst hj
    exact absurd hij (lt_irrefl _)

/-! ## Restriction to an embedded vertex set -/

theorem g_inj {a b : ℕ} (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ)) : Function.Injective g := by
  intro i j h
  rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
  · have := hg i j h1
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact Fin.ext h1
  · have := hg j i h1
    rw [h] at this
    exact absurd this (lt_irrefl _)

theorem g_refl {a b : ℕ} (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ)) (i j : Fin b)
    (h : (g i : ℕ) < (g j : ℕ)) : (i : ℕ) < (j : ℕ) := by
  rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
  · exact h1
  · rw [Fin.ext h1] at h
    exact absurd h (lt_irrefl _)
  · have := hg j i h1
    omega

open Classical in
/-- Where input `e` of the `a`-vertex graph is read from: a kept pair goes to its pair in the
`b`-vertex graph; a pair inside the part `P` not kept is zero; every other pair reads `ρ`. -/
noncomputable def rmap (a b : ℕ) (g : Fin b → Fin a) (P : Fin a → Prop)
    (ρ : Fin (a * (a - 1) / 2) → Bool) (e : Fin (a * (a - 1) / 2)) : Fin (b * (b - 1) / 2) ⊕ Bool :=
  if h : ∃ p : Fin b × Fin b, (p.1 : ℕ) < (p.2 : ℕ) ∧
      (e : ℕ) = (g p.2 : ℕ) * ((g p.2 : ℕ) - 1) / 2 + (g p.1 : ℕ) then
    Sum.inl ⟨(h.choose.2 : ℕ) * ((h.choose.2 : ℕ) - 1) / 2 + (h.choose.1 : ℕ),
      e_lt h.choose_spec.1 h.choose.2.isLt⟩
  else if ∃ p q : Fin a, (p : ℕ) < (q : ℕ) ∧ P p ∧ P q ∧
      (e : ℕ) = (q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ) then
    Sum.inr false
  else Sum.inr (ρ e)

theorem rd_kept (a b : ℕ) (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ))
    (P : Fin a → Prop) (ρ : Fin (a * (a - 1) / 2) → Bool) (y : Fin (b * (b - 1) / 2) → Bool)
    (i j : Fin b) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (fun e => Sum.elim y id (rmap a b g P ρ e))).getD
        ((g j : ℕ) * ((g j : ℕ) - 1) / 2 + (g i : ℕ)) false
      = (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false := by
  rw [getD_ofFn _ _ (e_lt (hg i j hij) (g j).isLt), getD_ofFn y _ (e_lt hij j.isLt)]
  unfold rmap
  split_ifs with h1 h2
  · have hc := h1.choose_spec
    have he := e_inj (hg i j hij) (hg _ _ hc.1) hc.2
    have e1 : h1.choose.1 = i := g_inj g hg (Fin.ext he.1.symm)
    have e2 : h1.choose.2 = j := g_inj g hg (Fin.ext he.2.symm)
    show y _ = y _
    congr 1
    apply Fin.ext
    show (h1.choose.2 : ℕ) * ((h1.choose.2 : ℕ) - 1) / 2 + (h1.choose.1 : ℕ)
      = (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)
    rw [e1, e2]
  · exact absurd ⟨(i, j), hij, rfl⟩ h1
  · exact absurd ⟨(i, j), hij, rfl⟩ h1

theorem rd_out_in (a b : ℕ) (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ))
    (P : Fin a → Prop) (ρ : Fin (a * (a - 1) / 2) → Bool) (y : Fin (b * (b - 1) / 2) → Bool)
    (p q : Fin a) (hpq : (p : ℕ) < (q : ℕ)) (hn : (¬ ∃ i, g i = p) ∨ (¬ ∃ j, g j = q))
    (hP2 : P p ∧ P q) :
    (List.ofFn (fun e => Sum.elim y id (rmap a b g P ρ e))).getD
        ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = false := by
  rw [getD_ofFn _ _ (e_lt hpq q.isLt)]
  unfold rmap
  split_ifs with h1 h2
  · exfalso
    obtain ⟨c, hc1, hc2⟩ := h1
    have he := e_inj hpq (hg _ _ hc1) hc2
    rcases hn with hn | hn
    · exact hn ⟨c.1, Fin.ext he.1.symm⟩
    · exact hn ⟨c.2, Fin.ext he.2.symm⟩
  · rfl
  · exact absurd ⟨p, q, hpq, hP2.1, hP2.2, rfl⟩ h2

theorem rd_out_off (a b : ℕ) (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ))
    (P : Fin a → Prop) (hP : ∀ i, P (g i)) (ρ : Fin (a * (a - 1) / 2) → Bool)
    (y : Fin (b * (b - 1) / 2) → Bool)
    (p q : Fin a) (hpq : (p : ℕ) < (q : ℕ)) (hn : ¬ (P p ∧ P q)) :
    (List.ofFn (fun e => Sum.elim y id (rmap a b g P ρ e))).getD
        ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false
      = (List.ofFn ρ).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false := by
  rw [getD_ofFn _ _ (e_lt hpq q.isLt), getD_ofFn ρ _ (e_lt hpq q.isLt)]
  unfold rmap
  split_ifs with h1 h2
  · exfalso
    obtain ⟨c, hc1, hc2⟩ := h1
    have he := e_inj hpq (hg _ _ hc1) hc2
    have e1 : g c.1 = p := Fin.ext he.1.symm
    have e2 : g c.2 = q := Fin.ext he.2.symm
    exact hn ⟨by rw [← e1]; exact hP _, by rw [← e2]; exact hP _⟩
  · exfalso
    obtain ⟨p', q', hpq', hp', hq', he'⟩ := h2
    have he := e_inj hpq hpq' he'
    have e1 : p' = p := Fin.ext he.1.symm
    have e2 : q' = q := Fin.ext he.2.symm
    exact hn ⟨by rw [← e1]; exact hp', by rw [← e2]; exact hq'⟩
  · rfl

theorem clique_embed (a b k : ℕ) (hk : 2 ≤ k) (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ))
    (P : Fin a → Prop) (hP : ∀ i, P (g i))
    (x : Fin (a * (a - 1) / 2) → Bool) (y : Fin (b * (b - 1) / 2) → Bool)
    (h1 : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((g j : ℕ) * ((g j : ℕ) - 1) / 2 + (g i : ℕ)) false
        = (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false)
    (h2 : ∀ p q : Fin a, (p : ℕ) < (q : ℕ) → P p → P q → ((¬ ∃ i, g i = p) ∨ (¬ ∃ j, g j = q)) →
      (List.ofFn x).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false = false) :
    (∃ K : Finset (Fin a), K.card = k ∧ (∀ i ∈ K, P i) ∧
      ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    CL b k y := by
  have ginj := g_inj g hg
  constructor
  · rintro ⟨K, hK, hKP, hcl⟩
    have hrng : ∀ z ∈ K, ∃ i, g i = z := by
      intro z hz
      obtain ⟨z', hz', hne⟩ := Finset.exists_mem_ne (show 1 < K.card by omega) z
      by_contra hn
      rcases lt_trichotomy (z : ℕ) z' with hlt | heq | hgt
      · have := hcl z hz z' hz' hlt
        rw [h2 z z' hlt (hKP z hz) (hKP z' hz') (Or.inl hn)] at this
        exact Bool.false_ne_true this
      · exact hne (Fin.ext heq.symm)
      · have := hcl z' hz' z hz hgt
        rw [h2 z' z hgt (hKP z' hz') (hKP z hz) (Or.inr hn)] at this
        exact Bool.false_ne_true this
    have hmap : (Finset.univ.filter (fun i => g i ∈ K)).image g = K := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hz
        obtain ⟨i, rfl⟩ := hrng z hz
        exact ⟨i, hz, rfl⟩
    refine ⟨Finset.univ.filter (fun i => g i ∈ K), ?_, ?_⟩
    · have := Finset.card_image_of_injective (Finset.univ.filter (fun i => g i ∈ K)) ginj
      rw [hmap] at this
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [← h1 i j hij]
      exact hcl _ hi _ hj (hg i j hij)
  · rintro ⟨K, hK, hcl⟩
    refine ⟨K.image g, by rw [Finset.card_image_of_injective K ginj, hK], ?_, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hP i
    · intro z1 hz1 z2 hz2 hlt
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz2
      have hij := g_refl g hg i j hlt
      rw [h1 i j hij]
      exact hcl i hi j hj hij

/-- Restricting a circuit to an embedded vertex set (pairs outside the part fixed by `ρ`, pairs
inside the part not kept set to zero) costs at most two gates, adds no NOT, keeps NOT-freeness. -/
theorem restrict (a b k s t : ℕ) (hk : 2 ≤ k) (g : Fin b → Fin a)
    (hg : ∀ i j : Fin b, (i : ℕ) < (j : ℕ) → (g i : ℕ) < (g j : ℕ))
    (P : Fin a → Prop) (hP : ∀ i, P (g i)) (ρ : Fin (a * (a - 1) / 2) → Bool) (E : Circuit)
    (hF : FanInTwo E) (hs : E.size ≤ s) (ht : nots E ≤ t)
    (hE : ∀ x : Fin (a * (a - 1) / 2) → Bool,
      (∀ p q : Fin a, (p : ℕ) < (q : ℕ) → ¬ (P p ∧ P q) →
        (List.ofFn x).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false
          = (List.ofFn ρ).getD ((q : ℕ) * ((q : ℕ) - 1) / 2 + (p : ℕ)) false) →
      (E.eval (List.ofFn x) = true ↔ ∃ K : Finset (Fin a), K.card = k ∧ (∀ i ∈ K, P i) ∧
        ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ s + 2 ∧ nots D ≤ t ∧ (Monotone2 E → Monotone2 D) ∧
      ∀ y : Fin (b * (b - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ CL b k y) := by
  obtain ⟨D, hDF, hDs, hDt, hDm, hDv⟩ := PEqualNP.MetaComplexity.L115546 (a * (a - 1) / 2)
    (b * (b - 1) / 2) s t (rmap a b g P ρ) E hF hs ht
  refine ⟨D, hDF, hDs, hDt, hDm, fun y => ?_⟩
  rw [hDv y]
  exact (hE _ (fun p q hpq hn => rd_out_off a b g hg P hP ρ y p q hpq hn)).trans
    (clique_embed a b k hk g hg P hP _ y (rd_kept a b g hg P ρ y)
      (fun p q hpq hp hq hn => rd_out_in a b g hg P ρ y p q hpq hn ⟨hp, hq⟩))

/-! ## The induction -/

theorem zero_case (k : ℕ) : ∀ (v w s : ℕ) (C : Circuit), w = v / 2 ^ 0 → FanInTwo C →
    C.size ≤ s → nots C ≤ 0 →
    (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ CL v k x)) →
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s + 3 * 0 ∧
      ∀ y : Fin (w * (w - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ CL w k y) := by
  intro v w s C hw hF hs ht hC
  have hwv : w = v := by simpa using hw
  subst hwv
  exact ⟨C, base C hF ht, by omega, hC⟩

theorem main (k : ℕ) (hk : 2 ≤ k) : ∀ (T v w s : ℕ) (C : Circuit), w = v / 2 ^ T →
    FanInTwo C → C.size ≤ s → nots C ≤ T →
    (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ CL v k x)) →
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s + 3 * T ∧
      ∀ y : Fin (w * (w - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ CL w k y) := by
  intro T
  induction T with
  | zero => exact zero_case k
  | succ T ih =>
    intro v w s C hw hF hs ht hC
    by_cases hT : nots C ≤ T
    · obtain ⟨D', hD'm, hD's, hD'c⟩ := ih v (v / 2 ^ T) s C rfl hF hs hT hC
      have hle : w ≤ v / 2 ^ T := by
        rw [hw, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
      obtain ⟨D, -, hDs, -, hDm, hDc⟩ := restrict (v / 2 ^ T) w k (s + 3 * T) 0 hk
        (Fin.castLE hle) (fun i j h => h) (fun _ => True) (fun _ => trivial) (fun _ => false) D'
        (m2_fan D' hD'm) hD's (by rw [nots_m2 D' hD'm]) (fun x _ => by
          rw [hD'c x]
          exact ⟨fun ⟨K, h1, h2⟩ => ⟨K, h1, fun _ _ => trivial, h2⟩,
            fun ⟨K, h1, _, h2⟩ => ⟨K, h1, h2⟩⟩)
      exact ⟨D, hDm hD'm, by omega, hDc⟩
    · have hT1 : nots C = T + 1 := by omega
      classical
      have hf : ∀ x : Fin (v * (v - 1) / 2) → Bool, C.eval (List.ofFn x) = decide (CL v k x) :=
        fun x => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hC x)
      obtain ⟨B, ⟨DB, hDBm, -, hDB⟩, ⟨E1, hE1F, hE1t, hE1s, hE1⟩, ⟨E2, hE2F, hE2t, hE2s, hE2⟩⟩ :=
        PEqualNP.Library.L3442 (v * (v - 1) / 2) s T (fun x => decide (CL v k x)) C hF hs hT1 hf
      have hBinc : ∀ x y : Fin (v * (v - 1) / 2) → Bool, (∀ e, x e = true → y e = true) →
          B x = true → B y = true := by
        intro x y hxy hBx
        rw [← hDB x] at hBx
        rw [← hDB y]
        exact mono_eval _ DB hDBm x y hxy hBx
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin v), ∀ i, i ∈ S ↔ (i : ℕ) < v / 2 :=
        ⟨Finset.univ.filter (fun i : Fin v => (i : ℕ) < v / 2), fun i => by simp⟩
      have hw' : w = v / 2 / 2 ^ T := by rw [hw, Nat.div_div_eq_div_mul, ← pow_succ']
      rcases PEqualNP.MetaComplexity.L115544 v k S B (fun h => absurd h (by omega)) hBinc with
        ⟨ρ, hA⟩ | ⟨ρ, hB⟩
      · obtain ⟨E', hE'F, hE's, hE't, -, hE'c⟩ := restrict v (v / 2) k (s + 1) T hk
          (fun i => ⟨(i : ℕ) + v / 2, by have := i.isLt; omega⟩)
          (fun i j h => by show (i : ℕ) + v / 2 < (j : ℕ) + v / 2; omega)
          (fun i => i ∉ S)
          (fun i h => by
            have h2 := (hS _).mp h
            dsimp only at h2
            omega)
          ρ E1 hE1F hE1s hE1t
          (fun x hx => by
            rw [hE1 x]
            simp only [Bool.and_eq_true, decide_eq_true_iff]
            exact hA x (fun i j hij hor => hx i j hij (fun h => hor.elim h.1 h.2)))
        obtain ⟨D, hDm, hDs, hDc⟩ := ih (v / 2) w (s + 1 + 2) E' hw' hE'F hE's hE't hE'c
        exact ⟨D, hDm, by omega, hDc⟩
      · obtain ⟨E', hE'F, hE's, hE't, -, hE'c⟩ := restrict v (v / 2) k (s + 1) T hk
          (Fin.castLE (Nat.div_le_self v 2)) (fun i j h => h)
          (fun i => i ∈ S)
          (fun i => (hS _).mpr i.isLt)
          ρ E2 hE2F hE2s hE2t
          (fun x hx => by
            rw [hE2 x]
            simp only [Bool.or_eq_true, decide_eq_true_iff]
            exact hB x (fun i j hij hor =>
              hx i j hij (fun h => hor.elim (fun h' => h' h.1) (fun h' => h' h.2))))
        obtain ⟨D, hDm, hDs, hDc⟩ := ih (v / 2) w (s + 1 + 2) E' hw' hE'F hE's hE't hE'c
        exact ⟨D, hDm, by omega, hDc⟩

theorem small (k : ℕ) (hk : k < 2) : ∀ (T v w s : ℕ) (C : Circuit), w = v / 2 ^ T →
    FanInTwo C → C.size ≤ s → nots C ≤ T →
    (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ CL v k x)) →
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s + 3 * T ∧
      ∀ y : Fin (w * (w - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ CL w k y) := by
  intro T v w s C hw hF hs ht hC
  cases T with
  | zero => exact zero_case k v w s C hw hF hs ht hC
  | succ T =>
    interval_cases k
    · obtain ⟨D, hDm, hDs, hDv⟩ := const_circ (w * (w - 1) / 2) true
      refine ⟨D, hDm, by omega, fun y => ?_⟩
      rw [hDv y]
      exact ⟨fun _ => ⟨∅, by simp, by simp⟩, fun _ => rfl⟩
    · obtain ⟨D, hDm, hDs, hDv⟩ := const_circ (w * (w - 1) / 2) (decide (0 < w))
      refine ⟨D, hDm, by omega, fun y => ?_⟩
      rw [hDv y, decide_eq_true_iff]
      exact (cl_one w y).symm

end PEqualNP.MetaComplexity.TRed115547

theorem PEqualNP.MetaComplexity.L115547 : ∀ (v k s T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s + 3 * T ∧
    ∀ y : Fin ((v / 2 ^ T) * (v / 2 ^ T - 1) / 2) → Bool, (D.eval (List.ofFn y) = true ↔ (∃ S : Finset (Fin (v / 2 ^ T)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v k s T C hF hs ht hC
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact PEqualNP.MetaComplexity.TRed115547.small k hk T v (v / 2 ^ T) s C rfl hF hs ht hC
  · exact PEqualNP.MetaComplexity.TRed115547.main k hk T v (v / 2 ^ T) s C rfl hF hs ht hC
