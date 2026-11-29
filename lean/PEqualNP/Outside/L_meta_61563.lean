import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61563

open Polynomial Classical

noncomputable def gWeight (c : Fin 3) : ℚ :=
  if c = 0 then 2 else -1

noncomputable def muWeight (c : Fin 3) : ℚ :=
  if c = 0 then 6 / 5 else 11 / 10

lemma gWeight_sum_three (c : Fin 3) :
    gWeight c + gWeight (c + 1) + gWeight (c + 2) = 0 := by
  fin_cases c <;> norm_num [gWeight]

lemma muWeight_nonneg (c : Fin 3) : 0 ≤ muWeight c := by
  fin_cases c <;> norm_num [muWeight]

lemma one_add_abs_gWeight_div_ten (c : Fin 3) :
    1 + |gWeight c| * (1 / 10 : ℚ) = muWeight c := by
  fin_cases c <;> norm_num [gWeight, muWeight]

lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (r : ℚ) :
    (s.sum f).eval r = s.sum (fun i => (f i).eval r) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a b ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (m : ℕ) :
    (s.sum f).coeff m = s.sum (fun i => (f i).coeff m) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a b ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

noncomputable def graphScore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℚ) : ℚ :=
  ((Finset.univ : Finset (V → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
    (Finset.univ : Finset V).prod (fun i =>
      if z i = 0 then 1 + 2 * r else 1 - r))

noncomputable def graphTests {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
  ∀ i, ((Finset.univ : Finset V).filter (fun j => G.Adj i j)).card ≤ 2

def sumGraph {V W : Type*} (G1 : SimpleGraph V) (G2 : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G1.Adj u v
    | Sum.inr u, Sum.inr v => G2.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact G1.adj_symm h
    · exact False.elim h
    · exact False.elim h
    · exact G2.adj_symm h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact G1.loopless.irrefl _ h
    · exact G2.loopless.irrefl _ h⟩

lemma graphScore_congr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) (H : SimpleGraph W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (r : ℚ) :
    graphScore G r = graphScore H r := by
  unfold graphScore
  refine Finset.sum_bij'
    (fun z _ => z ∘ e.symm)
    (fun z' _ => z' ∘ e)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro i j hij
    have hij' : G.Adj (e.symm i) (e.symm j) := by
      rw [he]
      simpa using hij
    exact hz (e.symm i) (e.symm j) hij'
  · intro z' hz'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
    intro i j hij
    exact hz' (e i) (e j) ((he i j).mp hij)
  · intro z _
    ext i
    simp
  · intro z' _
    ext i
    simp
  · intro z _
    refine Fintype.prod_equiv e (fun i => if z i = 0 then 1 + 2 * r else 1 - r)
      (fun j => if (z ∘ e.symm) j = 0 then 1 + 2 * r else 1 - r) ?_
    intro i
    simp

lemma graphTests_congr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) (H : SimpleGraph W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) :
    graphTests G ↔ graphTests H := by
  unfold graphTests
  constructor
  · rintro ⟨htr, hdeg⟩
    refine ⟨?_, ?_⟩
    · intro i j l hij hjl hil
      have hij' : G.Adj (e.symm i) (e.symm j) := (he _ _).mpr (by simpa using hij)
      have hjl' : G.Adj (e.symm j) (e.symm l) := (he _ _).mpr (by simpa using hjl)
      have hil' : e.symm i ≠ e.symm l := fun h => hil (e.symm.injective h)
      have hres := htr _ _ _ hij' hjl' hil'
      simpa using (he _ _).mp hres
    · intro i
      have hcard : ((Finset.univ : Finset W).filter (fun j => H.Adj i j)).card =
          ((Finset.univ : Finset V).filter (fun j => G.Adj (e.symm i) j)).card := by
        refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (he _ _).mpr (by simpa using hj)
        · intro j1 _ j2 _ h
          exact e.symm.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨e j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using (he _ _).mp hj
      rw [hcard]
      exact hdeg (e.symm i)
  · rintro ⟨htr, hdeg⟩
    refine ⟨?_, ?_⟩
    · intro i j l hij hjl hil
      have hres := htr (e i) (e j) (e l) ((he i j).mp hij) ((he j l).mp hjl)
        (fun h => hil (e.injective h))
      exact (he i l).mpr hres
    · intro i
      have hcard : ((Finset.univ : Finset V).filter (fun j => G.Adj i j)).card =
          ((Finset.univ : Finset W).filter (fun j => H.Adj (e i) j)).card := by
        refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (he _ _).mp hj
        · intro j1 _ j2 _ h
          exact e.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨e.symm j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (he _ _).mpr (by simpa using hj)
      rw [hcard]
      exact hdeg (e i)

lemma graphTests_sumGraph {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G1 : SimpleGraph V) (G2 : SimpleGraph W)
    (h1 : graphTests G1) (h2 : graphTests G2) :
    graphTests (sumGraph G1 G2) := by
  rcases h1 with ⟨htr1, hdeg1⟩
  rcases h2 with ⟨htr2, hdeg2⟩
  refine ⟨?_, ?_⟩
  · intro i j l hij hjl hil
    rcases i with u | u <;> rcases j with v | v <;> rcases l with w | w
    · exact htr1 u v w hij hjl (fun h => hil (congrArg Sum.inl h))
    · exact False.elim hjl
    · exact False.elim hij
    · exact False.elim hij
    · exact False.elim hij
    · exact False.elim hij
    · exact False.elim hjl
    · exact htr2 u v w hij hjl (fun h => hil (congrArg Sum.inr h))
  · intro i
    rcases i with u | u
    · have hcard : ((Finset.univ : Finset (V ⊕ W)).filter (fun j => (sumGraph G1 G2).Adj (Sum.inl u) j)).card =
          ((Finset.univ : Finset V).filter (fun v => G1.Adj u v)).card := by
        refine Finset.card_bij (fun j _ => match j with | Sum.inl v => v | Sum.inr _ => u) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases j with v | v
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          · exact False.elim hj
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          rcases j1 with v1 | v1 <;> rcases j2 with v2 | v2
          · exact congrArg Sum.inl h
          · exact False.elim hj2
          · exact False.elim hj1
          · exact False.elim hj1
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨Sum.inl v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [hcard]
      exact hdeg1 u
    · have hcard : ((Finset.univ : Finset (V ⊕ W)).filter (fun j => (sumGraph G1 G2).Adj (Sum.inr u) j)).card =
          ((Finset.univ : Finset W).filter (fun v => G2.Adj u v)).card := by
        refine Finset.card_bij (fun j _ => match j with | Sum.inr v => v | Sum.inl _ => u) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases j with v | v
          · exact False.elim hj
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          rcases j1 with v1 | v1 <;> rcases j2 with v2 | v2
          · exact False.elim hj1
          · exact False.elim hj1
          · exact False.elim hj2
          · exact congrArg Sum.inr h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨Sum.inr v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [hcard]
      exact hdeg2 u

lemma graphScore_sumGraph {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G1 : SimpleGraph V) (G2 : SimpleGraph W) (r : ℚ) :
    graphScore (sumGraph G1 G2) r = graphScore G1 r * graphScore G2 r := by
  unfold graphScore
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij'
    (fun p _ => Sum.elim p.1 p.2)
    (fun z _ => (z ∘ Sum.inl, z ∘ Sum.inr))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro x y hxy
    rcases x with u | u <;> rcases y with v | v
    · exact hp.1 u v hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact hp.2 u v hxy
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun u v h => hz _ _ h, fun u v h => hz _ _ h⟩
  · intro p _
    ext x <;> rfl
  · intro z _
    ext x
    cases x <;> rfl
  · intro p _
    symm
    rw [Fintype.prod_sum_type]
    rfl

lemma graphTests_bot {V : Type*} [Fintype V] [DecidableEq V] : graphTests (⊥ : SimpleGraph V) := by
  refine ⟨fun _ _ _ h => False.elim h, fun i => ?_⟩
  simp

lemma graphScore_bot_fin (m : ℕ) (r : ℚ) :
    graphScore (⊥ : SimpleGraph (Fin m)) r = (3 : ℚ) ^ m := by
  unfold graphScore
  have hpi : (Finset.univ : Finset (Fin m → Fin 3)) =
      Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin 3))) := by
    ext z
    simp
  have h3 : (Finset.univ : Finset (Fin 3)).sum (fun c => if c = 0 then 1 + 2 * r else 1 - r) = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
    ring
  calc
    _ = (Finset.univ : Finset (Fin m → Fin 3)).sum
          (fun z => (Finset.univ : Finset (Fin m)).prod (fun i => if z i = 0 then 1 + 2 * r else 1 - r)) :=
        Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
    _ = (3 : ℚ) ^ m := by
        rw [hpi, Finset.sum_prod_piFinset (g := fun _ c => if c = 0 then 1 + 2 * r else 1 - r)]
        simp [h3]

lemma graphTests_top_fin2 : graphTests (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨?_, ?_⟩
  · intro i j l _ _ hil
    exact hil
  · intro i
    have hsub : ((Finset.univ : Finset (Fin 2)).filter (fun j => (⊤ : SimpleGraph (Fin 2)).Adj i j)).card ≤
        (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    simpa using hsub

lemma graphScore_top_fin2 (r : ℚ) :
    graphScore (⊤ : SimpleGraph (Fin 2)) r = 6 * (1 - r ^ 2) := by
  unfold graphScore
  rw [Finset.sum_filter]
  trans ((Finset.univ : Finset (Fin 3 × Fin 3)).sum (fun p =>
      if p.1 ≠ p.2 then
        (if p.1 = 0 then 1 + 2 * r else 1 - r) *
        (if p.2 = 0 then 1 + 2 * r else 1 - r)
      else 0))
  · refine Finset.sum_bij'
      (fun z _ => (z 0, z 1))
      (fun p _ => fun i => if i = 0 then p.1 else p.2)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun z _ => by ext i; fin_cases i <;> simp)
      (fun p _ => by ext <;> simp)
      (fun z _ => ?_)
    by_cases hp : z 0 ≠ z 1
    · have hG : ∀ i j : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj i j → z i ≠ z j := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hp
        · exact hp.symm
        · exact False.elim (hij rfl)
      rw [if_pos hG, if_pos hp, Fin.prod_univ_two]
    · have hG : ¬ ∀ i j : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj i j → z i ≠ z j := by
        intro h
        exact hp (h 0 1 (show (0 : Fin 2) ≠ 1 from by decide))
      rw [if_neg hG, if_neg hp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num
  ring

lemma graphTests_top_fin3 : graphTests (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · intro i j l _ _ hil
    exact hil
  · intro i
    have hsub : ((Finset.univ : Finset (Fin 3)).filter (fun j => (⊤ : SimpleGraph (Fin 3)).Adj i j)) ⊆
        Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j⟩
    have hle := Finset.card_le_card hsub
    simpa using hle

lemma graphScore_top_fin3 (r : ℚ) :
    graphScore (⊤ : SimpleGraph (Fin 3)) r = 6 * (1 - 3 * r ^ 2 + 2 * r ^ 3) := by
  unfold graphScore
  rw [Finset.sum_filter]
  trans ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).sum (fun p =>
      if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
        (if p.1 = 0 then 1 + 2 * r else 1 - r) *
        (if p.2.1 = 0 then 1 + 2 * r else 1 - r) *
        (if p.2.2 = 0 then 1 + 2 * r else 1 - r)
      else 0))
  · refine Finset.sum_bij'
      (fun z _ => (z 0, z 1, z 2))
      (fun p _ => fun i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun z _ => by ext i; fin_cases i <;> simp)
      (fun p _ => by ext <;> simp)
      (fun z _ => ?_)
    by_cases hp : z 0 ≠ z 1 ∧ z 0 ≠ z 2 ∧ z 1 ≠ z 2
    · have hG : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j → z i ≠ z j := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hp.1
        · exact hp.2.1
        · exact hp.1.symm
        · exact False.elim (hij rfl)
        · exact hp.2.2
        · exact hp.2.1.symm
        · exact hp.2.2.symm
        · exact False.elim (hij rfl)
      rw [if_pos hG, if_pos hp, Fin.prod_univ_three]
    · have hG : ¬ ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j → z i ≠ z j := by
        intro h
        exact hp ⟨h 0 1 (show (0 : Fin 3) ≠ 1 from by decide),
          h 0 2 (show (0 : Fin 3) ≠ 2 from by decide),
          h 1 2 (show (1 : Fin 3) ≠ 2 from by decide)⟩
      rw [if_neg hG, if_neg hp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num
  ring

def pairGraph (b : ℕ) : SimpleGraph (Fin b × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma pairGraph_step (b : ℕ) :
    ∃ e : (Fin b × Fin 2) ⊕ Fin 2 ≃ Fin (b + 1) × Fin 2,
      ∀ x y, (sumGraph (pairGraph b) (⊤ : SimpleGraph (Fin 2))).Adj x y ↔
        (pairGraph (b + 1)).Adj (e x) (e y) := by
  let e : (Fin b × Fin 2) ⊕ Fin 2 ≃ Fin (b + 1) × Fin 2 :=
    { toFun := fun x => match x with
        | Sum.inl p => (p.1.castSucc, p.2)
        | Sum.inr a => (Fin.last b, a)
      invFun := fun q => if h : q.1.val < b then
        Sum.inl (⟨q.1.val, h⟩, q.2)
        else Sum.inr q.2
      left_inv := fun x => by
        rcases x with p | a
        · simp [p.1.isLt]
        · simp
      right_inv := fun q => by
        by_cases h : q.1.val < b
        · simp [h]
        · have hlast : q.1 = Fin.last b := by
            ext
            simp only [Fin.val_last]
            have := q.1.isLt
            omega
          simp only [h, ↓reduceDIte]
          exact Prod.ext hlast.symm rfl }
  refine ⟨e, fun x y => ?_⟩
  rcases x with p1 | a1 <;> rcases y with p2 | a2
  · simp [e, sumGraph, pairGraph, Fin.ext_iff]
  · refine ⟨fun h => False.elim h, fun h => ?_⟩
    have hfst : p1.1.castSucc = Fin.last b := h.1
    have hval : p1.1.val = b := by
      simpa [Fin.val_castSucc, Fin.val_last] using congrArg Fin.val hfst
    exact absurd hval (Nat.ne_of_lt p1.1.isLt)
  · refine ⟨fun h => False.elim h, fun h => ?_⟩
    have hfst : Fin.last b = p2.1.castSucc := h.1
    have hval : b = p2.1.val := by
      simpa [Fin.val_castSucc, Fin.val_last] using congrArg Fin.val hfst
    exact absurd hval.symm (Nat.ne_of_lt p2.1.isLt)
  · simp [e, sumGraph, pairGraph]

lemma graphTests_pairGraph (b : ℕ) : graphTests (pairGraph b) := by
  induction b with
  | zero =>
    refine ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩
  | succ b ih =>
    obtain ⟨e, he⟩ := pairGraph_step b
    exact (graphTests_congr e _ _ he).mp (graphTests_sumGraph _ _ ih graphTests_top_fin2)

lemma graphScore_pairGraph (b : ℕ) (r : ℚ) :
    graphScore (pairGraph b) r = (6 * (1 - r ^ 2)) ^ b := by
  induction b with
  | zero =>
    unfold graphScore
    have hu : (Finset.univ : Finset ((Fin 0 × Fin 2) → Fin 3)) = {fun p => p.1.elim0} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext p
      exact p.1.elim0
    rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun z _ => if_pos (fun i => i.1.elim0)), hu]
    simp
  | succ b ih =>
    obtain ⟨e, he⟩ := pairGraph_step b
    rw [← graphScore_congr e _ _ he r, graphScore_sumGraph, ih, graphScore_top_fin2]
    ring

lemma exists_testGraph_even (n b : ℕ) (hb : 2 * b ≤ n) :
    ∃ G : SimpleGraph (Fin n), graphTests G ∧
      ∀ r : ℚ, graphScore G r = (3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b * (1 - r ^ 2) ^ b := by
  let H := sumGraph (pairGraph b) (⊥ : SimpleGraph (Fin (n - 2 * b)))
  have hcard : Fintype.card ((Fin b × Fin 2) ⊕ Fin (n - 2 * b)) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let e : (Fin b × Fin 2) ⊕ Fin (n - 2 * b) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := H.comap e.symm
  refine ⟨G, ?_, ?_⟩
  · refine (graphTests_congr e H G (fun u v => ?_)).mp
      (graphTests_sumGraph _ _ (graphTests_pairGraph b) graphTests_bot)
    simp [G]
  · intro r
    rw [← graphScore_congr e H G (fun u v => by simp [G]) r]
    rw [graphScore_sumGraph, graphScore_pairGraph, graphScore_bot_fin]
    have hpow : (3 : ℚ) ^ n = (3 : ℚ) ^ (2 * b) * (3 : ℚ) ^ (n - 2 * b) := by
      rw [← pow_add, Nat.add_sub_cancel' hb]
    rw [hpow]
    have h3 : (6 * (1 - r ^ 2)) ^ b = (3 : ℚ) ^ (2 * b) * (2 / 3 : ℚ) ^ b * (1 - r ^ 2) ^ b := by
      rw [mul_pow, pow_mul]
      have : (6 : ℚ) ^ b = ((3 : ℚ) ^ 2) ^ b * (2 / 3 : ℚ) ^ b := by
        rw [← mul_pow]
        norm_num
      rw [this]
    rw [h3]
    ring

lemma exists_testGraph_odd (n b : ℕ) (hb : 3 + 2 * b ≤ n) :
    ∃ G : SimpleGraph (Fin n), graphTests G ∧
      ∀ r : ℚ, graphScore G r =
        (3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b *
          (1 - 3 * r ^ 2 + 2 * r ^ 3) * (1 - r ^ 2) ^ b := by
  let H := sumGraph (⊤ : SimpleGraph (Fin 3))
    (sumGraph (pairGraph b) (⊥ : SimpleGraph (Fin (n - 3 - 2 * b))))
  have hcard : Fintype.card (Fin 3 ⊕ ((Fin b × Fin 2) ⊕ Fin (n - 3 - 2 * b))) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let e : Fin 3 ⊕ ((Fin b × Fin 2) ⊕ Fin (n - 3 - 2 * b)) ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := H.comap e.symm
  refine ⟨G, ?_, ?_⟩
  · refine (graphTests_congr e H G (fun u v => ?_)).mp
      (graphTests_sumGraph _ _ graphTests_top_fin3
        (graphTests_sumGraph _ _ (graphTests_pairGraph b) graphTests_bot))
    simp [G]
  · intro r
    rw [← graphScore_congr e H G (fun u v => by simp [G]) r]
    rw [graphScore_sumGraph, graphScore_sumGraph, graphScore_top_fin3,
      graphScore_pairGraph, graphScore_bot_fin]
    have hpow : (3 : ℚ) ^ n = (3 : ℚ) ^ 3 * (3 : ℚ) ^ (2 * b) * (3 : ℚ) ^ (n - 3 - 2 * b) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow]
    have h3 : (6 * (1 - r ^ 2)) ^ b = (3 : ℚ) ^ (2 * b) * (2 / 3 : ℚ) ^ b * (1 - r ^ 2) ^ b := by
      rw [mul_pow, pow_mul]
      have : (6 : ℚ) ^ b = ((3 : ℚ) ^ 2) ^ b * (2 / 3 : ℚ) ^ b := by
        rw [← mul_pow]
        norm_num
      rw [this]
    rw [h3]
    ring

noncomputable def polyAbsNorm (r : ℚ) (P : ℚ[X]) : ℚ :=
  (Finset.range (P.natDegree + 1)).sum (fun m => |P.coeff m| * r ^ m)

lemma polyAbsNorm_eq_of_natDegree_le {r : ℚ} {P : ℚ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
    polyAbsNorm r P = (Finset.range (N + 1)).sum (fun m => |P.coeff m| * r ^ m) := by
  unfold polyAbsNorm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro m _ hnot
  simp only [Finset.mem_range, not_lt] at hnot
  have hc : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hnot
  simp [hc]

lemma polyAbsNorm_nonneg {r : ℚ} (hr : 0 ≤ r) (P : ℚ[X]) : 0 ≤ polyAbsNorm r P := by
  refine Finset.sum_nonneg (fun m _ => ?_)
  exact mul_nonneg (abs_nonneg _) (pow_nonneg hr m)

lemma polyAbsNorm_C (r a : ℚ) : polyAbsNorm r (C a) = |a| := by
  unfold polyAbsNorm
  simp

lemma polyAbsNorm_C_add_C_mul_X {r : ℚ} (hr : 0 ≤ r) (a b : ℚ) :
    polyAbsNorm r (C a + C b * X) ≤ |a| + |b| * r := by
  have hdeg : (C a + C b * X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    refine max_le (by simp) ?_
    exact (Polynomial.natDegree_mul_le.trans (by simp))
  rw [polyAbsNorm_eq_of_natDegree_le hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.coeff_X]

lemma polyAbsNorm_add_le {r : ℚ} (hr : 0 ≤ r) (P Q : ℚ[X]) :
    polyAbsNorm r (P + Q) ≤ polyAbsNorm r P + polyAbsNorm r Q := by
  let N := max P.natDegree Q.natDegree
  have hNP : P.natDegree ≤ N := le_max_left _ _
  have hNQ : Q.natDegree ≤ N := le_max_right _ _
  have hNPQ : (P + Q).natDegree ≤ N := (Polynomial.natDegree_add_le P Q).trans le_rfl
  rw [polyAbsNorm_eq_of_natDegree_le hNPQ, polyAbsNorm_eq_of_natDegree_le hNP,
    polyAbsNorm_eq_of_natDegree_le hNQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun m _ => ?_)
  rw [Polynomial.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr m)

lemma polyAbsNorm_sum_le {r : ℚ} (hr : 0 ≤ r) {ι : Type*} (A : Finset ι) (f : ι → ℚ[X]) :
    polyAbsNorm r (A.sum f) ≤ A.sum (fun i => polyAbsNorm r (f i)) := by
  induction A using Finset.induction with
  | empty => unfold polyAbsNorm; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyAbsNorm_add_le hr (f a) (s.sum f)).trans (add_le_add le_rfl ih)

lemma polyAbsNorm_C_mul_X_pow_mul {r : ℚ} (hr : 0 ≤ r) (a : ℚ) (i : ℕ) (Q : ℚ[X]) :
    polyAbsNorm r (C a * X ^ i * Q) ≤ |a| * r ^ i * polyAbsNorm r Q := by
  have hdeg : (C a * X ^ i * Q).natDegree ≤ i + Q.natDegree := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (C a * X ^ i).natDegree ≤ i := by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp [Polynomial.natDegree_X_pow]
    omega
  rw [polyAbsNorm_eq_of_natDegree_le hdeg]
  have hadd : i + Q.natDegree + 1 = i + (Q.natDegree + 1) := by omega
  rw [hadd, Finset.sum_range_add]
  have hzero : (Finset.range i).sum (fun m => |(C a * X ^ i * Q).coeff m| * r ^ m) = 0 := by
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hm' : m < i := Finset.mem_range.mp hm
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le_of_gt hm']
  rw [hzero, zero_add]
  have hshift : (Finset.range (Q.natDegree + 1)).sum
      (fun j => |(C a * X ^ i * Q).coeff (i + j)| * r ^ (i + j)) =
      |a| * r ^ i * polyAbsNorm r Q := by
    unfold polyAbsNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc, Polynomial.coeff_C_mul, add_comm i j, Polynomial.coeff_X_pow_mul,
      abs_mul, add_comm j i, pow_add]
    ring
  rw [hshift]

lemma polyAbsNorm_mul_le {r : ℚ} (hr : 0 ≤ r) (P Q : ℚ[X]) :
    polyAbsNorm r (P * Q) ≤ polyAbsNorm r P * polyAbsNorm r Q := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_mul]
  refine (polyAbsNorm_sum_le hr _ _).trans ?_
  calc
    (Finset.range (P.natDegree + 1)).sum (fun i => polyAbsNorm r (C (P.coeff i) * X ^ i * Q))
      ≤ (Finset.range (P.natDegree + 1)).sum (fun i => |P.coeff i| * r ^ i * polyAbsNorm r Q) := by
        refine Finset.sum_le_sum (fun i _ => polyAbsNorm_C_mul_X_pow_mul hr _ _ _)
    _ = polyAbsNorm r P * polyAbsNorm r Q := by
        rw [← Finset.sum_mul]
        rfl

lemma polyAbsNorm_prod_le {r : ℚ} (hr : 0 ≤ r) {ι : Type*} (A : Finset ι) (f : ι → ℚ[X]) :
    polyAbsNorm r (A.prod f) ≤ A.prod (fun i => polyAbsNorm r (f i)) := by
  induction A using Finset.induction with
  | empty => unfold polyAbsNorm; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyAbsNorm_mul_le hr _ _).trans
      (mul_le_mul_of_nonneg_left ih (polyAbsNorm_nonneg hr _))

lemma prod_one_add_C_mul_X_eval_zero {ι : Type*} (A : Finset ι) (a : ι → ℚ) :
    (A.prod (fun i => (1 : ℚ[X]) + C (a i) * X)).eval 0 = 1 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ih]
    ring

lemma prod_one_add_C_mul_X_coeff_one {ι : Type*} (A : Finset ι) (a : ι → ℚ) :
    (A.prod (fun i => (1 : ℚ[X]) + C (a i) * X)).coeff 1 = A.sum a := by
  induction A using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    norm_num
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    set P := s.prod (fun i => (1 : ℚ[X]) + C (a i) * X)
    have hcoeff0 : P.coeff 0 = 1 := by
      simpa [P, Polynomial.coeff_zero_eq_eval_zero] using prod_one_add_C_mul_X_eval_zero s a
    have hmul : ((1 : ℚ[X]) + C (a x) * X) * P = P + C (a x) * (X * P) := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcoeff0, ih]
    ring

lemma pow_two_mul_eq_sum_Q2 (b : ℕ) :
    (X : ℚ[X]) ^ (2 * b) =
      (Finset.range (b + 1)).sum (fun j =>
        C ((-1 : ℚ) ^ j * (b.choose j : ℚ)) * ((1 : ℚ[X]) - X ^ 2) ^ j) := by
  have h1 : (X : ℚ[X]) ^ (2 * b) = ((1 : ℚ[X]) - ((1 : ℚ[X]) - X ^ 2)) ^ b := by
    rw [pow_mul]
    congr 1
    ring
  rw [h1, sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [one_pow, mul_one, neg_pow]
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1,
    Polynomial.C_eq_natCast]
  ring

lemma sum_neg_half_pow_gt (M : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ M) :
    -(2 / 3 : ℚ) < D.sum (fun d => (-(1 : ℚ) / 2) ^ d) := by
  have hsplit : D.sum (fun d => (-(1 : ℚ) / 2) ^ d) =
      (D.filter Odd).sum (fun d => (-(1 : ℚ) / 2) ^ d) +
      (D.filter (fun d => ¬ Odd d)).sum (fun d => (-(1 : ℚ) / 2) ^ d) :=
    (Finset.sum_filter_add_sum_filter_not D Odd _).symm
  have heven : 0 ≤ (D.filter (fun d => ¬ Odd d)).sum (fun d => (-(1 : ℚ) / 2) ^ d) := by
    refine Finset.sum_nonneg (fun d hd => ?_)
    have hn : Even d := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
    rcases hn with ⟨m, rfl⟩
    rw [← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg _) m
  have hodd : (D.filter Odd).sum (fun d => -((-(1 : ℚ) / 2) ^ d)) ≤
      (Finset.range (M + 1)).sum (fun m => (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ m) := by
    refine Finset.sum_le_sum_of_injOn (fun d => d / 2) ?_ ?_ ?_ ?_
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
      rcases hd1.2 with ⟨m1, hm1⟩
      rcases hd2.2 with ⟨m2, hm2⟩
      dsimp only at heq
      omega
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_range]
      have hdm := (hD d hd.1).2
      have hdiv : d / 2 ≤ d := Nat.div_le_self d 2
      omega
    · intro d hd
      rw [Finset.mem_filter] at hd
      rcases hd.2 with ⟨m, hm⟩
      have hdiv : d / 2 = m := by omega
      rw [hdiv, hm, pow_succ, pow_mul]
      norm_num
      exact le_of_eq (by ring)
    · intro m _ _
      positivity
  have hgeom : (Finset.range (M + 1)).sum (fun m => (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ m) < 2 / 3 := by
    have hsum : (Finset.range (M + 1)).sum (fun m => (1 / 4 : ℚ) ^ m) =
        ((1 / 4 : ℚ) ^ (M + 1) - 1) / (1 / 4 - 1 : ℚ) := geom_sum_eq (by norm_num) (M + 1)
    rw [← Finset.mul_sum, hsum]
    have hsimp : (1 / 2 : ℚ) * (((1 / 4 : ℚ) ^ (M + 1) - 1) / (1 / 4 - 1 : ℚ)) =
        (2 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ (M + 1)) := by ring
    rw [hsimp]
    have hpos : (0 : ℚ) < (1 / 4 : ℚ) ^ (M + 1) := by positivity
    linarith
  have hodd' : -(2 / 3 : ℚ) < (D.filter Odd).sum (fun d => (-(1 : ℚ) / 2) ^ d) := by
    rw [Finset.sum_neg_distrib] at hodd
    linarith
  linarith

lemma abs_s_gt_one_third {k : ℕ} (l : Fin k → ℕ) (top : Fin k)
    (hinj : Function.Injective l) (hb : ∀ i, 5 ≤ l i ∧ l i ≤ l top) :
    (1 / 3 : ℚ) * (2 : ℚ) ^ (l top) <
      |(Finset.univ : Finset (Fin k)).sum (fun i => ((-(1 : ℚ) / 2) ^ (l i))⁻¹)| := by
  let L := l top
  let x : Fin k → ℚ := fun i => (-(1 : ℚ) / 2) ^ (l i)
  let s : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i => (x i)⁻¹)
  have hquot : s / (-(2 : ℚ)) ^ L =
      1 + (Finset.univ.erase top).sum (fun i => (-(1 : ℚ) / 2) ^ (L - l i)) := by
    have htop_mem : top ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ top
    have hs : s = (x top)⁻¹ + (Finset.univ.erase top).sum (fun i => (x i)⁻¹) :=
      (Finset.add_sum_erase Finset.univ (fun i => (x i)⁻¹) htop_mem).symm
    rw [hs, add_div]
    have hxinv : ∀ i : Fin k, (x i)⁻¹ = (-(2 : ℚ)) ^ (l i) := by
      intro i
      simp only [x, ← inv_pow]
      congr 1
      norm_num
    rw [hxinv top, div_self (pow_ne_zero L (by norm_num))]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hxinv i]
    have hle : l i ≤ L := (hb i).2
    have hpow : (-(2 : ℚ)) ^ L = (-(2 : ℚ)) ^ (l i) * (-(2 : ℚ)) ^ (L - l i) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, div_mul_cancel_left₀ (pow_ne_zero (l i) (by norm_num))]
    rw [← inv_pow]
    congr 1
    norm_num
  let D : Finset ℕ := (Finset.univ.erase top).image (fun i => L - l i)
  have hsum_eq : (Finset.univ.erase top).sum (fun i => (-(1 : ℚ) / 2) ^ (L - l i)) =
      D.sum (fun d => (-(1 : ℚ) / 2) ^ d) := by
    symm
    refine Finset.sum_image ?_
    intro i _ j _ heq
    have hi := (hb i).2
    have hj := (hb j).2
    dsimp only [L] at heq
    exact hinj (by omega)
  have hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ L := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    have hne : i ≠ top := (Finset.mem_erase.mp hi).1
    have hli_ne : l i ≠ l top := fun h => hne (hinj h)
    have hle : l i ≤ l top := (hb i).2
    change 1 ≤ l top - l i ∧ l top - l i ≤ l top
    omega
  have hgt : (1 / 3 : ℚ) < s / (-(2 : ℚ)) ^ L := by
    rw [hquot, hsum_eq]
    linarith [sum_neg_half_pow_gt L D hD]
  have habs_div : (1 / 3 : ℚ) < |s| / (2 : ℚ) ^ L := by
    have habs : |s / (-(2 : ℚ)) ^ L| = |s| / (2 : ℚ) ^ L := by
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    rw [← habs]
    exact hgt.trans_le (le_abs_self _)
  exact (lt_div_iff₀ (pow_pos (by norm_num) L)).mp habs_div

lemma prod_one_sub_quarter_gt (M : ℕ) (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ M) :
    (2 / 3 : ℚ) < A.prod (fun m => 1 - (1 / 4 : ℚ) ^ m) := by
  have hprod : 1 - A.sum (fun m => (1 / 4 : ℚ) ^ m) ≤
      A.prod (fun m => 1 - (1 / 4 : ℚ) ^ m) := by
    induction A using Finset.induction with
    | empty => simp
    | @insert a B ha ih =>
      have hB : ∀ m ∈ B, 1 ≤ m ∧ m ≤ M := fun m hm => hA m (Finset.mem_insert_of_mem hm)
      have ihB := ih hB
      have ha_pos : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ a := by positivity
      have ha_le : (1 / 4 : ℚ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hmul : (1 - (1 / 4 : ℚ) ^ a) * (1 - B.sum (fun m => (1 / 4 : ℚ) ^ m)) ≤
          (1 - (1 / 4 : ℚ) ^ a) * B.prod (fun m => 1 - (1 / 4 : ℚ) ^ m) :=
        mul_le_mul_of_nonneg_left ihB (by linarith)
      have hrem : 1 - ((1 / 4 : ℚ) ^ a + B.sum (fun m => (1 / 4 : ℚ) ^ m)) ≤
          (1 - (1 / 4 : ℚ) ^ a) * (1 - B.sum (fun m => (1 / 4 : ℚ) ^ m)) := by
        have hsum_nonneg : 0 ≤ B.sum (fun m => (1 / 4 : ℚ) ^ m) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        nlinarith
      exact hrem.trans hmul
  have hsum_lt : A.sum (fun m => (1 / 4 : ℚ) ^ m) < 1 / 3 := by
    calc
      A.sum (fun m => (1 / 4 : ℚ) ^ m)
        ≤ (Finset.Icc 1 M).sum (fun m => (1 / 4 : ℚ) ^ m) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          exact Finset.mem_Icc.mpr (hA m hm)
      _ < 1 / 3 := by
          have hshift : (Finset.Icc 1 M).sum (fun m => (1 / 4 : ℚ) ^ m) =
              (Finset.range M).sum (fun m => (1 / 4 : ℚ) * (1 / 4 : ℚ) ^ m) := by
            refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_Icc] at hm
              rw [Finset.mem_range]
              omega
            · intro m1 hm1 m2 hm2 heq
              rw [Finset.mem_Icc] at hm1 hm2
              omega
            · intro m hm
              rw [Finset.mem_range] at hm
              refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              rw [Finset.mem_Icc] at hm
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
              simp [pow_add]
              ring
          rw [hshift, ← Finset.mul_sum, geom_sum_eq (by norm_num) M]
          have hsimp : (1 / 4 : ℚ) * (((1 / 4 : ℚ) ^ M - 1) / (1 / 4 - 1 : ℚ)) =
              (1 - (1 / 4 : ℚ) ^ M) / 3 := by ring
          rw [hsimp]
          have hpos : (0 : ℚ) < (1 / 4 : ℚ) ^ M := by positivity
          linarith
  linarith

lemma neg_half_pow_inj : Function.Injective (fun m : ℕ => (-(1 : ℚ) / 2) ^ m) := by
  intro a b hab
  have h2 : |(-(1 : ℚ) / 2) ^ a| = |(-(1 : ℚ) / 2) ^ b| := congrArg abs hab
  simp only [abs_pow, abs_neg, abs_div, abs_one, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)] at h2
  have hpow : ((1 / 2 : ℚ) ^ a) = ((1 / 2 : ℚ) ^ b) := h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (1 / 2 : ℚ) ^ b < (1 / 2 : ℚ) ^ a := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    linarith
  · have : (1 / 2 : ℚ) ^ a < (1 / 2 : ℚ) ^ b := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
    linarith

lemma weights_l1_bound {k : ℕ} (l : Fin k → ℕ) (top : Fin k)
    (hinj : Function.Injective l) (hb : ∀ i, 5 ≤ l i ∧ l i ≤ l top) :
    let x := fun i => (-(1 : ℚ) / 2) ^ (l i)
    let s := (Finset.univ : Finset (Fin k)).sum (fun i => (x i)⁻¹)
    let lag0 := fun i => (Finset.univ.erase i).prod (fun j => (-x j) / (x i - x j))
    (Finset.univ : Finset (Fin k)).sum (fun i => |lag0 i / (s * x i)|) ≤ 7 := by
  intro x s lag0
  have hs_gt := abs_s_gt_one_third l top hinj hb
  have hx_ne : ∀ i : Fin k, x i ≠ 0 := fun i => pow_ne_zero _ (by norm_num)
  have hbelow_prod : ∀ i : Fin k,
      ((Finset.univ.erase i).filter (fun j => l j < l i)).prod
        (fun j => |(-x j) / (x i - x j)|) ≤ 3 / 2 := by
    intro i
    let B := (Finset.univ.erase i).filter (fun j => l j < l i)
    let Beven := B.filter (fun j => Even (l i - l j))
    let Bodd := B.filter (fun j => ¬ Even (l i - l j))
    have hBsplit : B.prod (fun j => |(-x j) / (x i - x j)|) =
        Beven.prod (fun j => |(-x j) / (x i - x j)|) *
        Bodd.prod (fun j => |(-x j) / (x i - x j)|) :=
      (Finset.prod_filter_mul_prod_filter_not B (fun j => Even (l i - l j)) _).symm
    have hodd_le : Bodd.prod (fun j => |(-x j) / (x i - x j)|) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j hj => ?_)
      have hjB := (Finset.mem_filter.mp hj).1
      have hlt : l j < l i := (Finset.mem_filter.mp hjB).2
      have hodd : Odd (l i - l j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
      have hsub : x i - x j = -x j * (1 - (-(1 : ℚ) / 2) ^ (l i - l j)) := by
        have hpow : x i = x j * (-(1 : ℚ) / 2) ^ (l i - l j) := by
          simp only [x, ← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hpow]
        ring
      rw [hsub, div_mul_eq_div_div, div_self (neg_ne_zero.mpr (hx_ne j)), one_div, abs_inv]
      have hge1 : 1 ≤ |1 - (-(1 : ℚ) / 2) ^ (l i - l j)| := by
        rcases hodd with ⟨m, hm⟩
        rw [hm, pow_succ, pow_mul]
        have hnonneg : (0 : ℚ) ≤ ((-(1 : ℚ) / 2) ^ 2) ^ m := pow_nonneg (sq_nonneg _) m
        have hpos : 1 ≤ 1 - ((-(1 : ℚ) / 2) ^ 2) ^ m * (-(1 : ℚ) / 2) := by linarith
        exact hpos.trans (le_abs_self _)
      exact inv_le_one_of_one_le₀ hge1
    have heven_le : Beven.prod (fun j => |(-x j) / (x i - x j)|) ≤ 3 / 2 := by
      let A : Finset ℕ := Beven.image (fun j => (l i - l j) / 2)
      have hprod_eq : Beven.prod (fun j => |(-x j) / (x i - x j)|) =
          (A.prod (fun m => 1 - (1 / 4 : ℚ) ^ m))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_bij (fun j _ => (l i - l j) / 2) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_image_of_mem _ hj
        · intro j1 hj1 j2 hj2 heq
          have he1 := (Finset.mem_filter.mp hj1).2
          have he2 := (Finset.mem_filter.mp hj2).2
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2
          have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
          rcases he1 with ⟨m1, hm1⟩
          rcases he2 with ⟨m2, hm2⟩
          have : l i - l j1 = l i - l j2 := by omega
          exact hinj (by omega)
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          exact ⟨j, hj, rfl⟩
        · intro j hj
          have hlt : l j < l i := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hev : Even (l i - l j) := (Finset.mem_filter.mp hj).2
          rcases hev with ⟨m, hm⟩
          have hdiv : (l i - l j) / 2 = m := by omega
          have hsub : x i - x j = -x j * (1 - (-(1 : ℚ) / 2) ^ (2 * m)) := by
            have hpow : x i = x j * (-(1 : ℚ) / 2) ^ (2 * m) := by
              simp only [x]
              rw [← pow_add]
              congr 1
              omega
            rw [hpow]
            ring
          rw [hdiv, hsub, div_mul_eq_div_div, div_self (neg_ne_zero.mpr (hx_ne j)),
            one_div, abs_inv, pow_mul]
          have hval : (-(1 : ℚ) / 2) ^ 2 = 1 / 4 := by norm_num
          rw [hval]
          have hle1 : (1 / 4 : ℚ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
      rw [hprod_eq]
      have hA : ∀ m ∈ A, 1 ≤ m ∧ m ≤ l i := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hev := (Finset.mem_filter.mp hj).2
        rcases hev with ⟨r, hr⟩
        omega
      have hgt := prod_one_sub_quarter_gt (l i) A hA
      have hinv : (A.prod (fun m => 1 - (1 / 4 : ℚ) ^ m))⁻¹ < (2 / 3 : ℚ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hgt
      linarith [show (2 / 3 : ℚ)⁻¹ = 3 / 2 by norm_num]
    rw [hBsplit]
    calc
      Beven.prod (fun j => |(-x j) / (x i - x j)|) * Bodd.prod (fun j => |(-x j) / (x i - x j)|)
        ≤ (3 / 2) * 1 := mul_le_mul heven_le hodd_le (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
      _ = 3 / 2 := mul_one _
  have habove_factor : ∀ i j : Fin k, l i < l j →
      |(-x j) / (x i - x j)| ≤ (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l j - l i) ∧
      |(-x j) / (x i - x j)| ≤ 1 := by
    intro i j hlt
    have hpow : x j = x i * (-(1 : ℚ) / 2) ^ (l j - l i) := by
      simp only [x, ← pow_add, Nat.add_sub_cancel' hlt.le]
    have hsub : x i - x j = x i * (1 - (-(1 : ℚ) / 2) ^ (l j - l i)) := by
      rw [hpow]
      ring
    rw [hsub, abs_div, abs_neg, abs_mul, hpow, abs_mul]
    have hxi_pos : 0 < |x i| := abs_pos.mpr (hx_ne i)
    rw [mul_div_mul_left _ _ hxi_pos.ne']
    have habs_p : |(-(1 : ℚ) / 2) ^ (l j - l i)| = (1 / 2 : ℚ) ^ (l j - l i) := by
      have habs_h : |-(1 : ℚ) / 2| = 1 / 2 := by norm_num
      rw [abs_pow, habs_h]
    rw [habs_p]
    by_cases h1 : l j - l i = 1
    · rw [h1]
      norm_num
    · have hd2 : 2 ≤ l j - l i := by omega
      have hle_q : (1 / 2 : ℚ) ^ (l j - l i) ≤ 1 / 4 := by
        calc
          (1 / 2 : ℚ) ^ (l j - l i) ≤ (1 / 2 : ℚ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
          _ = 1 / 4 := by norm_num
      have hden : 3 / 4 ≤ |1 - (-(1 : ℚ) / 2) ^ (l j - l i)| := by
        have htri : 1 - |(-(1 : ℚ) / 2) ^ (l j - l i)| ≤ |1 - (-(1 : ℚ) / 2) ^ (l j - l i)| := by
          linarith [abs_sub_abs_le_abs_sub (1 : ℚ) ((-(1 : ℚ) / 2) ^ (l j - l i))]
        rw [habs_p] at htri
        linarith
      have hbound : (1 / 2 : ℚ) ^ (l j - l i) / |1 - (-(1 : ℚ) / 2) ^ (l j - l i)| ≤
          (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l j - l i) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) (l j - l i)]
      refine ⟨hbound, hbound.trans ?_⟩
      linarith
  have hlag_split : ∀ i : Fin k,
      |lag0 i| =
        ((Finset.univ.erase i).filter (fun j => l j < l i)).prod (fun j => |(-x j) / (x i - x j)|) *
        ((Finset.univ.erase i).filter (fun j => l i < l j)).prod (fun j => |(-x j) / (x i - x j)|) := by
    intro i
    simp only [lag0, Finset.abs_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => l j < l i)]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_lt]
    constructor
    · rintro ⟨hne, hle⟩
      refine ⟨hne, lt_of_le_of_ne hle (fun heq => hne (hinj heq.symm))⟩
    · rintro ⟨hne, hlt⟩
      exact ⟨hne, hlt.le⟩
  have htop_bound : |lag0 top / (s * x top)| ≤ 9 / 2 := by
    have habove_empty : (Finset.univ.erase top).filter (fun j => l top < l j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.notMem_empty, iff_false, not_and, not_lt]
      exact fun _ => (hb j).2
    have hlag_le : |lag0 top| ≤ 3 / 2 := by
      rw [hlag_split top, habove_empty, Finset.prod_empty, mul_one]
      exact hbelow_prod top
    have hinv_le : (|s| * |x top|)⁻¹ ≤ 3 := by
      have hxtop : |x top| = ((2 : ℚ) ^ (l top))⁻¹ := by
        simp only [x, abs_pow, abs_neg, abs_div, abs_one,
          abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2), one_div, inv_pow]
      rw [hxtop]
      have hprod_gt : (1 / 3 : ℚ) < |s| * ((2 : ℚ) ^ (l top))⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ (pow_pos (by norm_num) (l top))]
        exact hs_gt
      have hinv := inv_strictAnti₀ (by norm_num) hprod_gt
      linarith [show (1 / 3 : ℚ)⁻¹ = 3 by norm_num]
    rw [abs_div, abs_mul, div_eq_mul_inv]
    calc
      |lag0 top| * (|s| * |x top|)⁻¹ ≤ (3 / 2) * 3 :=
        mul_le_mul hlag_le hinv_le (by positivity) (by norm_num)
      _ = 9 / 2 := by norm_num
  have hother_bound : ∀ i ∈ Finset.univ.erase top,
      |lag0 i / (s * x i)| ≤ 6 * (1 / 4 : ℚ) ^ (l top - l i) := by
    intro i hi
    have hne : i ≠ top := (Finset.mem_erase.mp hi).1
    have hlt_top : l i < l top := lt_of_le_of_ne (hb i).2 (fun h => hne (hinj h))
    have htop_mem : top ∈ (Finset.univ.erase i).filter (fun j => l i < l j) := by
      simp [hne.symm, hlt_top]
    have habove_le : ((Finset.univ.erase i).filter (fun j => l i < l j)).prod
        (fun j => |(-x j) / (x i - x j)|) ≤ (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l top - l i) := by
      rw [← Finset.mul_prod_erase _ _ htop_mem]
      have hrest_le : (((Finset.univ.erase i).filter (fun j => l i < l j)).erase top).prod
          (fun j => |(-x j) / (x i - x j)|) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => ?_)
        have hj' := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        exact (habove_factor i j hj').2
      calc
        |(-x top) / (x i - x top)| *
            (((Finset.univ.erase i).filter (fun j => l i < l j)).erase top).prod
              (fun j => |(-x j) / (x i - x j)|)
          ≤ |(-x top) / (x i - x top)| * 1 :=
            mul_le_mul_of_nonneg_left hrest_le (abs_nonneg _)
        _ = |(-x top) / (x i - x top)| := mul_one _
        _ ≤ (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l top - l i) := (habove_factor i top hlt_top).1
    have hlag_le : |lag0 i| ≤ 2 * (1 / 2 : ℚ) ^ (l top - l i) := by
      rw [hlag_split i]
      calc
        ((Finset.univ.erase i).filter (fun j => l j < l i)).prod (fun j => |(-x j) / (x i - x j)|) *
            ((Finset.univ.erase i).filter (fun j => l i < l j)).prod (fun j => |(-x j) / (x i - x j)|)
          ≤ (3 / 2) * ((4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l top - l i)) :=
            mul_le_mul (hbelow_prod i) habove_le (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
        _ = 2 * (1 / 2 : ℚ) ^ (l top - l i) := by ring
    have hinv_le : (|s| * |x i|)⁻¹ ≤ 3 * (1 / 2 : ℚ) ^ (l top - l i) := by
      have hxi : |x i| = ((2 : ℚ) ^ (l i))⁻¹ := by
        simp only [x, abs_pow, abs_neg, abs_div, abs_one,
          abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2), one_div, inv_pow]
      have hpow_split : (2 : ℚ) ^ (l top) = (2 : ℚ) ^ (l i) * (2 : ℚ) ^ (l top - l i) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt_top.le]
      have hgt_mul : (1 / 3 : ℚ) * (2 : ℚ) ^ (l top - l i) < |s| * |x i| := by
        rw [hxi, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos (by norm_num) (l i))]
        calc
          (1 / 3 : ℚ) * (2 : ℚ) ^ (l top - l i) * (2 : ℚ) ^ (l i)
            = (1 / 3 : ℚ) * ((2 : ℚ) ^ (l i) * (2 : ℚ) ^ (l top - l i)) := by ring
          _ = (1 / 3 : ℚ) * (2 : ℚ) ^ (l top) := by rw [hpow_split]
          _ < |s| := hs_gt
      have hinv := inv_strictAnti₀ (by positivity) hgt_mul
      have hrhs : ((1 / 3 : ℚ) * (2 : ℚ) ^ (l top - l i))⁻¹ =
          3 * (1 / 2 : ℚ) ^ (l top - l i) := by
        rw [mul_inv_rev, ← inv_pow]
        norm_num
        ring
      rw [hrhs] at hinv
      linarith
    rw [abs_div, abs_mul, div_eq_mul_inv]
    calc
      |lag0 i| * (|s| * |x i|)⁻¹
        ≤ (2 * (1 / 2 : ℚ) ^ (l top - l i)) * (3 * (1 / 2 : ℚ) ^ (l top - l i)) :=
          mul_le_mul hlag_le hinv_le (by positivity) (by positivity)
      _ = 6 * (1 / 4 : ℚ) ^ (l top - l i) := by
          have : (1 / 2 : ℚ) ^ (l top - l i) * (1 / 2 : ℚ) ^ (l top - l i) =
              (1 / 4 : ℚ) ^ (l top - l i) := by
            rw [← mul_pow]
            norm_num
          linarith
  have hsum_other : (Finset.univ.erase top).sum (fun i => |lag0 i / (s * x i)|) ≤ 2 := by
    calc
      (Finset.univ.erase top).sum (fun i => |lag0 i / (s * x i)|)
        ≤ (Finset.univ.erase top).sum (fun i => 6 * (1 / 4 : ℚ) ^ (l top - l i)) :=
          Finset.sum_le_sum hother_bound
      _ ≤ (Finset.Icc 1 (l top)).sum (fun d => 6 * (1 / 4 : ℚ) ^ d) := by
          refine Finset.sum_le_sum_of_injOn (fun i => l top - l i) ?_ ?_ ?_ ?_
          · intro i1 hi1 i2 hi2 heq
            rw [Finset.mem_coe, Finset.mem_erase] at hi1 hi2
            have h1 := (hb i1).2
            have h2 := (hb i2).2
            dsimp only at heq
            exact hinj (by omega)
          · intro d hd
            rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
            rw [Finset.mem_erase] at hi
            rw [Finset.mem_Icc]
            have hne := hi.1
            have hlt : l i < l top := lt_of_le_of_ne (hb i).2 (fun h => hne (hinj h))
            omega
          · intro _ _
            exact le_rfl
          · intro _ _ _
            positivity
      _ ≤ 2 := by
          have hshift : (Finset.Icc 1 (l top)).sum (fun d => 6 * (1 / 4 : ℚ) ^ d) =
              (Finset.range (l top)).sum (fun d => (3 / 2 : ℚ) * (1 / 4 : ℚ) ^ d) := by
            refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
            · intro d hd
              rw [Finset.mem_Icc] at hd
              rw [Finset.mem_range]
              omega
            · intro d1 hd1 d2 hd2 heq
              rw [Finset.mem_Icc] at hd1 hd2
              omega
            · intro d hd
              rw [Finset.mem_range] at hd
              refine ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro d hd
              rw [Finset.mem_Icc] at hd
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd.1
              simp [pow_add]
              ring
          rw [hshift, ← Finset.mul_sum, geom_sum_eq (by norm_num) (l top)]
          have hsimp : (3 / 2 : ℚ) * (((1 / 4 : ℚ) ^ (l top) - 1) / (1 / 4 - 1 : ℚ)) =
              2 * (1 - (1 / 4 : ℚ) ^ (l top)) := by ring
          rw [hsimp]
          have hpos : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ (l top) := by positivity
          linarith
  rw [← Finset.add_sum_erase Finset.univ (fun i => |lag0 i / (s * x i)|) (Finset.mem_univ top)]
  linarith

lemma prod_zero_outside_split {R : Type*} [CommRing R] {n : ℕ}
    (A : Finset (Fin n)) (F : Fin 3 → R) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z => ∀ i ∉ A, z i = 0)).sum
        (fun z => A.prod (fun i => F (z i))) =
      A.prod (fun _ => (Finset.univ : Finset (Fin 3)).sum F) := by
  induction A using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, not_false_eq_true, true_implies, Finset.prod_empty]
    have huniq : (Finset.univ : Finset (Fin n → Fin 3)).filter (fun z => ∀ i, z i = 0) =
        {fun _ => 0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
    rw [huniq]
    simp
  | @insert a B ha ih =>
    rw [Finset.prod_insert ha, ← ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun z _ => (z a, fun i => if i = a then 0 else z i))
      (fun p _ => fun i => if i = a then p.1 else p.2 i)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hz
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      intro i hi
      split_ifs with hia
      · rfl
      · exact hz i ⟨hia, hi⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      intro i hi
      simp only [hi.1, ↓reduceIte]
      exact hp i hi.2
    · intro z _
      ext i
      by_cases hia : i = a <;> simp [hia]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      refine Prod.ext (by simp) (funext (fun i => ?_))
      by_cases hia : i = a
      · simp [hia, (hp a ha).symm]
      · simp [hia]
    · intro z _
      rw [Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp [hne]

lemma star_sum_bound (d : ℕ) (hd : 1 ≤ d) :
    (6 / 5 : ℚ) * (11 / 5 : ℚ) ^ d + (11 / 5 : ℚ) * (23 / 10 : ℚ) ^ d ≤ (3 : ℚ) ^ (d + 1) := by
  have h1 : (6 / 5 : ℚ) * (11 / 5 : ℚ) ^ d + (11 / 5 : ℚ) * (23 / 10 : ℚ) ^ d ≤
      (17 / 5 : ℚ) * (23 / 10 : ℚ) ^ d := by
    have hpow : (11 / 5 : ℚ) ^ d ≤ (23 / 10 : ℚ) ^ d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) d
    linarith
  refine h1.trans ?_
  clear h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, ← mul_assoc]
    calc
      (17 / 5 : ℚ) * (23 / 10 : ℚ) ^ (m + 1) * (23 / 10 : ℚ)
        ≤ (3 : ℚ) ^ (m + 1 + 1) * (23 / 10 : ℚ) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ (3 : ℚ) ^ (m + 1 + 1) * 3 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (3 : ℚ) ^ (m + 1 + 1 + 1) := by ring

noncomputable def validOn {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun z => (∀ i ∉ S, z i = 0) ∧ ∀ u ∈ S, ∀ v ∈ S, (u, v) ∈ E → z u ≠ z v)

lemma validOn_star_bound {n : ℕ} (E : Finset (Fin n × Fin n))
    (hsym : ∀ p ∈ E, (p.2, p.1) ∈ E ∧ p.1 ≠ p.2)
    (c : Fin n) (L : Finset (Fin n)) (hc : c ∉ L) (hL : L.Nonempty)
    (hE_c : ∀ v ∈ L, (c, v) ∈ E)
    (hE_only : ∀ u ∈ insert c L, ∀ v ∈ insert c L, (u, v) ∈ E → u = c ∨ v = c) :
    (validOn E (insert c L)).sum (fun z => (insert c L).prod (fun i => muWeight (z i))) ≤
      (3 : ℚ) ^ (insert c L).card := by
  let star := insert c L
  let fiber := fun col : Fin 3 =>
    (Finset.univ : Finset (Fin n → Fin 3)).filter
      (fun z => (∀ i ∉ L, z i = 0) ∧ ∀ v ∈ L, z v ≠ col)
  have hsplit : (validOn E star).sum (fun z => star.prod (fun i => muWeight (z i))) =
      (Finset.univ : Finset (Fin 3)).sum (fun col =>
        muWeight col * (fiber col).sum (fun zL => L.prod (fun i => muWeight (zL i)))) := by
    have hmul : (Finset.univ.sigma fiber).sum (fun p =>
        muWeight p.1 * L.prod (fun i => muWeight (p.2 i))) =
        (validOn E star).sum (fun z => star.prod (fun i => muWeight (z i))) := by
      refine Finset.sum_bij'
        (fun p _ => fun i => if i = c then p.1 else p.2 i)
        (fun z _ => ⟨z c, fun i => if i = c then 0 else z i⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp
        have hpf := hp.2
        dsimp only [fiber] at hpf
        rw [Finset.mem_filter] at hpf
        simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi
          have hic : i ≠ c := fun h => hi (h ▸ Finset.mem_insert_self c L)
          have hiL : i ∉ L := fun h => hi (Finset.mem_insert_of_mem h)
          simp [hic, hpf.2.1 i hiL]
        · intro u hu v hv huv
          rcases hE_only u hu v hv huv with huc | hvc
          · have hvL : v ∈ L := (Finset.mem_insert.mp hv).resolve_left (huc ▸ (hsym _ huv).2.symm)
            have hvc : v ≠ c := fun h => hc (h ▸ hvL)
            simp [huc, hvc, (hpf.2.2 v hvL).symm]
          · have huL : u ∈ L := (Finset.mem_insert.mp hu).resolve_left (hvc ▸ (hsym _ huv).2)
            have huc : u ≠ c := fun h => hc (h ▸ huL)
            simp [hvc, huc, hpf.2.2 u huL]
      · intro z hz
        simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [fiber]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i hi
          dsimp only
          split_ifs with hic
          · rfl
          · exact hz.1 i (fun h => hic ((Finset.mem_insert.mp h).resolve_right hi))
        · intro v hv
          have hvc : v ≠ c := fun h => hc (h ▸ hv)
          dsimp only
          simp only [hvc, ↓reduceIte]
          exact hz.2 v (Finset.mem_insert_of_mem hv) c (Finset.mem_insert_self c L)
            (hsym _ (hE_c v hv)).1
      · intro p hp
        rw [Finset.mem_sigma] at hp
        have hpf := hp.2
        dsimp only [fiber] at hpf
        rw [Finset.mem_filter] at hpf
        rw [Sigma.ext_iff, heq_eq_eq]
        refine ⟨by simp, funext (fun i => ?_)⟩
        dsimp only
        split_ifs with hic
        · rw [hic]; exact (hpf.2.1 c hc).symm
        · rfl
      · intro z _
        ext i
        split_ifs with hic
        · rw [hic]
        · simp [hic]
      · intro p _
        rw [Finset.prod_insert hc]
        congr 1
        · simp
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hic : i ≠ c := fun h => hc (h ▸ hi)
          simp [hic]
    rw [← hmul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
  have hfiber_val : ∀ col : Fin 3,
      (fiber col).sum (fun zL => L.prod (fun i => muWeight (zL i))) =
        (if col = 0 then (11 / 5 : ℚ) else (23 / 10 : ℚ)) ^ L.card := by
    intro col
    have hprod_eq : (fiber col).sum (fun zL => L.prod (fun i => muWeight (zL i))) =
        ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun zL => ∀ i ∉ L, zL i = 0)).sum
          (fun zL => L.prod (fun i => if zL i = col then 0 else muWeight (zL i))) := by
      dsimp [fiber]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun zL _ => ?_)
      by_cases h1 : ∀ i ∉ L, zL i = 0
      · by_cases h2 : ∀ v ∈ L, zL v ≠ col
        · rw [if_pos ⟨h1, h2⟩, if_pos h1]
          exact (Finset.prod_congr rfl (fun i hi => if_neg (h2 i hi))).symm
        · rw [if_neg (fun h => h2 h.2), if_pos h1]
          have h2' : ∃ v ∈ L, zL v = col := by
            by_contra hnone
            exact h2 (fun v hv hvc => hnone ⟨v, hv, hvc⟩)
          rcases h2' with ⟨v, hv, hvc⟩
          symm
          exact Finset.prod_eq_zero hv (if_pos hvc)
      · rw [if_neg (fun h => h1 h.1), if_neg h1]
    rw [hprod_eq, prod_zero_outside_split L (fun c' => if c' = col then 0 else muWeight c')]
    have hsum3 : (Finset.univ : Finset (Fin 3)).sum (fun c' => if c' = col then 0 else muWeight c') =
        if col = 0 then (11 / 5 : ℚ) else (23 / 10 : ℚ) := by
      fin_cases col <;> simp [Fin.sum_univ_three, muWeight] <;> norm_num
    rw [hsum3, Finset.prod_const]
  rw [hsplit]
  simp only [hfiber_val, Finset.card_insert_of_notMem hc]
  have hfin : ((Finset.univ : Finset (Fin 3)).sum (fun col =>
      muWeight col * (if col = 0 then (11 / 5 : ℚ) else (23 / 10 : ℚ)) ^ L.card)) =
      (6 / 5 : ℚ) * (11 / 5 : ℚ) ^ L.card + (11 / 5 : ℚ) * (23 / 10 : ℚ) ^ L.card := by
    rw [Fin.sum_univ_three]
    simp only [muWeight]
    norm_num
    ring
  rw [hfin]
  exact star_sum_bound L.card hL.card_pos

lemma validOn_Emin_bound {n : ℕ} (E : Finset (Fin n × Fin n))
    (hsym : ∀ p ∈ E, (p.2, p.1) ∈ E ∧ p.1 ≠ p.2)
    (hstar : ∀ u v, (u, v) ∈ E →
      (∀ w, (u, w) ∈ E → w = v) ∨ (∀ w, (v, w) ∈ E → w = u)) :
    ∀ N : ℕ, ∀ S : Finset (Fin n), S.card ≤ N →
      (∀ u ∈ S, ∀ v, (u, v) ∈ E → v ∈ S) →
      (∀ u ∈ S, ∃ v ∈ S, (u, v) ∈ E) →
      (validOn E S).sum (fun z => S.prod (fun i => muWeight (z i))) ≤ (3 : ℚ) ^ S.card := by
  intro N
  induction N with
  | zero =>
    intro S hS _ _
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst h0
    have hval : validOn E (∅ : Finset (Fin n)) = {fun _ => 0} := by
      ext z
      simp only [validOn, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
        not_false_eq_true, forall_true_left, false_implies, implies_true, and_true,
        true_and, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [hval]
    simp
  | succ N ih =>
    intro S hS hclosed hdeg
    by_cases hS_empty : S = ∅
    · subst hS_empty
      have hval : validOn E (∅ : Finset (Fin n)) = {fun _ => 0} := by
        ext z
        simp only [validOn, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
          not_false_eq_true, forall_true_left, false_implies, implies_true, and_true,
          true_and, Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h i => by rw [h]⟩
      rw [hval]
      simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨b, hbS, hab⟩ := hdeg a ha
      let c : Fin n := if ∃ b' ∈ S, b' ≠ b ∧ (a, b') ∈ E then a else b
      have hcS : c ∈ S := by
        dsimp [c]
        split_ifs <;> assumption
      let L : Finset (Fin n) := S.filter (fun v => (c, v) ∈ E)
      have hcL : c ∉ L := fun h => (hsym _ (Finset.mem_filter.mp h).2).2 rfl
      have hLne : L.Nonempty := by
        dsimp [L, c]
        split_ifs with h
        · exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hab⟩⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨ha, (hsym _ hab).1⟩⟩
      have hE_only : ∀ u ∈ insert c L, ∀ v ∈ insert c L, (u, v) ∈ E → u = c ∨ v = c := by
        intro u hu v hv huv
        by_contra hneither
        push_neg at hneither
        have huL : u ∈ L := (Finset.mem_insert.mp hu).resolve_left hneither.1
        have hvL : v ∈ L := (Finset.mem_insert.mp hv).resolve_left hneither.2
        have hcu : (c, u) ∈ E := (Finset.mem_filter.mp huL).2
        rcases hstar c u hcu with hdegc | hdegu
        · have hcu_eq : ∀ w, (c, w) ∈ E → w = u := hdegc
          dsimp [c] at hcu_eq hcu L
          split_ifs at hcu_eq hcu L with h2
          · rcases h2 with ⟨b', _, hb'ne, hab'⟩
            have h1 := hcu_eq b hab
            have h2' := hcu_eq b' hab'
            exact hb'ne (h2'.trans h1.symm)
          · have hc_eq : c = b := by
              dsimp [c]
              exact if_neg h2
            have hau : a = u := hcu_eq a (hsym _ hab).1
            have hvc : (a, v) ∈ E := hau ▸ huv
            have hv_eq : v = b := by
              by_contra hvb
              exact h2 ⟨v, (Finset.mem_filter.mp hvL).1, hvb, hvc⟩
            exact hneither.2 (hv_eq.trans hc_eq.symm)
        · exact hneither.2 (hdegu v huv)
      let star := insert c L
      have hstar_sub : star ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxL
        · exact hcS
        · exact (Finset.mem_filter.mp hxL).1
      have hstar_closed : ∀ u ∈ star, ∀ v, (u, v) ∈ E → v ∈ star := by
        intro u hu v huv
        rcases Finset.mem_insert.mp hu with rfl | huL
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hclosed c hcS v huv, huv⟩)
        · have hcu : (c, u) ∈ E := (Finset.mem_filter.mp huL).2
          rcases hstar c u hcu with hdegc | hdegu
          · dsimp [c] at hdegc hcu L
            split_ifs at hdegc hcu L with h2
            · rcases h2 with ⟨b', _, hb'ne, hab'⟩
              have hb1 := hdegc b hab
              have hb2 := hdegc b' hab'
              exact False.elim (hb'ne (hb2.trans hb1.symm))
            · have hc_eq : c = b := by
                dsimp [c]
                exact if_neg h2
              have hau : a = u := hdegc a (hsym _ hab).1
              have hav : (a, v) ∈ E := hau ▸ huv
              have hvS : v ∈ S := hclosed a ha v hav
              by_cases hvb : v = b
              · rw [hvb, ← hc_eq]; exact Finset.mem_insert_self c L
              · exact False.elim (h2 ⟨v, hvS, hvb, hav⟩)
          · have hvc : v = c := hdegu v huv
            subst hvc
            exact Finset.mem_insert_self c L
      let S' := S \ star
      have hS_union : star ∪ S' = S := Finset.union_sdiff_of_subset hstar_sub
      have hdisj : Disjoint star S' := disjoint_sdiff_self_right
      have hS'_closed : ∀ u ∈ S', ∀ v, (u, v) ∈ E → v ∈ S' := by
        intro u hu v huv
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨hclosed u hu.1 v huv, fun hv_star => ?_⟩
        have hu_star : u ∈ star := hstar_closed v hv_star u (hsym _ huv).1
        exact hu.2 hu_star
      have hS'_deg : ∀ u ∈ S', ∃ v ∈ S', (u, v) ∈ E := by
        intro u hu
        obtain ⟨v, _, huv⟩ := hdeg u (Finset.mem_sdiff.mp hu).1
        exact ⟨v, hS'_closed u hu v huv, huv⟩
      have hS'_card : S'.card ≤ N := by
        have hsum : star.card + S'.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hS_union]
        have hpos : 1 ≤ star.card := Finset.card_pos.mpr ⟨c, Finset.mem_insert_self c L⟩
        omega
      have hih := ih S' hS'_card hS'_closed hS'_deg
      have hstar_bd : (validOn E star).sum (fun z => star.prod (fun i => muWeight (z i))) ≤
          (3 : ℚ) ^ star.card :=
        validOn_star_bound E hsym c L hcL hLne
          (fun v hv => (Finset.mem_filter.mp hv).2) hE_only
      have hfact : (validOn E S).sum (fun z => S.prod (fun i => muWeight (z i))) =
          (validOn E star).sum (fun z => star.prod (fun i => muWeight (z i))) *
          (validOn E S').sum (fun z => S'.prod (fun i => muWeight (z i))) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij'
          (fun p _ => fun i => if i ∈ star then p.1 i else p.2 i)
          (fun z _ => (fun i => if i ∈ star then z i else 0, fun i => if i ∈ S' then z i else 0))
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product] at hp
          have hp1 := (Finset.mem_filter.mp hp.1).2
          have hp2 := (Finset.mem_filter.mp hp.2).2
          simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            have his : i ∉ star := fun h => hi (hstar_sub h)
            have his' : i ∉ S' := fun h => hi (Finset.sdiff_subset h)
            simp [his, hp2.1 i his']
          · intro u hu v hv huv
            by_cases hus : u ∈ star
            · have hvs : v ∈ star := hstar_closed u hus v huv
              simp only [hus, hvs, ↓reduceIte]
              exact hp1.2 u hus v hvs huv
            · have huS' : u ∈ S' := Finset.mem_sdiff.mpr ⟨hu, hus⟩
              have hvS' : v ∈ S' := hS'_closed u huS' v huv
              have hvs : v ∉ star := (Finset.mem_sdiff.mp hvS').2
              simp only [hus, hvs, ↓reduceIte]
              exact hp2.2 u huS' v hvS' huv
        · intro z hz
          simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rw [Finset.mem_product]
          refine ⟨?_, ?_⟩
          · simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => by simp [hi], fun u hu v hv huv => ?_⟩
            simp only [hu, hv, ↓reduceIte]
            exact hz.2 u (hstar_sub hu) v (hstar_sub hv) huv
          · simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hi => by simp [hi], fun u hu v hv huv => ?_⟩
            simp only [hu, hv, ↓reduceIte]
            exact hz.2 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv
        · intro p hp
          rw [Finset.mem_product] at hp
          have hp1 := (Finset.mem_filter.mp hp.1).2
          have hp2 := (Finset.mem_filter.mp hp.2).2
          refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))
          · by_cases his : i ∈ star
            · simp [his]
            · simp [his, hp1.1 i his]
          · by_cases hiS' : i ∈ S'
            · have his : i ∉ star := (Finset.mem_sdiff.mp hiS').2
              simp [his, hiS']
            · by_cases his : i ∈ star
              · simp [hiS', his, (hp2.1 i hiS').symm]
              · simp [hiS', his, (hp2.1 i hiS').symm]
        · intro z hz
          simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          ext i
          by_cases his : i ∈ star
          · simp [his]
          · by_cases hiS' : i ∈ S'
            · simp [his, hiS']
            · have hiS : i ∉ S := fun h => hiS' (Finset.mem_sdiff.mpr ⟨h, his⟩)
              simp [his, hiS', hz.1 i hiS]
        · intro p _
          rw [← hS_union, Finset.prod_union hdisj]
          congr 1
          · refine Finset.prod_congr rfl (fun i hi => by simp [hi])
          · refine Finset.prod_congr rfl (fun i hi => ?_)
            have hni : i ∉ star := Finset.disjoint_right.mp hdisj hi
            simp [hni]
      rw [hfact]
      have hcard_eq : star.card + S'.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hS_union]
      rw [← hcard_eq, pow_add]
      exact mul_le_mul hstar_bd hih
        (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => muWeight_nonneg _)))
        (by positivity)

noncomputable def scorePoly {n : ℕ} (G : SimpleGraph (Fin n)) : ℚ[X] :=
  ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
    (Finset.univ : Finset (Fin n)).prod (fun i => 1 + C (gWeight (z i)) * X))

lemma scorePoly_eval {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℚ) :
    (scorePoly G).eval r = graphScore G r := by
  unfold scorePoly graphScore
  rw [poly_eval_finset_sum]
  refine Finset.sum_congr (by ext z; simp) (fun z _ => ?_)
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, gWeight]
  by_cases hz0 : z i = 0 <;> simp [gWeight, hz0] <;> ring

lemma scorePoly_natDegree_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).natDegree ≤ n := by
  unfold scorePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun z _ => ?_)
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc
    (Finset.univ : Finset (Fin n)).sum (fun i => ((1 : ℚ[X]) + C (gWeight (z i)) * X).natDegree)
      ≤ (Finset.univ : Finset (Fin n)).sum (fun _ : Fin n => (1 : ℕ)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le.trans (by simp))
    _ = n := by simp

lemma scorePoly_coeff_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).coeff 1 = 0 := by
  let valid := (Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)
  have hcoeff : (scorePoly G).coeff 1 = valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i))) := by
    unfold scorePoly
    rw [poly_coeff_finset_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    exact prod_one_add_C_mul_X_coeff_one Finset.univ (fun i => gWeight (z i))
  have hshift_eq : ∀ t : Fin 3,
      valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i + t))) =
      valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i))) := by
    intro t
    refine Finset.sum_bij'
      (fun z _ => fun i => z i + t)
      (fun z _ => fun i => z i - t)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro i j hij h
      exact hz i j hij (add_right_cancel h)
    · intro z hz
      simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro i j hij h
      exact hz i j hij (by simpa using congrArg (· + t) h)
    · intro z _
      ext i
      simp
    · intro z _
      ext i
      simp
    · intro z _
      rfl
  have h3 : (3 : ℚ) * (scorePoly G).coeff 1 = 0 := by
    rw [hcoeff]
    have hsum3 : (3 : ℚ) * valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i))) =
        valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i))) +
        valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i + 1))) +
        valid.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => gWeight (z i + 2))) := by
      rw [hshift_eq 1, hshift_eq 2]
      ring
    rw [hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact gWeight_sum_three (z i)
  linarith

lemma scorePoly_norm_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    polyAbsNorm (1 / 10 : ℚ) (scorePoly G) ≤ (3 : ℚ) ^ n := by
  let EG : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  let noniso : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, G.Adj i j)
  let iso : Finset (Fin n) := Finset.univ \ noniso
  have hdisj : Disjoint iso noniso := disjoint_sdiff_self_left
  have hunion : iso ∪ noniso = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hscore_fact : scorePoly G =
      C ((3 : ℚ) ^ iso.card) *
      (validOn EG noniso).sum (fun z => noniso.prod (fun i => 1 + C (gWeight (z i)) * X)) := by
    let Ziso := (Finset.univ : Finset (Fin n → Fin 3)).filter (fun z => ∀ i ∉ iso, z i = 0)
    have hiso_val : Ziso.sum (fun z => iso.prod (fun i => 1 + C (gWeight (z i)) * X)) =
        C ((3 : ℚ) ^ iso.card) := by
      dsimp [Ziso]
      rw [prod_zero_outside_split iso (fun c => (1 : ℚ[X]) + C (gWeight c) * X)]
      have h3 : (Finset.univ : Finset (Fin 3)).sum (fun c => (1 : ℚ[X]) + C (gWeight c) * X) = C 3 := by
        rw [Fin.sum_univ_three]
        simp only [gWeight]
        norm_num
        have hc2 : C (2 : ℚ) = 2 := map_ofNat C 2
        have hc3 : C (3 : ℚ) = 3 := map_ofNat C 3
        rw [hc2, hc3]
        ring
      rw [h3, Finset.prod_const, ← map_pow C 3 iso.card]
    rw [← hiso_val, Finset.sum_mul_sum, ← Finset.sum_product']
    unfold scorePoly
    symm
    refine Finset.sum_bij'
      (fun p _ => fun i => if i ∈ iso then p.1 i else p.2 i)
      (fun z _ => (fun i => if i ∈ iso then z i else 0, fun i => if i ∈ noniso then z i else 0))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      have hp1 := (Finset.mem_filter.mp hp.1).2
      have hp2 := (Finset.mem_filter.mp hp.2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      have hi_ni : i ∈ noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
      have hj_ni : j ∈ noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, G.adj_symm hij⟩⟩
      have hi_niso : i ∉ iso := Finset.disjoint_right.mp hdisj hi_ni
      have hj_niso : j ∉ iso := Finset.disjoint_right.mp hdisj hj_ni
      simp only [hi_niso, hj_niso, ↓reduceIte]
      exact hp2.2 i hi_ni j hj_ni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
      simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => by simp [hi], fun u _ v _ huv => ?_⟩
      simp only [EG, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hu_ni : u ∈ noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, huv⟩⟩
      have hv_ni : v ∈ noniso := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, G.adj_symm huv⟩⟩
      simp only [hu_ni, hv_ni, ↓reduceIte]
      exact hz u v huv
    · intro p hp
      rw [Finset.mem_product] at hp
      have hp1 := (Finset.mem_filter.mp hp.1).2
      have hp2 := (Finset.mem_filter.mp hp.2).2
      refine Prod.ext (funext (fun i => ?_)) (funext (fun i => ?_))
      · by_cases hi : i ∈ iso
        · simp [hi]
        · simp [hi, hp1 i hi]
      · by_cases hi_ni : i ∈ noniso
        · have hi_niso : i ∉ iso := Finset.disjoint_right.mp hdisj hi_ni
          simp [hi_niso, hi_ni]
        · have hi_iso : i ∈ iso := by
            have : i ∈ iso ∪ noniso := hunion.symm ▸ Finset.mem_univ i
            exact (Finset.mem_union.mp this).resolve_right hi_ni
          simp [hi_iso, hi_ni, hp2.1 i hi_ni]
    · intro z _
      ext i
      by_cases hi : i ∈ iso
      · simp [hi]
      · have hi_ni : i ∈ noniso := by
          have : i ∈ iso ∪ noniso := hunion.symm ▸ Finset.mem_univ i
          exact (Finset.mem_union.mp this).resolve_left hi
        simp [hi, hi_ni]
    · intro p _
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => by simp [hi])
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hni : i ∉ iso := Finset.disjoint_right.mp hdisj hi
        simp [hni]
  have hnorm_split : polyAbsNorm (1 / 10 : ℚ) (scorePoly G) ≤
      (3 : ℚ) ^ iso.card * (validOn EG noniso).sum (fun z => noniso.prod (fun i => muWeight (z i))) := by
    rw [hscore_fact]
    refine (polyAbsNorm_mul_le (by norm_num) _ _).trans ?_
    rw [polyAbsNorm_C, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (polyAbsNorm_sum_le (by norm_num) _ _).trans ?_
    refine Finset.sum_le_sum (fun z _ => ?_)
    refine (polyAbsNorm_prod_le (by norm_num) _ _).trans ?_
    refine Finset.prod_le_prod₀ (fun _ _ => polyAbsNorm_nonneg (by norm_num) _) (fun i _ => ?_)
    have h1 := polyAbsNorm_C_add_C_mul_X (by norm_num : (0 : ℚ) ≤ 1 / 10) 1 (gWeight (z i))
    rw [Polynomial.C_1, abs_one, one_add_abs_gWeight_div_ten] at h1
    simpa using h1
  let cands : Finset (Finset (Fin n × Fin n)) :=
    EG.powerset.filter (fun E =>
      (∀ p ∈ E, (p.2, p.1) ∈ E ∧ p.1 ≠ p.2) ∧ ∀ v ∈ noniso, ∃ w, (v, w) ∈ E)
  have hEG_mem : EG ∈ cands := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.refl _, ?_, ?_⟩
    · intro p hp
      simp only [EG, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨G.adj_symm hp, G.ne_of_adj hp⟩
    · intro v hv
      simp only [noniso, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨w, hvw⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  obtain ⟨Emin, hEmin_mem, hEmin_min⟩ := Finset.exists_min_image cands Finset.card ⟨EG, hEG_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hEmin_mem
  have hEmin_sub : Emin ⊆ EG := hEmin_mem.1
  have hEmin_sym : ∀ p ∈ Emin, (p.2, p.1) ∈ Emin ∧ p.1 ≠ p.2 := hEmin_mem.2.1
  have hEmin_cov : ∀ v ∈ noniso, ∃ w, (v, w) ∈ Emin := hEmin_mem.2.2
  have hEmin_star : ∀ u v, (u, v) ∈ Emin →
      (∀ w, (u, w) ∈ Emin → w = v) ∨ (∀ w, (v, w) ∈ Emin → w = u) := by
    intro u v huv
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨⟨u', hu', hu'ne⟩, ⟨v', hv', hv'ne⟩⟩
    let E' := (Emin.erase (v, u)).erase (u, v)
    have hE'_mem : E' ∈ cands := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hEmin_sub), ?_, ?_⟩
      · intro p hp
        have hp1 := Finset.mem_erase.mp hp
        have hp2 := Finset.mem_erase.mp hp1.2
        have hsym_p := hEmin_sym p hp2.2
        refine ⟨?_, hsym_p.2⟩
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h => hp2.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
          fun h => hp1.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), hsym_p.1⟩
      · intro w hw
        by_cases hwu : w = u
        · subst hwu
          refine ⟨u', ?_⟩
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨fun h => hu'ne (congrArg Prod.snd h),
            fun h => (hEmin_sym _ huv).2 (congrArg Prod.fst h), hu'⟩
        · by_cases hwv : w = v
          · subst hwv
            refine ⟨v', ?_⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨fun h => (hEmin_sym _ huv).2 (congrArg Prod.fst h).symm,
              fun h => hv'ne (congrArg Prod.snd h), hv'⟩
          · obtain ⟨z, hwz⟩ := hEmin_cov w hw
            refine ⟨z, ?_⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨fun h => hwu (congrArg Prod.fst h), fun h => hwv (congrArg Prod.fst h), hwz⟩
    have hcard_lt : E'.card < Emin.card := by
      have hv_mem : (v, u) ∈ Emin := (hEmin_sym _ huv).1
      have huv_mem' : (u, v) ∈ Emin.erase (v, u) :=
        Finset.mem_erase.mpr ⟨fun h => (hEmin_sym _ huv).2 (congrArg Prod.fst h), huv⟩
      have hc1 : E'.card < (Emin.erase (v, u)).card := Finset.card_erase_lt_of_mem huv_mem'
      have hc2 : (Emin.erase (v, u)).card < Emin.card := Finset.card_erase_lt_of_mem hv_mem
      omega
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (hEmin_min E' hE'_mem) hcard_lt)
  have hvalid_sub : validOn EG noniso ⊆ validOn Emin noniso := by
    intro z hz
    simp only [validOn, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, fun u hu v hv huv => hz.2 u hu v hv (hEmin_sub huv)⟩
  have hsum_le : (validOn EG noniso).sum (fun z => noniso.prod (fun i => muWeight (z i))) ≤
      (validOn Emin noniso).sum (fun z => noniso.prod (fun i => muWeight (z i))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hvalid_sub
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => muWeight_nonneg _))
  have hnoniso_closed : ∀ u ∈ noniso, ∀ v, (u, v) ∈ Emin → v ∈ noniso := by
    intro u _ v huv
    have hG := hEmin_sub huv
    simp only [EG, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, G.adj_symm hG⟩⟩
  have hnoniso_deg : ∀ u ∈ noniso, ∃ v ∈ noniso, (u, v) ∈ Emin := by
    intro u hu
    obtain ⟨v, huv⟩ := hEmin_cov u hu
    exact ⟨v, hnoniso_closed u hu v huv, huv⟩
  have hnoniso_bd := validOn_Emin_bound Emin hEmin_sym hEmin_star noniso.card noniso le_rfl
    hnoniso_closed hnoniso_deg
  have hcard_eq : iso.card + noniso.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  calc
    polyAbsNorm (1 / 10 : ℚ) (scorePoly G)
      ≤ (3 : ℚ) ^ iso.card * (validOn EG noniso).sum (fun z => noniso.prod (fun i => muWeight (z i))) :=
        hnorm_split
    _ ≤ (3 : ℚ) ^ iso.card * (validOn Emin noniso).sum (fun z => noniso.prod (fun i => muWeight (z i))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (3 : ℚ) ^ iso.card * (3 : ℚ) ^ noniso.card :=
        mul_le_mul_of_nonneg_left hnoniso_bd (by positivity)
    _ = (3 : ℚ) ^ n := by
        rw [← pow_add, hcard_eq]

lemma lower_bound_proof {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (l : Fin k → ℕ) (top : Fin k) (hinj : Function.Injective l)
    (hb : ∀ i, 5 ≤ l i ∧ l i ≤ l top)
    (e : ℚ) (he0 : 0 ≤ e) (he3 : e ≤ (3 : ℚ) ^ n)
    (w : Fin k → ℚ) (t : ℚ)
    (ht : ∀ G : SimpleGraph (Fin n), graphTests G →
      ∀ z : Fin k → ℚ, (∀ i, |z i - graphScore G ((-(1 : ℚ) / 2) ^ (l i))| ≤ e) →
        |(Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - graphScore G 0| ≤ t) :
    e ≤ t ∧ (3 : ℚ) ^ n ≤ t * 5 * 3 ^ k * 2 ^ ((Finset.univ : Finset (Fin k)).sum l + l top) := by
  let x : Fin k → ℚ := fun i => (-(1 : ℚ) / 2) ^ (l i)
  let S : ℕ := (Finset.univ : Finset (Fin k)).sum l + l top
  have he_le : e ≤ t := by
    let W : ℚ := (Finset.univ : Finset (Fin k)).sum w
    let L1 : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i => |w i|)
    let bias : ℚ := (W - 1) * (3 : ℚ) ^ n
    let sgnBias : ℚ := if 0 ≤ bias then 1 else -1
    let z : Fin k → ℚ := fun i => (3 : ℚ) ^ n + sgnBias * (if 0 ≤ w i then 1 else -1) * e
    have hz : ∀ i, |z i - graphScore (⊥ : SimpleGraph (Fin n)) (x i)| ≤ e := by
      intro i
      rw [graphScore_bot_fin]
      simp only [z, add_sub_cancel_left, abs_mul]
      have hs1 : |sgnBias| = 1 := by dsimp [sgnBias]; split_ifs <;> norm_num
      have hs2 : |(if 0 ≤ w i then (1 : ℚ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hs1, hs2, one_mul, one_mul, abs_of_nonneg he0]
    have hbot := ht (⊥ : SimpleGraph (Fin n)) graphTests_bot z hz
    rw [graphScore_bot_fin] at hbot
    have hsum : (Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - (3 : ℚ) ^ n =
        bias + sgnBias * e * L1 := by
      simp only [z, mul_add, Finset.sum_add_distrib]
      have h1 : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (3 : ℚ) ^ n) - (3 : ℚ) ^ n = bias := by
        rw [← Finset.sum_mul]
        dsimp [bias, W]
        ring
      have h2 : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (sgnBias * (if 0 ≤ w i then 1 else -1) * e)) =
          sgnBias * e * L1 := by
        have heq : ∀ i : Fin k, w i * (sgnBias * (if 0 ≤ w i then (1 : ℚ) else -1) * e) =
            sgnBias * e * |w i| := by
          intro i
          by_cases hw : 0 ≤ w i
          · simp [hw, abs_of_nonneg hw]; ring
          · push_neg at hw
            simp [not_le_of_gt hw, abs_of_neg hw]; ring
        simp_rw [heq, ← Finset.mul_sum]
        rfl
      linarith
    rw [hsum] at hbot
    have hlow : |bias| + e * L1 ≤ t := by
      by_cases hbn : 0 ≤ bias
      · have hs : sgnBias = 1 := if_pos hbn
        rw [hs, one_mul] at hbot
        rw [abs_of_nonneg hbn]
        exact (le_abs_self _).trans hbot
      · push_neg at hbn
        have hs : sgnBias = -1 := if_neg hbn.not_ge
        rw [hs, neg_one_mul] at hbot
        rw [abs_of_neg hbn]
        have hneg : bias + -e * L1 = -(-bias + e * L1) := by ring
        rw [hneg, abs_neg, abs_of_nonneg (by
          have hL1_nonneg : 0 ≤ e * L1 := mul_nonneg he0 (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          linarith)] at hbot
        exact hbot
    by_cases hL1 : 1 ≤ L1
    · calc
        e = e * 1 := (mul_one e).symm
        _ ≤ e * L1 := mul_le_mul_of_nonneg_left hL1 he0
        _ ≤ |bias| + e * L1 := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ t := hlow
    · push_neg at hL1
      have hW_abs : 1 - L1 ≤ |W - 1| := by
        have hW_le : W ≤ L1 := by
          calc
            W ≤ |W| := le_abs_self W
            _ ≤ L1 := Finset.abs_sum_le_sum_abs _ _
        calc
          1 - L1 ≤ 1 - W := by linarith
          _ = -(W - 1) := by ring
          _ ≤ |W - 1| := neg_le_abs (W - 1)
      have hbias_ge : e * (1 - L1) ≤ |bias| := by
        dsimp [bias]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ n)]
        calc
          e * (1 - L1) ≤ (3 : ℚ) ^ n * (1 - L1) :=
            mul_le_mul_of_nonneg_right he3 (by linarith)
          _ ≤ (3 : ℚ) ^ n * |W - 1| :=
            mul_le_mul_of_nonneg_left hW_abs (by positivity)
          _ = |W - 1| * (3 : ℚ) ^ n := mul_comm _ _
      linarith
  have ht0 : 0 ≤ t := he0.trans he_le
  let Lam : ℚ[X] → ℚ := fun P =>
    (Finset.univ : Finset (Fin k)).sum (fun i => w i * P.eval (x i)) - P.eval 0
  have hLam_add : ∀ P Q : ℚ[X], Lam (P + Q) = Lam P + Lam Q := by
    intro P Q
    simp only [Lam, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
    ring
  have hLam_sub : ∀ P Q : ℚ[X], Lam (P - Q) = Lam P - Lam Q := by
    intro P Q
    simp only [Lam, Polynomial.eval_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hLam_C_mul : ∀ (c : ℚ) (P : ℚ[X]), Lam (C c * P) = c * Lam P := by
    intro c P
    simp only [Lam, Polynomial.eval_mul, Polynomial.eval_C]
    have heq : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (c * P.eval (x i))) =
        c * (Finset.univ : Finset (Fin k)).sum (fun i => w i * P.eval (x i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    ring
  have hLam_sum : ∀ {ι : Type} (A : Finset ι) (f : ι → ℚ[X]),
      Lam (A.sum f) = A.sum (fun i => Lam (f i)) := by
    intro ι A f
    induction A using Finset.induction with
    | empty => simp [Lam]
    | @insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hLam_add, ih]
  let Q2 : ℚ[X] := 1 - X ^ 2
  let Q3 : ℚ[X] := 1 - 3 * X ^ 2 + 2 * X ^ 3
  have hLam_Q2 : ∀ b : ℕ, 2 * b ≤ n → |Lam (Q2 ^ b)| ≤ (3 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
    intro b hb2
    obtain ⟨G, hGtests, hGscore⟩ := exists_testGraph_even n b hb2
    have hz : ∀ i, |graphScore G (x i) - graphScore G (x i)| ≤ e := fun i => by
      simp [he0]
    have hok := ht G hGtests (fun i => graphScore G (x i)) hz
    simp only [hGscore] at hok
    have hLam_eq : Lam (Q2 ^ b) =
        ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b)⁻¹ *
          ((Finset.univ : Finset (Fin k)).sum (fun i => w i * ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b * (1 - (x i) ^ 2) ^ b)) -
            (3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b * (1 - (0 : ℚ) ^ 2) ^ b) := by
      have heval : ∀ r : ℚ, (Q2 ^ b).eval r = (1 - r ^ 2) ^ b := fun r => by simp [Q2]
      dsimp [Lam]
      simp only [heval]
      have hne : ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b) ≠ 0 := by positivity
      have hfactor : (Finset.univ : Finset (Fin k)).sum (fun i => w i * ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b * (1 - x i ^ 2) ^ b)) =
          ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b) * (Finset.univ : Finset (Fin k)).sum (fun i => w i * (1 - x i ^ 2) ^ b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hfactor]
      field_simp [hne]
    rw [hLam_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc
      ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b)⁻¹ * _
        ≤ ((3 : ℚ) ^ n * (2 / 3 : ℚ) ^ b)⁻¹ * t :=
          mul_le_mul_of_nonneg_left hok (by positivity)
      _ = (3 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
          rw [mul_inv, ← inv_pow (2 / 3 : ℚ) b]
          have : ((2 / 3 : ℚ)⁻¹) = 3 / 2 := by norm_num
          rw [this, div_eq_mul_inv]
          ring
  have hLam_Q3 : ∀ b : ℕ, 3 + 2 * b ≤ n →
      |Lam (Q3 * Q2 ^ b)| ≤ (9 / 2 : ℚ) * (3 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
    intro b hb3
    obtain ⟨G, hGtests, hGscore⟩ := exists_testGraph_odd n b hb3
    have hz : ∀ i, |graphScore G (x i) - graphScore G (x i)| ≤ e := fun i => by
      simp [he0]
    have hok := ht G hGtests (fun i => graphScore G (x i)) hz
    simp only [hGscore] at hok
    have heval : ∀ r : ℚ, (Q3 * Q2 ^ b).eval r = (1 - 3 * r ^ 2 + 2 * r ^ 3) * (1 - r ^ 2) ^ b := fun r => by
      simp [Q3, Q2]
    have hLam_eq : Lam (Q3 * Q2 ^ b) =
        ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b)⁻¹ *
          ((Finset.univ : Finset (Fin k)).sum (fun i => w i *
            ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b * (1 - 3 * x i ^ 2 + 2 * x i ^ 3) * (1 - x i ^ 2) ^ b)) -
            (3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b * (1 - 3 * 0 ^ 2 + 2 * 0 ^ 3) * (1 - 0 ^ 2) ^ b) := by
      dsimp [Lam]
      simp only [heval]
      have hne : ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b) ≠ 0 := by positivity
      have hfactor : (Finset.univ : Finset (Fin k)).sum (fun i => w i *
          ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b * (1 - 3 * x i ^ 2 + 2 * x i ^ 3) * (1 - x i ^ 2) ^ b)) =
          ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b) *
            (Finset.univ : Finset (Fin k)).sum (fun i => w i * ((1 - 3 * x i ^ 2 + 2 * x i ^ 3) * (1 - x i ^ 2) ^ b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have h0a : (1 - 3 * (0 : ℚ) ^ 2 + 2 * (0 : ℚ) ^ 3) = 1 := by norm_num
      have h0b : (1 - (0 : ℚ) ^ 2) ^ b = 1 := by norm_num
      rw [hfactor, h0a, h0b, mul_one, mul_one, mul_one]
      field_simp [hne]
      ring
    rw [hLam_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc
      ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b)⁻¹ * _
        ≤ ((3 : ℚ) ^ n * (2 / 9 : ℚ) * (2 / 3 : ℚ) ^ b)⁻¹ * t :=
          mul_le_mul_of_nonneg_left hok (by positivity)
      _ = (9 / 2 : ℚ) * (3 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
          rw [mul_inv, mul_inv, ← inv_pow (2 / 3 : ℚ) b]
          have h23 : (2 / 3 : ℚ)⁻¹ = 3 / 2 := by norm_num
          have h29 : (2 / 9 : ℚ)⁻¹ = 9 / 2 := by norm_num
          rw [h23, h29]
          ring
  have hLam_even_exact : ∀ m : ℕ, 2 * m ≤ n →
      |Lam (X ^ (2 * m))| ≤ (5 / 2 : ℚ) ^ m * (t / (3 : ℚ) ^ n) := by
    intro m hm2
    rw [pow_two_mul_eq_sum_Q2 m, hLam_sum (Finset.range (m + 1))]
    calc
      |(Finset.range (m + 1)).sum (fun j => Lam (C ((-1 : ℚ) ^ j * (m.choose j : ℚ)) * Q2 ^ j))|
        ≤ (Finset.range (m + 1)).sum (fun j => |Lam (C ((-1 : ℚ) ^ j * (m.choose j : ℚ)) * Q2 ^ j)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.range (m + 1)).sum (fun j => (m.choose j : ℚ) * ((3 / 2 : ℚ) ^ j * (t / (3 : ℚ) ^ n))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [hLam_C_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hj2 : 2 * j ≤ n := by
            have := Finset.mem_range.mp hj
            omega
          exact mul_le_mul_of_nonneg_left (hLam_Q2 j hj2) (Nat.cast_nonneg _)
      _ = ((Finset.range (m + 1)).sum (fun j => (m.choose j : ℚ) * (3 / 2 : ℚ) ^ j)) * (t / (3 : ℚ) ^ n) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ = (5 / 2 : ℚ) ^ m * (t / (3 : ℚ) ^ n) := by
          have hadd : (5 / 2 : ℚ) ^ m = ((3 / 2 : ℚ) + 1) ^ m := by norm_num
          rw [hadd, add_pow]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => by ring)
  have hLam_even : ∀ b : ℕ, 2 * b ≤ k + 1 → |Lam (X ^ (2 * b))| ≤ 2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n) := by
    intro b hb2
    refine (hLam_even_exact b (hb2.trans (by omega))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ht0 (by positivity))
    calc
      (5 / 2 : ℚ) ^ b ≤ (4 : ℚ) ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
      _ = (2 : ℚ) ^ (2 * b) := by rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ (2 : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hb2
      _ = 2 * (2 : ℚ) ^ k := by rw [pow_succ]; ring
  have hLam_odd : ∀ b : ℕ, 2 * b + 3 ≤ k + 1 →
      |Lam (X ^ (2 * b + 3))| ≤ 2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n) := by
    intro b hb3
    have hpoly : (X : ℚ[X]) ^ (2 * b + 3) =
        C (1 / 2 : ℚ) * (Q3 * X ^ (2 * b)) - C (1 / 2 : ℚ) * X ^ (2 * b) +
          C (3 / 2 : ℚ) * X ^ (2 * (b + 1)) := by
      have h12 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
        rw [← map_ofNat C 2, ← Polynomial.C_mul]
        norm_num
      have h32 : C (3 / 2 : ℚ) = C (1 / 2 : ℚ) * (3 : ℚ[X]) := by
        rw [← map_ofNat C 3, ← Polynomial.C_mul]
        norm_num
      dsimp [Q3]
      symm
      calc
        C (1 / 2 : ℚ) * ((1 - 3 * X ^ 2 + 2 * X ^ 3) * X ^ (2 * b)) -
            C (1 / 2 : ℚ) * X ^ (2 * b) + C (3 / 2 : ℚ) * X ^ (2 * (b + 1))
          = C (1 / 2 : ℚ) * ((1 - 3 * X ^ 2 + 2 * X ^ 3) * X ^ (2 * b) -
              X ^ (2 * b) + 3 * X ^ (2 * (b + 1))) := by
              rw [h32]
              ring
        _ = C (1 / 2 : ℚ) * 2 * X ^ (2 * b + 3) := by ring
        _ = X ^ (2 * b + 3) := by rw [h12, one_mul]
    rw [hpoly, hLam_add, hLam_sub, hLam_C_mul, hLam_C_mul, hLam_C_mul]
    have hq3_mul : Q3 * (X : ℚ[X]) ^ (2 * b) =
        (Finset.range (b + 1)).sum (fun j =>
          C ((-1 : ℚ) ^ j * (b.choose j : ℚ)) * (Q3 * Q2 ^ j)) := by
      rw [pow_two_mul_eq_sum_Q2 b, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hpart1 : |Lam (Q3 * X ^ (2 * b))| ≤ (9 / 2 : ℚ) * (5 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
      rw [hq3_mul, hLam_sum (Finset.range (b + 1))]
      calc
        |(Finset.range (b + 1)).sum (fun j => Lam (C ((-1 : ℚ) ^ j * (b.choose j : ℚ)) * (Q3 * Q2 ^ j)))|
          ≤ (Finset.range (b + 1)).sum (fun j => |Lam (C ((-1 : ℚ) ^ j * (b.choose j : ℚ)) * (Q3 * Q2 ^ j))|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.range (b + 1)).sum (fun j =>
              (b.choose j : ℚ) * ((9 / 2 : ℚ) * (3 / 2 : ℚ) ^ j * (t / (3 : ℚ) ^ n))) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [hLam_C_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _)]
            have hj3 : 3 + 2 * j ≤ n := by
              have := Finset.mem_range.mp hj
              omega
            exact mul_le_mul_of_nonneg_left (hLam_Q3 j hj3) (Nat.cast_nonneg _)
        _ = (9 / 2 : ℚ) * ((Finset.range (b + 1)).sum (fun j => (b.choose j : ℚ) * (3 / 2 : ℚ) ^ j)) *
              (t / (3 : ℚ) ^ n) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = (9 / 2 : ℚ) * (5 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
            have hadd : (5 / 2 : ℚ) ^ b = ((3 / 2 : ℚ) + 1) ^ b := by norm_num
            rw [hadd, add_pow]
            congr 2
            refine Finset.sum_congr rfl (fun j _ => by ring)
    have hpart2 := hLam_even_exact b (by omega)
    have hpart3 := hLam_even_exact (b + 1) (by omega)
    calc
      |(1 / 2 : ℚ) * Lam (Q3 * X ^ (2 * b)) - (1 / 2 : ℚ) * Lam (X ^ (2 * b)) +
          (3 / 2 : ℚ) * Lam (X ^ (2 * (b + 1)))|
        ≤ |(1 / 2 : ℚ) * Lam (Q3 * X ^ (2 * b)) - (1 / 2 : ℚ) * Lam (X ^ (2 * b))| +
            |(3 / 2 : ℚ) * Lam (X ^ (2 * (b + 1)))| := abs_add_le _ _
      _ ≤ (|(1 / 2 : ℚ) * Lam (Q3 * X ^ (2 * b))| + |(1 / 2 : ℚ) * Lam (X ^ (2 * b))|) +
            |(3 / 2 : ℚ) * Lam (X ^ (2 * (b + 1)))| := by
          gcongr; exact abs_sub _ _
      _ = (1 / 2 : ℚ) * |Lam (Q3 * X ^ (2 * b))| + (1 / 2 : ℚ) * |Lam (X ^ (2 * b))| +
            (3 / 2 : ℚ) * |Lam (X ^ (2 * (b + 1)))| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 2)]
      _ ≤ (1 / 2 : ℚ) * ((9 / 2 : ℚ) * (5 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n)) +
            (1 / 2 : ℚ) * ((5 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n)) +
            (3 / 2 : ℚ) * ((5 / 2 : ℚ) ^ (b + 1) * (t / (3 : ℚ) ^ n)) := by gcongr
      _ = (13 / 2 : ℚ) * (5 / 2 : ℚ) ^ b * (t / (3 : ℚ) ^ n) := by
          rw [pow_succ]; ring
      _ ≤ 2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ht0 (by positivity))
          have hk2 : 2 ≤ k := by omega
          calc
            (13 / 2 : ℚ) * (5 / 2 : ℚ) ^ b ≤ (13 / 2 : ℚ) * (4 : ℚ) ^ b :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) b) (by norm_num)
            _ = (13 / 2 : ℚ) * (2 : ℚ) ^ (2 * b) := by
              rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
            _ ≤ (13 / 2 : ℚ) * (2 : ℚ) ^ (k - 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
            _ = (13 / 8 : ℚ) * (2 : ℚ) ^ k := by
              have hkpow : (2 : ℚ) ^ k = (2 : ℚ) ^ 2 * (2 : ℚ) ^ (k - 2) := by
                rw [← pow_add, Nat.add_sub_cancel' hk2]
              rw [hkpow]
              ring
            _ ≤ 2 * (2 : ℚ) ^ k := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let s : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i => (x i)⁻¹)
  let V : ℚ[X] := (1 + C s * X) * (Finset.univ : Finset (Fin k)).prod (fun j => 1 - C (x j)⁻¹ * X)
  have hV_eval0 : V.eval 0 = 1 := by
    simp [V, Polynomial.eval_prod]
  have hV_evalx : ∀ i : Fin k, V.eval (x i) = 0 := by
    intro i
    simp only [V, Polynomial.eval_mul, Polynomial.eval_prod]
    have hzero : (Finset.univ : Finset (Fin k)).prod (fun j => (1 - C (x j)⁻¹ * X).eval (x i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hxne : x i ≠ 0 := pow_ne_zero _ (by norm_num)
      simp [hxne]
    rw [hzero, mul_zero]
  have hV_coeff1 : V.coeff 1 = 0 := by
    let F := (Finset.univ : Finset (Fin k)).prod (fun j => (1 : ℚ[X]) + C (-(x j)⁻¹) * X)
    have hVeq : V = (1 + C s * X) * F := by
      dsimp [V, F]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => by simp [sub_eq_add_neg])
    have hF0 : F.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact prod_one_add_C_mul_X_eval_zero Finset.univ (fun j => -(x j)⁻¹)
    have hF1 : F.coeff 1 = -s := by
      rw [prod_one_add_C_mul_X_coeff_one Finset.univ (fun j => -(x j)⁻¹), Finset.sum_neg_distrib]
    have hmul : ((1 : ℚ[X]) + C s * X) * F = F + C s * (X * F) := by ring
    rw [hVeq, hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hF0, hF1]
    ring
  have hV_deg : V.natDegree ≤ k + 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (1 + C s * X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le.trans (by simp))
    have h2 : ((Finset.univ : Finset (Fin k)).prod (fun j => 1 - C (x j)⁻¹ * X)).natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc
        (Finset.univ : Finset (Fin k)).sum (fun j => (1 - C (x j)⁻¹ * X).natDegree)
          ≤ (Finset.univ : Finset (Fin k)).sum (fun _ => 1) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_mul_le.trans (by simp))
        _ = k := by simp
    omega
  have hs_le : |s| ≤ 2 * (2 : ℚ) ^ (l top) := by
    have hsum_le : |s| ≤ (Finset.univ : Finset (Fin k)).sum (fun i => (2 : ℚ) ^ (l i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hxinv : |(x i)⁻¹| = (2 : ℚ) ^ (l i) := by
        simp only [x, ← inv_pow, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
        congr 1
        norm_num
      rw [hxinv]
    calc
      |s| ≤ (Finset.univ : Finset (Fin k)).sum (fun i => (2 : ℚ) ^ (l i)) := hsum_le
      _ ≤ (Finset.range (l top + 1)).sum (fun m => (2 : ℚ) ^ m) := by
          refine Finset.sum_le_sum_of_injOn l ?_ ?_ ?_ ?_
          · intro i _ j _ heq
            exact hinj heq
          · intro m hm
            rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (hb i).2
          · intro _ _
            exact le_rfl
          · intro _ _ _
            positivity
      _ = (2 : ℚ) ^ (l top + 1) - 1 := by
          rw [geom_sum_eq (by norm_num) (l top + 1)]
          ring
      _ ≤ 2 * (2 : ℚ) ^ (l top) := by
          rw [pow_succ]
          linarith
  have hV_norm : polyAbsNorm 1 V ≤ (65 / 32 : ℚ) * (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ S := by
    refine (polyAbsNorm_mul_le (by norm_num) _ _).trans ?_
    have h1 : polyAbsNorm 1 (1 + C s * X) ≤ (65 / 32 : ℚ) * (2 : ℚ) ^ (l top) := by
      have hp := polyAbsNorm_C_add_C_mul_X (by norm_num : (0 : ℚ) ≤ 1) 1 s
      rw [Polynomial.C_1, abs_one, mul_one] at hp
      have h32 : (32 : ℚ) ≤ (2 : ℚ) ^ (l top) := by
        calc
          (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
          _ ≤ (2 : ℚ) ^ (l top) := pow_le_pow_right₀ (by norm_num) (hb top).1
      linarith
    have h2 : polyAbsNorm 1 ((Finset.univ : Finset (Fin k)).prod (fun j => 1 - C (x j)⁻¹ * X)) ≤
        (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ ((Finset.univ : Finset (Fin k)).sum l) := by
      refine (polyAbsNorm_prod_le (by norm_num) _ _).trans ?_
      calc
        (Finset.univ : Finset (Fin k)).prod (fun j => polyAbsNorm 1 (1 - C (x j)⁻¹ * X))
          ≤ (Finset.univ : Finset (Fin k)).prod (fun j => (33 / 32 : ℚ) * (2 : ℚ) ^ (l j)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => polyAbsNorm_nonneg (by norm_num) _) (fun j _ => ?_)
            have hsub : 1 - C (x j)⁻¹ * X = C 1 + C (-(x j)⁻¹) * X := by
              rw [Polynomial.C_1, Polynomial.C_neg]
              ring
            rw [hsub]
            have hp := polyAbsNorm_C_add_C_mul_X (by norm_num : (0 : ℚ) ≤ 1) 1 (-(x j)⁻¹)
            rw [abs_one, mul_one, abs_neg] at hp
            have hxinv : |(x j)⁻¹| = (2 : ℚ) ^ (l j) := by
              simp only [x, ← inv_pow, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
              congr 1
              norm_num
            have h32 : (32 : ℚ) ≤ (2 : ℚ) ^ (l j) := by
              calc
                (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
                _ ≤ (2 : ℚ) ^ (l j) := pow_le_pow_right₀ (by norm_num) (hb j).1
            linarith
        _ = (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ ((Finset.univ : Finset (Fin k)).sum l) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
    calc
      polyAbsNorm 1 (1 + C s * X) *
          polyAbsNorm 1 ((Finset.univ : Finset (Fin k)).prod (fun j => 1 - C (x j)⁻¹ * X))
        ≤ ((65 / 32 : ℚ) * (2 : ℚ) ^ (l top)) *
            ((33 / 32 : ℚ) ^ k * (2 : ℚ) ^ ((Finset.univ : Finset (Fin k)).sum l)) :=
          mul_le_mul h1 h2 (polyAbsNorm_nonneg (by norm_num) _) (by positivity)
      _ = (65 / 32 : ℚ) * (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ S := by
          dsimp [S]
          rw [pow_add]
          ring
  have hLam_V : Lam V = -1 := by
    simp only [Lam, hV_eval0, hV_evalx, mul_zero, Finset.sum_const_zero, zero_sub]
  have h1_le : 1 ≤ |Lam V| := by rw [hLam_V]; norm_num
  have hLam_V_bound : |Lam V| ≤ polyAbsNorm 1 V * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n)) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' V (Nat.lt_succ_of_le hV_deg), hLam_sum (Finset.range (k + 2))]
    calc
      |(Finset.range (k + 2)).sum (fun m => Lam (C (V.coeff m) * X ^ m))|
        ≤ (Finset.range (k + 2)).sum (fun m => |Lam (C (V.coeff m) * X ^ m)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.range (k + 2)).sum (fun m => |V.coeff m| * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n))) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hm' : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [hLam_C_mul, abs_mul]
          by_cases hm1 : m = 1
          · rw [hm1, hV_coeff1, abs_zero, zero_mul]
            positivity
          · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rcases Nat.even_or_odd m with ⟨b, rfl⟩ | ⟨b, rfl⟩
            · rw [← two_mul] at hm' ⊢
              exact hLam_even b hm'
            · rcases b with _ | b
              · exact False.elim (hm1 rfl)
              · have hm_eq : 2 * (b + 1) + 1 = 2 * b + 3 := by omega
                rw [hm_eq] at hm' ⊢
                exact hLam_odd b hm'
      _ = ((Finset.range (k + 2)).sum (fun m => |V.coeff m|)) * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n)) := by
          rw [← Finset.sum_mul]
      _ = polyAbsNorm 1 V * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n)) := by
          rw [polyAbsNorm_eq_of_natDegree_le hV_deg]
          simp [one_pow]
  have hfinal : 1 ≤ t * 5 * 3 ^ k * 2 ^ S / (3 : ℚ) ^ n := by
    calc
      (1 : ℚ) ≤ |Lam V| := h1_le
      _ ≤ polyAbsNorm 1 V * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n)) := hLam_V_bound
      _ ≤ ((65 / 32 : ℚ) * (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ S) * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n)) :=
          mul_le_mul_of_nonneg_right hV_norm (by positivity)
      _ = t * ((65 / 16 : ℚ) * (33 / 16 : ℚ) ^ k) * (2 : ℚ) ^ S / (3 : ℚ) ^ n := by
          have : (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ k = (33 / 16 : ℚ) ^ k := by
            rw [← mul_pow]
            norm_num
          calc
            ((65 / 32 : ℚ) * (33 / 32 : ℚ) ^ k * (2 : ℚ) ^ S) * (2 * (2 : ℚ) ^ k * (t / (3 : ℚ) ^ n))
              = t * ((65 / 16 : ℚ) * ((33 / 32 : ℚ) ^ k * (2 : ℚ) ^ k)) * (2 : ℚ) ^ S / (3 : ℚ) ^ n := by ring
            _ = t * ((65 / 16 : ℚ) * (33 / 16 : ℚ) ^ k) * (2 : ℚ) ^ S / (3 : ℚ) ^ n := by rw [this]
      _ ≤ t * (5 * (3 : ℚ) ^ k) * (2 : ℚ) ^ S / (3 : ℚ) ^ n := by
          have h5 : (65 / 16 : ℚ) * (33 / 16 : ℚ) ^ k ≤ 5 * (3 : ℚ) ^ k :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity) (by norm_num)
          gcongr
      _ = t * 5 * 3 ^ k * 2 ^ S / (3 : ℚ) ^ n := by ring
  refine ⟨he_le, (one_le_div (by positivity : (0 : ℚ) < (3 : ℚ) ^ n)).mp hfinal⟩

lemma upper_bound_proof {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (l : Fin k → ℕ) (top : Fin k) (hinj : Function.Injective l)
    (hb : ∀ i, 5 ≤ l i ∧ l i ≤ l top)
    (e : ℚ) (he0 : 0 ≤ e) :
    ∃ w : Fin k → ℚ, ∀ G : SimpleGraph (Fin n),
      ∀ z : Fin k → ℚ, (∀ i, |z i - graphScore G ((-(1 : ℚ) / 2) ^ (l i))| ≤ e) →
        |(Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - graphScore G 0| ≤
          7 * e + (3 : ℚ) ^ (n + 1) * 10 ^ (k + 1) / 2 ^ ((Finset.univ : Finset (Fin k)).sum l + l top) := by
  let x : Fin k → ℚ := fun i => (-(1 : ℚ) / 2) ^ (l i)
  let S : ℕ := (Finset.univ : Finset (Fin k)).sum l + l top
  let s : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i => (x i)⁻¹)
  let lag0 : Fin k → ℚ := fun i => (Finset.univ.erase i).prod (fun j => (-x j) / (x i - x j))
  let w : Fin k → ℚ := fun i => lag0 i / (s * x i)
  have hs_gt := abs_s_gt_one_third l top hinj hb
  have hs_ne : s ≠ 0 := abs_pos.mp (lt_trans (by positivity) hs_gt)
  have hx_ne : ∀ i : Fin k, x i ≠ 0 := fun i => pow_ne_zero _ (by norm_num)
  have hx_inj : Function.Injective x := fun i j h => hinj (neg_half_pow_inj h)
  have hl1 : (Finset.univ : Finset (Fin k)).sum (fun i => |w i|) ≤ 7 :=
    weights_l1_bound l top hinj hb
  let L : Fin k → ℚ[X] := fun i =>
    (Finset.univ.erase i).prod (fun j => C (x i - x j)⁻¹ * (X - C (x j)))
  have hL_deg : ∀ i : Fin k, (L i).natDegree < k := by
    intro i
    have hle : (L i).natDegree ≤ k - 1 := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc
        (Finset.univ.erase i).sum (fun j => (C (x i - x j)⁻¹ * (X - C (x j))).natDegree)
          ≤ (Finset.univ.erase i).sum (fun _ => 1) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            refine Polynomial.natDegree_mul_le.trans ?_
            simp [Polynomial.natDegree_X_sub_C]
        _ = k - 1 := by simp
    omega
  have hL_eval_self : ∀ i : Fin k, (L i).eval (x i) = 1 := by
    intro i
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hxne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hx_inj h).symm)
    simp [hxne]
  have hL_eval_ne : ∀ i j : Fin k, j ≠ i → (L i).eval (x j) = 0 := by
    intro i j hne
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) ?_
    simp
  have hL_eval0 : ∀ i : Fin k, (L i).eval 0 = lag0 i := by
    intro i
    simp only [L, lag0, Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [div_eq_inv_mul]
  have hL_sum_eq_one : (Finset.univ : Finset (Fin k)).sum L = 1 := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx_inj ?_ ?_
    · intro j
      rw [poly_eval_finset_sum, Polynomial.eval_one]
      rw [← Finset.add_sum_erase Finset.univ (fun i => (L i).eval (x j)) (Finset.mem_univ j)]
      have hzero : (Finset.univ.erase j).sum (fun i => (L i).eval (x j)) = 0 :=
        Finset.sum_eq_zero (fun i hi => hL_eval_ne i j (Finset.mem_erase.mp hi).1.symm)
      rw [hzero, add_zero, hL_eval_self j]
    · simp only [Fintype.card_fin, max_lt_iff, Polynomial.natDegree_one]
      refine ⟨?_, hk1⟩
      have hdeg_le : ((Finset.univ : Finset (Fin k)).sum L).natDegree ≤ k - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => Nat.le_pred_of_lt (hL_deg i))
      omega
  have hL_form_clean : ∀ i : Fin k,
      L i = C (lag0 i) * (Finset.univ.erase i).prod (fun j => 1 + C (-(x j)⁻¹) * X) := by
    intro i
    dsimp [L, lag0]
    rw [map_prod C, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hxjne := hx_ne j
    rw [div_eq_mul_inv, mul_comm (-x j) (x i - x j)⁻¹, Polynomial.C_mul, mul_assoc]
    congr 1
    rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_neg]
    have hmul_inv : (-x j) * -(x j)⁻¹ = 1 := by
      rw [neg_mul_neg, mul_inv_cancel₀ hxjne]
    rw [hmul_inv, Polynomial.C_1, one_mul]
    ring
  have hlag0_sum : (Finset.univ : Finset (Fin k)).sum lag0 = 1 := by
    have h := congrArg (Polynomial.eval 0) hL_sum_eq_one
    rw [poly_eval_finset_sum, Polynomial.eval_one] at h
    simpa [hL_eval0] using h
  have hw_sum_one : (Finset.univ : Finset (Fin k)).sum w = 1 := by
    have h1 := congrArg (fun P : ℚ[X] => P.coeff 1) hL_sum_eq_one
    rw [poly_coeff_finset_sum, Polynomial.coeff_one] at h1
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
    have hcoeff_each : ∀ i : Fin k, (L i).coeff 1 = -lag0 i * (s - (x i)⁻¹) := by
      intro i
      rw [hL_form_clean i, Polynomial.coeff_C_mul,
        prod_one_add_C_mul_X_coeff_one (Finset.univ.erase i) (fun j => -(x j)⁻¹),
        Finset.sum_neg_distrib]
      have hs_erase : (Finset.univ.erase i).sum (fun j => (x j)⁻¹) = s - (x i)⁻¹ :=
        Finset.sum_erase_eq_sub (Finset.mem_univ i)
      rw [hs_erase]
      ring
    simp_rw [hcoeff_each] at h1
    have hsum_split : (Finset.univ : Finset (Fin k)).sum (fun i => -lag0 i * (s - (x i)⁻¹)) =
        -s * (Finset.univ : Finset (Fin k)).sum lag0 +
        (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum_split, hlag0_sum, mul_one] at h1
    have hsum_inv : (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i)⁻¹) = s := by
      linarith
    have hw_eq : (Finset.univ : Finset (Fin k)).sum w =
        s⁻¹ * (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by simp [w, div_eq_mul_inv]; ring)
    rw [hw_eq, hsum_inv, inv_mul_cancel₀ hs_ne]
  have hM_zero : ∀ r : ℕ, 1 ≤ r → r < k →
      (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i) ^ r) = 0 := by
    intro r hr1 hrk
    have hpoly : (X : ℚ[X]) ^ r = (Finset.univ : Finset (Fin k)).sum (fun i => C ((x i) ^ r) * L i) := by
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx_inj ?_ ?_
      · intro j
        rw [Polynomial.eval_X_pow, poly_eval_finset_sum]
        rw [← Finset.add_sum_erase Finset.univ (fun i => (C ((x i) ^ r) * L i).eval (x j)) (Finset.mem_univ j)]
        have hzero : (Finset.univ.erase j).sum (fun i => (C ((x i) ^ r) * L i).eval (x j)) = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            simp [hL_eval_ne i j (Finset.mem_erase.mp hi).1.symm])
        rw [hzero, add_zero]
        simp [hL_eval_self j]
      · simp only [Fintype.card_fin, max_lt_iff, Polynomial.natDegree_X_pow]
        refine ⟨hrk, ?_⟩
        have hdeg_le : ((Finset.univ : Finset (Fin k)).sum (fun i => C ((x i) ^ r) * L i)).natDegree ≤ k - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
            Nat.le_pred_of_lt (Polynomial.natDegree_mul_le.trans_lt (by simpa using hL_deg i)))
        omega
    have h0 := congrArg (Polynomial.eval 0) hpoly
    rw [Polynomial.eval_X_pow, zero_pow (by omega), poly_eval_finset_sum] at h0
    simpa [hL_eval0, mul_comm] using h0.symm
  have hw_vanish : ∀ m : ℕ, 2 ≤ m → m ≤ k →
      (Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m) = 0 := by
    intro m hm2 hmk
    have hm_sub : m = (m - 1) + 1 := by omega
    have hsum : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m) =
        s⁻¹ * (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i) ^ (m - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hm_sub, pow_succ]
      have hxi := hx_ne i
      dsimp [w]
      field_simp [hs_ne, hxi]
    rw [hsum, hM_zero (m - 1) (by omega) (by omega), mul_zero]
  let E : ℚ[X] := (Finset.univ : Finset (Fin k)).prod (fun j => 1 - C (x j) * X)
  let H : ℚ[X] := (Finset.univ : Finset (Fin k)).prod
    (fun j => (Finset.range (n + 1)).sum (fun a => C ((x j) ^ a) * X ^ a))
  have hE0 : E.coeff 0 = 1 := by
    simpa [E, sub_eq_add_neg, Polynomial.coeff_zero_eq_eval_zero] using
      prod_one_add_C_mul_X_eval_zero Finset.univ (fun j => -(x j))
  have hE_deg : E.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc
      (Finset.univ : Finset (Fin k)).sum (fun j => (1 - C (x j) * X).natDegree)
        ≤ (Finset.univ : Finset (Fin k)).sum (fun _ => 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_mul_le.trans (by simp))
      _ = k := by simp
  have hEH : E * H = (Finset.univ : Finset (Fin k)).prod (fun j => 1 - C ((x j) ^ (n + 1)) * X ^ (n + 1)) := by
    dsimp [E, H]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hgeom : ∀ m : ℕ,
        (1 - C (x j) * X) * (Finset.range m).sum (fun a => (C (x j) * X) ^ a) =
          1 - (C (x j) * X) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hpow_eq : (Finset.range (n + 1)).sum (fun a => C ((x j) ^ a) * X ^ a) =
        (Finset.range (n + 1)).sum (fun a => (C (x j) * X) ^ a) := by
      refine Finset.sum_congr rfl (fun a _ => by rw [mul_pow, Polynomial.C_pow])
    rw [hpow_eq, hgeom (n + 1), mul_pow, ← Polynomial.C_pow]
  have hEH_coeff : ∀ d : ℕ, 1 ≤ d → d ≤ n → (E * H).coeff d = 0 := by
    intro d hd1 hdn
    rw [hEH]
    have hgen : ∀ A : Finset (Fin k),
        ((A.prod (fun j => 1 - C ((x j) ^ (n + 1)) * X ^ (n + 1))).coeff 0 = 1) ∧
        (∀ m, 1 ≤ m → m ≤ n → (A.prod (fun j => 1 - C ((x j) ^ (n + 1)) * X ^ (n + 1))).coeff m = 0) := by
      intro A
      induction A using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        exact ⟨rfl, fun m hm1 _ => if_neg (by omega)⟩
      | @insert a B ha ih =>
        rw [Finset.prod_insert ha]
        set P := B.prod (fun j => 1 - C ((x j) ^ (n + 1)) * X ^ (n + 1))
        refine ⟨?_, ?_⟩
        · simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X_pow,
            zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero, one_mul]
          simpa [Polynomial.coeff_zero_eq_eval_zero] using ih.1
        · intro m hm1 hmn
          have hsub : (1 - C ((x a) ^ (n + 1)) * X ^ (n + 1)) * P =
              P - C ((x a) ^ (n + 1)) * (X ^ (n + 1) * P) := by ring
          rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          have hnot : ¬ (n + 1 ≤ m) := by omega
          simp [hnot, ih.2 m hm1 hmn]
    exact (hgen Finset.univ).2 d hd1 hdn
  have hH0 : H.coeff 0 = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hEH
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X_pow, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero,
      Finset.prod_const_one] at h0
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, hE0, one_mul] at h0
    exact h0
  have hH_bound : ∀ d : ℕ, |H.coeff d| ≤ (1 / 10 : ℚ) ^ d := by
    have hgen : ∀ A : Finset (Fin k), ∀ d : ℕ,
        |(A.prod (fun j => (Finset.range (n + 1)).sum (fun a => C ((x j) ^ a) * X ^ a))).coeff d| ≤
          (A.sum (fun j => |x j|)) ^ d := by
      intro A
      induction A using Finset.induction with
      | empty =>
        intro d
        cases d with
        | zero => simp
        | succ d => simp [Polynomial.coeff_one]
      | @insert a B ha ih =>
        intro d
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        set F := (Finset.range (n + 1)).sum (fun c => C ((x a) ^ c) * X ^ c)
        set G := B.prod (fun j => (Finset.range (n + 1)).sum (fun c => C ((x j) ^ c) * X ^ c))
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun c e => F.coeff c * G.coeff e)]
        have hF_coeff : ∀ c : ℕ, |F.coeff c| ≤ |x a| ^ c := by
          intro c
          simp only [F, poly_coeff_finset_sum, Polynomial.coeff_C_mul_X_pow]
          by_cases hc : c ∈ Finset.range (n + 1)
          · rw [Finset.sum_eq_single c]
            · simp [abs_pow]
            · intro b _ hbc
              simp [hbc.symm]
            · intro hnot
              exact False.elim (hnot hc)
          · have hzero : (Finset.range (n + 1)).sum (fun b => if c = b then (x a) ^ b else 0) = 0 := by
              refine Finset.sum_eq_zero (fun b hb => ?_)
              simp only [ite_eq_right_iff]
              intro hcb
              subst hcb
              exact False.elim (hc hb)
            rw [hzero, abs_zero]
            positivity
        calc
          |(Finset.range (d + 1)).sum (fun c => F.coeff c * G.coeff (d - c))|
            ≤ (Finset.range (d + 1)).sum (fun c => |F.coeff c| * |G.coeff (d - c)|) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum (fun c _ => ?_)
              rw [abs_mul]
          _ ≤ (Finset.range (d + 1)).sum (fun c => |x a| ^ c * (B.sum (fun j => |x j|)) ^ (d - c)) := by
              refine Finset.sum_le_sum (fun c _ => ?_)
              exact mul_le_mul (hF_coeff c) (ih (d - c)) (abs_nonneg _) (by positivity)
          _ ≤ (Finset.range (d + 1)).sum (fun c => |x a| ^ c * (B.sum (fun j => |x j|)) ^ (d - c) * (d.choose c : ℚ)) := by
              refine Finset.sum_le_sum (fun c hc => ?_)
              have hch : 1 ≤ (d.choose c : ℚ) := by
                have := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
                exact_mod_cast this
              calc
                |x a| ^ c * (B.sum (fun j => |x j|)) ^ (d - c)
                  = |x a| ^ c * (B.sum (fun j => |x j|)) ^ (d - c) * 1 := (mul_one _).symm
                _ ≤ |x a| ^ c * (B.sum (fun j => |x j|)) ^ (d - c) * (d.choose c : ℚ) :=
                  mul_le_mul_of_nonneg_left hch (by positivity)
          _ = (|x a| + B.sum (fun j => |x j|)) ^ d := (add_pow _ _ d).symm
    intro d
    have hsum_x : (Finset.univ : Finset (Fin k)).sum (fun j => |x j|) ≤ 1 / 10 := by
      let M := l top
      have hle_sum : (Finset.univ : Finset (Fin k)).sum (fun j => |x j|) ≤
          (Finset.Icc 5 M).sum (fun m => (1 / 2 : ℚ) ^ m) := by
        refine Finset.sum_le_sum_of_injOn l ?_ ?_ ?_ ?_
        · intro i _ j _ heq
          exact hinj heq
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
          rw [Finset.mem_Icc]
          exact hb j
        · intro j _
          have habs_h : |-(1 : ℚ) / 2| = 1 / 2 := by norm_num
          simp only [x, abs_pow, habs_h]
          rfl
        · intro _ _ _
          positivity
      have hgeom_le : (Finset.Icc 5 M).sum (fun m => (1 / 2 : ℚ) ^ m) ≤ 1 / 16 := by
        by_cases hM5 : 5 ≤ M
        · have hshift : (Finset.Icc 5 M).sum (fun m => (1 / 2 : ℚ) ^ m) =
              (Finset.range (M - 4)).sum (fun d => (1 / 32 : ℚ) * (1 / 2 : ℚ) ^ d) := by
            refine Finset.sum_bij (fun m _ => m - 5) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_Icc] at hm
              rw [Finset.mem_range]
              omega
            · intro m1 hm1 m2 hm2 heq
              rw [Finset.mem_Icc] at hm1 hm2
              omega
            · intro d hd
              rw [Finset.mem_range] at hd
              refine ⟨d + 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              rw [Finset.mem_Icc] at hm
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
              simp [pow_add]
              ring
          rw [hshift, ← Finset.mul_sum, geom_sum_eq (by norm_num) (M - 4)]
          have hsimp : (1 / 32 : ℚ) * (((1 / 2 : ℚ) ^ (M - 4) - 1) / (1 / 2 - 1 : ℚ)) =
              (1 / 16 : ℚ) * (1 - (1 / 2 : ℚ) ^ (M - 4)) := by ring
          rw [hsimp]
          have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (M - 4) := by positivity
          linarith
        · have hemp : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp]
          norm_num
      linarith
    exact (hgen Finset.univ d).trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hsum_x d)
  let Q : ℚ[X] := (Finset.univ : Finset (Fin k)).prod (fun j => X - C (x j))
  have hQ_coeff : ∀ r : ℕ, r ≤ k → Q.coeff r = E.coeff (k - r) := by
    have hgen : ∀ A : Finset (Fin k), ∀ r : ℕ, r ≤ A.card →
        (A.prod (fun j => X - C (x j))).coeff r =
          (A.prod (fun j => 1 - C (x j) * X)).coeff (A.card - r) := by
      intro A
      induction A using Finset.induction with
      | empty =>
        intro r hr
        rw [Finset.card_empty] at hr
        have hr0 : r = 0 := by omega
        subst hr0
        simp
      | @insert a B ha ih =>
        intro r hr
        rw [Finset.card_insert_of_notMem ha] at hr
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        set P := B.prod (fun j => X - C (x j))
        set R := B.prod (fun j => 1 - C (x j) * X)
        have hR_deg : R.natDegree ≤ B.card := by
          refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
          calc
            B.sum (fun j => (1 - C (x j) * X).natDegree) ≤ B.sum (fun _ => 1) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le.trans (by simp))))
            _ = B.card := by simp
        by_cases hrTop : r = B.card + 1
        · subst hrTop
          have hP_deg : P.natDegree ≤ B.card := by
            refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
            calc
              B.sum (fun j => (X - C (x j)).natDegree) ≤ B.sum (fun _ => 1) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                simp
              _ = B.card := by simp
          have hL : ((X - C (x a)) * P).coeff (B.card + 1) = P.coeff B.card := by
            have hsub : (X - C (x a)) * P = X * P - C (x a) * P := by ring
            rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
            have hgt : P.coeff (B.card + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hgt, mul_zero, sub_zero]
          have hRt : ((1 - C (x a) * X) * R).coeff (B.card + 1 - (B.card + 1)) = R.coeff 0 := by
            rw [Nat.sub_self]
            simp
          rw [hL, hRt]
          simpa [Nat.sub_self] using ih B.card le_rfl
        · have hrle : r ≤ B.card := by omega
          have hL : ((X - C (x a)) * P).coeff r =
              (if r = 0 then 0 else P.coeff (r - 1)) - x a * P.coeff r := by
            have hsub : (X - C (x a)) * P = X * P - C (x a) * P := by ring
            rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            cases r with
            | zero => simp
            | succ r' => simp
          have hRt : ((1 - C (x a) * X) * R).coeff (B.card + 1 - r) =
              R.coeff (B.card + 1 - r) - x a * R.coeff (B.card - r) := by
            have hsub : (1 - C (x a) * X) * R = R - C (x a) * (X * R) := by ring
            rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have hsub1 : B.card + 1 - r = (B.card - r) + 1 := by omega
            rw [hsub1, Polynomial.coeff_X_mul, ← hsub1]
          rw [hL, hRt]
          cases r with
          | zero =>
            have hdeg_gt : R.coeff (B.card + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp only [↓reduceIte, Nat.sub_zero, hdeg_gt, zero_sub]
            rw [ih 0 (Nat.zero_le _), Nat.sub_zero]
          | succ r' =>
            have hr'_le : r' ≤ B.card := by omega
            have hr1_le : r' + 1 ≤ B.card := by omega
            have h1 : r' + 1 - 1 = r' := by omega
            have h2 : B.card + 1 - (r' + 1) = B.card - r' := by omega
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rw [h1, h2, ih r' hr'_le, ih (r' + 1) hr1_le]
    intro r hr
    simpa using hgen Finset.univ r (by simpa using hr)
  have hQ_eval0 : Q.coeff 0 = (-1 : ℚ) ^ k * (Finset.univ : Finset (Fin k)).prod x := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have heq : (Finset.univ : Finset (Fin k)).prod (fun j => -x j) =
        (Finset.univ : Finset (Fin k)).prod (fun j => (-1 : ℚ) * x j) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hQ_deg : Q.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc
      (Finset.univ : Finset (Fin k)).sum (fun j => (X - C (x j)).natDegree)
        ≤ (Finset.univ : Finset (Fin k)).sum (fun _ => 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          simp [Polynomial.natDegree_X_sub_C]
      _ = k := by simp
  let M : ℕ → ℚ := fun m => (Finset.univ : Finset (Fin k)).sum (fun i => lag0 i * (x i) ^ m)
  have hM_rec : ∀ d : ℕ,
      M (k + d) = -(Finset.range k).sum (fun r => E.coeff (k - r) * M (r + d)) := by
    intro d
    have hsum0 : (Finset.univ : Finset (Fin k)).sum (fun i => Q.eval (x i) * (lag0 i * (x i) ^ d)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hQi : Q.eval (x i) = 0 := by
        simp only [Q, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hQi, zero_mul]
    have hpoly_exp : ∀ i : Fin k, Q.eval (x i) * (lag0 i * (x i) ^ d) =
        (Finset.range (k + 1)).sum (fun r => Q.coeff r * (lag0 i * (x i) ^ (r + d))) := by
      intro i
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le hQ_deg)]
      rw [poly_eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow]
      rw [pow_add]
      ring
    simp_rw [hpoly_exp] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hfactor : (Finset.range (k + 1)).sum (fun r =>
        (Finset.univ : Finset (Fin k)).sum (fun i => Q.coeff r * (lag0 i * (x i) ^ (r + d)))) =
        (Finset.range (k + 1)).sum (fun r => Q.coeff r * M (r + d)) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      dsimp [M]
      rw [Finset.mul_sum]
    rw [hfactor, Finset.sum_range_succ, hQ_coeff k le_rfl, Nat.sub_self, hE0, one_mul] at hsum0
    have hsub : (Finset.range k).sum (fun r => Q.coeff r * M (r + d)) =
        (Finset.range k).sum (fun r => E.coeff (k - r) * M (r + d)) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [hQ_coeff r (Finset.mem_range.mp hr).le]
    rw [hsub] at hsum0
    linarith
  have hM_high : ∀ d : ℕ, d ≤ n →
      M (k + d) = (-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x * H.coeff d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdn
      cases d with
      | zero =>
        rw [hM_rec 0]
        have hzero : (Finset.range k).sum (fun r => E.coeff (k - r) * M (r + 0)) =
            E.coeff k * M 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro r hr hr0
            have hMr : M r = 0 := hM_zero r (Nat.pos_of_ne_zero hr0) (Finset.mem_range.mp hr)
            simp [hMr]
          · intro h0
            exact False.elim (h0 (Finset.mem_range.mpr hk1))
        have hEk : E.coeff k = (-1 : ℚ) ^ k * (Finset.univ : Finset (Fin k)).prod x := by
          have hEkQ : E.coeff k = Q.coeff 0 := by
            simpa [Nat.sub_zero] using (hQ_coeff 0 (Nat.zero_le _)).symm
          rw [hEkQ]
          exact hQ_eval0
        have hk_sign : -((-1 : ℚ) ^ k) = (-1 : ℚ) ^ (k - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          rw [Nat.add_sub_cancel, pow_succ]
          ring
        rw [hzero, hEk, show M 0 = 1 from by simpa [M] using hlag0_sum, hH0]
        calc
          -((-1 : ℚ) ^ k * (Finset.univ : Finset (Fin k)).prod x * 1)
            = -((-1 : ℚ) ^ k) * (Finset.univ : Finset (Fin k)).prod x * 1 := by ring
          _ = (-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x * 1 := by rw [hk_sign]
      | succ d' =>
        let d := d' + 1
        rw [hM_rec d]
        have href : (Finset.range k).sum (fun r => E.coeff (k - r) * M (r + d)) =
            (Finset.Icc 1 k).sum (fun j => E.coeff j * M (k + d - j)) := by
          refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_range] at hr
            rw [Finset.mem_Icc]
            omega
          · intro r1 hr1 r2 hr2 heq
            rw [Finset.mem_range] at hr1 hr2
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            refine ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr
            rw [Finset.mem_range] at hr
            congr 2
            omega
        have hIcc_eq : (Finset.Icc 1 k).sum (fun j => E.coeff j * M (k + d - j)) =
            (Finset.Icc 1 d).sum (fun j => E.coeff j * M (k + d - j)) := by
          refine Finset.sum_bij_ne_zero (fun j _ _ => j) ?_ ?_ ?_ ?_
          · intro j hj hnz
            rw [Finset.mem_Icc] at hj ⊢
            refine ⟨hj.1, ?_⟩
            by_contra hgt
            push_neg at hgt
            have hM0 : M (k + d - j) = 0 := hM_zero (k + d - j) (by omega) (by omega)
            apply hnz
            simp [hM0]
          · intro j1 _ _ j2 _ _ h
            exact h
          · intro j hj hnz
            rw [Finset.mem_Icc] at hj
            refine ⟨j, Finset.mem_Icc.mpr ⟨hj.1, ?_⟩, hnz, rfl⟩
            by_contra hgt
            push_neg at hgt
            have hE0' : E.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hE_deg.trans_lt hgt)
            apply hnz
            simp [hE0']
          · intro _ _ _
            rfl
        rw [href, hIcc_eq]
        have hih_sub : (Finset.Icc 1 d).sum (fun j => E.coeff j * M (k + d - j)) =
            ((-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x) *
              (Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_Icc] at hj
          have hsub_eq : k + d - j = k + (d - j) := by omega
          rw [hsub_eq, ih (d - j) (by omega) (by omega)]
          ring
        have hEH0 := hEH_coeff d (by omega) hdn
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j b => E.coeff j * H.coeff b)] at hEH0
        have hsplit0 : (Finset.range (d + 1)).sum (fun j => E.coeff j * H.coeff (d - j)) =
            E.coeff 0 * H.coeff d + (Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j)) := by
          have hrange_split : (Finset.range (d + 1)).sum (fun j => E.coeff j * H.coeff (d - j)) =
              E.coeff 0 * H.coeff (d - 0) +
              (Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j)) := by
            have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase (Finset.range (d + 1)) (fun j => E.coeff j * H.coeff (d - j)) h0_mem]
            congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j
            simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
            omega
          simpa using hrange_split
        rw [hsplit0, hE0, one_mul] at hEH0
        have hsum_neg : -(Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j)) = H.coeff d := by
          linarith
        rw [hih_sub]
        calc
          -((-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x *
              (Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j)))
            = (-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x *
                (-(Finset.Icc 1 d).sum (fun j => E.coeff j * H.coeff (d - j))) := by ring
          _ = (-1 : ℚ) ^ (k - 1) * (Finset.univ : Finset (Fin k)).prod x * H.coeff d := by rw [hsum_neg]
  have hw_high : ∀ d : ℕ, d ≤ n →
      |(Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ (k + 1 + d))| ≤
        (3 / (2 : ℚ) ^ S) * (1 / 10 : ℚ) ^ d := by
    intro d hdn
    have hsum_eq : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ (k + 1 + d)) =
        s⁻¹ * M (k + d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hpow : (x i) ^ (k + 1 + d) = x i * (x i) ^ (k + d) := by
        rw [show k + 1 + d = (k + d) + 1 by omega, pow_succ']
      rw [hpow]
      have hxi := hx_ne i
      dsimp [w]
      field_simp [hs_ne, hxi]
    rw [hsum_eq, hM_high d hdn]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_inv]
    have hs_inv : |s|⁻¹ ≤ 3 / (2 : ℚ) ^ (l top) := by
      rw [le_div_iff₀ (pow_pos (by norm_num) (l top))]
      have h1 : (1 / 3 : ℚ) * (2 : ℚ) ^ (l top) ≤ |s| := hs_gt.le
      rw [inv_mul_le_iff₀ (abs_pos.mpr hs_ne)]
      linarith
    have hprod_x : |(Finset.univ : Finset (Fin k)).prod x| = ((2 : ℚ) ^ (Finset.univ : Finset (Fin k)).sum l)⁻¹ := by
      rw [Finset.abs_prod]
      have h2 : (Finset.univ : Finset (Fin k)).prod (fun i => |x i|) =
          (Finset.univ : Finset (Fin k)).prod (fun i => ((2 : ℚ) ^ (l i))⁻¹) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp only [x, abs_pow, abs_neg, abs_div, abs_one,
          abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2), one_div, inv_pow]
      rw [h2, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_x]
    have h3S : (3 / (2 : ℚ) ^ (l top)) * ((2 : ℚ) ^ (Finset.univ : Finset (Fin k)).sum l)⁻¹ =
        3 / (2 : ℚ) ^ S := by
      dsimp [S]
      rw [pow_add]
      field_simp [pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]
    calc
      |s|⁻¹ * (((2 : ℚ) ^ (Finset.univ : Finset (Fin k)).sum l)⁻¹ * |H.coeff d|)
        ≤ (3 / (2 : ℚ) ^ (l top)) * (((2 : ℚ) ^ (Finset.univ : Finset (Fin k)).sum l)⁻¹ * (1 / 10 : ℚ) ^ d) := by
          refine mul_le_mul hs_inv
            (mul_le_mul_of_nonneg_left (hH_bound d) (by positivity))
            (by positivity) (by positivity)
      _ = (3 / (2 : ℚ) ^ S) * (1 / 10 : ℚ) ^ d := by
          rw [← mul_assoc, h3S]
  refine ⟨w, fun G z hz => ?_⟩
  have hnoise : |(Finset.univ : Finset (Fin k)).sum (fun i => w i * (z i - graphScore G (x i)))| ≤ 7 * e := by
    calc
      |(Finset.univ : Finset (Fin k)).sum (fun i => w i * (z i - graphScore G (x i)))|
        ≤ (Finset.univ : Finset (Fin k)).sum (fun i => |w i * (z i - graphScore G (x i))|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.univ : Finset (Fin k)).sum (fun i => |w i| * e) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ = (Finset.univ : Finset (Fin k)).sum (fun i => |w i|) * e := (Finset.sum_mul _ _ _).symm
      _ ≤ 7 * e := mul_le_mul_of_nonneg_right hl1 he0
  have htrunc : |(Finset.univ : Finset (Fin k)).sum (fun i => w i * graphScore G (x i)) - graphScore G 0| ≤
      (3 : ℚ) ^ (n + 1) * 10 ^ (k + 1) / 2 ^ S := by
    let P := scorePoly G
    have hP_eval : ∀ r : ℚ, graphScore G r =
        (Finset.range (n + 1)).sum (fun m => P.coeff m * r ^ m) := by
      intro r
      rw [← scorePoly_eval G r]
      have hP_sum : P = (Finset.range (n + 1)).sum (fun i => C (P.coeff i) * X ^ i) :=
        Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le (scorePoly_natDegree_le G))
      change P.eval r = _
      conv_lhs => rw [hP_sum]
      rw [poly_eval_finset_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow]
    have hP0 : graphScore G 0 = P.coeff 0 := by
      rw [← scorePoly_eval G 0, Polynomial.coeff_zero_eq_eval_zero]
    have hdiff_eq : (Finset.univ : Finset (Fin k)).sum (fun i => w i * graphScore G (x i)) - graphScore G 0 =
        (Finset.range (n + 1)).sum (fun m =>
          P.coeff m * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m))) - P.coeff 0 := by
      rw [hP0]
      congr 1
      simp_rw [hP_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have h0_split : (Finset.range (n + 1)).sum (fun m =>
        P.coeff m * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m))) - P.coeff 0 =
        (Finset.Icc (k + 1) n).sum (fun m =>
          P.coeff m * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m))) := by
      have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ h0_mem]
      have hm0 : P.coeff 0 * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ 0)) = P.coeff 0 := by
        simp [hw_sum_one]
      rw [hm0, add_sub_cancel_left]
      refine Finset.sum_bij_ne_zero (fun m _ _ => m) ?_ ?_ ?_ ?_
      · intro m hm hnz
        rw [Finset.mem_erase, Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        refine ⟨?_, by omega⟩
        by_contra hlt
        push_neg at hlt
        apply hnz
        by_cases hm1 : m = 1
        · rw [hm1, scorePoly_coeff_one G, zero_mul]
        · have hm2 : 2 ≤ m := by omega
          rw [hw_vanish m hm2 (by omega), mul_zero]
      · intro m1 _ _ m2 _ _ h
        exact h
      · intro m hm hnz
        rw [Finset.mem_Icc] at hm
        refine ⟨m, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, hnz, rfl⟩
      · intro _ _ _
        rfl
    rw [hdiff_eq, h0_split]
    calc
      |(Finset.Icc (k + 1) n).sum (fun m =>
          P.coeff m * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m)))|
        ≤ (Finset.Icc (k + 1) n).sum (fun m =>
            |P.coeff m * ((Finset.univ : Finset (Fin k)).sum (fun i => w i * (x i) ^ m))|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.Icc (k + 1) n).sum (fun m =>
            |P.coeff m| * ((3 / (2 : ℚ) ^ S) * (1 / 10 : ℚ) ^ (m - (k + 1)))) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rw [Finset.mem_Icc] at hm
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hm_eq : m = k + 1 + (m - (k + 1)) := by omega
          conv_lhs => rw [hm_eq]
          exact hw_high (m - (k + 1)) (by omega)
      _ = (3 * (10 : ℚ) ^ (k + 1) / (2 : ℚ) ^ S) *
            (Finset.Icc (k + 1) n).sum (fun m => |P.coeff m| * (1 / 10 : ℚ) ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [Finset.mem_Icc] at hm
          have hpow10 : (10 : ℚ) ^ (k + 1) * (1 / 10 : ℚ) ^ m = (1 / 10 : ℚ) ^ (m - (k + 1)) := by
            have hsplit : (1 / 10 : ℚ) ^ m = (1 / 10 : ℚ) ^ (k + 1) * (1 / 10 : ℚ) ^ (m - (k + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hm.1]
            rw [hsplit, ← mul_assoc]
            have h10 : (10 : ℚ) ^ (k + 1) * (1 / 10 : ℚ) ^ (k + 1) = 1 := by
              rw [← mul_pow]
              norm_num
            rw [h10, one_mul]
          rw [← hpow10]
          ring
      _ ≤ (3 * (10 : ℚ) ^ (k + 1) / (2 : ℚ) ^ S) * polyAbsNorm (1 / 10 : ℚ) P := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [polyAbsNorm_eq_of_natDegree_le (scorePoly_natDegree_le G)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rw [Finset.mem_Icc] at hm
          exact Finset.mem_range.mpr (by omega)
      _ ≤ (3 * (10 : ℚ) ^ (k + 1) / (2 : ℚ) ^ S) * (3 : ℚ) ^ n :=
          mul_le_mul_of_nonneg_left (scorePoly_norm_le G) (by positivity)
      _ = (3 : ℚ) ^ (n + 1) * 10 ^ (k + 1) / 2 ^ S := by
          rw [pow_succ]
          ring
  have hcomb : (Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - graphScore G 0 =
      (Finset.univ : Finset (Fin k)).sum (fun i => w i * (z i - graphScore G (x i))) +
      ((Finset.univ : Finset (Fin k)).sum (fun i => w i * graphScore G (x i)) - graphScore G 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hcomb]
  exact (abs_add_le _ _).trans (add_le_add hnoise htrunc)

end PEqualNP.Outside.L_meta_61563

theorem PEqualNP.Outside.L_meta_61563 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 2 ≤ n →
  let score := fun (G : SimpleGraph (Fin n)) (r : ℚ) =>
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
      ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
      (Finset.univ : Finset (Fin n)).prod (fun i =>
        if z i = 0 then 1+2*r else 1-r))
  let tests := fun (G : SimpleGraph (Fin n)) =>
    (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
    ∀ i, ((Finset.univ : Finset (Fin n)).filter (fun j => G.Adj i j)).card ≤ 2
  ∀ (k : Nat), 1 ≤ k → k < n →
    ∀ (l : Fin k → Nat) (top : Fin k), Function.Injective l →
    (∀ i, 5 ≤ l i ∧ l i ≤ l top) →
    let x := fun i => (-(1:ℚ)/2)^(l i)
    let S := (Finset.univ : Finset (Fin k)).sum l + l top
    ∀ e : ℚ, 0 ≤ e → e ≤ (3:ℚ)^n →
      let ok := fun (w : Fin k → ℚ) (G : SimpleGraph (Fin n)) (t : ℚ) =>
        ∀ z : Fin k → ℚ, (∀ i, |z i - score G (x i)| ≤ e) →
          |(Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - score G 0| ≤ t
      (∀ (w : Fin k → ℚ) (t : ℚ), (∀ G, tests G → ok w G t) →
        e ≤ t ∧ (3:ℚ)^n ≤ t*5*3^k*2^S) ∧
      ∃ w, ∀ G, ok w G (7*e+(3:ℚ)^(n+1)*10^(k+1)/2^S)) := by
  intro n _ score tests k hk1 hkn l top hinj hb x S e he0 he3 ok
  have hscore_pt : ∀ (G : SimpleGraph (Fin n)) (r : ℚ),
      score G r = PEqualNP.Outside.L_meta_61563.graphScore G r := by
    intro G r
    dsimp only [score]
    unfold PEqualNP.Outside.L_meta_61563.graphScore
    refine Finset.sum_congr (by ext z; simp) (fun z _ => Finset.prod_congr rfl (fun i _ => ?_))
    by_cases hz0 : z i = 0 <;> simp [hz0]
  have htests_pt : ∀ (G : SimpleGraph (Fin n)),
      tests G ↔ PEqualNP.Outside.L_meta_61563.graphTests G := by
    intro G
    dsimp only [tests]
    unfold PEqualNP.Outside.L_meta_61563.graphTests
    convert Iff.rfl
  refine ⟨?_, ?_⟩
  · intro w t ht
    have ht' : ∀ (G : SimpleGraph (Fin n)),
        PEqualNP.Outside.L_meta_61563.graphTests G →
          ∀ (z : Fin k → ℚ),
            (∀ (i : Fin k), |z i - PEqualNP.Outside.L_meta_61563.graphScore G ((-(1 : ℚ) / 2) ^ l i)| ≤ e) →
              |(Finset.univ : Finset (Fin k)).sum (fun i => w i * z i) - PEqualNP.Outside.L_meta_61563.graphScore G 0| ≤ t := by
      intro G hG z hz
      have hz' : ∀ i, |z i - score G (x i)| ≤ e := fun i => by
        rw [hscore_pt G (x i)]
        exact hz i
      have hres := ht G ((htests_pt G).mpr hG) z hz'
      rwa [hscore_pt G 0] at hres
    exact PEqualNP.Outside.L_meta_61563.lower_bound_proof hk1 hkn l top hinj hb e he0 he3 w t ht'
  · obtain ⟨w, hw⟩ := PEqualNP.Outside.L_meta_61563.upper_bound_proof hk1 hkn l top hinj hb e he0
    refine ⟨w, fun G z hz => ?_⟩
    have hz' : ∀ i, |z i - PEqualNP.Outside.L_meta_61563.graphScore G ((-(1 : ℚ) / 2) ^ l i)| ≤ e := fun i => by
      have hx := hz i
      rwa [hscore_pt G (x i)] at hx
    have hres := hw G z hz'
    rwa [← hscore_pt G 0] at hres
