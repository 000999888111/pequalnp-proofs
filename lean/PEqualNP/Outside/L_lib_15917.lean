import PEqualNP.Defs
import Mathlib.RingTheory.Polynomial.Vieta

namespace PEqualNP.Outside.L_lib_15917

lemma color_univ : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

lemma counts (c : Fin 9 → ZMod 3)
    (h : ∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 3) :
    ∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card = 3 := by
  have hs := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin 9)) Finset.univ c
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hs
  rw [color_univ] at hs
  simp only [Finset.sum_insert (show (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) by decide), Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), Finset.sum_singleton] at hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  intro k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
    have := Finset.mem_univ k
    rw [color_univ] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hk with rfl | rfl | rfl <;> omega

lemma product_colors (c : Fin 9 → ZMod 3)
    (h : ∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card = 3) :
    (Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i)) =
    (Polynomial.X : Polynomial (ZMod 3)) ^ 9 - Polynomial.X ^ 3 := by
  rw [← Finset.prod_fiberwise' Finset.univ c (fun k => Polynomial.X - Polynomial.C k)]
  simp only [Finset.prod_const, h]
  rw [color_univ]
  simp only [Finset.prod_insert (show (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) by decide), Finset.prod_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), Finset.prod_singleton]
  have hc2 : Polynomial.C (2 : ZMod 3) = (-1 : Polynomial (ZMod 3)) := by
    rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  have hp3 : (3 : Polynomial (ZMod 3)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 3 → Polynomial (ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  norm_num only [Polynomial.C_0, Polynomial.C_1, hc2, sub_zero]
  ring_nf
  simp [hp3]

lemma square_colors (c : Fin 9 → ZMod 3)
    (h : ∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card = 3) :
    (Finset.univ : Finset (Fin 9)).sum (fun i => c i * c i) = 0 := by
  rw [← Finset.sum_fiberwise' Finset.univ c (fun k => k * k)]
  simp only [Finset.sum_const, h]
  rw [color_univ]
  simp only [Finset.sum_insert (show (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) by decide), Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), Finset.sum_singleton]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma subsets1 : (Finset.univ : Finset (Fin 9)).powersetCard 1 = {{0},{1},{2},{3},{4},{5},{6},{7},{8}} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma subsets2 : (Finset.univ : Finset (Fin 9)).powersetCard 2 = {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{0,8},{1,2},{1,3},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,4},{2,5},{2,6},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma subsets3 : (Finset.univ : Finset (Fin 9)).powersetCard 3 = {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,1,6},{0,1,7},{0,1,8},{0,2,3},{0,2,4},{0,2,5},{0,2,6},{0,2,7},{0,2,8},{0,3,4},{0,3,5},{0,3,6},{0,3,7},{0,3,8},{0,4,5},{0,4,6},{0,4,7},{0,4,8},{0,5,6},{0,5,7},{0,5,8},{0,6,7},{0,6,8},{0,7,8},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,2,7},{1,2,8},{1,3,4},{1,3,5},{1,3,6},{1,3,7},{1,3,8},{1,4,5},{1,4,6},{1,4,7},{1,4,8},{1,5,6},{1,5,7},{1,5,8},{1,6,7},{1,6,8},{1,7,8},{2,3,4},{2,3,5},{2,3,6},{2,3,7},{2,3,8},{2,4,5},{2,4,6},{2,4,7},{2,4,8},{2,5,6},{2,5,7},{2,5,8},{2,6,7},{2,6,8},{2,7,8},{3,4,5},{3,4,6},{3,4,7},{3,4,8},{3,5,6},{3,5,7},{3,5,8},{3,6,7},{3,6,8},{3,7,8},{4,5,6},{4,5,7},{4,5,8},{4,6,7},{4,6,8},{4,7,8},{5,6,7},{5,6,8},{5,7,8},{6,7,8}} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma coeff1 (c : Fin 9 → ZMod 3) :
    ((Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i))).coeff 8 =
    -( (Finset.univ : Finset (Fin 9)).sum c ) := by
  have hc := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin 9)) (fun i => -c i) (k := 8) (by decide)
  simp only [Polynomial.C_neg, ← sub_eq_add_neg, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc]
  norm_num only at *
  rw [subsets1]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton]
  simp [Fin.sum_univ_succ, Finset.sum_filter]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma coeff2 (c : Fin 9 → ZMod 3) :
    ((Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i))).coeff 7 =
    (Finset.univ : Finset (Fin 9)).sum (fun i => (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j => c i * c j)) := by
  have hc := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin 9)) (fun i => -c i) (k := 7) (by decide)
  simp only [Polynomial.C_neg, ← sub_eq_add_neg, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc]
  norm_num only at *
  rw [subsets2]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton]
  simp [Fin.sum_univ_succ, Finset.sum_filter]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma coeff3 (c : Fin 9 → ZMod 3) :
    ((Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i))).coeff 6 =
    -((Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k => c i * c j * c k)))) := by
  have hc := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin 9)) (fun i => -c i) (k := 6) (by decide)
  simp only [Polynomial.C_neg, ← sub_eq_add_neg, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc]
  norm_num only at *
  rw [subsets3]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton]
  simp [Fin.sum_univ_succ, Finset.sum_filter]
  ring

end PEqualNP.Outside.L_lib_15917

open PEqualNP.Outside.L_lib_15917 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_15917 : (∀ c : Fin 9 → ZMod 3,
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 3) →
  let e1 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum c;
  let p2 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i => c i * c i);
  let e2 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i =>
    (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j => c i * c j));
  let e3 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i =>
    (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
      (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k => c i * c j * c k)));
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card = 3) ∧
  (Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i)) =
    (Polynomial.X : Polynomial (ZMod 3)) ^ 9 - Polynomial.X ^ 3 ∧
  e1 = 0 ∧ p2 = 0 ∧ e2 = 0 ∧ e3 = 0) := by
  intro c h
  dsimp only
  have hn := counts c h
  have hp := product_colors c hn
  refine ⟨hn, hp, ?_, square_colors c hn, ?_, ?_⟩
  · have hh := coeff1 c
    rw [hp] at hh
    simpa using hh.symm
  · have hh := coeff2 c
    rw [hp] at hh
    simpa using hh.symm
  · have hh := coeff3 c
    rw [hp] at hh
    simpa using hh.symm
