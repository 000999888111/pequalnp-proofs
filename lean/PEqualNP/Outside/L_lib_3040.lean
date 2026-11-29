import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3040_aux

def validF {m : Nat} (s l t r : Fin (2 * m + 2))
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))) : Prop :=
  f (0, 0) = Sum.inl s ∧
  f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)),
    (∃ u v, f (j, i.castSucc) = Sum.inl u ∧ f (j, i.succ) = Sum.inr v) ∨
    (∃ u v, f (j, i.castSucc) = Sum.inr v ∧ f (j, i.succ) = Sum.inl u)

noncomputable def stepEdge {m : Nat}
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)))
    (ji : Fin 2 × Fin (2 * m + 1)) : Fin (2 * m + 2) × Fin (2 * m + 2) :=
  match f (ji.1, ji.2.castSucc), f (ji.1, ji.2.succ) with
  | Sum.inl u, Sum.inr v => (u, v)
  | Sum.inr v, Sum.inl u => (u, v)
  | _, _ => (0, 0)

noncomputable def pathEdges {m : Nat}
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))) :
    Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
  Finset.univ.image (stepEdge f)

lemma stepEdge_mem_pathEdges {m : Nat}
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)))
    (j : Fin 2) (i : Fin (2 * m + 1)) : stepEdge f (j, i) ∈ pathEdges f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma stepEdge_spec {m : Nat} {s l t r : Fin (2 * m + 2)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))}
    (hf : validF s l t r f) (j : Fin 2) (i : Fin (2 * m + 1)) :
    (f (j, i.castSucc) = Sum.inl (stepEdge f (j, i)).1 ∧ f (j, i.succ) = Sum.inr (stepEdge f (j, i)).2) ∨
    (f (j, i.castSucc) = Sum.inr (stepEdge f (j, i)).2 ∧ f (j, i.succ) = Sum.inl (stepEdge f (j, i)).1) := by
  rcases hf.2.2.2 j i with ⟨u, v, h1, h2⟩ | ⟨u, v, h1, h2⟩
  · left; simp [stepEdge, h1, h2]
  · right; simp [stepEdge, h1, h2]

lemma mem_pathEdges_iff {m : Nat} {s l t r : Fin (2 * m + 2)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))}
    (hf : validF s l t r f) (e : Fin (2 * m + 2) × Fin (2 * m + 2)) :
    e ∈ pathEdges f ↔ ∃ (j : Fin 2) (i : Fin (2 * m + 1)),
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1) := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨⟨j, i⟩, _, rfl⟩
    exact ⟨j, i, stepEdge_spec hf j i⟩
  · rintro ⟨j, i, h⟩
    refine Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [stepEdge, h1, h2]
    · simp [stepEdge, h1, h2]

lemma validF_parity {m : Nat} {s l t r : Fin (2 * m + 2)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))}
    (hf : validF s l t r f) (j : Fin 2) (k : Fin (2 * m + 2)) :
    (k.val % 2 = 0 → ∃ u, f (j, k) = Sum.inl u) ∧
    (k.val % 2 = 1 → ∃ v, f (j, k) = Sum.inr v) := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero =>
    constructor
    · intro _
      fin_cases j
      · exact ⟨s, hf.1⟩
      · exact ⟨l, hf.2.1⟩
    · intro h; dsimp at h; omega
  | succ kv ih =>
    have hkv' : kv < 2 * m + 1 := by omega
    have hih := ih (by omega)
    have hstep := hf.2.2.2 j ⟨kv, hkv'⟩
    constructor
    · intro hev
      dsimp at hev
      rcases hih.2 (by dsimp; omega) with ⟨v, hv⟩
      rcases hstep with ⟨u, v', h1, _⟩ | ⟨u, v', _, h2⟩
      · have : (⟨kv, hkv'⟩ : Fin (2 * m + 1)).castSucc = ⟨kv, by omega⟩ := rfl
        rw [this, hv] at h1
        exact (Sum.inr_ne_inl h1).elim
      · exact ⟨u, h2⟩
    · intro hodd
      dsimp at hodd
      rcases hih.1 (by dsimp; omega) with ⟨u, hu⟩
      rcases hstep with ⟨u', v, _, h2⟩ | ⟨u', v, h1, _⟩
      · exact ⟨v, h2⟩
      · have : (⟨kv, hkv'⟩ : Fin (2 * m + 1)).castSucc = ⟨kv, by omega⟩ := rfl
        rw [this, hu] at h1
        exact (Sum.inl_ne_inr h1).elim

lemma card_pathEdges {m : Nat} {s l t r : Fin (2 * m + 2)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))}
    (hf : validF s l t r f) :
    (pathEdges f).card = 2 * (2 * m + 1) := by
  have hinj : Function.Injective (stepEdge f) := by
    intro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
    have hs1 := stepEdge_spec hf j1 i1
    have hs2 := stepEdge_spec hf j2 i2
    rw [heq] at hs1
    rcases hs1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hs2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · have h1 := f.injective (a1.trans a2.symm)
      exact Prod.ext (Prod.mk.inj h1).1 (Fin.ext (congrArg (fun p => p.2.val) h1))
    · have h1 := f.injective (a1.trans b2.symm)
      have h2 := f.injective (b1.trans a2.symm)
      have h1v : i1.val = i2.val + 1 := congrArg (fun p => p.2.val) h1
      have h2v : i1.val + 1 = i2.val := congrArg (fun p => p.2.val) h2
      omega
    · have h1 := f.injective (a1.trans b2.symm)
      have h2 := f.injective (b1.trans a2.symm)
      have h1v : i1.val = i2.val + 1 := congrArg (fun p => p.2.val) h1
      have h2v : i1.val + 1 = i2.val := congrArg (fun p => p.2.val) h2
      omega
    · have h1 := f.injective (a1.trans a2.symm)
      exact Prod.ext (Prod.mk.inj h1).1 (Fin.ext (congrArg (fun p => p.2.val) h1))
  rw [pathEdges, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]

lemma good_iff_ends_at_r {m : Nat} {s l t r : Fin (2 * m + 2)} (htr : t ≠ r)
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2))}
    (hf : validF s l t r f) :
    (∃ (c p : Fin 3) (left right : Fin (2 * m + 2) → Fin 3),
      c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧
      ∀ e ∈ pathEdges f, left e.1 ≠ right e.2) ↔
    f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hedge⟩
    have hthird : ∀ x y : Fin 3, x ≠ c → y ≠ c → x ≠ y → (x = p ∨ y = p) := by
      intro x y hx hy hxy
      fin_cases c <;> fin_cases p <;> fin_cases x <;> fin_cases y <;> simp_all
    have htwo : ∀ x y z : Fin 3, x ≠ c → y ≠ c → z ≠ c → x ≠ y → y ≠ z → x = z := by
      intro x y z hx hy hz hxy hyz
      fin_cases c <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
    let col : Fin 2 × Fin (2 * m + 2) → Fin 3 := fun q =>
      match f q with
      | Sum.inl u => left u
      | Sum.inr v => right v
    have hcol_nc : ∀ q, col q ≠ c := by
      intro q; dsimp [col]
      cases hfq : f q with
      | inl u => exact (hnc u).1
      | inr v => exact (hnc v).2
    have hcol_adj : ∀ (j : Fin 2) (i : Fin (2 * m + 1)), col (j, i.castSucc) ≠ col (j, i.succ) := by
      intro j i
      have hspec := stepEdge_spec hf j i
      have hmem : stepEdge f (j, i) ∈ pathEdges f := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hne := hedge _ hmem
      dsimp [col]
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hne
      · rw [h1, h2]; exact hne.symm
    have hpar_col : ∀ (k : Nat) (hk : k < 2 * m + 2),
        (k % 2 = 0 → col (0, ⟨k, hk⟩) = col (0, 0)) ∧
        (k % 2 = 1 → col (0, ⟨k, hk⟩) ≠ col (0, 0)) := by
      intro k
      induction k with
      | zero =>
        intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hadj := hcol_adj 0 ⟨k, by omega⟩
        constructor
        · intro hev
          have h1 : col (0, ⟨k, by omega⟩) ≠ col (0, 0) := hih.2 (by omega)
          exact htwo _ _ _ (hcol_nc _) (hcol_nc _) (hcol_nc _) hadj.symm h1
        · intro hodd
          have h1 : col (0, ⟨k, by omega⟩) = col (0, 0) := hih.1 (by omega)
          rw [← h1]; exact hadj.symm
    have hlast_ne : col (0, Fin.last (2 * m + 1)) ≠ col (0, 0) :=
      (hpar_col (2 * m + 1) (by omega)).2 (by omega)
    have hcol0 : col (0, 0) = left s := by simp [col, hf.1]
    have hlast_eq_p : col (0, Fin.last (2 * m + 1)) = p := by
      rcases hthird (col (0, 0)) (col (0, Fin.last (2 * m + 1))) (hcol_nc _) (hcol_nc _) hlast_ne.symm with h | h
      · rw [hcol0] at h; exact (hls h).elim
      · exact h
    rcases hf.2.2.1 with ⟨h0t, _⟩ | ⟨h0r, _⟩
    · have : col (0, Fin.last (2 * m + 1)) = right t := by simp [col, h0t]
      rw [this] at hlast_eq_p
      exact (hrt hlast_eq_p).elim
    · exact h0r
  · intro h0r
    have h1t : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
      rcases hf.2.2.1 with ⟨h0t, _⟩ | ⟨_, h1t⟩
      · exact (htr (Sum.inr.inj (h0t.symm.trans h0r))).elim
      · exact h1t
    refine ⟨(2 : Fin 3), (1 : Fin 3),
      fun u => if (f.symm (Sum.inl u)).1 = 0 then (0 : Fin 3) else (1 : Fin 3),
      fun v => if (f.symm (Sum.inr v)).1 = 0 then (1 : Fin 3) else (0 : Fin 3),
      by decide, ?_, ?_, ?_, ?_⟩
    · have : f.symm (Sum.inl s) = (0, 0) := by rw [← hf.1, f.symm_apply_apply]
      dsimp only; rw [this]; simp
    · have : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by rw [← h1t, f.symm_apply_apply]
      dsimp only; rw [this]; simp
    · intro i
      constructor
      · dsimp only; split_ifs <;> decide
      · dsimp only; split_ifs <;> decide
    · intro e he
      rcases (mem_pathEdges_iff hf e).mp he with ⟨j, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hs1 : f.symm (Sum.inl e.1) = (j, i.castSucc) := by rw [← h1, f.symm_apply_apply]
        have hs2 : f.symm (Sum.inr e.2) = (j, i.succ) := by rw [← h2, f.symm_apply_apply]
        dsimp only; rw [hs1, hs2]; dsimp; split_ifs <;> decide
      · have hs1 : f.symm (Sum.inl e.1) = (j, i.succ) := by rw [← h2, f.symm_apply_apply]
        have hs2 : f.symm (Sum.inr e.2) = (j, i.castSucc) := by rw [← h1, f.symm_apply_apply]
        dsimp only; rw [hs1, hs2]; dsimp; split_ifs <;> decide

abbrev VL {m : Nat} (s l : Fin (2 * m + 2)) := {u : Fin (2 * m + 2) // u ≠ s ∧ u ≠ l}
abbrev VR {m : Nat} (t r : Fin (2 * m + 2)) := {v : Fin (2 * m + 2) // v ≠ t ∧ v ≠ r}
abbrev GoodParam {m : Nat} (s l t r : Fin (2 * m + 2)) :=
  ((Fin 2 × Fin m) ≃ VL s l) × ((Fin 2 × Fin m) ≃ VR t r)

def mkGoodFun {m : Nat} (s l t r : Fin (2 * m + 2)) (g : GoodParam s l t r) :
    Fin 2 × Fin (2 * m + 2) → Fin (2 * m + 2) ⊕ Fin (2 * m + 2) := fun p =>
  if h0 : p.2.val = 0 then
    if p.1 = 0 then Sum.inl s else Sum.inl l
  else if hlast : p.2.val = 2 * m + 1 then
    if p.1 = 0 then Sum.inr r else Sum.inr t
  else if hev : p.2.val % 2 = 0 then
    Sum.inl (g.1 (p.1, ⟨p.2.val / 2 - 1, by have := p.2.isLt; omega⟩)).val
  else
    Sum.inr (g.2 (p.1, ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)).val

lemma mkGoodFun_bijective {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) : Function.Bijective (mkGoodFun s l t r g) := by
  have hinj : Function.Injective (mkGoodFun s l t r g) := by
    intro ⟨j1, ⟨i1, hi1⟩⟩ ⟨j2, ⟨i2, hi2⟩⟩ heq
    dsimp [mkGoodFun] at heq
    by_cases h10 : i1 = 0 <;> by_cases h20 : i2 = 0
    · simp only [h10, h20, ↓reduceDIte] at heq
      fin_cases j1 <;> fin_cases j2 <;> simp_all
    · by_cases h2l : i2 = 2 * m + 1
      · simp only [h10, h20, h2l, ↓reduceDIte] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp at heq
      · by_cases h2e : i2 % 2 = 0
        · simp only [h10, h20, h2l, h2e, ↓reduceDIte] at heq
          fin_cases j1 <;> simp at heq
          · exact ((g.1 (j2, ⟨i2 / 2 - 1, by omega⟩)).property.1 heq.symm).elim
          · exact ((g.1 (j2, ⟨i2 / 2 - 1, by omega⟩)).property.2 heq.symm).elim
        · simp only [h10, h20, h2l, h2e, ↓reduceDIte] at heq
          fin_cases j1 <;> simp at heq
    · by_cases h1l : i1 = 2 * m + 1
      · simp only [h10, h20, h1l, ↓reduceDIte] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp at heq
      · by_cases h1e : i1 % 2 = 0
        · simp only [h10, h20, h1l, h1e, ↓reduceDIte] at heq
          fin_cases j2 <;> simp at heq
          · exact ((g.1 (j1, ⟨i1 / 2 - 1, by omega⟩)).property.1 heq).elim
          · exact ((g.1 (j1, ⟨i1 / 2 - 1, by omega⟩)).property.2 heq).elim
        · simp only [h10, h20, h1l, h1e, ↓reduceDIte] at heq
          fin_cases j2 <;> simp at heq
    · by_cases h1l : i1 = 2 * m + 1 <;> by_cases h2l : i2 = 2 * m + 1
      · simp only [h10, h20, h1l, h2l, ↓reduceDIte] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp_all [htr.symm]
      · by_cases h2e : i2 % 2 = 0
        · simp only [h10, h20, h1l, h2l, h2e, ↓reduceDIte] at heq
          fin_cases j1 <;> simp at heq
        · simp only [h10, h20, h1l, h2l, h2e, ↓reduceDIte] at heq
          fin_cases j1 <;> simp at heq
          · exact ((g.2 (j2, ⟨i2 / 2, by omega⟩)).property.2 heq.symm).elim
          · exact ((g.2 (j2, ⟨i2 / 2, by omega⟩)).property.1 heq.symm).elim
      · by_cases h1e : i1 % 2 = 0
        · simp only [h10, h20, h1l, h2l, h1e, ↓reduceDIte] at heq
          fin_cases j2 <;> simp at heq
        · simp only [h10, h20, h1l, h2l, h1e, ↓reduceDIte] at heq
          fin_cases j2 <;> simp at heq
          · exact ((g.2 (j1, ⟨i1 / 2, by omega⟩)).property.2 heq).elim
          · exact ((g.2 (j1, ⟨i1 / 2, by omega⟩)).property.1 heq).elim
      · by_cases h1e : i1 % 2 = 0 <;> by_cases h2e : i2 % 2 = 0
        · simp only [h10, h20, h1l, h2l, h1e, h2e, ↓reduceDIte, Sum.inl.injEq] at heq
          have hpair := g.1.injective (Subtype.ext heq)
          have hj : j1 = j2 := congrArg Prod.fst hpair
          have hk : i1 / 2 - 1 = i2 / 2 - 1 := congrArg (fun q => q.2.val) hpair
          exact Prod.ext hj (Fin.ext (by dsimp; omega))
        · simp only [h10, h20, h1l, h2l, h1e, h2e, ↓reduceDIte] at heq
          exact (Sum.inl_ne_inr heq).elim
        · simp only [h10, h20, h1l, h2l, h1e, h2e, ↓reduceDIte] at heq
          exact (Sum.inr_ne_inl heq).elim
        · simp only [h10, h20, h1l, h2l, h1e, h2e, ↓reduceDIte, Sum.inr.injEq] at heq
          have hpair := g.2.injective (Subtype.ext heq)
          have hj : j1 = j2 := congrArg Prod.fst hpair
          have hk : i1 / 2 = i2 / 2 := congrArg (fun q => q.2.val) hpair
          exact Prod.ext hj (Fin.ext (by dsimp; omega))
  have hcard : Fintype.card (Fin 2 × Fin (2 * m + 2)) =
      Fintype.card (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) := by
    simp; ring
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

noncomputable def mkGoodF {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) :
    (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) :=
  Equiv.ofBijective (mkGoodFun s l t r g) (mkGoodFun_bijective hsl htr g)

lemma mkGoodF_valid {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) : validF s l t r (mkGoodF hsl htr g) := by
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩, ?_⟩
  · simp [mkGoodF, mkGoodFun]
  · simp [mkGoodF, mkGoodFun]
  · simp [mkGoodF, mkGoodFun, Fin.last]
  · simp [mkGoodF, mkGoodFun, Fin.last]
  · intro j i
    have hpar : ∀ (k : Fin (2 * m + 2)),
        (k.val % 2 = 0 → ∃ u, mkGoodF hsl htr g (j, k) = Sum.inl u) ∧
        (k.val % 2 = 1 → ∃ v, mkGoodF hsl htr g (j, k) = Sum.inr v) := by
      intro k
      constructor
      · intro hev
        dsimp [mkGoodF, mkGoodFun]
        by_cases h0 : k.val = 0
        · rw [dif_pos h0]; split_ifs <;> exact ⟨_, rfl⟩
        · have hl' : k.val ≠ 2 * m + 1 := by omega
          simp only [h0, hl', hev, ↓reduceDIte]; exact ⟨_, rfl⟩
      · intro hodd
        dsimp [mkGoodF, mkGoodFun]
        have h0 : k.val ≠ 0 := by omega
        by_cases hl' : k.val = 2 * m + 1
        · rw [dif_neg h0, dif_pos hl']; split_ifs <;> exact ⟨_, rfl⟩
        · have hev : ¬ (k.val % 2 = 0) := by omega
          simp only [h0, hl', hev, ↓reduceDIte]; exact ⟨_, rfl⟩
    by_cases hev : i.val % 2 = 0
    · left
      rcases (hpar i.castSucc).1 hev with ⟨u, hu⟩
      rcases (hpar i.succ).2 (by simp only [Fin.val_succ]; omega) with ⟨v, hv⟩
      exact ⟨u, v, hu, hv⟩
    · right
      rcases (hpar i.castSucc).2 (by simp only [Fin.val_castSucc]; omega) with ⟨v, hv⟩
      rcases (hpar i.succ).1 (by simp only [Fin.val_succ]; omega) with ⟨u, hu⟩
      exact ⟨u, v, hv, hu⟩

lemma mkGoodF_ends_r {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) : mkGoodF hsl htr g (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  simp [mkGoodF, mkGoodFun, Fin.last]

lemma card_VL {m : Nat} {s l : Fin (2 * m + 2)} (hsl : s ≠ l) :
    Fintype.card (VL s l) = 2 * m := by
  have hset : (Finset.univ.filter (fun u : Fin (2 * m + 2) => u ≠ s ∧ u ≠ l)) =
      ((Finset.univ : Finset (Fin (2 * m + 2))).erase s).erase l := by
    ext u; simp [and_comm]
  have hcard := congrArg Finset.card hset
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsl.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin] at hcard
  have hsub : Fintype.card (VL s l) = (Finset.univ.filter (fun u : Fin (2 * m + 2) => u ≠ s ∧ u ≠ l)).card :=
    Fintype.card_subtype _
  omega

lemma card_VR {m : Nat} {t r : Fin (2 * m + 2)} (htr : t ≠ r) :
    Fintype.card (VR t r) = 2 * m := card_VL htr

lemma goodParam_nonempty {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r) :
    Nonempty (GoodParam s l t r) := by
  have hL : Fintype.card (Fin 2 × Fin m) = Fintype.card (VL s l) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_VL hsl]
  have hR : Fintype.card (Fin 2 × Fin m) = Fintype.card (VR t r) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_VR htr]
  exact ⟨(Fintype.equivOfCardEq hL, Fintype.equivOfCardEq hR)⟩

def leftLayer {m : Nat} {s l t r : Fin (2 * m + 2)} (g : GoodParam s l t r)
    (u : Fin (2 * m + 2)) : Nat :=
  if hu : u ≠ s ∧ u ≠ l then (g.1.symm ⟨u, hu⟩).2.val + 1 else 0

def rightLayer {m : Nat} {s l t r : Fin (2 * m + 2)} (g : GoodParam s l t r)
    (v : Fin (2 * m + 2)) : Nat :=
  if hv : v ≠ t ∧ v ≠ r then (g.2.symm ⟨v, hv⟩).2.val else m

def edgeStep {m : Nat} {s l t r : Fin (2 * m + 2)} (g : GoodParam s l t r)
    (e : Fin (2 * m + 2) × Fin (2 * m + 2)) (i : Fin (2 * m + 1)) : Prop :=
  (i.val % 2 = 0 ∧ leftLayer g e.1 = i.val / 2 ∧ rightLayer g e.2 = i.val / 2) ∨
  (i.val % 2 = 1 ∧ rightLayer g e.2 = i.val / 2 ∧ leftLayer g e.1 = i.val / 2 + 1)

lemma edgeStep_unique {m : Nat} {s l t r : Fin (2 * m + 2)} (g : GoodParam s l t r)
    (e : Fin (2 * m + 2) × Fin (2 * m + 2)) {i1 i2 : Fin (2 * m + 1)}
    (h1 : edgeStep g e i1) (h2 : edgeStep g e i2) : i1 = i2 := by
  ext
  rcases h1 with ⟨p1, a1, b1⟩ | ⟨p1, b1, a1⟩ <;> rcases h2 with ⟨p2, a2, b2⟩ | ⟨p2, b2, a2⟩ <;> omega

lemma mkGoodF_left_layer {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (j : Fin 2) (k : Fin (2 * m + 2)) (u : Fin (2 * m + 2))
    (h : mkGoodF hsl htr g (j, k) = Sum.inl u) :
    k.val % 2 = 0 ∧ leftLayer g u = k.val / 2 := by
  dsimp [mkGoodF, mkGoodFun] at h
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceDIte] at h
    split_ifs at h
    · have hu := Sum.inl.inj h; subst hu
      exact ⟨by omega, by dsimp [leftLayer]; rw [dif_neg (fun h => h.1 rfl)]; omega⟩
    · have hu := Sum.inl.inj h; subst hu
      exact ⟨by omega, by dsimp [leftLayer]; rw [dif_neg (fun h => h.2 rfl)]; omega⟩
  · by_cases hl' : k.val = 2 * m + 1
    · simp only [h0, hl', ↓reduceDIte] at h
      fin_cases j <;> simp at h
    · by_cases hev : k.val % 2 = 0
      · simp only [h0, hl', hev, ↓reduceDIte, Sum.inl.injEq] at h
        have hlt := k.isLt
        have hu_prop : u ≠ s ∧ u ≠ l := by rw [← h]; exact (g.1 (j, ⟨k.val / 2 - 1, by omega⟩)).property
        have hsub : (⟨u, hu_prop⟩ : VL s l) = g.1 (j, ⟨k.val / 2 - 1, by omega⟩) := Subtype.ext h.symm
        have hsym := congrArg g.1.symm hsub
        rw [g.1.symm_apply_apply] at hsym
        refine ⟨hev, ?_⟩
        dsimp [leftLayer]
        rw [dif_pos hu_prop]
        have hv : (g.1.symm ⟨u, hu_prop⟩).2.val = k.val / 2 - 1 := congrArg (fun q => q.2.val) hsym
        omega
      · simp only [h0, hl', hev, ↓reduceDIte] at h
        exact (Sum.inr_ne_inl h).elim

lemma mkGoodF_right_layer {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (j : Fin 2) (k : Fin (2 * m + 2)) (v : Fin (2 * m + 2))
    (h : mkGoodF hsl htr g (j, k) = Sum.inr v) :
    k.val % 2 = 1 ∧ rightLayer g v = k.val / 2 := by
  dsimp [mkGoodF, mkGoodFun] at h
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceDIte] at h
    fin_cases j <;> simp at h
  · by_cases hl' : k.val = 2 * m + 1
    · simp only [h0, hl', ↓reduceDIte] at h
      have hv : v = r ∨ v = t := by
        by_cases hj : j = 0
        · simp [hj] at h; first | exact Or.inl h.symm | exact Or.inl h
        · simp [hj] at h; first | exact Or.inr h.symm | exact Or.inr h
      refine ⟨by omega, ?_⟩
      have hnot : ¬ (v ≠ t ∧ v ≠ r) := by
        rcases hv with rfl | rfl
        · exact fun h => h.2 rfl
        · exact fun h => h.1 rfl
      dsimp [rightLayer]; rw [dif_neg hnot]; omega
    · by_cases hev : k.val % 2 = 0
      · simp only [h0, hl', hev, ↓reduceDIte] at h
        exact (Sum.inl_ne_inr h).elim
      · simp only [h0, hl', hev, ↓reduceDIte, Sum.inr.injEq] at h
        have hlt := k.isLt
        have hv_prop : v ≠ t ∧ v ≠ r := by rw [← h]; exact (g.2 (j, ⟨k.val / 2, by omega⟩)).property
        have hsub : (⟨v, hv_prop⟩ : VR t r) = g.2 (j, ⟨k.val / 2, by omega⟩) := Subtype.ext h.symm
        have hsym := congrArg g.2.symm hsub
        rw [g.2.symm_apply_apply] at hsym
        refine ⟨by omega, ?_⟩
        dsimp [rightLayer]
        rw [dif_pos hv_prop]
        exact congrArg (fun q => q.2.val) hsym

lemma mem_pathEdges_edgeStep {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (e : Fin (2 * m + 2) × Fin (2 * m + 2))
    (he : e ∈ pathEdges (mkGoodF hsl htr g)) :
    ∃ i : Fin (2 * m + 1), edgeStep g e i := by
  rcases (mem_pathEdges_iff (mkGoodF_valid hsl htr g) e).mp he with ⟨j, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hl := mkGoodF_left_layer hsl htr g j i.castSucc e.1 h1
    have hr := mkGoodF_right_layer hsl htr g j i.succ e.2 h2
    refine ⟨i, Or.inl ⟨hl.1, hl.2, ?_⟩⟩
    have h0 : (i.castSucc : Fin (2 * m + 2)).val = i.val := rfl
    have hl1 : i.val % 2 = 0 := by simpa [h0] using hl.1
    have : (i.succ : Fin (2 * m + 2)).val / 2 = i.val / 2 := by simp [Fin.val_succ]; omega
    rw [hr.2, this]
  · have hr := mkGoodF_right_layer hsl htr g j i.castSucc e.2 h1
    have hl := mkGoodF_left_layer hsl htr g j i.succ e.1 h2
    refine ⟨i, Or.inr ⟨hr.1, hr.2, ?_⟩⟩
    have h0 : (i.castSucc : Fin (2 * m + 2)).val = i.val := rfl
    have hr1 : i.val % 2 = 1 := by simpa [h0] using hr.1
    have : (i.succ : Fin (2 * m + 2)).val / 2 = i.val / 2 + 1 := by simp [Fin.val_succ]; omega
    rw [hl.2, this]

def flipTrack (b : Bool) (j : Fin 2) : Fin 2 := if b then 1 - j else j

lemma flipTrack_invol (b : Bool) (j : Fin 2) : flipTrack b (flipTrack b j) = j := by
  cases b <;> fin_cases j <;> decide

lemma flipTrack_comp (a b : Bool) (j : Fin 2) : flipTrack a (flipTrack b j) = flipTrack (xor a b) j := by
  cases a <;> cases b <;> fin_cases j <;> decide

def flipParam {m : Nat} {s l t r : Fin (2 * m + 2)} (x : Fin (2 * m) → Bool)
    (g : GoodParam s l t r) : GoodParam s l t r :=
  ({ toFun := fun p => g.1 (flipTrack (x ⟨2 * p.2.val, by have := p.2.isLt; omega⟩) p.1, p.2)
     invFun := fun u =>
       let q := g.1.symm u
       (flipTrack (x ⟨2 * q.2.val, by have := q.2.isLt; omega⟩) q.1, q.2)
     left_inv := fun p => by simp only [Equiv.symm_apply_apply, flipTrack_invol]
     right_inv := fun u => by simp only [flipTrack_invol, Prod.mk.eta, Equiv.apply_symm_apply] },
   { toFun := fun p => g.2 (flipTrack (x ⟨2 * p.2.val + 1, by have := p.2.isLt; omega⟩) p.1, p.2)
     invFun := fun v =>
       let q := g.2.symm v
       (flipTrack (x ⟨2 * q.2.val + 1, by have := q.2.isLt; omega⟩) q.1, q.2)
     left_inv := fun p => by simp only [Equiv.symm_apply_apply, flipTrack_invol]
     right_inv := fun v => by simp only [flipTrack_invol, Prod.mk.eta, Equiv.apply_symm_apply] })

lemma flipParam_leftLayer {m : Nat} {s l t r : Fin (2 * m + 2)}
    (x : Fin (2 * m) → Bool) (g : GoodParam s l t r) (u : Fin (2 * m + 2)) :
    leftLayer (flipParam x g) u = leftLayer g u := by
  dsimp [leftLayer, flipParam]

lemma flipParam_rightLayer {m : Nat} {s l t r : Fin (2 * m + 2)}
    (x : Fin (2 * m) → Bool) (g : GoodParam s l t r) (v : Fin (2 * m + 2)) :
    rightLayer (flipParam x g) v = rightLayer g v := by
  dsimp [rightLayer, flipParam]

lemma flipParam_edgeStep {m : Nat} {s l t r : Fin (2 * m + 2)}
    (x : Fin (2 * m) → Bool) (g : GoodParam s l t r)
    (e : Fin (2 * m + 2) × Fin (2 * m + 2)) (i : Fin (2 * m + 1)) :
    edgeStep (flipParam x g) e i ↔ edgeStep g e i := by
  simp [edgeStep, flipParam_leftLayer, flipParam_rightLayer]

lemma flipParam_invol {m : Nat} {s l t r : Fin (2 * m + 2)}
    (x : Fin (2 * m) → Bool) (g : GoodParam s l t r) :
    flipParam x (flipParam x g) = g := by
  ext p
  · dsimp [flipParam]; rw [flipTrack_invol]
  · dsimp [flipParam]; rw [flipTrack_invol]

def tailSwap (m : Nat) (i0 : Fin (2 * m + 1)) :
    (Fin 2 × Fin (2 * m + 2)) ≃ (Fin 2 × Fin (2 * m + 2)) :=
  { toFun := fun p => if p.2.val ≤ i0.val then p else (1 - p.1, p.2)
    invFun := fun p => if p.2.val ≤ i0.val then p else (1 - p.1, p.2)
    left_inv := fun ⟨j, k⟩ => by
      dsimp; split_ifs with h
      · rfl
      · exact Prod.ext (by fin_cases j <;> rfl) rfl
    right_inv := fun ⟨j, k⟩ => by
      dsimp; split_ifs with h
      · rfl
      · exact Prod.ext (by fin_cases j <;> rfl) rfl }

lemma tailSwap_valid {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (i0 : Fin (2 * m + 1)) :
    validF s l t r ((tailSwap m i0).trans (mkGoodF hsl htr g)) := by
  have hf := mkGoodF_valid hsl htr g
  have hlt := i0.isLt
  have h0 : tailSwap m i0 (0, 0) = (0, 0) := by simp [tailSwap]
  have h1 : tailSwap m i0 (1, 0) = (1, 0) := by simp [tailSwap]
  have h0l : tailSwap m i0 (0, Fin.last (2 * m + 1)) = (1, Fin.last (2 * m + 1)) := by
    dsimp [tailSwap, Fin.last]; rw [if_neg (by omega)]
  have h1l : tailSwap m i0 (1, Fin.last (2 * m + 1)) = (0, Fin.last (2 * m + 1)) := by
    dsimp [tailSwap, Fin.last]; rw [if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0, hf.1]
  · simp [h1, hf.2.1]
  · simp only [Equiv.trans_apply, h0l, h1l]
    rcases hf.2.2.1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨b, a⟩
  · intro j i
    have hpar : ∀ q : Fin 2 × Fin (2 * m + 2), (tailSwap m i0 q).2 = q.2 := fun q => by
      dsimp [tailSwap]; split_ifs <;> rfl
    simp only [Equiv.trans_apply]
    by_cases hev : i.val % 2 = 0
    · left
      rcases (validF_parity hf (tailSwap m i0 (j, i.castSucc)).1 (tailSwap m i0 (j, i.castSucc)).2).1
        (by rw [hpar]; exact hev) with ⟨u, hu⟩
      rcases (validF_parity hf (tailSwap m i0 (j, i.succ)).1 (tailSwap m i0 (j, i.succ)).2).2
        (by rw [hpar]; simp only [Fin.val_succ]; omega) with ⟨v, hv⟩
      exact ⟨u, v, hu, hv⟩
    · right
      rcases (validF_parity hf (tailSwap m i0 (j, i.castSucc)).1 (tailSwap m i0 (j, i.castSucc)).2).2
        (by rw [hpar]; simp only [Fin.val_castSucc]; omega) with ⟨v, hv⟩
      rcases (validF_parity hf (tailSwap m i0 (j, i.succ)).1 (tailSwap m i0 (j, i.succ)).2).1
        (by rw [hpar]; simp only [Fin.val_succ]; omega) with ⟨u, hu⟩
      exact ⟨u, v, hv, hu⟩

lemma tailSwap_symmDiff_edgeStep {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (i0 : Fin (2 * m + 1)) (e : Fin (2 * m + 2) × Fin (2 * m + 2)) :
    (e ∈ pathEdges (mkGoodF hsl htr g) ↔ e ∈ pathEdges ((tailSwap m i0).trans (mkGoodF hsl htr g))) ∨
    edgeStep g e i0 := by
  by_cases hst : edgeStep g e i0
  · exact Or.inr hst
  · left
    have hf := mkGoodF_valid hsl htr g
    have hf' := tailSwap_valid hsl htr g i0
    rw [mem_pathEdges_iff hf, mem_pathEdges_iff hf']
    constructor
    · rintro ⟨j, i, hji⟩
      have hne : i ≠ i0 := by
        intro heq; subst heq
        apply hst
        rcases hji with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl := mkGoodF_left_layer hsl htr g j i.castSucc e.1 h1
          have hr := mkGoodF_right_layer hsl htr g j i.succ e.2 h2
          have hl1 : i.val % 2 = 0 := hl.1
          exact Or.inl ⟨hl1, hl.2, by rw [hr.2]; simp [Fin.val_succ]; omega⟩
        · have hr := mkGoodF_right_layer hsl htr g j i.castSucc e.2 h1
          have hl := mkGoodF_left_layer hsl htr g j i.succ e.1 h2
          have hr1 : i.val % 2 = 1 := hr.1
          exact Or.inr ⟨hr1, hr.2, by rw [hl.2]; simp [Fin.val_succ]; omega⟩
      by_cases hlt : i.val < i0.val
      · refine ⟨j, i, ?_⟩
        have t1 : tailSwap m i0 (j, i.castSucc) = (j, i.castSucc) := by dsimp [tailSwap]; rw [if_pos (by simp; omega)]
        have t2 : tailSwap m i0 (j, i.succ) = (j, i.succ) := by dsimp [tailSwap]; rw [if_pos (by simp; omega)]
        simpa [Equiv.trans_apply, t1, t2] using hji
      · have hgt : i0.val < i.val := by
          have : i.val ≠ i0.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨1 - j, i, ?_⟩
        have t1 : tailSwap m i0 (1 - j, i.castSucc) = (j, i.castSucc) := by
          dsimp [tailSwap]; rw [if_neg (by simp; omega)]; exact Prod.ext (by fin_cases j <;> rfl) rfl
        have t2 : tailSwap m i0 (1 - j, i.succ) = (j, i.succ) := by
          dsimp [tailSwap]; rw [if_neg (by simp; omega)]; exact Prod.ext (by fin_cases j <;> rfl) rfl
        simpa [Equiv.trans_apply, t1, t2] using hji
    · rintro ⟨j, i, hji⟩
      have hne : i ≠ i0 := by
        intro heq; subst heq
        apply hst
        simp only [Equiv.trans_apply] at hji
        have t1 : tailSwap m i (j, i.castSucc) = (j, i.castSucc) := by dsimp [tailSwap]; rw [if_pos (by simp)]
        have t2 : tailSwap m i (j, i.succ) = (1 - j, i.succ) := by dsimp [tailSwap]; rw [if_neg (by simp)]
        rw [t1, t2] at hji
        rcases hji with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl := mkGoodF_left_layer hsl htr g j i.castSucc e.1 h1
          have hr := mkGoodF_right_layer hsl htr g (1 - j) i.succ e.2 h2
          have hl1 : i.val % 2 = 0 := hl.1
          exact Or.inl ⟨hl1, hl.2, by rw [hr.2]; simp [Fin.val_succ]; omega⟩
        · have hr := mkGoodF_right_layer hsl htr g j i.castSucc e.2 h1
          have hl := mkGoodF_left_layer hsl htr g (1 - j) i.succ e.1 h2
          have hr1 : i.val % 2 = 1 := hr.1
          exact Or.inr ⟨hr1, hr.2, by rw [hl.2]; simp [Fin.val_succ]; omega⟩
      by_cases hlt : i.val < i0.val
      · refine ⟨j, i, ?_⟩
        have t1 : tailSwap m i0 (j, i.castSucc) = (j, i.castSucc) := by dsimp [tailSwap]; rw [if_pos (by simp; omega)]
        have t2 : tailSwap m i0 (j, i.succ) = (j, i.succ) := by dsimp [tailSwap]; rw [if_pos (by simp; omega)]
        simpa [Equiv.trans_apply, t1, t2] using hji
      · have hgt : i0.val < i.val := by
          have : i.val ≠ i0.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨1 - j, i, ?_⟩
        have t1 : tailSwap m i0 (j, i.castSucc) = (1 - j, i.castSucc) := by
          dsimp [tailSwap]; rw [if_neg (by simp; omega)]
        have t2 : tailSwap m i0 (j, i.succ) = (1 - j, i.succ) := by
          dsimp [tailSwap]; rw [if_neg (by simp; omega)]
        simpa [Equiv.trans_apply, t1, t2] using hji

lemma flipParam_step_disjoint {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (g : GoodParam s l t r) (x : Fin (2 * m) → Bool) (hx : x ≠ fun _ => false) :
    ∃ i0 : Fin (2 * m + 1), ∀ e, edgeStep g e i0 →
      ¬ (e ∈ pathEdges (mkGoodF hsl htr g) ∧ e ∈ pathEdges (mkGoodF hsl htr (flipParam x g))) ∧
      (e ∈ pathEdges (mkGoodF hsl htr g) ∨ e ∈ pathEdges (mkGoodF hsl htr (flipParam x g))) := by
  have hex : ∃ k : Fin (2 * m), x k = true := by
    by_contra h
    push_neg at h
    apply hx; ext k
    have := h k
    cases hxk : x k <;> simp_all
  have hm : 0 < m := by
    rcases hex with ⟨k, _⟩; have := k.isLt; omega
  let bpos : Fin (2 * m + 2) → Bool := fun p =>
    if h0 : p.val = 0 then false
    else if hlast : p.val = 2 * m + 1 then false
    else if hev : p.val % 2 = 0 then x ⟨2 * (p.val / 2 - 1), by have := p.isLt; omega⟩
    else x ⟨2 * (p.val / 2) + 1, by have := p.isLt; omega⟩
  have hb0 : bpos 0 = false := by simp [bpos]
  have hex_p : ∃ p : Fin (2 * m + 2), bpos p = true := by
    rcases hex with ⟨k, hxk⟩
    by_cases hev : k.val % 2 = 0
    · refine ⟨⟨2 * (k.val / 2 + 1), by have := k.isLt; omega⟩, ?_⟩
      have h1 : ¬ (2 * (k.val / 2 + 1) = 0) := by omega
      have h2 : ¬ (2 * (k.val / 2 + 1) = 2 * m + 1) := by have := k.isLt; omega
      have h3 : 2 * (k.val / 2 + 1) % 2 = 0 := by omega
      simp only [bpos, h1, h2, h3, dite_false, dite_true]
      exact (congrArg x (Fin.ext (by simp only; omega))).trans hxk
    · refine ⟨⟨2 * (k.val / 2) + 1, by have := k.isLt; omega⟩, ?_⟩
      have h1 : ¬ (2 * (k.val / 2) + 1 = 0) := by omega
      have h2 : ¬ (2 * (k.val / 2) + 1 = 2 * m + 1) := by have := k.isLt; omega
      have h3 : ¬ (2 * (k.val / 2) + 1) % 2 = 0 := by omega
      simp only [bpos, h1, h2, h3, dite_false]
      exact (congrArg x (Fin.ext (by simp only; omega))).trans hxk
  have hdiff : ∃ i0 : Fin (2 * m + 1), bpos i0.castSucc ≠ bpos i0.succ := by
    by_contra hall
    push_neg at hall
    have hconst : ∀ p : Fin (2 * m + 2), bpos p = false := by
      intro ⟨pv, hpv⟩
      induction pv with
      | zero => exact hb0
      | succ pv ih =>
        have hstep := hall ⟨pv, by omega⟩
        have hih := ih (by omega)
        exact hstep.symm.trans hih
    rcases hex_p with ⟨p, hp⟩
    rw [hconst p] at hp; exact Bool.false_ne_true hp
  rcases hdiff with ⟨i0, hi0⟩
  have hmk_flip : ∀ (j : Fin 2) (p : Fin (2 * m + 2)),
      mkGoodF hsl htr (flipParam x g) (j, p) = mkGoodF hsl htr g (flipTrack (bpos p) j, p) := by
    intro j p
    by_cases h0 : p.val = 0
    · obtain rfl : p = 0 := Fin.ext h0
      simp [mkGoodF, mkGoodFun, flipParam, bpos, flipTrack]
    · have hp0 : p ≠ 0 := fun h => h0 (by simp [h])
      by_cases hlast : p.val = 2 * m + 1
      · simp [mkGoodF, mkGoodFun, flipParam, bpos, h0, hp0, hlast, flipTrack]
      · by_cases hev : p.val % 2 = 0
        · simp [mkGoodF, mkGoodFun, flipParam, bpos, h0, hp0, hlast, hev]
        · simp [mkGoodF, mkGoodFun, flipParam, bpos, h0, hp0, hlast, hev]
  refine ⟨i0, fun e hst => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · rcases (mem_pathEdges_iff (mkGoodF_valid hsl htr g) e).mp h1 with ⟨j1, i1, hji1⟩
    rcases (mem_pathEdges_iff (mkGoodF_valid hsl htr (flipParam x g)) e).mp h2 with ⟨j2, i2, hji2⟩
    have hi1_eq : i1 = i0 := by
      apply edgeStep_unique g e _ hst
      rcases hji1 with ⟨a, b⟩ | ⟨a, b⟩
      · have hl := mkGoodF_left_layer hsl htr g j1 i1.castSucc e.1 a
        have hr := mkGoodF_right_layer hsl htr g j1 i1.succ e.2 b
        have hl1 : i1.val % 2 = 0 := hl.1
        exact Or.inl ⟨hl1, hl.2, by rw [hr.2]; simp [Fin.val_succ]; omega⟩
      · have hr := mkGoodF_right_layer hsl htr g j1 i1.castSucc e.2 a
        have hl := mkGoodF_left_layer hsl htr g j1 i1.succ e.1 b
        have hr1 : i1.val % 2 = 1 := hr.1
        exact Or.inr ⟨hr1, hr.2, by rw [hl.2]; simp [Fin.val_succ]; omega⟩
    have hi2_eq : i2 = i0 := by
      apply edgeStep_unique g e _ hst
      rw [← flipParam_edgeStep x g]
      rcases hji2 with ⟨a, b⟩ | ⟨a, b⟩
      · have hl := mkGoodF_left_layer hsl htr (flipParam x g) j2 i2.castSucc e.1 a
        have hr := mkGoodF_right_layer hsl htr (flipParam x g) j2 i2.succ e.2 b
        have hl1 : i2.val % 2 = 0 := hl.1
        exact Or.inl ⟨hl1, hl.2, by rw [hr.2]; simp [Fin.val_succ]; omega⟩
      · have hr := mkGoodF_right_layer hsl htr (flipParam x g) j2 i2.castSucc e.2 a
        have hl := mkGoodF_left_layer hsl htr (flipParam x g) j2 i2.succ e.1 b
        have hr1 : i2.val % 2 = 1 := hr.1
        exact Or.inr ⟨hr1, hr.2, by rw [hl.2]; simp [Fin.val_succ]; omega⟩
    rcases hi1_eq.symm with rfl; rcases hi2_eq.symm with rfl
    rw [hmk_flip, hmk_flip] at hji2
    rcases hji1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hji2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · have hq1 := (mkGoodF hsl htr g).injective (a1.trans a2.symm)
      have hq2 := (mkGoodF hsl htr g).injective (b1.trans b2.symm)
      have hf1 : j1 = flipTrack (bpos i0.castSucc) j2 := congrArg Prod.fst hq1
      have hf2 : j1 = flipTrack (bpos i0.succ) j2 := congrArg Prod.fst hq2
      have hfeq : flipTrack (bpos i0.castSucc) j2 = flipTrack (bpos i0.succ) j2 := hf1.symm.trans hf2
      cases hba : bpos i0.castSucc <;> cases hbb : bpos i0.succ <;> fin_cases j2 <;> simp_all [flipTrack]
    · have hq := (mkGoodF hsl htr g).injective (a1.trans b2.symm)
      have hv : i0.castSucc.val = i0.succ.val := congrArg (fun p => p.2.val) hq
      simp [Fin.val_succ] at hv
    · have hq := (mkGoodF hsl htr g).injective (b1.trans a2.symm)
      have hv : i0.succ.val = i0.castSucc.val := congrArg (fun p => p.2.val) hq
      simp [Fin.val_succ] at hv
    · have hq1 := (mkGoodF hsl htr g).injective (a1.trans a2.symm)
      have hq2 := (mkGoodF hsl htr g).injective (b1.trans b2.symm)
      have hf1 : j1 = flipTrack (bpos i0.castSucc) j2 := congrArg Prod.fst hq1
      have hf2 : j1 = flipTrack (bpos i0.succ) j2 := congrArg Prod.fst hq2
      have hfeq : flipTrack (bpos i0.castSucc) j2 = flipTrack (bpos i0.succ) j2 := hf1.symm.trans hf2
      cases hba : bpos i0.castSucc <;> cases hbb : bpos i0.succ <;> fin_cases j2 <;> simp_all [flipTrack]
  · let qL := (mkGoodF hsl htr g).symm (Sum.inl e.1)
    let qR := (mkGoodF hsl htr g).symm (Sum.inr e.2)
    have hqL_eq : mkGoodF hsl htr g qL = Sum.inl e.1 := (mkGoodF hsl htr g).apply_symm_apply _
    have hqR_eq : mkGoodF hsl htr g qR = Sum.inr e.2 := (mkGoodF hsl htr g).apply_symm_apply _
    have hlL := mkGoodF_left_layer hsl htr g qL.1 qL.2 e.1 hqL_eq
    have hlR := mkGoodF_right_layer hsl htr g qR.1 qR.2 e.2 hqR_eq
    rcases hst with ⟨hp, a, b⟩ | ⟨hp, b, a⟩
    · have hqL2 : qL.2 = i0.castSucc := Fin.ext (by simp [Fin.val_castSucc]; omega)
      have hqR2 : qR.2 = i0.succ := Fin.ext (by simp [Fin.val_succ]; omega)
      have hL_at : mkGoodF hsl htr g (qL.1, i0.castSucc) = Sum.inl e.1 := by
        rw [← hqL2]; exact hqL_eq
      have hR_at : mkGoodF hsl htr g (qR.1, i0.succ) = Sum.inr e.2 := by
        rw [← hqR2]; exact hqR_eq
      by_cases hj : qL.1 = qR.1
      · left
        rw [mem_pathEdges_iff (mkGoodF_valid hsl htr g)]
        exact ⟨qL.1, i0, Or.inl ⟨hL_at, hj ▸ hR_at⟩⟩
      · right
        rw [mem_pathEdges_iff (mkGoodF_valid hsl htr (flipParam x g))]
        refine ⟨flipTrack (bpos i0.castSucc) qL.1, i0, Or.inl ⟨?_, ?_⟩⟩
        · rw [hmk_flip, flipTrack_invol]; exact hL_at
        · rw [hmk_flip]
          have hfl : flipTrack (bpos i0.succ) (flipTrack (bpos i0.castSucc) qL.1) = qR.1 := by
            generalize haL : qL.1 = jL at hj ⊢
            generalize haR : qR.1 = jR at hj ⊢
            cases hba : bpos i0.castSucc <;> cases hbb : bpos i0.succ <;> fin_cases jL <;> fin_cases jR <;> simp_all [flipTrack]
          rw [hfl]; exact hR_at
    · have hqR2 : qR.2 = i0.castSucc := Fin.ext (by simp [Fin.val_castSucc]; omega)
      have hqL2 : qL.2 = i0.succ := Fin.ext (by simp [Fin.val_succ]; omega)
      have hR_at : mkGoodF hsl htr g (qR.1, i0.castSucc) = Sum.inr e.2 := by
        rw [← hqR2]; exact hqR_eq
      have hL_at : mkGoodF hsl htr g (qL.1, i0.succ) = Sum.inl e.1 := by
        rw [← hqL2]; exact hqL_eq
      by_cases hj : qR.1 = qL.1
      · left
        rw [mem_pathEdges_iff (mkGoodF_valid hsl htr g)]
        exact ⟨qR.1, i0, Or.inr ⟨hR_at, hj ▸ hL_at⟩⟩
      · right
        rw [mem_pathEdges_iff (mkGoodF_valid hsl htr (flipParam x g))]
        refine ⟨flipTrack (bpos i0.castSucc) qR.1, i0, Or.inr ⟨?_, ?_⟩⟩
        · rw [hmk_flip, flipTrack_invol]; exact hR_at
        · rw [hmk_flip]
          have hfl : flipTrack (bpos i0.succ) (flipTrack (bpos i0.castSucc) qR.1) = qL.1 := by
            generalize haR : qR.1 = jR at hj ⊢
            generalize haL : qL.1 = jL at hj ⊢
            cases hba : bpos i0.castSucc <;> cases hbb : bpos i0.succ <;> fin_cases jR <;> fin_cases jL <;> simp_all [flipTrack]
          rw [hfl]; exact hL_at

def matchesSet {m : Nat} {s l t r : Fin (2 * m + 2)}
    (A : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (g : GoodParam s l t r) : Prop :=
  ∃ inj : {e // e ∈ A} → Fin (2 * m + 1), Function.Injective inj ∧ ∀ e : {e // e ∈ A}, edgeStep g e.val (inj e)

lemma exists_internal_leaf {m : Nat} {s l t r : Fin (2 * m + 2)}
    (A : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (hA_pos : 0 < A.card) (hA_lt : A.card < 2 * m + 1)
    (g : GoodParam s l t r) (hg : matchesSet A g) :
    ∃ e ∈ A,
      ((e.1 ≠ s ∧ e.1 ≠ l) ∧ ∀ e' ∈ A.erase e, e'.1 ≠ e.1) ∨
      ((e.2 ≠ t ∧ e.2 ≠ r) ∧ ∀ e' ∈ A.erase e, e'.2 ≠ e.2) := by
  rcases hg with ⟨inj, hinj, hstep⟩
  let img : Finset (Fin (2 * m + 1)) := Finset.univ.image inj
  have himg_card : img.card = A.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hmiss : ∃ i0 : Fin (2 * m + 1), i0 ∉ img := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset (Fin (2 * m + 1))) ⊆ img := fun x _ => hall x
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, himg_card] at hc
    omega
  rcases hmiss with ⟨i0, hi0_not⟩
  have hpos_of_edgeStep : ∀ (e : Fin (2 * m + 2) × Fin (2 * m + 2)) (i : Fin (2 * m + 1)),
      edgeStep g e i →
      (2 * leftLayer g e.1 = i.val ∧ 2 * rightLayer g e.2 + 1 = i.val + 1) ∨
      (2 * rightLayer g e.2 + 1 = i.val ∧ 2 * leftLayer g e.1 = i.val + 1) := by
    intro e i h
    rcases h with ⟨hp, a, b⟩ | ⟨hp, b, a⟩
    · left; omega
    · right; omega
  by_cases hgt : ∃ i ∈ img, i0.val < i.val
  · let S := img.filter (fun i => i0.val < i.val)
    have hSne : S.Nonempty := by
      rcases hgt with ⟨i, hi, hlt⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
    let imin := S.min' hSne
    have himin_mem : imin ∈ S := Finset.min'_mem S hSne
    have himin_img : imin ∈ img := (Finset.mem_filter.mp himin_mem).1
    have himin_gt : i0.val < imin.val := (Finset.mem_filter.mp himin_mem).2
    have hprev_not : (⟨imin.val - 1, by have := imin.isLt; omega⟩ : Fin (2 * m + 1)) ∉ img := by
      intro hmem
      by_cases heq : imin.val - 1 = i0.val
      · have : (⟨imin.val - 1, by have := imin.isLt; omega⟩ : Fin (2 * m + 1)) = i0 := Fin.ext heq
        rw [this] at hmem; exact hi0_not hmem
      · have hmemS : (⟨imin.val - 1, by have := imin.isLt; omega⟩ : Fin (2 * m + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨hmem, by dsimp; omega⟩
        have hle := Finset.min'_le S _ hmemS
        change imin.val ≤ imin.val - 1 at hle
        omega
    rcases Finset.mem_image.mp himin_img with ⟨e, _, he_eq⟩
    refine ⟨e.val, e.property, ?_⟩
    have hst := hstep e
    rw [he_eq] at hst
    rcases hpos_of_edgeStep e.val imin hst with ⟨hl_eq, _⟩ | ⟨hr_eq, _⟩
    · left
      have hint : e.val.1 ≠ s ∧ e.val.1 ≠ l := by
        by_contra h
        have h0 : leftLayer g e.val.1 = 0 := by dsimp [leftLayer]; rw [dif_neg h]
        omega
      refine ⟨hint, fun e' he' hsame => ?_⟩
      have he'A : e' ∈ A := (Finset.mem_erase.mp he').2
      have hne' : e' ≠ e.val := (Finset.mem_erase.mp he').1
      have hst' := hstep ⟨e', he'A⟩
      have hpos' := hpos_of_edgeStep e' (inj ⟨e', he'A⟩) hst'
      rw [hsame] at hpos'
      rcases hpos' with ⟨h1, _⟩ | ⟨_, h2⟩
      · have heqi : inj ⟨e', he'A⟩ = imin := Fin.ext (by omega)
        have := hinj (heqi.trans he_eq.symm)
        exact hne' (congrArg Subtype.val this)
      · have heqi : inj ⟨e', he'A⟩ = ⟨imin.val - 1, by have := imin.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have hmem_prev : (⟨imin.val - 1, by have := imin.isLt; omega⟩ : Fin (2 * m + 1)) ∈ img := by
          rw [← heqi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hprev_not hmem_prev
    · right
      have hint : e.val.2 ≠ t ∧ e.val.2 ≠ r := by
        by_contra h
        have hm : rightLayer g e.val.2 = m := by dsimp [rightLayer]; rw [dif_neg h]
        have := imin.isLt
        omega
      refine ⟨hint, fun e' he' hsame => ?_⟩
      have he'A : e' ∈ A := (Finset.mem_erase.mp he').2
      have hne' : e' ≠ e.val := (Finset.mem_erase.mp he').1
      have hst' := hstep ⟨e', he'A⟩
      have hpos' := hpos_of_edgeStep e' (inj ⟨e', he'A⟩) hst'
      rw [hsame] at hpos'
      rcases hpos' with ⟨_, h2⟩ | ⟨h1, _⟩
      · have heqi : inj ⟨e', he'A⟩ = ⟨imin.val - 1, by have := imin.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have hmem_prev : (⟨imin.val - 1, by have := imin.isLt; omega⟩ : Fin (2 * m + 1)) ∈ img := by
          rw [← heqi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hprev_not hmem_prev
      · have heqi : inj ⟨e', he'A⟩ = imin := Fin.ext (by omega)
        have := hinj (heqi.trans he_eq.symm)
        exact hne' (congrArg Subtype.val this)
  · push_neg at hgt
    have himg_ne : img.Nonempty := by
      have : 0 < img.card := by rw [himg_card]; exact hA_pos
      exact Finset.card_pos.mp this
    let imax := img.max' himg_ne
    have himax_img : imax ∈ img := Finset.max'_mem img himg_ne
    have himax_lt : imax.val < i0.val := by
      have hle := hgt imax himax_img
      have hne : imax ≠ i0 := fun h => hi0_not (h ▸ himax_img)
      have hval : imax.val ≠ i0.val := fun h => hne (Fin.ext h)
      omega
    have hnext_not : (⟨imax.val + 1, by have := i0.isLt; omega⟩ : Fin (2 * m + 1)) ∉ img := by
      intro hmem
      have hle := Finset.le_max' img _ hmem
      change imax.val + 1 ≤ imax.val at hle
      omega
    rcases Finset.mem_image.mp himax_img with ⟨e, _, he_eq⟩
    refine ⟨e.val, e.property, ?_⟩
    have hst := hstep e
    rw [he_eq] at hst
    rcases hpos_of_edgeStep e.val imax hst with ⟨_, hr_eq⟩ | ⟨_, hl_eq⟩
    · right
      have hint : e.val.2 ≠ t ∧ e.val.2 ≠ r := by
        by_contra h
        have hm : rightLayer g e.val.2 = m := by dsimp [rightLayer]; rw [dif_neg h]
        have := i0.isLt
        omega
      refine ⟨hint, fun e' he' hsame => ?_⟩
      have he'A : e' ∈ A := (Finset.mem_erase.mp he').2
      have hne' : e' ≠ e.val := (Finset.mem_erase.mp he').1
      have hst' := hstep ⟨e', he'A⟩
      have hpos' := hpos_of_edgeStep e' (inj ⟨e', he'A⟩) hst'
      rw [hsame] at hpos'
      rcases hpos' with ⟨_, h2⟩ | ⟨h1, _⟩
      · have heqi : inj ⟨e', he'A⟩ = imax := Fin.ext (by omega)
        have := hinj (heqi.trans he_eq.symm)
        exact hne' (congrArg Subtype.val this)
      · have heqi : inj ⟨e', he'A⟩ = ⟨imax.val + 1, by have := i0.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have hmem_next : (⟨imax.val + 1, by have := i0.isLt; omega⟩ : Fin (2 * m + 1)) ∈ img := by
          rw [← heqi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hnext_not hmem_next
    · left
      have hint : e.val.1 ≠ s ∧ e.val.1 ≠ l := by
        by_contra h
        have h0 : leftLayer g e.val.1 = 0 := by dsimp [leftLayer]; rw [dif_neg h]
        omega
      refine ⟨hint, fun e' he' hsame => ?_⟩
      have he'A : e' ∈ A := (Finset.mem_erase.mp he').2
      have hne' : e' ≠ e.val := (Finset.mem_erase.mp he').1
      have hst' := hstep ⟨e', he'A⟩
      have hpos' := hpos_of_edgeStep e' (inj ⟨e', he'A⟩) hst'
      rw [hsame] at hpos'
      rcases hpos' with ⟨h1, _⟩ | ⟨_, h2⟩
      · have heqi : inj ⟨e', he'A⟩ = ⟨imax.val + 1, by have := i0.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        have hmem_next : (⟨imax.val + 1, by have := i0.isLt; omega⟩ : Fin (2 * m + 1)) ∈ img := by
          rw [← heqi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact hnext_not hmem_next
      · have heqi : inj ⟨e', he'A⟩ = imax := Fin.ext (by omega)
        have := hinj (heqi.trans he_eq.symm)
        exact hne' (congrArg Subtype.val this)

open Classical in
lemma matchesSet_card_bound {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r) :
    ∀ (h : Nat), h < 2 * m + 1 →
    ∀ (A : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))), A.card = h →
    ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card *
      (h.factorial * (2 * m + 1).choose h) ≤
      8 ^ h * Fintype.card (GoodParam s l t r) := by
  classical
  intro h
  induction h with
  | zero =>
    intro _ A _
    have hle : ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card ≤
        Fintype.card (GoodParam s l t r) := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (GoodParam s l t r)) (matchesSet A)
    simpa using hle
  | succ h ih =>
    intro hlt A hcardA
    let GoodA := (Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)
    by_cases hemp : GoodA.card = 0
    · simp [GoodA, hemp]
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hemp) with ⟨g0, hg0⟩
      have hg0_m : matchesSet A g0 := (Finset.mem_filter.mp hg0).2
      rcases exists_internal_leaf A (by omega) (by omega) g0 hg0_m with ⟨e, heA, hleafL | hleafR⟩
      · let A' := A.erase e
        have hcardA' : A'.card = h := by rw [Finset.card_erase_of_mem heA, hcardA]; simp
        let GoodA' := (Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A')
        have hih := ih (by omega) A' hcardA'
        rcases hleafL with ⟨he1_int, hno_e1⟩
        let u0 : VL s l := ⟨e.1, he1_int⟩
        let usedL : Finset (Fin (2 * m + 2)) := A'.image Prod.fst
        have husedL_card : usedL.card ≤ h := le_trans Finset.card_image_le (by rw [hcardA'])
        have hstep_dc : (2 * m - h) * GoodA.card ≤ 4 * GoodA'.card := by
          let swaps (g : GoodParam s l t r) : Finset (Fin 2 × Fin m) :=
            Finset.univ.filter (fun p => (g.1 p).val ∉ usedL)
          have hsw_card : ∀ g : GoodParam s l t r, 2 * m - h ≤ (swaps g).card := by
            intro g
            have hcomp : (Finset.univ.filter (fun p : Fin 2 × Fin m => (g.1 p).val ∉ usedL)).card +
                (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.1 p).val ∉ usedL)).card =
                (Finset.univ : Finset (Fin 2 × Fin m)).card := Finset.card_filter_add_card_filter_not _
            have hbad : (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.1 p).val ∉ usedL)).card ≤ h := by
              have hsub : (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.1 p).val ∉ usedL)).image (fun p => (g.1 p).val) ⊆ usedL := by
                intro v hv
                rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
                have := (Finset.mem_filter.mp hp).2
                push_neg at this; exact this
              have hinj : Function.Injective (fun p : Fin 2 × Fin m => (g.1 p).val) :=
                fun p1 p2 hp => g.1.injective (Subtype.ext hp)
              rw [← Finset.card_image_of_injective _ hinj]
              exact le_trans (Finset.card_le_card hsub) husedL_card
            have huniv : (Finset.univ : Finset (Fin 2 × Fin m)).card = 2 * m := by
              simp [Fintype.card_prod]
            show 2 * m - h ≤ (Finset.univ.filter _).card
            omega
          let act (g : GoodParam s l t r) (p : Fin 2 × Fin m) : GoodParam s l t r :=
            ((Equiv.swap (g.1.symm u0) p).trans g.1, g.2)
          have hact_mem : ∀ g ∈ GoodA, ∀ p ∈ swaps g, act g p ∈ GoodA' := by
            intro g hg p hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.mp hg).2 with ⟨inj, hinj, hst⟩
            refine ⟨fun x => inj ⟨x.val, (Finset.mem_erase.mp x.property).2⟩,
              fun x y hxy => Subtype.ext (by have h := congrArg Subtype.val (hinj hxy); simpa using h), fun x => ?_⟩
            have hx_orig := hst ⟨x.val, (Finset.mem_erase.mp x.property).2⟩
            have hlr : leftLayer (act g p) x.val.1 = leftLayer g x.val.1 := by
              dsimp [leftLayer]
              split_ifs with hxu
              · have hne1 : (⟨x.val.1, hxu⟩ : VL s l) ≠ u0 := fun heq =>
                  hno_e1 x.val x.property (congrArg Subtype.val heq)
                have hne2 : (⟨x.val.1, hxu⟩ : VL s l) ≠ g.1 p := by
                  intro heq
                  have hmem : x.val.1 ∈ usedL := Finset.mem_image_of_mem Prod.fst x.property
                  have hval := congrArg Subtype.val heq; dsimp only at hval; rw [hval] at hmem
                  exact (Finset.mem_filter.mp hp).2 hmem
                have hsym : (act g p).1.symm ⟨x.val.1, hxu⟩ = g.1.symm ⟨x.val.1, hxu⟩ := by
                  dsimp [act]
                  rw [Equiv.swap_apply_of_ne_of_ne]
                  · intro h; exact hne1 (g.1.symm.injective h)
                  · intro h; apply hne2; rw [← g.1.apply_symm_apply ⟨x.val.1, hxu⟩, h]
                rw [hsym]
              · rfl
            have hrr : rightLayer (act g p) x.val.2 = rightLayer g x.val.2 := rfl
            simpa [edgeStep, hlr, hrr] using hx_orig
          have hact_inj : ∀ g : GoodParam s l t r, Function.Injective (act g) := by
            intro g p1 p2 heq
            have h1 : ((Equiv.swap (g.1.symm u0) p1).trans g.1).symm u0 =
                ((Equiv.swap (g.1.symm u0) p2).trans g.1).symm u0 := by
              have := congrArg (fun q : GoodParam s l t r => q.1.symm u0) heq
              exact this
            simpa [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] using h1
          let pairs := GoodA.biUnion (fun g => (swaps g).image (fun p => (g, act g p)))
          have hlb : (2 * m - h) * GoodA.card ≤ pairs.card := by
            rw [Finset.card_biUnion]
            · calc (2 * m - h) * GoodA.card
                  = ∑ _g ∈ GoodA, (2 * m - h) := by simp [mul_comm]
              _ ≤ ∑ g ∈ GoodA, ((swaps g).image (fun p => (g, act g p))).card := by
                    apply Finset.sum_le_sum; intro g _
                    rw [Finset.card_image_of_injective _ (fun p1 p2 hp => hact_inj g (congrArg Prod.snd hp))]
                    exact hsw_card g
            · intro g1 _ g2 _ hne
              simp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
              exact hne (congrArg Prod.fst heq).symm
          have hub : pairs.card ≤ 4 * GoodA'.card := by
            let pre (g' : GoodParam s l t r) : Finset (GoodParam s l t r × GoodParam s l t r) :=
              (Finset.univ.filter (fun q : Fin 2 × Fin m =>
                q.2.val + 1 = rightLayer g' e.2 ∨ q.2.val = rightLayer g' e.2)).image
                (fun q => (((Equiv.swap (g'.1.symm u0) q).trans g'.1, g'.2), g'))
            have hsub_p : pairs ⊆ GoodA'.biUnion pre := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨g, hgA, hgx⟩
              rcases Finset.mem_image.mp hgx with ⟨p, hp, rfl⟩
              refine Finset.mem_biUnion.mpr ⟨act g p, hact_mem g hgA p hp, ?_⟩
              refine Finset.mem_image.mpr ⟨g.1.symm u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rcases (Finset.mem_filter.mp hgA).2 with ⟨inj, _, hst⟩
                have hse := hst ⟨e, heA⟩
                dsimp only at hse
                have hl_eq : leftLayer g e.1 = (g.1.symm u0).2.val + 1 := by
                  dsimp [leftLayer]; rw [dif_pos he1_int]
                have hr_eq : rightLayer (act g p) e.2 = rightLayer g e.2 := rfl
                rw [hr_eq]
                rcases hse with ⟨_, a, b⟩ | ⟨_, b, a⟩
                · left; omega
                · right; omega
              · refine Prod.ext (Prod.ext ?_ rfl) rfl
                ext q
                have hsym : (act g p).1.symm u0 = p := by
                  dsimp [act]; simp
                rw [hsym]
                dsimp [act]
                rw [Equiv.swap_comm p (g.1.symm u0), Equiv.swap_apply_self]
            have hpre_card : ∀ g' : GoodParam s l t r, (pre g').card ≤ 4 := by
              intro g'
              refine le_trans Finset.card_image_le ?_
              have hsub4 : (Finset.univ.filter (fun q : Fin 2 × Fin m =>
                  q.2.val + 1 = rightLayer g' e.2 ∨ q.2.val = rightLayer g' e.2)) ⊆
                  ((Finset.univ : Finset (Fin 2)) ×ˢ
                    (Finset.univ.filter (fun k : Fin m =>
                      k.val + 1 = rightLayer g' e.2 ∨ k.val = rightLayer g' e.2))) := by
                intro q hq
                exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩
              refine le_trans (Finset.card_le_card hsub4) ?_
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
              have hk2 : (Finset.univ.filter (fun k : Fin m =>
                  k.val + 1 = rightLayer g' e.2 ∨ k.val = rightLayer g' e.2)).card ≤ 2 := by
                let f : {k : Fin m // k ∈ Finset.univ.filter (fun k : Fin m =>
                    k.val + 1 = rightLayer g' e.2 ∨ k.val = rightLayer g' e.2)} → Fin 2 :=
                  fun k => if k.val.val = rightLayer g' e.2 then 0 else 1
                have hinj : Function.Injective f := by
                  intro x y hxy
                  have hx := (Finset.mem_filter.mp x.property).2
                  have hy := (Finset.mem_filter.mp y.property).2
                  dsimp [f] at hxy
                  split_ifs at hxy with h1 h2 h2
                  · exact Subtype.ext (Fin.ext (by omega))
                  · exact ((by decide : (0 : Fin 2) ≠ 1) hxy).elim
                  · exact ((by decide : (1 : Fin 2) ≠ 0) hxy).elim
                  · exact Subtype.ext (Fin.ext (by omega))
                have hcf := Fintype.card_le_of_injective f hinj
                rw [Fintype.card_coe, Fintype.card_fin] at hcf
                exact hcf
              omega
            calc pairs.card ≤ (GoodA'.biUnion pre).card := Finset.card_le_card hsub_p
              _ ≤ ∑ g' ∈ GoodA', (pre g').card := Finset.card_biUnion_le
              _ ≤ ∑ _g' ∈ GoodA', 4 := Finset.sum_le_sum (fun g' _ => hpre_card g')
              _ = 4 * GoodA'.card := by simp [mul_comm]
          exact le_trans hlb hub
        have hdesc : (h + 1).factorial * (2 * m + 1).choose (h + 1) =
            (2 * m + 1 - h) * (h.factorial * (2 * m + 1).choose h) := by
          have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * m + 1) (h + 1)
          have h2 := Nat.descFactorial_eq_factorial_mul_choose (2 * m + 1) h
          have h3 := Nat.descFactorial_succ (2 * m + 1) h
          rw [← h1, h3, h2]
        have h2le : 2 * m + 1 - h ≤ 2 * (2 * m - h) := by omega
        calc GoodA.card * ((h + 1).factorial * (2 * m + 1).choose (h + 1))
            = (2 * m + 1 - h) * GoodA.card * (h.factorial * (2 * m + 1).choose h) := by rw [hdesc]; ring
          _ ≤ (2 * (2 * m - h)) * GoodA.card * (h.factorial * (2 * m + 1).choose h) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2le)
          _ = 2 * ((2 * m - h) * GoodA.card) * (h.factorial * (2 * m + 1).choose h) := by ring
          _ ≤ 2 * (4 * GoodA'.card) * (h.factorial * (2 * m + 1).choose h) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep_dc)
          _ = 8 * (GoodA'.card * (h.factorial * (2 * m + 1).choose h)) := by ring
          _ ≤ 8 * (8 ^ h * Fintype.card (GoodParam s l t r)) := Nat.mul_le_mul_left _ hih
          _ = 8 ^ (h + 1) * Fintype.card (GoodParam s l t r) := by rw [pow_succ']; ring
      · let A' := A.erase e
        have hcardA' : A'.card = h := by rw [Finset.card_erase_of_mem heA, hcardA]; simp
        let GoodA' := (Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A')
        have hih := ih (by omega) A' hcardA'
        rcases hleafR with ⟨he2_int, hno_e2⟩
        let v0 : VR t r := ⟨e.2, he2_int⟩
        let usedR : Finset (Fin (2 * m + 2)) := A'.image Prod.snd
        have husedR_card : usedR.card ≤ h := le_trans Finset.card_image_le (by rw [hcardA'])
        have hstep_dc : (2 * m - h) * GoodA.card ≤ 4 * GoodA'.card := by
          let swaps (g : GoodParam s l t r) : Finset (Fin 2 × Fin m) :=
            Finset.univ.filter (fun p => (g.2 p).val ∉ usedR)
          have hsw_card : ∀ g : GoodParam s l t r, 2 * m - h ≤ (swaps g).card := by
            intro g
            have hcomp : (Finset.univ.filter (fun p : Fin 2 × Fin m => (g.2 p).val ∉ usedR)).card +
                (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.2 p).val ∉ usedR)).card =
                (Finset.univ : Finset (Fin 2 × Fin m)).card := Finset.card_filter_add_card_filter_not _
            have hbad : (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.2 p).val ∉ usedR)).card ≤ h := by
              have hsub : (Finset.univ.filter (fun p : Fin 2 × Fin m => ¬ (g.2 p).val ∉ usedR)).image (fun p => (g.2 p).val) ⊆ usedR := by
                intro v hv
                rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
                have := (Finset.mem_filter.mp hp).2
                push_neg at this; exact this
              have hinj : Function.Injective (fun p : Fin 2 × Fin m => (g.2 p).val) :=
                fun p1 p2 hp => g.2.injective (Subtype.ext hp)
              rw [← Finset.card_image_of_injective _ hinj]
              exact le_trans (Finset.card_le_card hsub) husedR_card
            have huniv : (Finset.univ : Finset (Fin 2 × Fin m)).card = 2 * m := by
              simp [Fintype.card_prod]
            show 2 * m - h ≤ (Finset.univ.filter _).card
            omega
          let act (g : GoodParam s l t r) (p : Fin 2 × Fin m) : GoodParam s l t r :=
            (g.1, (Equiv.swap (g.2.symm v0) p).trans g.2)
          have hact_mem : ∀ g ∈ GoodA, ∀ p ∈ swaps g, act g p ∈ GoodA' := by
            intro g hg p hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.mp hg).2 with ⟨inj, hinj, hst⟩
            refine ⟨fun x => inj ⟨x.val, (Finset.mem_erase.mp x.property).2⟩,
              fun x y hxy => Subtype.ext (by have h := congrArg Subtype.val (hinj hxy); simpa using h), fun x => ?_⟩
            have hx_orig := hst ⟨x.val, (Finset.mem_erase.mp x.property).2⟩
            have hrr : rightLayer (act g p) x.val.2 = rightLayer g x.val.2 := by
              dsimp [rightLayer]
              split_ifs with hxv
              · have hne1 : (⟨x.val.2, hxv⟩ : VR t r) ≠ v0 := fun heq =>
                  hno_e2 x.val x.property (congrArg Subtype.val heq)
                have hne2 : (⟨x.val.2, hxv⟩ : VR t r) ≠ g.2 p := by
                  intro heq
                  have hmem : x.val.2 ∈ usedR := Finset.mem_image_of_mem Prod.snd x.property
                  have hval := congrArg Subtype.val heq; dsimp only at hval; rw [hval] at hmem
                  exact (Finset.mem_filter.mp hp).2 hmem
                have hsym : (act g p).2.symm ⟨x.val.2, hxv⟩ = g.2.symm ⟨x.val.2, hxv⟩ := by
                  dsimp [act]
                  rw [Equiv.swap_apply_of_ne_of_ne]
                  · intro h; exact hne1 (g.2.symm.injective h)
                  · intro h; apply hne2; rw [← g.2.apply_symm_apply ⟨x.val.2, hxv⟩, h]
                rw [hsym]
              · rfl
            have hlr : leftLayer (act g p) x.val.1 = leftLayer g x.val.1 := rfl
            simpa [edgeStep, hlr, hrr] using hx_orig
          have hact_inj : ∀ g : GoodParam s l t r, Function.Injective (act g) := by
            intro g p1 p2 heq
            have h1 : ((Equiv.swap (g.2.symm v0) p1).trans g.2).symm v0 =
                ((Equiv.swap (g.2.symm v0) p2).trans g.2).symm v0 := by
              exact congrArg (fun q : GoodParam s l t r => q.2.symm v0) heq
            simpa [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] using h1
          let pairs := GoodA.biUnion (fun g => (swaps g).image (fun p => (g, act g p)))
          have hlb : (2 * m - h) * GoodA.card ≤ pairs.card := by
            rw [Finset.card_biUnion]
            · calc (2 * m - h) * GoodA.card
                  = ∑ _g ∈ GoodA, (2 * m - h) := by simp [mul_comm]
              _ ≤ ∑ g ∈ GoodA, ((swaps g).image (fun p => (g, act g p))).card := by
                    apply Finset.sum_le_sum; intro g _
                    rw [Finset.card_image_of_injective _ (fun p1 p2 hp => hact_inj g (congrArg Prod.snd hp))]
                    exact hsw_card g
            · intro g1 _ g2 _ hne
              simp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
              exact hne (congrArg Prod.fst heq).symm
          have hub : pairs.card ≤ 4 * GoodA'.card := by
            let pre (g' : GoodParam s l t r) : Finset (GoodParam s l t r × GoodParam s l t r) :=
              (Finset.univ.filter (fun q : Fin 2 × Fin m =>
                q.2.val = leftLayer g' e.1 ∨ q.2.val + 1 = leftLayer g' e.1)).image
                (fun q => ((g'.1, (Equiv.swap (g'.2.symm v0) q).trans g'.2), g'))
            have hsub_p : pairs ⊆ GoodA'.biUnion pre := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨g, hgA, hgx⟩
              rcases Finset.mem_image.mp hgx with ⟨p, hp, rfl⟩
              refine Finset.mem_biUnion.mpr ⟨act g p, hact_mem g hgA p hp, ?_⟩
              refine Finset.mem_image.mpr ⟨g.2.symm v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rcases (Finset.mem_filter.mp hgA).2 with ⟨inj, _, hst⟩
                have hse := hst ⟨e, heA⟩
                dsimp only at hse
                have hr_eq : rightLayer g e.2 = (g.2.symm v0).2.val := by
                  dsimp [rightLayer]; rw [dif_pos he2_int]
                have hl_eq : leftLayer (act g p) e.1 = leftLayer g e.1 := rfl
                rw [hl_eq]
                rcases hse with ⟨_, a, b⟩ | ⟨_, b, a⟩
                · left; omega
                · right; omega
              · refine Prod.ext (Prod.ext rfl ?_) rfl
                ext q
                have hsym : (act g p).2.symm v0 = p := by
                  dsimp [act]; simp
                rw [hsym]
                dsimp [act]
                rw [Equiv.swap_comm p (g.2.symm v0), Equiv.swap_apply_self]
            have hpre_card : ∀ g' : GoodParam s l t r, (pre g').card ≤ 4 := by
              intro g'
              refine le_trans Finset.card_image_le ?_
              have hsub4 : (Finset.univ.filter (fun q : Fin 2 × Fin m =>
                  q.2.val = leftLayer g' e.1 ∨ q.2.val + 1 = leftLayer g' e.1)) ⊆
                  ((Finset.univ : Finset (Fin 2)) ×ˢ
                    (Finset.univ.filter (fun k : Fin m =>
                      k.val = leftLayer g' e.1 ∨ k.val + 1 = leftLayer g' e.1))) := by
                intro q hq
                exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩⟩
              refine le_trans (Finset.card_le_card hsub4) ?_
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
              have hk2 : (Finset.univ.filter (fun k : Fin m =>
                  k.val = leftLayer g' e.1 ∨ k.val + 1 = leftLayer g' e.1)).card ≤ 2 := by
                let f : {k : Fin m // k ∈ Finset.univ.filter (fun k : Fin m =>
                    k.val = leftLayer g' e.1 ∨ k.val + 1 = leftLayer g' e.1)} → Fin 2 :=
                  fun k => if k.val.val = leftLayer g' e.1 then 0 else 1
                have hinj : Function.Injective f := by
                  intro x y hxy
                  have hx := (Finset.mem_filter.mp x.property).2
                  have hy := (Finset.mem_filter.mp y.property).2
                  dsimp [f] at hxy
                  split_ifs at hxy with h1 h2 h2
                  · exact Subtype.ext (Fin.ext (by omega))
                  · exact ((by decide : (0 : Fin 2) ≠ 1) hxy).elim
                  · exact ((by decide : (1 : Fin 2) ≠ 0) hxy).elim
                  · exact Subtype.ext (Fin.ext (by omega))
                have hcf := Fintype.card_le_of_injective f hinj
                rw [Fintype.card_coe, Fintype.card_fin] at hcf
                exact hcf
              omega
            calc pairs.card ≤ (GoodA'.biUnion pre).card := Finset.card_le_card hsub_p
              _ ≤ ∑ g' ∈ GoodA', (pre g').card := Finset.card_biUnion_le
              _ ≤ ∑ _g' ∈ GoodA', 4 := Finset.sum_le_sum (fun g' _ => hpre_card g')
              _ = 4 * GoodA'.card := by simp [mul_comm]
          exact le_trans hlb hub
        have hdesc : (h + 1).factorial * (2 * m + 1).choose (h + 1) =
            (2 * m + 1 - h) * (h.factorial * (2 * m + 1).choose h) := by
          have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * m + 1) (h + 1)
          have h2 := Nat.descFactorial_eq_factorial_mul_choose (2 * m + 1) h
          have h3 := Nat.descFactorial_succ (2 * m + 1) h
          rw [← h1, h3, h2]
        have h2le : 2 * m + 1 - h ≤ 2 * (2 * m - h) := by omega
        calc GoodA.card * ((h + 1).factorial * (2 * m + 1).choose (h + 1))
            = (2 * m + 1 - h) * GoodA.card * (h.factorial * (2 * m + 1).choose h) := by rw [hdesc]; ring
          _ ≤ (2 * (2 * m - h)) * GoodA.card * (h.factorial * (2 * m + 1).choose h) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2le)
          _ = 2 * ((2 * m - h) * GoodA.card) * (h.factorial * (2 * m + 1).choose h) := by ring
          _ ≤ 2 * (4 * GoodA'.card) * (h.factorial * (2 * m + 1).choose h) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep_dc)
          _ = 8 * (GoodA'.card * (h.factorial * (2 * m + 1).choose h)) := by ring
          _ ≤ 8 * (8 ^ h * Fintype.card (GoodParam s l t r)) := Nat.mul_le_mul_left _ hih
          _ = 8 ^ (h + 1) * Fintype.card (GoodParam s l t r) := by rw [pow_succ']; ring

open Classical in
lemma hitsAllSteps_bound {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (W : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (h : Nat) (hlt : h < 2 * m + 1) :
    ((Finset.univ : Finset (GoodParam s l t r)).filter
      (fun g => ∀ i : Fin (2 * m + 1), ∃ e ∈ W, edgeStep g e i)).card *
      (h.factorial * (2 * m + 1).choose h) ≤
      8 ^ h * W.card.choose h * Fintype.card (GoodParam s l t r) := by
  classical
  let H := (Finset.univ : Finset (GoodParam s l t r)).filter
    (fun g => ∀ i : Fin (2 * m + 1), ∃ e ∈ W, edgeStep g e i)
  let PowI := (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard h
  let PowW := W.powersetCard h
  have hcard_I : PowI.card = (2 * m + 1).choose h := by simp [PowI]
  have hcard_W : PowW.card = W.card.choose h := by simp [PowW]
  have hper_g : ∀ g ∈ H,
      PowI.card ≤ (PowW.filter (fun A => matchesSet A g)).card := by
    intro g hg
    have hall : ∀ i : Fin (2 * m + 1), ∃ e ∈ W, edgeStep g e i := (Finset.mem_filter.mp hg).2
    let pick : Fin (2 * m + 1) → Fin (2 * m + 2) × Fin (2 * m + 2) := fun i => (hall i).choose
    have hpick_mem : ∀ i, pick i ∈ W := fun i => (hall i).choose_spec.1
    have hpick_step : ∀ i, edgeStep g (pick i) i := fun i => (hall i).choose_spec.2
    have hpick_inj : Function.Injective pick := by
      intro i1 i2 heq
      have h1 := hpick_step i1
      rw [heq] at h1
      exact edgeStep_unique g (pick i2) h1 (hpick_step i2)
    let mapI : Finset (Fin (2 * m + 1)) → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
      fun I => I.image pick
    have hmap_sub : PowI.image mapI ⊆ PowW.filter (fun A => matchesSet A g) := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨I, hI, rfl⟩
      have hI_card : I.card = h := (Finset.mem_powersetCard.mp hI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact hpick_mem i
      · rw [Finset.card_image_of_injective _ hpick_inj, hI_card]
      · have hexI : ∀ e : {e // e ∈ I.image pick}, ∃ i ∈ I, pick i = e.val := fun e =>
          Finset.mem_image.mp e.property
        refine ⟨fun e => (hexI e).choose, fun e1 e2 heq => ?_, fun e => ?_⟩
        · dsimp at heq; apply Subtype.ext
          rw [← (hexI e1).choose_spec.2, ← (hexI e2).choose_spec.2, heq]
        · rw [← (hexI e).choose_spec.2]
          exact hpick_step _
    have hmap_inj : Set.InjOn mapI PowI := by
      intro I1 _ I2 _ heq
      ext i
      constructor
      · intro hi
        have hmem : pick i ∈ I2.image pick := by dsimp [mapI] at heq; rw [← heq]; exact Finset.mem_image_of_mem pick hi
        rcases Finset.mem_image.mp hmem with ⟨i', hi', hpi⟩
        rwa [hpick_inj hpi] at hi'
      · intro hi
        have hmem : pick i ∈ I1.image pick := by dsimp [mapI] at heq; rw [heq]; exact Finset.mem_image_of_mem pick hi
        rcases Finset.mem_image.mp hmem with ⟨i', hi', hpi⟩
        rwa [hpick_inj hpi] at hi'
    rw [← Finset.card_image_of_injOn hmap_inj]
    exact Finset.card_le_card hmap_sub
  have hsum_le : H.card * (2 * m + 1).choose h ≤
      ∑ A ∈ PowW, ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card := by
    calc H.card * (2 * m + 1).choose h
        = ∑ _g ∈ H, PowI.card := by simp [hcard_I]
      _ ≤ ∑ g ∈ H, (PowW.filter (fun A => matchesSet A g)).card := Finset.sum_le_sum hper_g
      _ = ∑ g ∈ H, ∑ A ∈ PowW, if matchesSet A g then 1 else 0 := by
            apply Finset.sum_congr rfl; intro g _; rw [Finset.card_filter]
      _ = ∑ A ∈ PowW, ∑ g ∈ H, if matchesSet A g then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ A ∈ PowW, ∑ g : GoodParam s l t r, if matchesSet A g then 1 else 0 := by
            apply Finset.sum_le_sum; intro A _
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ A ∈ PowW, ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card := by
            apply Finset.sum_congr rfl; intro A _; rw [Finset.card_filter]
  calc H.card * (h.factorial * (2 * m + 1).choose h)
      = h.factorial * (H.card * (2 * m + 1).choose h) := by ring
    _ ≤ h.factorial * ∑ A ∈ PowW, ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card :=
          Nat.mul_le_mul_left _ hsum_le
    _ = ∑ A ∈ PowW, ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card * h.factorial := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro A _; ring
    _ ≤ ∑ A ∈ PowW, ((Finset.univ : Finset (GoodParam s l t r)).filter (matchesSet A)).card *
          (h.factorial * (2 * m + 1).choose h) := by
          apply Finset.sum_le_sum; intro A _
          have hpos : 0 < (2 * m + 1).choose h := Nat.choose_pos (by omega)
          have hle : h.factorial ≤ h.factorial * (2 * m + 1).choose h := Nat.le_mul_of_pos_right _ hpos
          exact Nat.mul_le_mul_left _ hle
    _ ≤ ∑ _A ∈ PowW, (8 ^ h * Fintype.card (GoodParam s l t r)) := by
          apply Finset.sum_le_sum; intro A hA
          exact matchesSet_card_bound hsl htr h hlt A (Finset.mem_powersetCard.mp hA).2
    _ = 8 ^ h * W.card.choose h * Fintype.card (GoodParam s l t r) := by
          simp [hcard_W]; ring

lemma orbit_card_le {m : Nat} {s l t r : Fin (2 * m + 2)}
    (S H : Finset (GoodParam s l t r))
    (hS_sub : S ⊆ H)
    (hH_inv : ∀ (x : Fin (2 * m) → Bool) (g : GoodParam s l t r), g ∈ H → flipParam x g ∈ H)
    (hS_one : ∀ g ∈ S, ∀ x : Fin (2 * m) → Bool, flipParam x g ∈ S → x = fun _ => false) :
    2 ^ (2 * m) * S.card ≤ H.card := by
  let f : (Fin (2 * m) → Bool) × {g // g ∈ S} → GoodParam s l t r := fun p => flipParam p.1 p.2.val
  have hsub : Finset.univ.image f ⊆ H := by
    intro g' hg'
    rcases Finset.mem_image.mp hg' with ⟨⟨x, g⟩, _, rfl⟩
    exact hH_inv x g.val (hS_sub g.property)
  have hinj : Function.Injective f := by
    intro ⟨x1, g1⟩ ⟨x2, g2⟩ heq
    dsimp [f] at heq
    have h1 : flipParam x2 (flipParam x1 g1.val) = g2.val := by
      rw [heq, flipParam_invol]
    let x12 : Fin (2 * m) → Bool := fun k => xor (x1 k) (x2 k)
    have hcomp : flipParam x2 (flipParam x1 g1.val) = flipParam x12 g1.val := by
      ext ⟨j, k⟩ <;> simp [flipParam, x12, flipTrack_comp]
    rw [hcomp] at h1
    have hx0 : x12 = fun _ => false := hS_one g1.val g1.property x12 (h1.symm ▸ g2.property)
    have hx_eq : x1 = x2 := by
      ext k
      have hk : xor (x1 k) (x2 k) = false := congrFun hx0 k
      cases h1k : x1 k <;> cases h2k : x2 k <;> simp_all
    subst hx_eq
    have hg_eq : g1 = g2 := Subtype.ext (by
      have := congrArg (flipParam x1) heq
      rwa [flipParam_invol, flipParam_invol] at this)
    exact Prod.ext rfl hg_eq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

lemma part2_construction {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r) :
    ∃ U : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) × Finset (Fin (2 * m + 2) × Fin (2 * m + 2))),
      U.card ≤ ((2 * m).choose m * m.factorial) ^ 2 ∧
      (∀ u ∈ U, u.2 = ∅ ∧ u.1.card = 2 * m + 1) ∧
      ∀ f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
        validF s l t r f →
        (f (0, Fin.last (2 * m + 1)) = Sum.inr r ↔
          ∃ u ∈ U, u.1 ⊆ pathEdges f ∧ Disjoint u.2 (pathEdges f)) := by
  classical
  let InjL := {p : Fin m → VL s l // Function.Injective p}
  let InjR := {q : Fin m → VR t r // Function.Injective q}
  have hcardL : Fintype.card InjL = (2 * m).choose m * m.factorial := by
    have heq : Fintype.card InjL = Fintype.card (Fin m ↪ VL s l) :=
      Fintype.card_congr
        { toFun := fun p => ⟨p.val, p.property⟩
          invFun := fun p => ⟨p.toFun, p.injective⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, card_VL hsl,
        Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hcardR : Fintype.card InjR = (2 * m).choose m * m.factorial := by
    have heq : Fintype.card InjR = Fintype.card (Fin m ↪ VR t r) :=
      Fintype.card_congr
        { toFun := fun q => ⟨q.val, q.property⟩
          invFun := fun q => ⟨q.toFun, q.injective⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, card_VR htr,
        Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  let mkPath (pq : InjL × InjR) : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
    (Finset.univ : Finset (Fin (2 * m + 1))).image (fun i =>
      if hev : i.val % 2 = 0 then
        let u := if h0 : i.val = 0 then s else (pq.1.val ⟨i.val / 2 - 1, by have := i.isLt; omega⟩).val
        let v := if hl' : i.val = 2 * m then r else (pq.2.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        (u, v)
      else
        let v := (pq.2.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        let u := (pq.1.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        (u, v))
  let U : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) × Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) :=
    (Finset.univ : Finset (InjL × InjR)).image (fun pq => (mkPath pq, ∅))
  have hU_card : U.card ≤ ((2 * m).choose m * m.factorial) ^ 2 := by
    calc U.card ≤ (Finset.univ : Finset (InjL × InjR)).card := Finset.card_image_le
      _ = Fintype.card (InjL × InjR) := Finset.card_univ
      _ = ((2 * m).choose m * m.factorial) ^ 2 := by rw [Fintype.card_prod, hcardL, hcardR, sq]
  have hmkPath_card : ∀ pq : InjL × InjR, (mkPath pq).card = 2 * m + 1 := by
    intro pq
    have hinj : Function.Injective (fun i : Fin (2 * m + 1) =>
      if hev : i.val % 2 = 0 then
        let u := if h0 : i.val = 0 then s else (pq.1.val ⟨i.val / 2 - 1, by have := i.isLt; omega⟩).val
        let v := if hl' : i.val = 2 * m then r else (pq.2.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        (u, v)
      else
        let v := (pq.2.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        let u := (pq.1.val ⟨i.val / 2, by have := i.isLt; omega⟩).val
        (u, v)) := by
      intro i1 i2 heq
      have hi1 := i1.isLt; have hi2 := i2.isLt
      by_cases e1 : i1.val % 2 = 0 <;> by_cases e2 : i2.val % 2 = 0
      · simp only [e1, e2, ↓reduceDIte] at heq
        have h1 := (Prod.mk.inj heq).1
        by_cases z1 : i1.val = 0 <;> by_cases z2 : i2.val = 0
        · exact Fin.ext (by omega)
        · simp only [z1, z2, ↓reduceDIte] at h1
          exact ((pq.1.val ⟨i2.val / 2 - 1, by omega⟩).property.1 h1.symm).elim
        · simp only [z1, z2, ↓reduceDIte] at h1
          exact ((pq.1.val ⟨i1.val / 2 - 1, by omega⟩).property.1 h1).elim
        · simp only [z1, z2, ↓reduceDIte] at h1
          have hk := congrArg Fin.val (pq.1.property (Subtype.ext h1))
          exact Fin.ext (by dsimp at hk; omega)
      · simp only [e1, e2, ↓reduceDIte] at heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        by_cases z1 : i1.val = 0
        · simp only [z1, ↓reduceDIte] at h1
          exact ((pq.1.val ⟨i2.val / 2, by omega⟩).property.1 h1.symm).elim
        · simp only [z1, ↓reduceDIte] at h1
          have hk1 := congrArg Fin.val (pq.1.property (Subtype.ext h1))
          by_cases l1 : i1.val = 2 * m
          · simp only [l1, ↓reduceDIte] at h2
            exact ((pq.2.val ⟨i2.val / 2, by omega⟩).property.2 h2.symm).elim
          · simp only [l1, ↓reduceDIte] at h2
            have hk2 := congrArg Fin.val (pq.2.property (Subtype.ext h2))
            dsimp at hk1 hk2; omega
      · simp only [e1, e2, ↓reduceDIte] at heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        by_cases z2 : i2.val = 0
        · simp only [z2, ↓reduceDIte] at h1
          exact ((pq.1.val ⟨i1.val / 2, by omega⟩).property.1 h1).elim
        · simp only [z2, ↓reduceDIte] at h1
          have hk1 := congrArg Fin.val (pq.1.property (Subtype.ext h1))
          by_cases l2 : i2.val = 2 * m
          · simp only [l2, ↓reduceDIte] at h2
            exact ((pq.2.val ⟨i1.val / 2, by omega⟩).property.2 h2).elim
          · simp only [l2, ↓reduceDIte] at h2
            have hk2 := congrArg Fin.val (pq.2.property (Subtype.ext h2))
            dsimp at hk1 hk2; omega
      · simp only [e1, e2, ↓reduceDIte] at heq
        have h1 := (Prod.mk.inj heq).1
        have hk := congrArg Fin.val (pq.1.property (Subtype.ext h1))
        exact Fin.ext (by dsimp at hk; omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨U, hU_card, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨pq, _, rfl⟩
    exact ⟨rfl, hmkPath_card pq⟩
  · intro f hf
    constructor
    · intro h0r
      have h1t : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
        rcases hf.2.2.1 with ⟨h0t, _⟩ | ⟨_, h1t⟩
        · exact (htr (Sum.inr.inj (h0t.symm.trans h0r))).elim
        · exact h1t
      have hL_val : ∀ k : Fin m, ∃ u : VL s l, f (0, ⟨2 * (k.val + 1), by have := k.isLt; omega⟩) = Sum.inl u.val := by
        intro k
        rcases (validF_parity hf 0 ⟨2 * (k.val + 1), by have := k.isLt; omega⟩).1 (by simp) with ⟨u, hu⟩
        have hns : u ≠ s := by
          intro h; subst h
          have := f.injective (hu.trans hf.1.symm)
          have : 2 * (k.val + 1) = 0 := congrArg (fun p => p.2.val) this
          omega
        have hnl : u ≠ l := by
          intro h; subst h
          have := f.injective (hu.trans hf.2.1.symm)
          have : (0 : Fin 2) = 1 := congrArg Prod.fst this
          exact (by decide : (0 : Fin 2) ≠ 1) this
        exact ⟨⟨u, hns, hnl⟩, hu⟩
      have hR_val : ∀ k : Fin m, ∃ v : VR t r, f (0, ⟨2 * k.val + 1, by have := k.isLt; omega⟩) = Sum.inr v.val := by
        intro k
        rcases (validF_parity hf 0 ⟨2 * k.val + 1, by have := k.isLt; omega⟩).2 (by dsimp; omega) with ⟨v, hv⟩
        have hnt : v ≠ t := by
          intro h; subst h
          have := f.injective (hv.trans h1t.symm)
          have : (0 : Fin 2) = 1 := congrArg Prod.fst this
          exact (by decide : (0 : Fin 2) ≠ 1) this
        have hnr : v ≠ r := by
          intro h; subst h
          have := f.injective (hv.trans h0r.symm)
          have : 2 * k.val + 1 = 2 * m + 1 := congrArg (fun p => p.2.val) this
          have := k.isLt; omega
        exact ⟨⟨v, hnt, hnr⟩, hv⟩
      let p : InjL := ⟨fun k => (hL_val k).choose, fun k1 k2 heq => by
        dsimp at heq
        have h1 := (hL_val k1).choose_spec
        have h2 := (hL_val k2).choose_spec
        rw [heq] at h1
        have := f.injective (h1.trans h2.symm)
        have hv : 2 * (k1.val + 1) = 2 * (k2.val + 1) := congrArg (fun q => q.2.val) this
        exact Fin.ext (by omega)⟩
      let q : InjR := ⟨fun k => (hR_val k).choose, fun k1 k2 heq => by
        dsimp at heq
        have h1 := (hR_val k1).choose_spec
        have h2 := (hR_val k2).choose_spec
        rw [heq] at h1
        have := f.injective (h1.trans h2.symm)
        have hv : 2 * k1.val + 1 = 2 * k2.val + 1 := congrArg (fun q => q.2.val) this
        exact Fin.ext (by omega)⟩
      refine ⟨(mkPath (p, q), ∅), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, Finset.disjoint_empty_left _⟩
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [mem_pathEdges_iff hf]
      refine ⟨0, i, ?_⟩
      have hi := i.isLt
      by_cases hev : i.val % 2 = 0
      · left
        simp only [hev, ↓reduceDIte]
        constructor
        · by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte]
            have : i.castSucc = 0 := Fin.ext h0
            rw [this, hf.1]
          · simp only [h0, ↓reduceDIte]
            have heq_idx : i.castSucc = ⟨2 * ((i.val / 2 - 1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq_idx]
            exact (hL_val ⟨i.val / 2 - 1, by omega⟩).choose_spec
        · by_cases hl' : i.val = 2 * m
          · simp only [hl', ↓reduceDIte]
            have : i.succ = Fin.last (2 * m + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [this, h0r]
          · simp only [hl', ↓reduceDIte]
            have heq_idx : i.succ = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq_idx]
            exact (hR_val ⟨i.val / 2, by omega⟩).choose_spec
      · right
        simp only [hev, ↓reduceDIte]
        constructor
        · have heq_idx : i.castSucc = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]
          exact (hR_val ⟨i.val / 2, by omega⟩).choose_spec
        · have heq_idx : i.succ = ⟨2 * ((i.val / 2) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]
          exact (hL_val ⟨i.val / 2, by omega⟩).choose_spec
    · rintro ⟨u, hu, hsub, _⟩
      rcases Finset.mem_image.mp hu with ⟨pq, _, rfl⟩
      have htrack : ∀ (k : Nat) (hk : k < 2 * m + 2),
          (∀ hev : k % 2 = 0, f (0, ⟨k, hk⟩) = Sum.inl (if h0 : k = 0 then s else (pq.1.val ⟨k / 2 - 1, by omega⟩).val)) ∧
          (∀ hodd : k % 2 = 1, f (0, ⟨k, hk⟩) = Sum.inr (if hl' : k = 2 * m + 1 then r else (pq.2.val ⟨k / 2, by omega⟩).val)) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k IH =>
          rcases k with _ | k
          · intro _
            exact ⟨fun _ => by simp [hf.1], fun h => by omega⟩
          intro hk
          have hih := IH k (by omega) (by omega)
          have hmem_e : (if hev : k % 2 = 0 then
              (if h0 : k = 0 then s else (pq.1.val ⟨k / 2 - 1, by omega⟩).val,
               if hl' : k = 2 * m then r else (pq.2.val ⟨k / 2, by omega⟩).val)
            else
              ((pq.1.val ⟨k / 2, by omega⟩).val, (pq.2.val ⟨k / 2, by omega⟩).val)) ∈ pathEdges f := by
            apply hsub
            exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, by dsimp⟩
          rcases (mem_pathEdges_iff hf _).mp hmem_e with ⟨j', i', hji'⟩
          constructor
          · intro hev
            have hodd : k % 2 = 1 := by omega
            have hprev := hih.2 hodd
            have hne_last : k ≠ 2 * m + 1 := by omega
            simp only [hne_last, ↓reduceDIte] at hprev
            simp only [show ¬ (k % 2 = 0) by omega, ↓reduceDIte] at hji'
            have h0' : k + 1 ≠ 0 := by omega
            simp only [h0', ↓reduceDIte]
            rcases hji' with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hpos := f.injective (hb.trans hprev.symm)
              have hj0 : j' = 0 := congrArg Prod.fst hpos
              have hi_eq : i'.val + 1 = k := congrArg (fun q => q.2.val) hpos
              subst hj0
              have hprev2 := (IH (k - 1) (by omega) (by omega)).1 (by omega)
              have : (⟨k - 1, by omega⟩ : Fin (2 * m + 2)) = i'.castSucc := Fin.ext (by simp; omega)
              rw [this, ha] at hprev2
              by_cases hz : k - 1 = 0
              · simp only [hz, ↓reduceDIte] at hprev2
                exact ((pq.1.val ⟨k / 2, by omega⟩).property.1 (Sum.inl.inj hprev2)).elim
              · simp only [hz, ↓reduceDIte] at hprev2
                have := congrArg Fin.val (pq.1.property (Subtype.ext (Sum.inl.inj hprev2)))
                dsimp at this; omega
            · have hpos := f.injective (ha.trans hprev.symm)
              have hj0 : j' = 0 := congrArg Prod.fst hpos
              have hi_eq : i'.val = k := congrArg (fun q => q.2.val) hpos
              subst hj0
              have hidx : i'.succ = ⟨k + 1, hk⟩ := Fin.ext (by simp; omega)
              rw [hidx] at hb
              have hdiv : (k + 1) / 2 - 1 = k / 2 := by omega
              simpa [hdiv] using hb
          · intro hodd
            have hev : k % 2 = 0 := by omega
            have hprev := hih.1 hev
            simp only [hev, ↓reduceDIte] at hji'
            rcases hji' with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hpos := f.injective (ha.trans hprev.symm)
              have hj0 : j' = 0 := congrArg Prod.fst hpos
              have hi_eq : i'.val = k := congrArg (fun q => q.2.val) hpos
              subst hj0
              have hidx : i'.succ = ⟨k + 1, hk⟩ := Fin.ext (by simp; omega)
              rw [hidx] at hb
              by_cases hl' : k = 2 * m
              · have hl1 : k + 1 = 2 * m + 1 := by omega
                simp only [hl', ↓reduceDIte] at hb
                simp only [hl1, ↓reduceDIte]
                exact hb
              · have hl1 : k + 1 ≠ 2 * m + 1 := by omega
                simp only [hl', ↓reduceDIte] at hb
                simp only [hl1, ↓reduceDIte]
                have hdiv : (k + 1) / 2 = k / 2 := by omega
                simpa [hdiv] using hb
            · have hpos := f.injective (hb.trans hprev.symm)
              have hj0 : j' = 0 := congrArg Prod.fst hpos
              have hi_eq : i'.val + 1 = k := congrArg (fun q => q.2.val) hpos
              subst hj0
              have hprev2 := (IH (k - 1) (by omega) (by omega)).2 (by omega)
              have hne_l : k - 1 ≠ 2 * m + 1 := by omega
              simp only [hne_l, ↓reduceDIte] at hprev2
              have : (⟨k - 1, by omega⟩ : Fin (2 * m + 2)) = i'.castSucc := Fin.ext (by simp; omega)
              rw [this, ha] at hprev2
              by_cases hl' : k = 2 * m
              · simp only [hl', ↓reduceDIte] at hprev2
                exact ((pq.2.val _).property.2 (Sum.inr.inj hprev2).symm).elim
              · simp only [hl', ↓reduceDIte] at hprev2
                have := congrArg Fin.val (pq.2.property (Subtype.ext (Sum.inr.inj hprev2)))
                dsimp at this; omega
      have hlast := (htrack (2 * m + 1) (by omega)).2 (by omega)
      simpa [Fin.last] using hlast

lemma part3_construction {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r) :
    ∃ U : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) × Finset (Fin (2 * m + 2) × Fin (2 * m + 2))),
      U.card ≤ ((2 * m).choose m) ^ 2 ∧
      (∀ u ∈ U, u.1 = ∅ ∧ 2 * u.2.card = (2 * m + 2) * (2 * m + 2)) ∧
      ∀ f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
        validF s l t r f →
        (f (0, Fin.last (2 * m + 1)) = Sum.inr r ↔
          ∃ u ∈ U, u.1 ⊆ pathEdges f ∧ Disjoint u.2 (pathEdges f)) := by
  classical
  let V := Fin (2 * m + 2)
  let VL_set : Finset V := (Finset.univ.erase s).erase l
  let VR_set : Finset V := (Finset.univ.erase t).erase r
  have hVL_card : VL_set.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsl.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    omega
  have hVR_card : VR_set.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htr.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
    omega
  let PowL := VL_set.powersetCard m
  let PowR := VR_set.powersetCard m
  let cutSet (AB : Finset V × Finset V) : Finset (V × V) :=
    let L0 := insert s AB.1
    let R0 := insert r AB.2
    (L0 ×ˢ R0ᶜ) ∪ (L0ᶜ ×ˢ R0)
  let U : Finset (Finset (V × V) × Finset (V × V)) :=
    (PowL ×ˢ PowR).image (fun AB => (∅, cutSet AB))
  have hU_card : U.card ≤ ((2 * m).choose m) ^ 2 := by
    calc U.card ≤ (PowL ×ˢ PowR).card := Finset.card_image_le
      _ = ((2 * m).choose m) ^ 2 := by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
                hVL_card, hVR_card, sq]
  refine ⟨U, hU_card, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨AB, hAB, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    have hs_not : s ∉ AB.1 := fun hs => (Finset.mem_erase.mp (Finset.mem_erase.mp (hAsub hs)).2).1 rfl
    have hr_not : r ∉ AB.2 := fun hr => (Finset.mem_erase.mp (hBsub hr)).1 rfl
    have hL0 : (insert s AB.1).card = m + 1 := by rw [Finset.card_insert_of_notMem hs_not, hAcard]
    have hR0 : (insert r AB.2).card = m + 1 := by rw [Finset.card_insert_of_notMem hr_not, hBcard]
    have hL0c : (insert s AB.1)ᶜ.card = m + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hL0]; omega
    have hR0c : (insert r AB.2)ᶜ.card = m + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hR0]; omega
    have hdisj : Disjoint ((insert s AB.1) ×ˢ (insert r AB.2)ᶜ) ((insert s AB.1)ᶜ ×ˢ (insert r AB.2)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have a1 := (Finset.mem_product.mp h1).1
      have a2 := Finset.mem_compl.mp (Finset.mem_product.mp h2).1
      exact a2 a1
    dsimp [cutSet]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        hL0, hR0, hL0c, hR0c]
    ring
  · intro f hf
    constructor
    · intro h0r
      have h1t : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
        rcases hf.2.2.1 with ⟨h0t, _⟩ | ⟨_, h1t⟩
        · exact (htr (Sum.inr.inj (h0t.symm.trans h0r))).elim
        · exact h1t
      let A : Finset V := (Finset.univ : Finset (Fin m)).image (fun k =>
        match f (0, ⟨2 * (k.val + 1), by have := k.isLt; omega⟩) with
        | Sum.inl u => u
        | Sum.inr _ => s)
      let B : Finset V := (Finset.univ : Finset (Fin m)).image (fun k =>
        match f (0, ⟨2 * k.val + 1, by have := k.isLt; omega⟩) with
        | Sum.inr v => v
        | Sum.inl _ => r)
      have hA_sub : A ⊆ VL_set := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
        rcases (validF_parity hf 0 ⟨2 * (k.val + 1), by have := k.isLt; omega⟩).1 (by simp) with ⟨u0, hu0⟩
        rw [hu0]; dsimp
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro heq; subst heq
          have := f.injective (hu0.trans hf.2.1.symm)
          exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst this)
        · intro heq; subst heq
          have := f.injective (hu0.trans hf.1.symm)
          have : 2 * (k.val + 1) = 0 := congrArg (fun p => p.2.val) this
          omega
      have hB_sub : B ⊆ VR_set := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
        rcases (validF_parity hf 0 ⟨2 * k.val + 1, by have := k.isLt; omega⟩).2 (by dsimp; omega) with ⟨v0, hv0⟩
        rw [hv0]; dsimp
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro heq; subst heq
          have := f.injective (hv0.trans h0r.symm)
          have : 2 * k.val + 1 = 2 * m + 1 := congrArg (fun p => p.2.val) this
          have := k.isLt; omega
        · intro heq; subst heq
          have := f.injective (hv0.trans h1t.symm)
          exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst this)
      have hA_card : A.card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro k1 k2 heq
          rcases (validF_parity hf 0 ⟨2 * (k1.val + 1), by have := k1.isLt; omega⟩).1 (by simp) with ⟨u1, hu1⟩
          rcases (validF_parity hf 0 ⟨2 * (k2.val + 1), by have := k2.isLt; omega⟩).1 (by simp) with ⟨u2, hu2⟩
          simp only [hu1, hu2] at heq; subst heq
          have := f.injective (hu1.trans hu2.symm)
          have : 2 * (k1.val + 1) = 2 * (k2.val + 1) := congrArg (fun p => p.2.val) this
          exact Fin.ext (by omega)
      have hB_card : B.card = m := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro k1 k2 heq
          rcases (validF_parity hf 0 ⟨2 * k1.val + 1, by have := k1.isLt; omega⟩).2 (by dsimp; omega) with ⟨v1, hv1⟩
          rcases (validF_parity hf 0 ⟨2 * k2.val + 1, by have := k2.isLt; omega⟩).2 (by dsimp; omega) with ⟨v2, hv2⟩
          simp only [hv1, hv2] at heq; subst heq
          have := f.injective (hv1.trans hv2.symm)
          have : 2 * k1.val + 1 = 2 * k2.val + 1 := congrArg (fun p => p.2.val) this
          exact Fin.ext (by omega)
      have hAB_mem : (A, B) ∈ PowL ×ˢ PowR :=
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩,
          Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩⟩
      refine ⟨(∅, cutSet (A, B)), Finset.mem_image_of_mem _ hAB_mem, Finset.empty_subset _, ?_⟩
      have hL0_iff : ∀ u : V, u ∈ insert s A ↔ (f.symm (Sum.inl u)).1 = 0 := by
        intro u
        constructor
        · intro hu
          rcases Finset.mem_insert.mp hu with h | huA
          · subst h; have : f.symm (Sum.inl u) = (0, 0) := by rw [← hf.1, f.symm_apply_apply]
            rw [this]
          · rcases Finset.mem_image.mp huA with ⟨k, _, rfl⟩
            rcases (validF_parity hf 0 ⟨2 * (k.val + 1), by have := k.isLt; omega⟩).1 (by simp) with ⟨u0, hu0⟩
            rw [hu0]; dsimp
            have : f.symm (Sum.inl u0) = (0, ⟨2 * (k.val + 1), by have := k.isLt; omega⟩) := by
              rw [← hu0, f.symm_apply_apply]
            rw [this]
        · intro h0
          let q := f.symm (Sum.inl u)
          have hfq : f q = Sum.inl u := f.apply_symm_apply _
          have hq0 : q.1 = 0 := h0
          have hev : q.2.val % 2 = 0 := by
            by_contra hodd
            rcases (validF_parity hf q.1 q.2).2 (by omega) with ⟨v, hv⟩
            rw [hv] at hfq; exact Sum.inr_ne_inl hfq
          by_cases hz : q.2.val = 0
          · have hq_eq : q = (0, 0) := Prod.ext hq0 (Fin.ext hz)
            rw [hq_eq, hf.1] at hfq
            rw [Sum.inl.inj hfq]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            have hk_lt : q.2.val / 2 - 1 < m := by have := q.2.isLt; omega
            refine Finset.mem_image.mpr ⟨⟨q.2.val / 2 - 1, hk_lt⟩, Finset.mem_univ _, ?_⟩
            have hq_eq : (0, ⟨2 * (q.2.val / 2 - 1 + 1), by omega⟩) = q := Prod.ext hq0.symm (Fin.ext (by dsimp; omega))
            rw [hq_eq, hfq]
      have hR0_iff : ∀ v : V, v ∈ insert r B ↔ (f.symm (Sum.inr v)).1 = 0 := by
        intro v
        constructor
        · intro hv
          rcases Finset.mem_insert.mp hv with h | hvB
          · subst h; have : f.symm (Sum.inr v) = (0, Fin.last (2 * m + 1)) := by rw [← h0r, f.symm_apply_apply]
            rw [this]
          · rcases Finset.mem_image.mp hvB with ⟨k, _, rfl⟩
            rcases (validF_parity hf 0 ⟨2 * k.val + 1, by have := k.isLt; omega⟩).2 (by dsimp; omega) with ⟨v0, hv0⟩
            rw [hv0]; dsimp
            have : f.symm (Sum.inr v0) = (0, ⟨2 * k.val + 1, by have := k.isLt; omega⟩) := by
              rw [← hv0, f.symm_apply_apply]
            rw [this]
        · intro h0
          let q := f.symm (Sum.inr v)
          have hfq : f q = Sum.inr v := f.apply_symm_apply _
          have hq0 : q.1 = 0 := h0
          have hodd : q.2.val % 2 = 1 := by
            by_contra hev
            rcases (validF_parity hf q.1 q.2).1 (by omega) with ⟨u, hu⟩
            rw [hu] at hfq; exact Sum.inl_ne_inr hfq
          by_cases hl' : q.2.val = 2 * m + 1
          · have hq_eq : q = (0, Fin.last (2 * m + 1)) := Prod.ext hq0 (Fin.ext hl')
            rw [hq_eq, h0r] at hfq
            rw [Sum.inr.inj hfq]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            have hk_lt : q.2.val / 2 < m := by have := q.2.isLt; omega
            refine Finset.mem_image.mpr ⟨⟨q.2.val / 2, hk_lt⟩, Finset.mem_univ _, ?_⟩
            have hq_eq : (0, ⟨2 * (q.2.val / 2) + 1, by omega⟩) = q := Prod.ext hq0.symm (Fin.ext (by dsimp; omega))
            rw [hq_eq, hfq]
      rw [Finset.disjoint_left]
      intro e heC heD
      rcases (mem_pathEdges_iff hf e).mp heD with ⟨j, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hs1 : (f.symm (Sum.inl e.1)).1 = j := by rw [← h1, f.symm_apply_apply]
        have hs2 : (f.symm (Sum.inr e.2)).1 = j := by rw [← h2, f.symm_apply_apply]
        dsimp [cutSet] at heC
        rcases Finset.mem_union.mp heC with h | h
        · rcases Finset.mem_product.mp h with ⟨a, b⟩
          exact (Finset.mem_compl.mp b) ((hR0_iff e.2).mpr (hs2.trans (hs1.symm.trans ((hL0_iff e.1).mp a))))
        · rcases Finset.mem_product.mp h with ⟨a, b⟩
          exact (Finset.mem_compl.mp a) ((hL0_iff e.1).mpr (hs1.trans (hs2.symm.trans ((hR0_iff e.2).mp b))))
      · have hs1 : (f.symm (Sum.inl e.1)).1 = j := by rw [← h2, f.symm_apply_apply]
        have hs2 : (f.symm (Sum.inr e.2)).1 = j := by rw [← h1, f.symm_apply_apply]
        dsimp [cutSet] at heC
        rcases Finset.mem_union.mp heC with h | h
        · rcases Finset.mem_product.mp h with ⟨a, b⟩
          exact (Finset.mem_compl.mp b) ((hR0_iff e.2).mpr (hs2.trans (hs1.symm.trans ((hL0_iff e.1).mp a))))
        · rcases Finset.mem_product.mp h with ⟨a, b⟩
          exact (Finset.mem_compl.mp a) ((hL0_iff e.1).mpr (hs1.trans (hs2.symm.trans ((hR0_iff e.2).mp b))))
    · rintro ⟨u, hu, _, hdisj⟩
      rcases Finset.mem_image.mp hu with ⟨AB, hAB, rfl⟩
      rcases Finset.mem_product.mp hAB with ⟨_, hB⟩
      have hBsub : AB.2 ⊆ VR_set := (Finset.mem_powersetCard.mp hB).1
      have ht_not : t ∉ insert r AB.2 := by
        intro ht
        rcases Finset.mem_insert.mp ht with htr' | htB
        · exact htr htr'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub htB)).2).1 rfl
      have hstay : ∀ (k : Nat) (hk : k < 2 * m + 2),
          (∀ u0, f (0, ⟨k, hk⟩) = Sum.inl u0 → u0 ∈ insert s AB.1) ∧
          (∀ v0, f (0, ⟨k, hk⟩) = Sum.inr v0 → v0 ∈ insert r AB.2) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨fun u0 hu0 => ?_, fun v0 hv0 => ?_⟩
          · change f (0, 0) = Sum.inl u0 at hu0; rw [hf.1] at hu0; rw [← Sum.inl.inj hu0]; exact Finset.mem_insert_self _ _
          · change f (0, 0) = Sum.inr v0 at hv0; rw [hf.1] at hv0; exact (Sum.inl_ne_inr hv0).elim
        | succ k ih =>
          intro hk
          have hih := ih (by omega)
          have hspec := stepEdge_spec hf 0 ⟨k, by omega⟩
          have hsucc_eq : (⟨k, by omega⟩ : Fin (2 * m + 1)).succ = ⟨k + 1, hk⟩ := rfl
          rw [hsucc_eq] at hspec
          have hmem : stepEdge f (0, ⟨k, by omega⟩) ∈ pathEdges f :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hnotC : stepEdge f (0, ⟨k, by omega⟩) ∉ cutSet AB :=
            Finset.disjoint_left.mp hdisj |> fun h => fun hC => h hC hmem
          refine ⟨fun u0 hu0 => ?_, fun v0 hv0 => ?_⟩
          · rcases hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
            · rw [h2] at hu0; exact (Sum.inr_ne_inl hu0).elim
            · have hv_in : (stepEdge f (0, ⟨k, by omega⟩)).2 ∈ insert r AB.2 := hih.2 _ h1
              rw [h2] at hu0; have heq := Sum.inl.inj hu0; subst heq
              by_contra hnot
              apply hnotC
              exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hnot, hv_in⟩)
          · rcases hspec with ⟨h1, h2⟩ | ⟨_, h2⟩
            · have hu_in : (stepEdge f (0, ⟨k, by omega⟩)).1 ∈ insert s AB.1 := hih.1 _ h1
              rw [h2] at hv0; have heq := Sum.inr.inj hv0; subst heq
              by_contra hnot
              apply hnotC
              exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu_in, Finset.mem_compl.mpr hnot⟩)
            · rw [h2] at hv0; exact (Sum.inl_ne_inr hv0).elim
      rcases hf.2.2.1 with ⟨h0t, _⟩ | ⟨h0r, _⟩
      · exact (ht_not ((hstay (2 * m + 1) (by omega)).2 t h0t)).elim
      · exact h0r

lemma part1_main {m : Nat} {s l t r : Fin (2 * m + 2)} (hsl : s ≠ l) (htr : t ≠ r)
    (U : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) × Finset (Fin (2 * m + 2) × Fin (2 * m + 2))))
    (hcov : ∀ f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
      validF s l t r f →
      (f (0, Fin.last (2 * m + 1)) = Sum.inr r ↔
        ∃ u ∈ U, u.1 ⊆ pathEdges f ∧ Disjoint u.2 (pathEdges f)))
    (h : Nat) (hlt : h < 2 * m + 1) :
    let scale := h.factorial * (2 * m + 1).choose h
    2 ^ (2 * m) * scale ≤ ∑ u ∈ U, min scale (8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h) := by
  classical
  let scale := h.factorial * (2 * m + 1).choose h
  have hG_pos : 0 < Fintype.card (GoodParam s l t r) :=
    Fintype.card_pos_iff.mpr (goodParam_nonempty hsl htr)
  let covG (u : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) × Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) :
      Finset (GoodParam s l t r) :=
    Finset.univ.filter (fun g => u.1 ⊆ pathEdges (mkGoodF hsl htr g) ∧ Disjoint u.2 (pathEdges (mkGoodF hsl htr g)))
  have hcover_all : (Finset.univ : Finset (GoodParam s l t r)) ⊆ U.biUnion covG := by
    intro g _
    have hgood := (hcov (mkGoodF hsl htr g) (mkGoodF_valid hsl htr g)).mp (mkGoodF_ends_r hsl htr g)
    rcases hgood with ⟨u, huU, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hsum_cov : Fintype.card (GoodParam s l t r) ≤ ∑ u ∈ U, (covG u).card := by
    calc Fintype.card (GoodParam s l t r)
        = (Finset.univ : Finset (GoodParam s l t r)).card := (Finset.card_univ).symm
      _ ≤ (U.biUnion covG).card := Finset.card_le_card hcover_all
      _ ≤ ∑ u ∈ U, (covG u).card := Finset.card_biUnion_le
  have hper_u : ∀ u ∈ U,
      2 ^ (2 * m) * scale * (covG u).card ≤
        min scale (8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h) * Fintype.card (GoodParam s l t r) := by
    intro u huU
    by_cases hemp : (covG u).card = 0
    · simp [hemp]
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hemp) with ⟨g0, hg0⟩
      have hu1_card : u.1.card ≤ 2 * (2 * m + 1) := by
        have hsub : u.1 ⊆ pathEdges (mkGoodF hsl htr g0) := (Finset.mem_filter.mp hg0).2.1
        calc u.1.card ≤ (pathEdges (mkGoodF hsl htr g0)).card := Finset.card_le_card hsub
          _ = 2 * (2 * m + 1) := card_pathEdges (mkGoodF_valid hsl htr g0)
      let W := u.1 ∪ u.2
      have hW_card : W.card ≤ 2 * (2 * m + 1) + u.2.card :=
        le_trans (Finset.card_union_le u.1 u.2) (Nat.add_le_add_right hu1_card _)
      have hhits : ∀ g ∈ covG u, ∀ i0 : Fin (2 * m + 1), ∃ e ∈ W, edgeStep g e i0 := by
        intro g hg i0
        by_contra hnone
        push_neg at hnone
        let f' := (tailSwap m i0).trans (mkGoodF hsl htr g)
        have hf'_valid := tailSwap_valid hsl htr g i0
        have hf'_bad : f' (0, Fin.last (2 * m + 1)) ≠ Sum.inr r := by
          have h0l : tailSwap m i0 (0, Fin.last (2 * m + 1)) = (1, Fin.last (2 * m + 1)) := by
            have := i0.isLt
            dsimp [tailSwap, Fin.last]; rw [if_neg (by omega)]
          have h1t : mkGoodF hsl htr g (1, Fin.last (2 * m + 1)) = Sum.inr t := by
            simp [mkGoodF, mkGoodFun, Fin.last]
          dsimp [f']; rw [h0l, h1t]
          intro heq; exact htr (Sum.inr.inj heq)
        have hsub' : u.1 ⊆ pathEdges f' := by
          intro e he1
          have heD : e ∈ pathEdges (mkGoodF hsl htr g) := (Finset.mem_filter.mp hg).2.1 he1
          rcases tailSwap_symmDiff_edgeStep hsl htr g i0 e with hiff | hst
          · exact hiff.mp heD
          · exact (hnone e (Finset.mem_union_left _ he1) hst).elim
        have hdisj' : Disjoint u.2 (pathEdges f') := by
          rw [Finset.disjoint_left]
          intro e he2 heD'
          have hnotD : e ∉ pathEdges (mkGoodF hsl htr g) :=
            Finset.disjoint_left.mp (Finset.mem_filter.mp hg).2.2 he2
          rcases tailSwap_symmDiff_edgeStep hsl htr g i0 e with hiff | hst
          · exact hnotD (hiff.mpr heD')
          · exact hnone e (Finset.mem_union_right _ he2) hst
        exact hf'_bad ((hcov f' hf'_valid).mpr ⟨u, huU, hsub', hdisj'⟩)
      have hone_per_orbit : ∀ g ∈ covG u, ∀ x : Fin (2 * m) → Bool,
          flipParam x g ∈ covG u → x = fun _ => false := by
        intro g hg x hgx
        by_contra hne
        rcases flipParam_step_disjoint hsl htr g x hne with ⟨i0, hdisj_i0⟩
        rcases hhits g hg i0 with ⟨e, heW, hst⟩
        rcases Finset.mem_union.mp heW with he1 | he2
        · exact (hdisj_i0 e hst).1 ⟨(Finset.mem_filter.mp hg).2.1 he1, (Finset.mem_filter.mp hgx).2.1 he1⟩
        · have hnot1 : e ∉ pathEdges (mkGoodF hsl htr g) :=
            Finset.disjoint_left.mp (Finset.mem_filter.mp hg).2.2 he2
          have hnot2 : e ∉ pathEdges (mkGoodF hsl htr (flipParam x g)) :=
            Finset.disjoint_left.mp (Finset.mem_filter.mp hgx).2.2 he2
          rcases (hdisj_i0 e hst).2 with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
      let H := (Finset.univ : Finset (GoodParam s l t r)).filter
        (fun g => ∀ i : Fin (2 * m + 1), ∃ e ∈ W, edgeStep g e i)
      have hH_sub : covG u ⊆ H := fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhits g hg⟩
      have hH_inv : ∀ (x : Fin (2 * m) → Bool) (g : GoodParam s l t r), g ∈ H → flipParam x g ∈ H := by
        intro x g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        rcases (Finset.mem_filter.mp hg).2 i with ⟨e, heW, hst⟩
        exact ⟨e, heW, (flipParam_edgeStep x g e i).mpr hst⟩
      have horb1 : 2 ^ (2 * m) * (covG u).card ≤ Fintype.card (GoodParam s l t r) := by
        have := orbit_card_le (covG u) Finset.univ (Finset.subset_univ _) (fun _ _ _ => Finset.mem_univ _) hone_per_orbit
        simpa using this
      have horb2 : 2 ^ (2 * m) * (covG u).card ≤ H.card :=
        orbit_card_le (covG u) H hH_sub hH_inv hone_per_orbit
      rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
      refine le_min ?_ ?_
      · calc 2 ^ (2 * m) * scale * (covG u).card
            = scale * (2 ^ (2 * m) * (covG u).card) := by ring
          _ ≤ scale * Fintype.card (GoodParam s l t r) := Nat.mul_le_mul_left _ horb1
      · calc 2 ^ (2 * m) * scale * (covG u).card
            = (2 ^ (2 * m) * (covG u).card) * scale := by ring
          _ ≤ H.card * scale := Nat.mul_le_mul_right _ horb2
          _ ≤ 8 ^ h * W.card.choose h * Fintype.card (GoodParam s l t r) :=
                hitsAllSteps_bound hsl htr W h hlt
          _ ≤ 8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h * Fintype.card (GoodParam s l t r) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose h hW_card))
  have hmul : 2 ^ (2 * m) * scale * Fintype.card (GoodParam s l t r) ≤
      (∑ u ∈ U, min scale (8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h)) * Fintype.card (GoodParam s l t r) := by
    calc 2 ^ (2 * m) * scale * Fintype.card (GoodParam s l t r)
        ≤ 2 ^ (2 * m) * scale * ∑ u ∈ U, (covG u).card := Nat.mul_le_mul_left _ hsum_cov
      _ = ∑ u ∈ U, 2 ^ (2 * m) * scale * (covG u).card := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ U, min scale (8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h) * Fintype.card (GoodParam s l t r) :=
            Finset.sum_le_sum hper_u
      _ = (∑ u ∈ U, min scale (8 ^ h * (2 * (2 * m + 1) + u.2.card).choose h)) * Fintype.card (GoodParam s l t r) :=
            (Finset.sum_mul _ _ _).symm
  exact Nat.le_of_mul_le_mul_right hmul hG_pos

end PEqualNP.Outside.L_lib_3040_aux

open PEqualNP.Outside.L_lib_3040_aux in
theorem PEqualNP.Outside.L_lib_3040 :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∀ m : ℕ,
      let len := 2*m+1
      let n := len+1
      let V := Fin n
      let E := V × V
      ∀ s l t r : V, s ≠ l → t ≠ r →
      let F := Finset.univ.filter (fun D : Finset E =>
        D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
          f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
          ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
           (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
          ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
            (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
            (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
      let good := fun D : Finset E =>
        ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
          (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
      let Term := Finset E × Finset E
      let exactCover := fun (U : Finset Term) => ∀ D ∈ F,
        good D ↔ ∃ u ∈ U, u.1 ⊆ D ∧ Disjoint u.2 D
      (∀ U : Finset Term, exactCover U → ∀ h : ℕ, h < len →
        let scale := h.factorial * len.choose h
        2^(len-1)*scale ≤ ∑ u ∈ U, min scale (8^h * (2*len+u.2.card).choose h)) ∧
      (∃ U : Finset Term, exactCover U ∧ U.card ≤ (((n-2).choose m)*m.factorial)^2 ∧
        ∀ u ∈ U, u.2 = ∅ ∧ u.1.card = len) ∧
      (∃ U : Finset Term, exactCover U ∧ U.card ≤ ((n-2).choose m)^2 ∧
        ∀ u ∈ U, u.1 = ∅ ∧ 2*u.2.card = n*n) := by
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  intro m len n V E s l t r hsl htr F good Term exactCover
  have hF_iff : ∀ D : Finset E, D ∈ F ↔ ∃ f, validF s l t r f ∧ D = pathEdges f := by
    intro D
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcard, f, h0, h1, hlast, hstep⟩
      have hf : validF s l t r f := ⟨h0, h1, hlast, fun j i => by
        rcases hstep j i with ⟨e, _, he | he⟩
        · exact Or.inl ⟨e.1, e.2, he⟩
        · exact Or.inr ⟨e.1, e.2, he⟩⟩
      have hsub : pathEdges f ⊆ D := by
        intro e he
        rcases (mem_pathEdges_iff hf e).mp he with ⟨j, i, hji⟩
        rcases hstep j i with ⟨e', he'D, hji'⟩
        have heq : e = e' := by
          rcases hji with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hji' with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · exact Prod.ext (Sum.inl.inj (a1.symm.trans a2)) (Sum.inr.inj (b1.symm.trans b2))
          · exact (Sum.inl_ne_inr (a1.symm.trans a2)).elim
          · exact (Sum.inr_ne_inl (a1.symm.trans a2)).elim
          · exact Prod.ext (Sum.inl.inj (b1.symm.trans b2)) (Sum.inr.inj (a1.symm.trans a2))
        rwa [heq]
      have heq : pathEdges f = D := Finset.eq_of_subset_of_card_le hsub (by rw [card_pathEdges hf, hcard])
      exact ⟨f, hf, heq.symm⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨card_pathEdges hf, f, hf.1, hf.2.1, hf.2.2.1, fun j i => ?_⟩
      exact ⟨stepEdge f (j, i), stepEdge_mem_pathEdges f j i, stepEdge_spec hf j i⟩
  have hcov_iff : ∀ U : Finset Term, exactCover U ↔
      ∀ f : (Fin 2 × Fin (2 * m + 2)) ≃ (V ⊕ V), validF s l t r f →
        (f (0, Fin.last (2 * m + 1)) = Sum.inr r ↔ ∃ u ∈ U, u.1 ⊆ pathEdges f ∧ Disjoint u.2 (pathEdges f)) := by
    intro U
    constructor
    · intro hU f hf
      have h1 := hU (pathEdges f) ((hF_iff _).mpr ⟨f, hf, rfl⟩)
      rw [← good_iff_ends_at_r htr hf]
      exact h1
    · intro hU D hD
      rcases (hF_iff D).mp hD with ⟨f, hf, rfl⟩
      dsimp only [good]; rw [good_iff_ends_at_r htr hf]
      exact hU f hf
  refine ⟨?_, ?_, ?_⟩
  · intro U hU h hlt
    exact part1_main hsl htr U ((hcov_iff U).mp hU) h hlt
  · rcases part2_construction hsl htr with ⟨U, hcard, hprop, hcov⟩
    exact ⟨U, (hcov_iff U).mpr hcov, hcard, hprop⟩
  · rcases part3_construction hsl htr with ⟨U, hcard, hprop, hcov⟩
    exact ⟨U, (hcov_iff U).mpr hcov, hcard, hprop⟩
