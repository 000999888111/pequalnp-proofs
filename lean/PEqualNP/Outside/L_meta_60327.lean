import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60327

noncomputable section

open Classical

private abbrev I (n : Nat) := Fin n
private abbrev V (n : Nat) := I n × Bool
private abbrev X (n : Nat) := Finset (V n)
private abbrev W2 (n : Nat) := Finset (Fin (2 * n))
private abbrev F2 (n : Nat) := (Fin (2 * n) → Bool) → Bool

private def eV (n : Nat) : V n ≃ Fin (2 * n) where
  toFun v := ⟨2 * v.1.val + if v.2 then 1 else 0, by cases v.2 <;> simp <;> omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, k.val % 2 == 1)
  left_inv v := by
    rcases v with ⟨⟨i, hi⟩, b⟩
    cases b <;> ext <;> simp <;> omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    ext
    dsimp
    by_cases h : k % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

private def color2 (n : Nat) (k : Fin (2 * n)) : Fin n :=
  ((eV n).symm k).1

private lemma color2_eV {n : Nat} (i : I n) (b : Bool) : color2 n (eV n (i, b)) = i := by
  simp [color2]

private lemma color2_surj (n : Nat) : Function.Surjective (color2 n) :=
  fun i => ⟨eV n (i, false), color2_eV i false⟩

private def edges2 (n : Nat) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.image (fun i : I n => (eV n (i, false), eV n (i, true)))

private lemma edges2_sorted (n : Nat) : ∀ e ∈ edges2 n, e.1 < e.2 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  change 2 * i.val + 0 < 2 * i.val + 1
  omega

private lemma edges2_card (n : Nat) : (edges2 n).card = n := by
  unfold edges2
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h1 := congrArg Prod.fst hij
    have h2 := (eV n).injective h1
    exact congrArg Prod.fst h2

private lemma edges2_classes (n : Nat) (Z : Finset (Fin (2 * n))) :
    (∀ e ∈ edges2 n, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ a b, color2 n a = color2 n b → (a ∈ Z ↔ b ∈ Z) := by
  constructor
  · intro h a b hab
    have hpair : ∀ i : I n, eV n (i, false) ∈ Z ↔ eV n (i, true) ∈ Z := fun i =>
      h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨⟨i, bi⟩, rfl⟩ := (eV n).surjective a
    obtain ⟨⟨j, bj⟩, rfl⟩ := (eV n).surjective b
    simp only [color2_eV] at hab
    subst hab
    cases bi <;> cases bj
    · rfl
    · exact hpair i
    · exact (hpair i).symm
    · rfl
  · intro h e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact h _ _ (by simp [color2_eV])

private def mapX (n : Nat) : X n ≃ W2 n :=
  Equiv.finsetCongr (eV n)

private lemma mem_mapX {n : Nat} (x : X n) (v : V n) :
    eV n v ∈ mapX n x ↔ v ∈ x := by
  simp [mapX]

private lemma mem_mapX_symm {n : Nat} (u : W2 n) (v : V n) :
    v ∈ (mapX n).symm u ↔ eV n v ∈ u := by
  rw [← mem_mapX, Equiv.apply_symm_apply]

private lemma wires_length_eq (gates : List PEqualNP.CircuitLowerBounds.Gate) (inp : List Bool) :
    (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ inp).length = inp.length + gates.length := by
  have hgen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (acc : List Bool),
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; simp
    | cons g gs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact hgen gates inp

private lemma remap_wires {m : Nat} (σ : Nat → Nat) (hσ : ∀ a < m, σ a < m)
    (inp1 inp2 : List Bool) (h1 : inp1.length = m) (h2 : inp2.length = m)
    (hagree : ∀ a < m, inp2.getD (σ a) false = inp1.getD a false)
    (gates : List PEqualNP.CircuitLowerBounds.Gate)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack m ⟨gates, 0⟩) :
    let rWire := fun a => if a < m then σ a else a
    let gates' := gates.map (fun g => ⟨g.op, g.inputs.map rWire⟩)
    let w1 := PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ inp1
    let w2 := PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates', 0⟩ inp2
    ∀ k < m + gates.length, w2.getD (rWire k) false = w1.getD k false := by
  intro rWire
  have hfold : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (∀ (idx : Nat) (hidx : idx < gs.length), ∀ a ∈ gs[idx].inputs, a < m + idx) →
      ∀ k < m + gs.length,
        ((gs.map (fun g => (⟨g.op, g.inputs.map rWire⟩ : PEqualNP.CircuitLowerBounds.Gate))).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp2).getD (rWire k) false =
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp1).getD k false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ k hk
      simp only [List.map_nil, List.foldl_nil, List.length_nil, Nat.add_zero] at hk ⊢
      simp only [rWire, hk, ↓reduceIte]
      exact hagree k hk
    | append_singleton gs g ih =>
      intro hrb k hk
      have hrb_pre : ∀ (idx : Nat) (hidx : idx < gs.length), ∀ a ∈ gs[idx].inputs, a < m + idx := by
        intro idx hidx a ha
        have hidx' : idx < (gs ++ [g]).length := by simp; omega
        have hget : (gs ++ [g])[idx]'hidx' = gs[idx]'hidx := List.getElem_append_left hidx
        rw [← hget] at ha
        exact hrb idx hidx' a ha
      have hrb_g : ∀ a ∈ g.inputs, a < m + gs.length := by
        have hidx' : gs.length < (gs ++ [g]).length := by simp
        have hget : (gs ++ [g])[gs.length]'hidx' = g := by simp
        intro a ha
        rw [← hget] at ha
        exact hrb gs.length hidx' a ha
      let gs' := gs.map (fun g => (⟨g.op, g.inputs.map rWire⟩ : PEqualNP.CircuitLowerBounds.Gate))
      let g' : PEqualNP.CircuitLowerBounds.Gate := ⟨g.op, g.inputs.map rWire⟩
      let step := fun (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
      let w1 := gs.foldl step inp1
      let w2 := gs'.foldl step inp2
      have hw1_len : w1.length = m + gs.length := by
        have h := wires_length_eq gs inp1
        simpa [w1, step, PEqualNP.CircuitLowerBounds.Circuit.wires, h1] using h
      have hw2_len : w2.length = m + gs.length := by
        have h := wires_length_eq gs' inp2
        simpa [w2, gs', step, PEqualNP.CircuitLowerBounds.Circuit.wires, h2] using h
      have hpre := ih hrb_pre
      have hg_eval : g'.op.eval (g'.inputs.map fun i => w2.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) := by
        congr 1
        simp only [g', List.map_map, Function.comp_def]
        exact List.map_congr_left (fun a ha => hpre a (hrb_g a ha))
      have hstep1 : (gs ++ [g]).foldl step inp1 = w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)] := by
        simp [w1, step]
      have hstep2 : ((gs ++ [g]).map (fun g => (⟨g.op, g.inputs.map rWire⟩ : PEqualNP.CircuitLowerBounds.Gate))).foldl step inp2 =
          w2 ++ [g'.op.eval (g'.inputs.map fun i => w2.getD i false)] := by
        simp [w2, gs', g', step]
      change (((gs ++ [g]).map (fun g => (⟨g.op, g.inputs.map rWire⟩ : PEqualNP.CircuitLowerBounds.Gate))).foldl step inp2).getD (rWire k) false =
        ((gs ++ [g]).foldl step inp1).getD k false
      rw [hstep1, hstep2, hg_eval]
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < m + gs.length
      · have hrlt : rWire k < w2.length := by
          rw [hw2_len]
          dsimp [rWire]
          split_ifs with hkm
          · exact lt_of_lt_of_le (hσ k hkm) (Nat.le_add_right m gs.length)
          · exact hlt
        have hlt1 : k < w1.length := hw1_len.symm ▸ hlt
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left hrlt, List.getElem_append_left hlt1,
          ← List.getD_eq_getElem _ _ hrlt, ← List.getD_eq_getElem _ _ hlt1]
        exact hpre k hlt
      · have hkeq : k = m + gs.length := by omega
        subst hkeq
        have hrk : rWire (m + gs.length) = m + gs.length := by
          dsimp [rWire]
          split_ifs with h
          · omega
          · rfl
        rw [hrk, List.getD_eq_getElem _ _ (by simp [hw2_len]), List.getD_eq_getElem _ _ (by simp [hw1_len]),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hw1_len, hw2_len]
  have hrb' : ∀ (idx : Nat) (hidx : idx < gates.length), ∀ a ∈ gates[idx].inputs, a < m + idx := by
    intro idx hidx a ha
    have hgate : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gates, 0⟩ idx = gates[idx] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      exact List.getD_eq_getElem _ _ hidx
    rw [← hgate] at ha
    exact hRB idx hidx a ha
  exact hfold gates hrb'

private lemma fits_transport {α β : Type} (e : α ≃ β)
    (L1 : List (α → Bool)) (L2 : List (β → Bool))
    (hsurj : ∀ f ∈ L1, ∃ j < L2.length, ∀ x, L2.getD j (fun _ => false) (e x) = f x)
    (A : Finset α) (T1 : Finset (α → Bool)) (T2 : Finset (β → Bool))
    (hT : ∀ g ∈ T2, (fun x => g (e x)) ∈ T1)
    (p : Nat) (hlen : L1.length = L2.length)
    (hfit : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L1.length C ∧
      C.output < L1.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ T1, ∃ j < L1.length + C.size,
        ∀ x ∈ A, (C.wires (L1.map (fun g => g x))).getD j false = f x) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L2.length C ∧
      C.output < L2.length + C.size ∧ C.size ≤ p ∧ ∀ g ∈ T2, ∃ j < L2.length + C.size,
        ∀ y ∈ A.map e.toEmbedding, (C.wires (L2.map (fun f => f y))).getD j false = g y := by
  obtain ⟨C, hM, hRB, hOut, hSz, hEval⟩ := hfit
  let m := L1.length
  have hchoice : ∀ a : Nat, a < m → ∃ j < L2.length, ∀ x, L2.getD j (fun _ => false) (e x) = L1.getD a (fun _ => false) x := by
    intro a ha
    have hmem : L1[a] ∈ L1 := List.getElem_mem ha
    obtain ⟨j, hj, hjeq⟩ := hsurj L1[a] hmem
    refine ⟨j, hj, fun x => ?_⟩
    rw [List.getD_eq_getElem _ _ ha]
    exact hjeq x
  let σ : Nat → Nat := fun a => if h : a < m then (hchoice a h).choose else a
  have hσ_lt : ∀ a < m, σ a < m := by
    intro a ha
    simp only [σ, ha, ↓reduceDIte]
    have h1 := (hchoice a ha).choose_spec.1
    omega
  have hσ_eq : ∀ a (ha : a < m) (x : α),
      (L2.map (fun f => f (e x))).getD (σ a) false = (L1.map (fun f => f x)).getD a false := by
    intro a ha x
    have h1 : σ a < L2.length := by have := hσ_lt a ha; omega
    have hspec := (hchoice a ha).choose_spec.2 x
    have hσval : σ a = (hchoice a ha).choose := by simp [σ, ha]
    rw [List.getD_eq_getElem _ _ (by simp [h1]), List.getD_eq_getElem _ _ (by simp [m, ha]),
      List.getElem_map, List.getElem_map]
    rw [← List.getD_eq_getElem L2 (fun _ => false) h1, ← List.getD_eq_getElem L1 (fun _ => false) ha, hσval]
    exact hspec
  let rWire : Nat → Nat := fun a => if a < m then σ a else a
  let C' : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map rWire⟩), rWire C.output⟩
  have hC'_size : C'.size = C.size := by simp [PEqualNP.CircuitLowerBounds.Circuit.size, C']
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hop, hlen0⟩ := hM g0 hg0
    exact ⟨hop, by simpa using hlen0⟩
  · intro idx hidx a ha
    have hidx' : idx < C.gates.length := by simpa [C'] using hidx
    have hgate' : PEqualNP.MetaComplexity.NestedCover.gateAt C' idx =
        ⟨C.gates[idx].op, C.gates[idx].inputs.map rWire⟩ := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem _ _ hidx]
      simp [C']
    have hgate : PEqualNP.MetaComplexity.NestedCover.gateAt C idx = C.gates[idx] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      exact List.getD_eq_getElem _ _ hidx'
    rw [hgate'] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    have ha0_lt := hRB idx hidx' a0 (hgate.symm ▸ ha0)
    rw [← hlen]
    dsimp [rWire]
    split_ifs with hlt
    · exact lt_of_lt_of_le (hσ_lt a0 hlt) (Nat.le_add_right m idx)
    · exact ha0_lt
  · rw [hC'_size, ← hlen]
    dsimp [C', rWire]
    split_ifs with hlt
    · exact lt_of_lt_of_le (hσ_lt C.output hlt) (Nat.le_add_right m C.size)
    · exact hOut
  · rw [hC'_size]; exact hSz
  · intro g hg
    obtain ⟨j, hj, hje⟩ := hEval (fun x => g (e x)) (hT g hg)
    refine ⟨rWire j, ?_, ?_⟩
    · rw [hC'_size, ← hlen]
      dsimp [rWire]
      split_ifs with hlt
      · exact lt_of_lt_of_le (hσ_lt j hlt) (Nat.le_add_right m C.size)
      · exact hj
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hw := remap_wires σ hσ_lt (L1.map (fun f => f x)) (L2.map (fun f => f (e x)))
        (by simp [m]) (by simp [m, hlen]) (fun a ha => hσ_eq a ha x) C.gates hRB j hj
      exact hw.trans (hje x hx)

private abbrev bitX {n : Nat} (v : V n) (x : X n) : Bool := decide (v ∈ x)
private abbrev negX {n : Nat} (v : V n) (x : X n) : Bool := !(bitX v x)
private abbrev sameX {n : Nat} (j : I n) (x : X n) : Bool := bitX (j, false) x == bitX (j, true) x

private abbrev rawX (n : Nat) : Finset (X n → Bool) :=
  {fun _ => false, fun _ => true} ∪
    Finset.univ.image bitX ∪ Finset.univ.image sameX ∪ Finset.univ.image (fun j x => !(sameX j x))

private abbrev needX (n : Nat) : Finset (X n → Bool) :=
  Finset.univ.image negX ∪
    Finset.univ.image (fun j x => negX (j, false) x && negX (j, true) x) ∪
    Finset.univ.image (fun j x => bitX (j, false) x && negX (j, true) x) ∪
    Finset.univ.image (fun j x => negX (j, false) x && bitX (j, true) x)

private abbrev raw2 (n : Nat) : Finset (F2 n) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    (edges2 n).image (fun e x => x e.1 == x e.2) ∪ (edges2 n).image (fun e x => xor (x e.1) (x e.2))

private abbrev target2 (n : Nat) : Finset (F2 n) :=
  Finset.univ.image (fun i x => !(x i)) ∪
    (edges2 n).image (fun e x => !(x e.1) && !(x e.2)) ∪
    (edges2 n).image (fun e x => x e.1 && !(x e.2)) ∪
    (edges2 n).image (fun e x => !(x e.1) && x e.2)

private abbrev val2 {n : Nat} (f : F2 n) (u : W2 n) : Bool := f (fun i => decide (i ∈ u))

private abbrev bank2 (n : Nat) (S : W2 n) : Finset (W2 n → Bool) :=
  ({fun _ : W2 n => false, fun _ : W2 n => true} : Finset (W2 n → Bool)) ∪
    Finset.univ.image (fun i u => decide (i ∈ u)) ∪
    (edges2 n).image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
    (edges2 n).image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
    S.image (fun i u => decide (i ∉ u))

private lemma bank_image_eq (n : Nat) (S : X n) :
    (rawX n ∪ S.image negX).image (fun f (u : W2 n) => f ((mapX n).symm u)) = bank2 n (mapX n S) := by
  ext g
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_univ, true_and, edges2]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases hf with ((((rfl | rfl) | ⟨v, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨v, hv, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨eV n v, ?_⟩)))
      funext u; simp [mem_mapX_symm]
    · refine Or.inl (Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, ?_⟩))
      funext u
      by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [mem_mapX_symm, h1, h2]
    · refine Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, ?_⟩)
      funext u
      by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [mem_mapX_symm, h1, h2]
    · refine Or.inr ⟨eV n v, (mem_mapX S v).mpr hv, ?_⟩
      funext u
      by_cases h : eV n v ∈ u <;> simp [mem_mapX_symm, h]
  · intro hg
    rcases hg with ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨k, hk, rfl⟩
    · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))), rfl⟩
    · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))), rfl⟩
    · refine ⟨bitX ((eV n).symm k), Or.inl (Or.inl (Or.inl (Or.inr ⟨(eV n).symm k, rfl⟩))), ?_⟩
      funext u; simp [mem_mapX_symm]
    · refine ⟨sameX j, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), ?_⟩
      funext u
      by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [mem_mapX_symm, h1, h2]
    · refine ⟨fun x => !(sameX j x), Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      funext u
      by_cases h1 : eV n (j, false) ∈ u <;> by_cases h2 : eV n (j, true) ∈ u <;> simp [mem_mapX_symm, h1, h2]
    · refine ⟨negX ((eV n).symm k), Or.inr ⟨(eV n).symm k, ?_, rfl⟩, ?_⟩
      · have h := (mem_mapX S ((eV n).symm k)).mp (by simpa using hk)
        exact h
      · funext u
        by_cases h : k ∈ u <;> simp [mem_mapX_symm, h]

private lemma need_image_eq (n : Nat) :
    (needX n).image (fun f (u : W2 n) => f ((mapX n).symm u)) = (target2 n).image val2 := by
  ext g
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and, edges2]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases hf with (((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨fun x => !(x (eV n v)), Or.inl (Or.inl (Or.inl ⟨eV n v, rfl⟩)), ?_⟩
      funext u; simp [val2, mem_mapX_symm]
    · refine ⟨fun x => !(x (eV n (j, false))) && !(x (eV n (j, true))),
        Or.inl (Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩)), ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
    · refine ⟨fun x => x (eV n (j, false)) && !(x (eV n (j, true))),
        Or.inl (Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩), ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
    · refine ⟨fun x => !(x (eV n (j, false))) && x (eV n (j, true)),
        Or.inr ⟨(eV n (j, false), eV n (j, true)), ⟨j, rfl⟩, rfl⟩, ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
  · rintro ⟨f, hf, rfl⟩
    rcases hf with (((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨negX ((eV n).symm k), Or.inl (Or.inl (Or.inl ⟨(eV n).symm k, rfl⟩)), ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
    · refine ⟨fun x => negX (j, false) x && negX (j, true) x, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
    · refine ⟨fun x => bitX (j, false) x && negX (j, true) x, Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]
    · refine ⟨fun x => negX (j, false) x && bitX (j, true) x, Or.inr ⟨j, rfl⟩, ?_⟩
      funext u; simp [val2, bitX, negX, mem_mapX_symm]

private lemma fits_iff_fits2 (n : Nat) (A : Finset (X n)) (S : X n) (p : Nat) :
    (let L := (rawX n ∪ S.image negX).toList
     ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
       PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
       C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
         ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (let L := (bank2 n (mapX n S)).toList
     ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
       PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
       C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ (target2 n).image val2, ∃ j < L.length + C.size,
         ∀ u ∈ A.map (mapX n).toEmbedding, (C.wires (L.map (fun g => g u))).getD j false = f u) := by
  let L1 := (rawX n ∪ S.image negX).toList
  let L2 := (bank2 n (mapX n S)).toList
  have hinj : Function.Injective (fun (f : X n → Bool) (u : W2 n) => f ((mapX n).symm u)) := by
    intro f1 f2 h
    funext x
    have hx := congrFun h (mapX n x)
    simpa using hx
  have hlen : L1.length = L2.length := by
    simp only [L1, L2, Finset.length_toList, ← bank_image_eq n S, Finset.card_image_of_injective _ hinj]
  constructor
  · intro hfit
    refine fits_transport (mapX n) L1 L2 ?_ A (needX n) ((target2 n).image val2) ?_ p hlen hfit
    · intro f hf
      have hf' : f ∈ rawX n ∪ S.image negX := Finset.mem_toList.mp hf
      have hmem : (fun u => f ((mapX n).symm u)) ∈ L2 := by
        rw [Finset.mem_toList, ← bank_image_eq n S]
        exact Finset.mem_image_of_mem _ hf'
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      refine ⟨j, hj, fun x => ?_⟩
      rw [List.getD_eq_getElem _ _ hj, hjeq]
      simp
    · intro g hg
      rw [← need_image_eq n] at hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      simpa using hf
  · intro hfit
    have hA : A = (A.map (mapX n).toEmbedding).map (mapX n).symm.toEmbedding := by
      ext x; simp
    rw [hA]
    refine fits_transport (mapX n).symm L2 L1 ?_ (A.map (mapX n).toEmbedding)
      ((target2 n).image val2) (needX n) ?_ p hlen.symm hfit
    · intro g hg
      have hg' : g ∈ bank2 n (mapX n S) := Finset.mem_toList.mp hg
      rw [← bank_image_eq n S] at hg'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg'
      have hmem : f ∈ L1 := Finset.mem_toList.mpr hf
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      refine ⟨j, hj, fun u => ?_⟩
      rw [List.getD_eq_getElem _ _ hj, hjeq]
    · intro f hf
      have hmem : (fun u => f ((mapX n).symm u)) ∈ (target2 n).image val2 := by
        rw [← need_image_eq n]
        exact Finset.mem_image_of_mem _ hf
      exact hmem

private lemma target2_disjoint_raw2 (n : Nat) :
    ∀ f ∈ target2 n, ∀ g ∈ raw2 n, f ≠ g := by
  intro f hf g hg heq
  subst heq
  have hf_all : f (fun _ => true) = false := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, edges2] at hf
    rcases hf with (((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) <;> rfl
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, edges2] at hg
  rcases hg with ((((h | h) | ⟨k, h⟩) | ⟨e, ⟨j, rfl⟩, h⟩) | ⟨e, ⟨j, rfl⟩, h⟩)
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, edges2] at hf
    rcases hf with (((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩)
    · have h0 := congrFun h (fun _ => false); simp at h0
    · have h0 := congrFun h (fun _ => false); simp at h0
    · have h0 := congrFun h (fun t => decide (t = eV n (j, false)))
      have hne : eV n (j, true) ≠ eV n (j, false) := fun hc => by
        have := congrArg Prod.snd ((eV n).injective hc); simp at this
      simp [hne] at h0
    · have h0 := congrFun h (fun t => decide (t = eV n (j, true)))
      have hne : eV n (j, false) ≠ eV n (j, true) := fun hc => by
        have := congrArg Prod.snd ((eV n).injective hc); simp at this
      simp [hne] at h0
  · have h1 := congrFun h (fun _ => true); simp [hf_all] at h1
  · have h1 := congrFun h (fun _ => true); simp [hf_all] at h1
  · have h1 := congrFun h (fun _ => true); simp [hf_all] at h1
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, edges2] at hf
    rcases hf with (((⟨k, rfl⟩ | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩)
    · have h0 := congrFun h (fun _ => false); simp at h0
    · have h0 := congrFun h (fun _ => false); simp at h0
    · have h0 := congrFun h (fun t => decide (t = eV n (j, true)))
      have hne : eV n (j, false) ≠ eV n (j, true) := fun hc => by
        have := congrArg Prod.snd ((eV n).injective hc); simp at this
      by_cases hij : i = j
      · subst hij; simp [hne] at h0
      · have hne2 : eV n (i, false) ≠ eV n (j, true) := fun hc => hij (congrArg Prod.fst ((eV n).injective hc))
        simp [hne, hne2] at h0
    · have h0 := congrFun h (fun t => decide (t = eV n (j, false)))
      have hne : eV n (j, true) ≠ eV n (j, false) := fun hc => by
        have := congrArg Prod.snd ((eV n).injective hc); simp at this
      by_cases hij : i = j
      · subst hij; simp [hne] at h0
      · have hne2 : eV n (i, true) ≠ eV n (j, false) := fun hc => hij (congrArg Prod.fst ((eV n).injective hc))
        simp [hne, hne2] at h0

private def overlapX {n : Nat} (w : X n → Nat) (j : I n) : Nat :=
  (Finset.univ.filter (fun x : X n => (j, false) ∉ x ∧ (j, true) ∉ x)).sum
    (fun x => min (w x) (w (x ∪ {(j, false), (j, true)})))

private def distX {n : Nat} (w : X n → Nat) (f g : F2 n) : Nat :=
  (Finset.univ.filter (fun x : X n => val2 f (mapX n x) ≠ val2 g (mapX n x))).sum w

private lemma valid_iff_dist {n D : Nat} (hD : 0 < D) (w : X n → Nat) :
    (∀ loss : X n → Nat, (∑ x, loss x) < D → ∀ (seeds : X n) (gates : Nat),
      (let L := (rawX n ∪ seeds.image negX).toList
       ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
         C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
           ∀ x ∈ Finset.univ.filter (fun x : X n => loss x < w x),
             (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (let L := (rawX n ∪ seeds.image negX).toList
       ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
         C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
           ∀ x ∈ (Finset.univ : Finset (X n)),
             (C.wires (L.map (fun g => g x))).getD j false = f x)) ↔
    (∀ j : I n, D ≤ overlapX w j) ∧
    (∀ f ∈ target2 n, ∀ g ∈ target2 n, f ≠ g → D ≤ distX w f g) ∧
    (∀ f ∈ target2 n, ∀ g ∈ raw2 n, D ≤ distX w f g) := by
  have huniv : ∀ (seeds : W2 n) (gates : Nat),
      (let L := (bank2 n seeds).toList
       ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
         PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
         C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ (target2 n).image val2, ∃ j < L.length + C.size,
           ∀ u ∈ (Finset.univ : Finset (W2 n)), (C.wires (L.map (fun g => g u))).getD j false = f u) ↔
      (∀ j : I n, ∃ i ∈ seeds, color2 n i = j) ∧ 2 * n + 3 * (edges2 n).card - seeds.card ≤ gates := by
    have hcrit0 := PEqualNP.GraphSampleDistance.criterion (2 * n) n (edges2 n) (color2 n)
      (color2_surj n) (edges2_sorted n) (edges2_classes n) Finset.univ (fun _ => 1) 0 (fun _ _ => Nat.one_pos)
    dsimp only at hcrit0
    have hrhs0 :
        (∀ j : I n, 0 < (Finset.univ.filter (fun u : W2 n =>
          Disjoint u (Finset.univ.filter (fun i => color2 n i = j)) ∧
          u ∪ Finset.univ.filter (fun i => color2 n i = j) ∈ (Finset.univ : Finset (W2 n)))).sum
            (fun _ => min 1 1)) ∧
        (∀ f ∈ target2 n, ∀ g ∈ target2 n, f ≠ g →
          0 < (Finset.univ.filter (fun u : W2 n => val2 f u ≠ val2 g u)).sum (fun _ => 1)) ∧
        (∀ f ∈ target2 n, ∀ g ∈ raw2 n,
          0 < (Finset.univ.filter (fun u : W2 n => val2 f u ≠ val2 g u)).sum (fun _ => 1)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        have hmem : (∅ : W2 n) ∈ Finset.univ.filter (fun u : W2 n =>
            Disjoint u (Finset.univ.filter (fun i => color2 n i = j)) ∧
            u ∪ Finset.univ.filter (fun i => color2 n i = j) ∈ (Finset.univ : Finset (W2 n))) := by
          simp
        exact lt_of_lt_of_le Nat.one_pos (Finset.single_le_sum (f := fun _ => min 1 1) (fun _ _ => Nat.zero_le _) hmem)
      · intro f _ g _ hne
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
        let u : W2 n := Finset.univ.filter (fun i => x i = true)
        have hval : ∀ h : F2 n, val2 h u = h x := by
          intro h
          have heqx : (fun i => decide (i ∈ u)) = x := by
            funext i; by_cases hi : x i = true <;> simp [u, hi]
          exact congrArg h heqx
        have hmem : u ∈ Finset.univ.filter (fun u : W2 n => val2 f u ≠ val2 g u) := by
          simp [hval f, hval g, hx]
        exact lt_of_lt_of_le Nat.one_pos (Finset.single_le_sum (f := fun _ => 1) (fun _ _ => Nat.zero_le _) hmem)
      · intro f hf g hg
        have hne := target2_disjoint_raw2 n f hf g hg
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
        let u : W2 n := Finset.univ.filter (fun i => x i = true)
        have hval : ∀ h : F2 n, val2 h u = h x := by
          intro h
          have heqx : (fun i => decide (i ∈ u)) = x := by
            funext i; by_cases hi : x i = true <;> simp [u, hi]
          exact congrArg h heqx
        have hmem : u ∈ Finset.univ.filter (fun u : W2 n => val2 f u ≠ val2 g u) := by
          simp [hval f, hval g, hx]
        exact lt_of_lt_of_le Nat.one_pos (Finset.single_le_sum (f := fun _ => 1) (fun _ _ => Nat.zero_le _) hmem)
    have hlhs0 := hcrit0.mpr hrhs0 (fun _ => 0) (by simp)
    intro seeds gates
    have hfilt0 : Finset.univ.filter (fun _ : W2 n => (0 : Nat) < 1) = Finset.univ := by
      ext u; simp
    simpa only [hfilt0] using hlhs0 seeds gates
  let d0 := D - 1
  have hD_eq : D = d0 + 1 := (Nat.sub_add_cancel hD).symm
  let w2 : W2 n → Nat := fun u => w ((mapX n).symm u)
  let A2 : Finset (W2 n) := Finset.univ.filter (fun u => 0 < w2 u)
  have hA2_pos : ∀ u ∈ A2, 0 < w2 u := fun u hu => (Finset.mem_filter.mp hu).2
  have hcrit := PEqualNP.GraphSampleDistance.criterion (2 * n) n (edges2 n) (color2 n)
    (color2_surj n) (edges2_sorted n) (edges2_classes n) A2 w2 d0 hA2_pos
  dsimp only at hcrit
  have hblock : ∀ j : I n, Finset.univ.filter (fun i : Fin (2 * n) => color2 n i = j) =
      {eV n (j, false), eV n (j, true)} := by
    intro j
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨⟨i, b⟩, rfl⟩ := (eV n).surjective k
    simp only [color2_eV, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    cases b <;> simp
  have hover : ∀ j : I n,
      (A2.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color2 n i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color2 n i = j) ∈ A2)).sum
          (fun u => min (w2 u) (w2 (u ∪ Finset.univ.filter (fun i => color2 n i = j)))) =
      overlapX w j := by
    intro j
    have h1 : (A2.filter (fun u => Disjoint u (Finset.univ.filter (fun i => color2 n i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color2 n i = j) ∈ A2)).sum
          (fun u => min (w2 u) (w2 (u ∪ Finset.univ.filter (fun i => color2 n i = j)))) =
        (Finset.univ.filter (fun u : W2 n => Disjoint u (Finset.univ.filter (fun i => color2 n i = j)))).sum
          (fun u => min (w2 u) (w2 (u ∪ Finset.univ.filter (fun i => color2 n i = j)))) := by
      apply Finset.sum_subset
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2.1
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt, Nat.le_zero] at hnot
        by_cases hwu : 0 < w2 u
        · have hw2 := hnot hwu hu; simp [hw2]
        · have hw1 := Nat.eq_zero_of_not_pos hwu; simp [hw1]
    rw [h1]
    unfold overlapX
    symm
    refine Finset.sum_bij (fun x _ => mapX n x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblock j] at hx ⊢
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hx.1 ((mem_mapX x (j, false)).mp ha)
      · exact hx.2 ((mem_mapX x (j, true)).mp ha)
    · intro x1 _ x2 _ h; exact (mapX n).injective h
    · intro u hu
      refine ⟨(mapX n).symm u, ?_, (mapX n).apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblock j] at hu ⊢
      constructor
      · intro hmem
        have hmem' : eV n (j, false) ∈ u := by
          have := (mem_mapX ((mapX n).symm u) (j, false)).mpr hmem
          simpa using this
        exact Finset.disjoint_left.mp hu hmem' (Finset.mem_insert_self _ _)
      · intro hmem
        have hmem' : eV n (j, true) ∈ u := by
          have := (mem_mapX ((mapX n).symm u) (j, true)).mpr hmem
          simpa using this
        exact Finset.disjoint_left.mp hu hmem' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro x _
      have hunion : mapX n x ∪ Finset.univ.filter (fun i => color2 n i = j) =
          mapX n (x ∪ {(j, false), (j, true)}) := by
        rw [hblock j]
        ext k
        obtain ⟨v, rfl⟩ := (eV n).surjective k
        simp [mem_mapX]
      rw [hunion]
      simp [w2]
  have hgap : ∀ f g : F2 n, (A2.filter (fun u => val2 f u ≠ val2 g u)).sum w2 = distX w f g := by
    intro f g
    have h1 : (A2.filter (fun u => val2 f u ≠ val2 g u)).sum w2 =
        (Finset.univ.filter (fun u : W2 n => val2 f u ≠ val2 g u)).sum w2 := by
      apply Finset.sum_subset
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        by_contra hne
        exact hnot (Nat.pos_of_ne_zero hne) hu
    rw [h1]
    unfold distX
    symm
    refine Finset.sum_bij (fun x _ => mapX n x) ?_ ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x1 _ x2 _ h; exact (mapX n).injective h
    · intro u hu; exact ⟨(mapX n).symm u, by simpa using hu, by simp⟩
    · intro x _; simp [w2]
  have hmain_lhs :
      (∀ loss : X n → Nat, (∑ x, loss x) < D → ∀ (seeds : X n) (gates : Nat),
        (let L := (rawX n ∪ seeds.image negX).toList
         ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
           PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
           C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
             ∀ x ∈ Finset.univ.filter (fun x : X n => loss x < w x),
               (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (let L := (rawX n ∪ seeds.image negX).toList
         ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
           PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
           C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
             ∀ x ∈ (Finset.univ : Finset (X n)),
               (C.wires (L.map (fun g => g x))).getD j false = f x)) ↔
      (∀ lost : W2 n → Nat, A2.sum lost ≤ d0 → ∀ (S : W2 n) (p : Nat),
        (let L := (bank2 n S).toList
         ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
           PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
           C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ (target2 n).image val2, ∃ j < L.length + C.size,
             ∀ u ∈ A2.filter (fun u => lost u < w2 u),
               (C.wires (L.map (fun g => g u))).getD j false = f u) ↔
        (∀ j : I n, ∃ i ∈ S, color2 n i = j) ∧ 2 * n + 3 * (edges2 n).card - S.card ≤ p) := by
    have huniv_map : (Finset.univ : Finset (X n)).map (mapX n).toEmbedding = Finset.univ := by
      ext u; simp
    constructor
    · intro h lost hsum S p
      let loss : X n → Nat := fun x => if mapX n x ∈ A2 then lost (mapX n x) else 0
      have hloss_lt : (∑ x : X n, loss x) < D := by
        have heq : (∑ x : X n, loss x) = A2.sum lost := by
          calc
            (∑ x : X n, loss x) = ∑ u : W2 n, (if u ∈ A2 then lost u else 0) :=
              Equiv.sum_comp (mapX n) (fun u => if u ∈ A2 then lost u else 0)
            _ = A2.sum lost := by
              simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        omega
      have hinst := h loss hloss_lt ((mapX n).symm S) p
      rw [fits_iff_fits2 n _ _ p, fits_iff_fits2 n _ _ p, huniv_map, Equiv.apply_symm_apply] at hinst
      rw [huniv S p] at hinst
      have hfilt : (Finset.univ.filter (fun x : X n => loss x < w x)).map (mapX n).toEmbedding =
          A2.filter (fun u => lost u < w2 u) := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, A2]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hA : mapX n x ∈ A2
          · simp only [loss, hA, ↓reduceIte] at hx
            exact ⟨(Finset.mem_filter.mp hA).2, by simpa [w2] using hx⟩
          · simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero, w2, Equiv.symm_apply_apply] at hA
            omega
        · rintro ⟨hpos, hlt⟩
          refine ⟨(mapX n).symm u, ?_, by simp⟩
          have hA : u ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
          dsimp [loss, w2] at hlt ⊢
          simp [hA, hlt]
      simpa only [hfilt] using hinst
    · intro h loss hlt seeds gates
      let lost : W2 n → Nat := fun u => loss ((mapX n).symm u)
      have hsum : A2.sum lost ≤ d0 := by
        have hle : A2.sum lost ≤ ∑ u : W2 n, lost u :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have heq : (∑ u : W2 n, lost u) = ∑ x : X n, loss x := by
          rw [← Equiv.sum_comp (mapX n) lost]; simp [lost]
        omega
      have hinst := h lost hsum (mapX n seeds) gates
      rw [fits_iff_fits2 n _ _ gates, fits_iff_fits2 n _ _ gates, huniv_map, huniv (mapX n seeds) gates]
      have hfilt : (Finset.univ.filter (fun x : X n => loss x < w x)).map (mapX n).toEmbedding =
          A2.filter (fun u => lost u < w2 u) := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, A2]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨by simp [w2]; omega, by simpa [lost, w2] using hx⟩
        · rintro ⟨_, hlt⟩
          exact ⟨(mapX n).symm u, hlt, by simp⟩
      simpa only [hfilt] using hinst
  rw [hmain_lhs, hcrit]
  simp only [hover, hgap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun j => by have := h1 j; omega,
      fun f hf g hg hne => by have := h2 f hf g hg hne; omega,
      fun f hf g hg => by have := h3 f hf g hg; omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun j => by have := h1 j; omega,
      fun f hf g hg hne => by have := h2 f hf g hg hne; omega,
      fun f hf g hg => by have := h3 f hf g hg; omega⟩

private def pureOf {n : Nat} (U : Finset (I n)) : X n :=
  Finset.univ.filter (fun v : V n => v.1 ∈ U)

private def mixOf {n : Nat} (U : Finset (I n)) : X n :=
  Finset.univ.filter (fun v : V n => v.2 = decide (v.1 ∈ U))

private lemma mem_mixOf_true {n : Nat} (U : Finset (I n)) (i : I n) :
    (i, true) ∈ mixOf U ↔ i ∈ U := by
  simp [mixOf]

private lemma mem_mixOf_false {n : Nat} (U : Finset (I n)) (i : I n) :
    (i, false) ∈ mixOf U ↔ i ∉ U := by
  simp [mixOf]

private lemma mixOf_inj {n : Nat} : Function.Injective (@mixOf n) := by
  intro U1 U2 h
  ext i
  rw [← mem_mixOf_true U1 i, ← mem_mixOf_true U2 i, h]

private lemma pureOf_ne_mixOf {n : Nat} (hn : 0 < n) (U1 U2 : Finset (I n)) :
    pureOf U1 ≠ mixOf U2 := by
  intro h
  let i0 : I n := ⟨0, hn⟩
  have h1 : (i0, false) ∈ pureOf U1 ↔ (i0, true) ∈ pureOf U1 := by simp [pureOf]
  rw [h] at h1
  simp [mem_mixOf_true, mem_mixOf_false] at h1

private def codeZ (n : Nat) (i : I n) : Fin (Nat.log2 (n + 1) + 1) → ZMod 2 :=
  fun k => if (i.val + 1).testBit k.val then 1 else 0

private lemma codeZ_ne {n : Nat} {i j : I n} (hij : i ≠ j) : codeZ n i ≠ codeZ n j := by
  intro h
  let m := Nat.log2 (n + 1) + 1
  have hm : n + 1 < 2 ^ m := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hi : i.val + 1 < 2 ^ m := by omega
  have hj : j.val + 1 < 2 ^ m := by omega
  have hbits : ∀ k : Nat, (i.val + 1).testBit k = (j.val + 1).testBit k := by
    intro k
    by_cases hk : k < m
    · have hk' := congrFun h ⟨k, hk⟩
      simp only [codeZ] at hk'
      by_cases b1 : (i.val + 1).testBit k <;> by_cases b2 : (j.val + 1).testBit k <;> simp [b1, b2] at hk' ⊢
    · have h1 : (i.val + 1).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (j.val + 1).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  have heq : i.val + 1 = j.val + 1 := Nat.eq_of_testBit_eq hbits
  exact hij (Fin.ext (by omega))

private def blockWord (n : Nat) (T : Finset (I n))
    (p : (Fin (Nat.log2 (n + 1) + 1) → ZMod 2) × ZMod 2) : Finset (I n) :=
  symmDiff (Finset.univ.filter (fun i : I n => (∑ k, p.1 k * codeZ n i k) + p.2 = 1)) T

private lemma blockWord_zero (n : Nat) (T : Finset (I n)) :
    blockWord n T (0, 0) = T := by
  ext i
  simp [blockWord, Finset.mem_symmDiff]

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_blockWord_bit (n : Nat) (T : Finset (I n)) (i : I n) :
    (Finset.univ.filter (fun p => i ∈ blockWord n T p)).card = 2 * 2 ^ (Nat.log2 (n + 1)) := by
  let P := (Fin (Nat.log2 (n + 1) + 1) → ZMod 2) × ZMod 2
  let S1 : Finset P := Finset.univ.filter (fun p => i ∈ blockWord n T p)
  let S0 : Finset P := Finset.univ.filter (fun p => i ∉ blockWord n T p)
  have hflip : ∀ p : P, (i ∈ blockWord n T (p.1, p.2 + 1)) ↔ (i ∉ blockWord n T p) := by
    intro p
    simp only [blockWord, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hval : (∑ k, p.1 k * codeZ n i k) + p.2 = z
    have hadd : (∑ k, p.1 k * codeZ n i k) + (p.2 + 1) = z + 1 := by rw [← hval]; ring
    rw [hadd]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases z with rfl | rfl <;> by_cases hT : i ∈ T <;> simp [hT, h11, h01]
  have heq : S1.card = S0.card := by
    refine Finset.card_bij (fun p _ => (p.1, p.2 + 1)) ?_ ?_ ?_
    · intro p hp
      simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro hc
      exact ((hflip p).mp hc) hp
    · intro p1 _ p2 _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (add_right_cancel h2)
    · intro p hp
      refine ⟨(p.1, p.2 + 1), ?_, ?_⟩
      · simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hflip p).mpr hp
      · apply Prod.ext
        · rfl
        · change p.2 + 1 + 1 = p.2
          have h2 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [add_assoc, h2, add_zero]
  have htot : S1.card + S0.card = Fintype.card P := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset P) (fun p => i ∈ blockWord n T p) (fun _ => 1)
    simpa [S1, S0] using hsum
  have hcardP : Fintype.card P = 4 * 2 ^ (Nat.log2 (n + 1)) := by
    simp [P, pow_succ]
    ring
  change S1.card = 2 * 2 ^ (Nat.log2 (n + 1))
  omega

private lemma card_blockWord_pair (n : Nat) (T : Finset (I n)) {i j : I n} (hij : i ≠ j) :
    (Finset.univ.filter (fun p => i ∈ blockWord n T p ∧ j ∈ blockWord n T p)).card = 2 ^ (Nat.log2 (n + 1)) := by
  let m := Nat.log2 (n + 1) + 1
  let P := (Fin m → ZMod 2) × ZMod 2
  have hexk : ∃ k : Fin m, codeZ n i k ≠ codeZ n j k := Function.ne_iff.mp (codeZ_ne hij)
  obtain ⟨k0, hk0⟩ := hexk
  let τ1 : P → P := fun p => (p.1, p.2 + 1)
  let τ2 : P → P := fun p => (Function.update p.1 k0 (p.1 k0 + 1), p.2)
  have hτ1_inv : ∀ p, τ1 (τ1 p) = p := by
    intro p; ext; · rfl
    · change p.2 + 1 + 1 = p.2
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
  have hτ2_inv : ∀ p, τ2 (τ2 p) = p := by
    intro p
    apply Prod.ext
    · funext k
      by_cases hk : k = k0
      · subst hk
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [τ2, add_assoc, h2]
      · simp [τ2, hk]
    · rfl
  have hτ1_bit : ∀ (p : P) (u : I n), (u ∈ blockWord n T (τ1 p)) ↔ (u ∉ blockWord n T p) := by
    intro p u
    simp only [blockWord, τ1, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hval : (∑ k, p.1 k * codeZ n u k) + p.2 = z
    have hadd : (∑ k, p.1 k * codeZ n u k) + (p.2 + 1) = z + 1 := by rw [← hval]; ring
    rw [hadd]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases z with rfl | rfl <;> by_cases hT : u ∈ T <;> simp [hT, h11, h01]
  have hτ2_sum : ∀ (p : P) (u : I n),
      (∑ k, (τ2 p).1 k * codeZ n u k) + (τ2 p).2 =
      ((∑ k, p.1 k * codeZ n u k) + p.2) + codeZ n u k0 := by
    intro p u
    have hsum : (∑ k : Fin m, (τ2 p).1 k * codeZ n u k) =
        (∑ k : Fin m, p.1 k * codeZ n u k) + codeZ n u k0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hrest : (∑ k ∈ Finset.univ.erase k0, (τ2 p).1 k * codeZ n u k) =
          ∑ k ∈ Finset.univ.erase k0, p.1 k * codeZ n u k := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [τ2, Finset.ne_of_mem_erase hk]
      rw [hrest]
      simp only [τ2, Function.update_self]
      ring
    simp only [τ2] at hsum ⊢
    rw [hsum]
    ring
  have hτ2_bit : ∀ (p : P) (u : I n),
      (u ∈ blockWord n T (τ2 p)) ↔
      (if codeZ n u k0 = 1 then u ∉ blockWord n T p else u ∈ blockWord n T p) := by
    intro p u
    simp only [blockWord, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hτ2_sum p u]
    generalize hval : (∑ k, p.1 k * codeZ n u k) + p.2 = z
    generalize hck : codeZ n u k0 = c
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases z with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;> by_cases hT : u ∈ T <;> simp [hT, h11, h01]
  let F := fun (b1 b2 : Bool) =>
    Finset.univ.filter (fun p : P => decide (i ∈ blockWord n T p) = b1 ∧ decide (j ∈ blockWord n T p) = b2)
  have hcard_eq : ∀ (b1 b2 c1 c2 : Bool) (φ : P → P),
      (∀ p, φ (φ p) = p) →
      (∀ p, (decide (i ∈ blockWord n T (φ p)) = c1 ∧ decide (j ∈ blockWord n T (φ p)) = c2) ↔
            (decide (i ∈ blockWord n T p) = b1 ∧ decide (j ∈ blockWord n T p) = b2)) →
      (F b1 b2).card = (F c1 c2).card := by
    intro b1 b2 c1 c2 φ hinv hiff
    refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
    · intro p hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hiff p).mpr hp
    · intro p1 _ p2 _ h
      have := congrArg φ h
      simpa [hinv] using this
    · intro p hp
      refine ⟨φ p, ?_, hinv p⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hiff (φ p)).mp (by simpa [hinv] using hp)
  have h11_00 : (F true true).card = (F false false).card := by
    apply hcard_eq true true false false τ1 hτ1_inv
    intro p
    have hi := hτ1_bit p i
    have hj := hτ1_bit p j
    by_cases hpi : i ∈ blockWord n T p <;> by_cases hpj : j ∈ blockWord n T p <;> simp [hi, hj, hpi, hpj]
  have h10_01 : (F true false).card = (F false true).card := by
    apply hcard_eq true false false true τ1 hτ1_inv
    intro p
    have hi := hτ1_bit p i
    have hj := hτ1_bit p j
    by_cases hpi : i ∈ blockWord n T p <;> by_cases hpj : j ∈ blockWord n T p <;> simp [hi, hj, hpi, hpj]
  have h11_10_or_01 : (F true true).card = (F true false).card := by
    generalize hci : codeZ n i k0 = ci at hk0
    generalize hcj : codeZ n j k0 = cj at hk0
    have h01z : (0 : ZMod 2) ≠ 1 := by decide
    rcases zmod2_cases ci with rfl | rfl <;> rcases zmod2_cases cj with rfl | rfl
    · exact absurd rfl hk0
    · apply hcard_eq true true true false τ2 hτ2_inv
      intro p
      have hi := hτ2_bit p i
      have hj := hτ2_bit p j
      rw [hci] at hi; rw [hcj] at hj
      by_cases hpi : i ∈ blockWord n T p <;> by_cases hpj : j ∈ blockWord n T p <;> simp [hi, hj, hpi, hpj, h01z]
    · have h11_01 : (F true true).card = (F false true).card := by
        apply hcard_eq true true false true τ2 hτ2_inv
        intro p
        have hi := hτ2_bit p i
        have hj := hτ2_bit p j
        rw [hci] at hi; rw [hcj] at hj
        by_cases hpi : i ∈ blockWord n T p <;> by_cases hpj : j ∈ blockWord n T p <;> simp [hi, hj, hpi, hpj, h01z]
      exact h11_01.trans h10_01.symm
    · exact absurd rfl hk0
  have hsum4 : (F true true).card + (F true false).card + (F false true).card + (F false false).card = Fintype.card P := by
    have hdisj1 : Disjoint (F true true) (F true false) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp [F] at h1 h2; exact absurd h1.2 (by simp [h2.2])
    have hdisj2 : Disjoint (F false true) (F false false) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp [F] at h1 h2; exact absurd h1.2 (by simp [h2.2])
    have hdisj12 : Disjoint (F true true ∪ F true false) (F false true ∪ F false false) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp [F] at h1 h2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1.1] at h2
    have hunion : (F true true ∪ F true false) ∪ (F false true ∪ F false false) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, F, Finset.mem_filter, true_and]
      by_cases h1 : i ∈ blockWord n T p <;> by_cases h2 : j ∈ blockWord n T p <;> simp [h1, h2]
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2, Finset.card_univ] at hcard
    omega
  have hcardP : Fintype.card P = 4 * 2 ^ (Nat.log2 (n + 1)) := by
    simp [P, m, pow_succ]
    ring
  have hFtt : (F true true).card =
      (Finset.univ.filter (fun p => i ∈ blockWord n T p ∧ j ∈ blockWord n T p)).card := by
    congr 1
  omega

private lemma bool_diff_card_ge_two (a1 a2 b1 b2 : Bool)
    (h : ¬(a1 = a2 ∧ b1 = b2 ∧ a1 = b1)) :
    2 ≤ (Finset.univ.filter (fun p : Bool × Bool =>
      (if p.1 then a2 else a1) ≠ (if p.2 then b2 else b1))).card := by
  revert h
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

private def famT (n : Nat) : Finset (Finset (I n)) :=
  Finset.univ.filter (fun T : Finset (I n) => T.card ≤ 2)

private lemma famT_card (n : Nat) : (famT n).card = 1 + n + Nat.choose n 2 := by
  let T0 : Finset (Finset (I n)) := Finset.univ.powersetCard 0
  let T1 : Finset (Finset (I n)) := Finset.univ.powersetCard 1
  let T2 : Finset (Finset (I n)) := Finset.univ.powersetCard 2
  have hunion : famT n = (T0 ∪ T1) ∪ T2 := by
    ext T
    simp only [famT, T0, T1, T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hd01 : Disjoint T0 T1 := by
    rw [Finset.disjoint_left]; intro T h0 h1
    have hc0 := (Finset.mem_powersetCard.mp h0).2
    have hc1 := (Finset.mem_powersetCard.mp h1).2
    omega
  have hd012 : Disjoint (T0 ∪ T1) T2 := by
    rw [Finset.disjoint_left]; intro T h01 h2
    have hc2 := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hc0 := (Finset.mem_powersetCard.mp h0).2; omega
    · have hc1 := (Finset.mem_powersetCard.mp h1).2; omega
  rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  simp [T0, T1, T2]

private lemma choose_two_eq_pairs (n : Nat) :
    ((Finset.univ : Finset (I n × I n)).filter (fun p => p.1 < p.2)).card = Nat.choose n 2 := by
  let pairs := (Finset.univ : Finset (I n × I n)).filter (fun p => p.1 < p.2)
  have hbij : pairs.card = (Finset.univ.powersetCard 2 : Finset (Finset (I n))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (I n))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hlt)]
    · intro p1 hp1 p2 hp2 h
      have hlt1 : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
      have hlt2 : p2.1 < p2.2 := (Finset.mem_filter.mp hp2).2
      have hmem1 : p1.1 ∈ ({p2.1, p2.2} : Finset (I n)) := h ▸ Finset.mem_insert_self _ _
      have hmem2 : p1.2 ∈ ({p2.1, p2.2} : Finset (I n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hlt1)
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
      · exact absurd (h1.trans h2.symm) (ne_of_lt hlt1)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  simpa using hbij

set_option maxHeartbeats 800000 in
private theorem main_proof : ∀ (n b : Nat), 0 < n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let N := n
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let S := 1+N+Nat.choose N 2
  let Q := 4 * 2^(Nat.log2 (N+1))
  let D := (Q/2)*(S + b*(1+N+2*Nat.choose N 2))
  ∃ G : Finset X, G.card ≤ N+1+Q*S ∧
    ∀ (r : I → Nat) (s : I → I → Nat),
      (∀ i, r i ≤ b) → (∀ i j, i < j → s i j ≤ b) →
      ∃ w : X → Nat, (∀ x, x ∉ G → w x = 0) ∧ (∑ x, w x) + b = (N+3)*D ∧
        ∀ e : X → Nat, (∑ x, e x) ≤ b →
          (valid D (fun x => w x + e x) ↔
            (∑ x, e x) = b ∧
            (∀ x, 0 < e x → ∀ i : I, (i,false) ∈ x ↔ (i,true) ∉ x) ∧
            (∀ i : I, ((Finset.univ : Finset X).filter (fun x => (i,true) ∈ x)).sum e = r i) ∧
            ∀ i j : I, i < j →
              ((Finset.univ : Finset X).filter (fun x => (i,true) ∈ x ∧ (j,true) ∈ x)).sum e = s i j) := by
  intro n b hn
  dsimp only
  let q0 := 2 ^ (Nat.log2 (n + 1))
  let S := 1 + n + Nat.choose n 2
  let Q := 4 * q0
  let M := S + b * (1 + n + 2 * Nat.choose n 2)
  let D := (Q / 2) * M
  have hq0_pos : 0 < q0 := Nat.two_pow_pos _
  have hQ_half : Q / 2 = 2 * q0 := by dsimp [Q]; omega
  have hD_eq : D = 2 * q0 * M := by dsimp [D]; rw [hQ_half]
  have hD_pos : 0 < D := by
    have hS : 1 ≤ S := by dsimp [S]; omega
    have hM : 1 ≤ M := by dsimp [M]; omega
    rw [hD_eq]; nlinarith
  let P := (Fin (Nat.log2 (n + 1) + 1) → ZMod 2) × ZMod 2
  have hcardP : Fintype.card P = Q := by
    simp [P, Q, q0, pow_succ]; ring
  let pureStar : Finset (X n) := {pureOf ∅} ∪ Finset.univ.image (fun i : I n => pureOf {i})
  let blockSet : Finset (I n) → Finset (X n) := fun T =>
    Finset.univ.image (fun p : P => mixOf (blockWord n T p))
  let G : Finset (X n) := pureStar ∪ (famT n).biUnion blockSet
  refine ⟨G, ?_, ?_⟩
  · have hstar_card : pureStar.card ≤ n + 1 := by
      calc
        pureStar.card ≤ ({pureOf ∅} : Finset (X n)).card + (Finset.univ.image (fun i : I n => pureOf {i})).card :=
          Finset.card_union_le _ _
        _ ≤ 1 + (Finset.univ : Finset (I n)).card := Nat.add_le_add_left Finset.card_image_le 1
        _ = n + 1 := by simp; omega
    have hblk_card : ∀ T ∈ famT n, (blockSet T).card ≤ Q := fun T _ =>
      Finset.card_image_le.trans (by simp [hcardP])
    have hbi_card : ((famT n).biUnion blockSet).card ≤ Q * S := by
      calc
        ((famT n).biUnion blockSet).card ≤ (famT n).sum (fun T => (blockSet T).card) := Finset.card_biUnion_le
        _ ≤ (famT n).sum (fun _ => Q) := Finset.sum_le_sum hblk_card
        _ = (famT n).card * Q := by simp
        _ = Q * S := by rw [famT_card n, mul_comm]
    calc
      G.card ≤ pureStar.card + ((famT n).biUnion blockSet).card := Finset.card_union_le _ _
      _ ≤ (n + 1) + Q * S := Nat.add_le_add hstar_card hbi_card
  · intro r s hr hs
    let pairs := (Finset.univ : Finset (I n × I n)).filter (fun p => p.1 < p.2)
    let symS : I n → I n → Nat := fun i j => if i < j then s i j else if j < i then s j i else 0
    have hsymS_lt : ∀ {i j}, i < j → symS i j = s i j := fun h => by simp [symS, h]
    have hsymS_gt : ∀ {i j}, j < i → symS i j = s j i := fun h => by
      simp [symS, not_lt.mpr (le_of_lt h), h]
    have hsymS_comm : ∀ i j, symS i j = symS j i := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · rw [hsymS_lt h, hsymS_gt h]
      · simp [symS]
      · rw [hsymS_gt h, hsymS_lt h]
    let μ : Finset (I n) → ℤ := fun T =>
      if h2 : T.card = 2 then
        let a := T.min' (Finset.card_pos.mp (by omega))
        let b' := T.max' (Finset.card_pos.mp (by omega))
        (s a b' : ℤ)
      else if h1 : T.card = 1 then
        let i := T.min' (Finset.card_pos.mp (by omega))
        (r i : ℤ) - ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ)
      else if T = ∅ then
        (b : ℤ) - (∑ i : I n, (r i : ℤ)) + ∑ p ∈ pairs, (s p.1 p.2 : ℤ)
      else 0
    have hμ_pair : ∀ {i j : I n}, i < j → μ {i, j} = (s i j : ℤ) := by
      intro i j hij
      have hcard : ({i, j} : Finset (I n)).card = 2 := Finset.card_pair (ne_of_lt hij)
      have hmin : ({i, j} : Finset (I n)).min' (Finset.card_pos.mp (by omega)) = i := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_insert_self i _)
        · apply Finset.le_min'; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact le_of_lt hij
      have hmax : ({i, j} : Finset (I n)).max' (Finset.card_pos.mp (by omega)) = j := by
        apply le_antisymm
        · apply Finset.max'_le; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact le_of_lt hij
          · exact le_rfl
        · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      simp only [μ, hcard, ↓reduceDIte]
      rw [hmin, hmax]
    have hμ_sing : ∀ i : I n, μ {i} = (r i : ℤ) - ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ) := by
      intro i
      simp [μ]
    have hμ_empty : μ ∅ = (b : ℤ) - (∑ i : I n, (r i : ℤ)) + ∑ p ∈ pairs, (s p.1 p.2 : ℤ) := by
      simp [μ]
    let cT : Finset (I n) → Nat := fun T =>
      if T = ∅ then 1 + b + b * Nat.choose n 2 else 1 + b
    have hμ_le_cT : ∀ T ∈ famT n, μ T ≤ (cT T : ℤ) := by
      intro T hT
      have hle2 : T.card ≤ 2 := (Finset.mem_filter.mp hT).2
      rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
      · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
        · have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h0)
          subst hTe
          rw [hμ_empty]
          simp only [cT, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          have hsr : (0 : ℤ) ≤ ∑ i : I n, (r i : ℤ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          have hss : (∑ p ∈ pairs, (s p.1 p.2 : ℤ)) ≤ (b : ℤ) * (Nat.choose n 2 : ℤ) := by
            calc
              (∑ p ∈ pairs, (s p.1 p.2 : ℤ)) ≤ ∑ _p ∈ pairs, (b : ℤ) :=
                Finset.sum_le_sum (fun p hp => Nat.cast_le.mpr (hs p.1 p.2 (Finset.mem_filter.mp hp).2))
              _ = (pairs.card : ℤ) * (b : ℤ) := by simp
              _ = (b : ℤ) * (Nat.choose n 2 : ℤ) := by rw [choose_two_eq_pairs n, mul_comm]
          linarith
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          rw [hμ_sing i]
          simp only [cT, Finset.singleton_ne_empty, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          have hnn : (0 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ) :=
            Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          have hri : (r i : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr (hr i)
          linarith
      · obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp h2
        have hne : ({a, b'} : Finset (I n)) ≠ ∅ := Finset.insert_ne_empty a _
        simp only [cT, hne, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [hμ_pair hlt]
          have hs' : (s a b' : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr (hs a b' hlt)
          linarith
        · rw [Finset.pair_comm, hμ_pair hgt]
          have hs' : (s b' a : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr (hs b' a hgt)
          linarith
    have hsum_cT : (famT n).sum cT = M := by
      have hmem0 : (∅ : Finset (I n)) ∈ famT n := by simp [famT]
      rw [← Finset.add_sum_erase _ _ hmem0]
      have hrest : ((famT n).erase ∅).sum cT = ((famT n).card - 1) * (1 + b) := by
        have hcongr : ((famT n).erase ∅).sum cT = ((famT n).erase ∅).sum (fun _ => 1 + b) :=
          Finset.sum_congr rfl (fun T hT => by simp [cT, Finset.ne_of_mem_erase hT])
        rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmem0]
      rw [hrest, famT_card n]
      simp only [↓reduceIte, M, S]
      have hsub : 1 + n + Nat.choose n 2 - 1 = n + Nat.choose n 2 := by omega
      rw [hsub]
      ring
    have hsum_pairs_er : ∀ i : I n,
        ∑ T ∈ (famT n).filter (fun T => T.card = 2 ∧ i ∈ T), μ T =
        ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ) := by
      intro i
      refine Finset.sum_bij (fun T hT => (T.erase i).min' (by
          have h2 : T.card = 2 := (Finset.mem_filter.mp hT).2.1
          have hi : i ∈ T := (Finset.mem_filter.mp hT).2.2
          exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, h2]; omega)))
        ?_ ?_ ?_ ?_
      · intro T hT
        have h2 : T.card = 2 := (Finset.mem_filter.mp hT).2.1
        have hi : i ∈ T := (Finset.mem_filter.mp hT).2.2
        have hmem := Finset.min'_mem (T.erase i) (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, h2]; omega))
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1, Finset.mem_univ _⟩
      · intro T1 hT1 T2 hT2 heq
        have h1 : T1.card = 2 ∧ i ∈ T1 := (Finset.mem_filter.mp hT1).2
        have h2 : T2.card = 2 ∧ i ∈ T2 := (Finset.mem_filter.mp hT2).2
        have hc1 : (T1.erase i).card = 1 := by rw [Finset.card_erase_of_mem h1.2, h1.1]
        have hc2 : (T2.erase i).card = 1 := by rw [Finset.card_erase_of_mem h2.2, h2.1]
        obtain ⟨a1, ha1⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨a2, ha2⟩ := Finset.card_eq_one.mp hc2
        have hm1 : (T1.erase i).min' (Finset.card_pos.mp (by rw [hc1]; omega)) = a1 := by simp [ha1]
        have hm2 : (T2.erase i).min' (Finset.card_pos.mp (by rw [hc2]; omega)) = a2 := by simp [ha2]
        rw [hm1, hm2] at heq
        subst heq
        have hT1eq : T1 = insert i (T1.erase i) := (Finset.insert_erase h1.2).symm
        have hT2eq : T2 = insert i (T2.erase i) := (Finset.insert_erase h2.2).symm
        rw [hT1eq, hT2eq, ha1, ha2]
      · intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        refine ⟨{i, j}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_pair hji.symm]⟩,
          Finset.card_pair hji.symm, Finset.mem_insert_self i _⟩, ?_⟩
        have her : ({i, j} : Finset (I n)).erase i = {j} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl⟩
            · exact absurd rfl hne
            · rfl
          · rintro rfl; exact ⟨hji, Or.inr rfl⟩
        simp [her]
      · intro T hT
        have h2 : T.card = 2 := (Finset.mem_filter.mp hT).2.1
        have hi : i ∈ T := (Finset.mem_filter.mp hT).2.2
        have hc : (T.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, h2]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
        have hm : (T.erase i).min' (Finset.card_pos.mp (by omega)) = j := by simp [hj]
        rw [hm]
        have hji : j ≠ i := by
          have hmem : j ∈ T.erase i := by rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_erase.mp hmem).1
        have hTeq : T = {i, j} := by
          rw [← Finset.insert_erase hi, hj]
        rw [hTeq]
        rcases lt_or_gt_of_ne hji.symm with hlt | hgt
        · rw [hμ_pair hlt, hsymS_lt hlt]
        · rw [Finset.pair_comm, hμ_pair hgt, hsymS_gt hgt]
    have hsum_T2 : ∑ T ∈ (famT n).filter (fun T => T.card = 2), μ T = ∑ p ∈ pairs, (s p.1 p.2 : ℤ) := by
      refine Finset.sum_bij (fun T hT =>
        (T.min' (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hT).2]; omega)),
         T.max' (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hT).2]; omega)))) ?_ ?_ ?_ ?_
      · intro T hT
        have h2 : T.card = 2 := (Finset.mem_filter.mp hT).2
        obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp h2
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hmin : ({a, b'} : Finset (I n)).min' (Finset.insert_nonempty _ _) = a := by
            apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
            apply Finset.le_min'; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_rfl; exact le_of_lt hlt
          have hmax : ({a, b'} : Finset (I n)).max' (Finset.insert_nonempty _ _) = b' := by
            apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            apply Finset.max'_le; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_of_lt hlt; exact le_rfl
          rw [hmin, hmax]; exact hlt
        · have hmin : ({a, b'} : Finset (I n)).min' (Finset.insert_nonempty _ _) = b' := by
            apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            apply Finset.le_min'; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_of_lt hgt; exact le_rfl
          have hmax : ({a, b'} : Finset (I n)).max' (Finset.insert_nonempty _ _) = a := by
            apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
            apply Finset.max'_le; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_rfl; exact le_of_lt hgt
          rw [hmin, hmax]; exact hgt
      · intro T1 hT1 T2 hT2 heq
        have h1 : T1.card = 2 := (Finset.mem_filter.mp hT1).2
        have h2 : T2.card = 2 := (Finset.mem_filter.mp hT2).2
        have hmin_eq : T1.min' (Finset.card_pos.mp (by omega)) = T2.min' (Finset.card_pos.mp (by omega)) := congrArg Prod.fst heq
        have hmax_eq : T1.max' (Finset.card_pos.mp (by omega)) = T2.max' (Finset.card_pos.mp (by omega)) := congrArg Prod.snd heq
        have hpair_eq : ∀ T : Finset (I n), (hc : T.card = 2) →
            T = {T.min' (Finset.card_pos.mp (by omega)), T.max' (Finset.card_pos.mp (by omega))} := by
          intro T hc
          obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp hc
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hmin : ({a, b'} : Finset (I n)).min' (Finset.insert_nonempty _ _) = a := by
              apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
              apply Finset.le_min'; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_rfl; exact le_of_lt hlt
            have hmax : ({a, b'} : Finset (I n)).max' (Finset.insert_nonempty _ _) = b' := by
              apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              apply Finset.max'_le; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_of_lt hlt; exact le_rfl
            rw [hmin, hmax]
          · have hmin : ({a, b'} : Finset (I n)).min' (Finset.insert_nonempty _ _) = b' := by
              apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              apply Finset.le_min'; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_of_lt hgt; exact le_rfl
            have hmax : ({a, b'} : Finset (I n)).max' (Finset.insert_nonempty _ _) = a := by
              apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
              apply Finset.max'_le; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_rfl; exact le_of_lt hgt
            rw [hmin, hmax, Finset.pair_comm]
        rw [hpair_eq T1 h1, hpair_eq T2 h2, hmin_eq, hmax_eq]
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        refine ⟨{p.1, p.2}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_pair (ne_of_lt hlt)]⟩,
          Finset.card_pair (ne_of_lt hlt)⟩, ?_⟩
        have hmin : ({p.1, p.2} : Finset (I n)).min' (Finset.insert_nonempty _ _) = p.1 := by
          apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
          apply Finset.le_min'; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_rfl; exact le_of_lt hlt
        have hmax : ({p.1, p.2} : Finset (I n)).max' (Finset.insert_nonempty _ _) = p.2 := by
          apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          apply Finset.max'_le; intro x hx; simp at hx; rcases hx with rfl | rfl; exact le_of_lt hlt; exact le_rfl
        ext <;> simp [hmin, hmax]
      · intro T hT
        have h2 : T.card = 2 := (Finset.mem_filter.mp hT).2
        simp only [μ, h2, ↓reduceDIte]
    have hsum_symS : ∑ i : I n, ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ) =
        2 * ∑ p ∈ pairs, (s p.1 p.2 : ℤ) := by
      have h1 : (∑ i : I n, ∑ j ∈ Finset.univ.erase i, (symS i j : ℤ)) =
          ∑ p ∈ (Finset.univ : Finset (I n × I n)).filter (fun p => p.1 ≠ p.2), (symS p.1 p.2 : ℤ) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter]
        congr 1; ext j; simp [ne_comm]
      rw [h1]
      let pairsGT := (Finset.univ : Finset (I n × I n)).filter (fun p => p.2 < p.1)
      have hunion : (Finset.univ : Finset (I n × I n)).filter (fun p => p.1 ≠ p.2) = pairs ∪ pairsGT := by
        ext p; simp only [pairs, pairsGT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint pairs pairsGT := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs, pairsGT, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      rw [hunion, Finset.sum_union hdisj]
      have hgt_eq : ∑ p ∈ pairsGT, (symS p.1 p.2 : ℤ) = ∑ p ∈ pairs, (s p.1 p.2 : ℤ) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; simpa [pairs, pairsGT] using hp
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; exact ⟨(p.2, p.1), by simpa [pairs, pairsGT] using hp, by ext <;> rfl⟩
        · intro p hp
          have hlt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
          rw [hsymS_gt hlt]
      have hlt_eq : ∑ p ∈ pairs, (symS p.1 p.2 : ℤ) = ∑ p ∈ pairs, (s p.1 p.2 : ℤ) :=
        Finset.sum_congr rfl (fun p hp => by rw [hsymS_lt (Finset.mem_filter.mp hp).2])
      rw [hlt_eq, hgt_eq, two_mul]
    have hμ_tot : (famT n).sum μ = (b : ℤ) := by
      let T0 := (famT n).filter (fun T => T.card = 0)
      let T1 := (famT n).filter (fun T => T.card = 1)
      let T2 := (famT n).filter (fun T => T.card = 2)
      have hunion : famT n = (T0 ∪ T1) ∪ T2 := by
        ext T; simp only [T0, T1, T2, famT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hd01 : Disjoint T0 T1 := by
        rw [Finset.disjoint_left]; intro T h0 h1
        have hc0 : T.card = 0 := (Finset.mem_filter.mp h0).2
        have hc1 : T.card = 1 := (Finset.mem_filter.mp h1).2
        omega
      have hd012 : Disjoint (T0 ∪ T1) T2 := by
        rw [Finset.disjoint_left]; intro T h01 h2
        have hc2 : T.card = 2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have hc0 : T.card = 0 := (Finset.mem_filter.mp h0).2; omega
        · have hc1 : T.card = 1 := (Finset.mem_filter.mp h1).2; omega
      rw [hunion, Finset.sum_union hd012, Finset.sum_union hd01]
      have hT0 : T0.sum μ = μ ∅ := by
        have h : T0 = {∅} := by
          ext T
          simp only [T0, famT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
          constructor
          · exact And.right
          · rintro rfl; simp
        rw [h, Finset.sum_singleton]
      have hT1 : T1.sum μ = ∑ i : I n, μ {i} := by
        refine Finset.sum_bij (fun T hT => T.min' (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hT).2]; omega))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro T1' h1 T2' h2 heq
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp h1).2
          obtain ⟨b', rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp h2).2
          simp at heq; subst heq; rfl
        · intro i _
          exact ⟨{i}, by simp [T1, famT], by simp⟩
        · intro T hT
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
          have hm : ({a} : Finset (I n)).min' _ = a := Finset.min'_singleton a
          rw [hm]
      rw [hT0, hT1, hsum_T2, hμ_empty]
      simp_rw [hμ_sing, Finset.sum_sub_distrib, hsum_symS]
      ring
    have hμ_bit : ∀ i : I n, ((famT n).filter (fun T => i ∈ T)).sum μ = (r i : ℤ) := by
      intro i
      let S1 := (famT n).filter (fun T => T.card = 1 ∧ i ∈ T)
      let S2 := (famT n).filter (fun T => T.card = 2 ∧ i ∈ T)
      have hunion : (famT n).filter (fun T => i ∈ T) = S1 ∪ S2 := by
        ext T
        simp only [S1, S2, famT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hle, hi⟩
          have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hi⟩
          by_cases h1 : T.card = 1
          · exact Or.inl ⟨hle, h1, hi⟩
          · exact Or.inr ⟨hle, by omega, hi⟩
        · rintro (⟨hle, _, hi⟩ | ⟨hle, _, hi⟩) <;> exact ⟨hle, hi⟩
      have hd : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro T h1 h2
        have hc1 : T.card = 1 := (Finset.mem_filter.mp h1).2.1
        have hc2 : T.card = 2 := (Finset.mem_filter.mp h2).2.1
        omega
      rw [hunion, Finset.sum_union hd, hsum_pairs_er i]
      have hS1 : S1 = {{i}} := by
        ext T
        simp only [S1, famT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h1, hi⟩
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
          simp at hi; subst hi; rfl
        · rintro rfl; simp
      rw [hS1, Finset.sum_singleton]
      have hs := hμ_sing i
      linarith
    have hμ_pair_sum : ∀ {i j : I n}, i < j →
        ((famT n).filter (fun T => i ∈ T ∧ j ∈ T)).sum μ = (s i j : ℤ) := by
      intro i j hij
      have hfilt : (famT n).filter (fun T => i ∈ T ∧ j ∈ T) = {{i, j}} := by
        ext T
        simp only [famT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hle, hi, hj⟩
          have hsub : ({i, j} : Finset (I n)) ⊆ T := by
            intro x hx; simp at hx; rcases hx with rfl | rfl; exact hi; exact hj
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (ne_of_lt hij)]; exact hle)).symm
        · rintro rfl
          simp [Finset.card_pair (ne_of_lt hij)]
      rw [hfilt, Finset.sum_singleton]
      exact hμ_pair hij
    let blkCnt : Finset (I n) → X n → Nat := fun T x =>
      (Finset.univ.filter (fun p : P => mixOf (blockWord n T p) = x)).card
    let wMixZ : Finset (I n) → X n → ℤ := fun T x =>
      (cT T : ℤ) * (blkCnt T x : ℤ) - if x = mixOf T then μ T else 0
    have hwMixZ_nn : ∀ T ∈ famT n, ∀ x : X n, 0 ≤ wMixZ T x := by
      intro T hT x
      dsimp [wMixZ]
      split_ifs with hx
      · subst hx
        have h1 : 1 ≤ blkCnt T (mixOf T) := by
          apply Finset.one_le_card.mpr
          exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [blockWord_zero]⟩⟩
        have hc : (0 : ℤ) ≤ (cT T : ℤ) := Nat.cast_nonneg _
        have hle := hμ_le_cT T hT
        have h1z : (1 : ℤ) ≤ (blkCnt T (mixOf T) : ℤ) := Nat.cast_le.mpr h1
        nlinarith
      · exact sub_nonneg.mpr (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) (cT T)) (Nat.cast_nonneg (α := ℤ) (blkCnt T x))])
    let wMix : X n → Nat := fun x => (famT n).sum (fun T => (wMixZ T x).toNat)
    let wStar : X n → Nat := fun x => if x ∈ pureStar then D else 0
    let w : X n → Nat := fun x => wStar x + wMix x
    have hwMix_cast : ∀ x : X n, (wMix x : ℤ) = (famT n).sum (fun T => wMixZ T x) := by
      intro x
      simp only [wMix, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro T hT
      exact Int.toNat_of_nonneg (hwMixZ_nn T hT x)
    have hblk_sum : ∀ (T : Finset (I n)) (Pred : X n → Prop),
        (Finset.univ.filter Pred).sum (fun x => blkCnt T x) =
        (Finset.univ.filter (fun p : P => Pred (mixOf (blockWord n T p)))).card := by
      intro T Pred
      simp only [blkCnt]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hp; exact ⟨mixOf (blockWord n T p), hp, rfl⟩
      · intro x1 _ x2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hwMix_sum_pred : ∀ (Pred : X n → Prop),
        (((Finset.univ.filter Pred).sum wMix : Nat) : ℤ) =
        (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ.filter (fun p : P => Pred (mixOf (blockWord n T p)))).card : ℤ)) -
        ((famT n).filter (fun T => Pred (mixOf T))).sum μ := by
      intro Pred
      rw [Nat.cast_sum]
      rw [Finset.sum_congr rfl (fun x _ => hwMix_cast x)]
      rw [Finset.sum_comm]
      simp_rw [wMixZ, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro T _
        rw [← Nat.cast_sum, hblk_sum T Pred]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro T _
        by_cases hP : Pred (mixOf T)
        · have hmem : mixOf T ∈ Finset.univ.filter Pred := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
          simp only [Finset.sum_ite_eq', hP, hmem, ↓reduceIte]; rfl
        · have hnot : mixOf T ∉ Finset.univ.filter Pred := by simp [hP]
          simp only [Finset.sum_ite_eq', hP, hnot, ↓reduceIte]
    have hstar_card_eq : pureStar.card = n + 1 := by
      have hdisj : Disjoint ({pureOf ∅} : Finset (X n)) (Finset.univ.image (fun i : I n => pureOf {i})) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_singleton] at h1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
        have hmem : (i, true) ∈ pureOf {i} := by simp [pureOf]
        rw [hi, h1] at hmem
        simp [pureOf] at hmem
      have hinj : Function.Injective (fun i : I n => pureOf {i}) := by
        intro i j hij
        dsimp only at hij
        have hmem : (i, true) ∈ pureOf {i} := by simp [pureOf]
        rw [hij] at hmem
        simpa [pureOf] using hmem
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_image_of_injective _ hinj]
      simp; omega
    have hwStar_tot : (∑ x : X n, wStar x) = (n + 1) * D := by
      simp only [wStar, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, hstar_card_eq]
    have hwMix_tot : ((∑ x : X n, wMix x : Nat) : ℤ) = (2 * D : ℤ) - (b : ℤ) := by
      have h := hwMix_sum_pred (fun _ => True)
      simp only [Finset.filter_true] at h
      rw [h, hμ_tot]
      have hsumQ : (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ : Finset P).card : ℤ)) = (2 * D : ℤ) := by
        simp only [Finset.card_univ, hcardP, ← Finset.sum_mul, ← Nat.cast_sum, hsum_cT, hD_eq, Q]
        push_cast; ring
      rw [hsumQ]
    have hwMix_supp : ∀ x, 0 < wMix x → ∀ i : I n, (i, false) ∈ x ↔ (i, true) ∉ x := by
      intro x hx i
      have hne : wMix x ≠ 0 := ne_of_gt hx
      have hex : ∃ T ∈ famT n, 0 < (wMixZ T x).toNat := by
        by_contra h
        push Not at h
        have h0 : wMix x = 0 := Finset.sum_eq_zero (fun T hT => Nat.le_zero.mp (h T hT))
        exact hne h0
      obtain ⟨T, _, hTpos⟩ := hex
      have hblk_pos : 0 < blkCnt T x ∨ x = mixOf T := by
        by_contra h
        push Not at h
        have h0 : wMixZ T x = 0 := by
          have hb0 : blkCnt T x = 0 := Nat.le_zero.mp h.1
          simp [wMixZ, hb0, h.2]
        omega
      rcases hblk_pos with hbp | rfl
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp hbp
        have hxeq : x = mixOf (blockWord n T p) := (Finset.mem_filter.mp hp).2.symm
        rw [hxeq, mem_mixOf_false, mem_mixOf_true]
      · rw [mem_mixOf_false, mem_mixOf_true]
    have hwMix_01 : ∀ i : I n,
        ((((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x)).sum wMix : Nat) : ℤ) = (D : ℤ) - (r i : ℤ) := by
      intro i
      have hpred := hwMix_sum_pred (fun x : X n => (i, true) ∈ x)
      rw [show ((((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x)).sum wMix : Nat) : ℤ) =
          (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ.filter (fun p : P => (i, true) ∈ mixOf (blockWord n T p))).card : ℤ)) -
          ((famT n).filter (fun T => (i, true) ∈ mixOf T)).sum μ from by convert hpred]
      simp only [mem_mixOf_true]
      rw [hμ_bit i]
      congr 1
      have hcongr : (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ.filter (fun p : P => i ∈ blockWord n T p)).card : ℤ)) =
          (famT n).sum (fun T => (cT T : ℤ) * (2 * q0 : ℤ)) := by
        apply Finset.sum_congr rfl; intro T _
        rw [card_blockWord_bit n T i]; push_cast; rfl
      rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, hsum_cT, hD_eq]
      push_cast; ring
    have hwMix_10 : ∀ i : I n,
        ((((Finset.univ : Finset (X n)).filter (fun x => (i, false) ∈ x)).sum wMix : Nat) : ℤ) = (D : ℤ) - ((b : ℤ) - (r i : ℤ)) := by
      intro i
      have hsplit : (∑ x : X n, wMix x) =
          ((Finset.univ.filter (fun x : X n => (i, false) ∈ x)).sum wMix) +
          ((Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix) := by
        have heq : (Finset.univ.filter (fun x : X n => (i, false) ∈ x)).sum wMix =
            (Finset.univ.filter (fun x : X n => (i, true) ∉ x)).sum wMix := by
          rw [Finset.sum_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro x _
          by_cases hw0 : wMix x = 0
          · dsimp only [wMix] at hw0; simp only [hw0, ite_self]
          · have hiff := hwMix_supp x (Nat.pos_of_ne_zero hw0) i
            by_cases ht : (i, true) ∈ x <;> simp [hiff, ht]
        rw [heq, add_comm]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X n => (i, true) ∈ x) wMix).symm
      have h01 := hwMix_01 i
      have htot := hwMix_tot
      have hsplitz : ((∑ x : X n, wMix x : Nat) : ℤ) =
          (((Finset.univ.filter (fun x : X n => (i, false) ∈ x)).sum wMix : Nat) : ℤ) +
          (((Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix : Nat) : ℤ) := by
        exact_mod_cast hsplit
      linarith
    have hwMix_01_01 : ∀ {i j : I n}, i < j →
        ((((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x ∧ (j, true) ∈ x)).sum wMix : Nat) : ℤ) =
        (q0 * M : ℤ) - (s i j : ℤ) := by
      intro i j hij
      have hpred := hwMix_sum_pred (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)
      rw [show ((((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x ∧ (j, true) ∈ x)).sum wMix : Nat) : ℤ) =
          (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ.filter (fun p : P => (i, true) ∈ mixOf (blockWord n T p) ∧ (j, true) ∈ mixOf (blockWord n T p))).card : ℤ)) -
          ((famT n).filter (fun T => (i, true) ∈ mixOf T ∧ (j, true) ∈ mixOf T)).sum μ from by convert hpred]
      simp only [mem_mixOf_true]
      rw [hμ_pair_sum hij]
      congr 1
      have hcongr : (famT n).sum (fun T => (cT T : ℤ) * ((Finset.univ.filter (fun p : P => i ∈ blockWord n T p ∧ j ∈ blockWord n T p)).card : ℤ)) =
          (famT n).sum (fun T => (cT T : ℤ) * (q0 : ℤ)) := by
        apply Finset.sum_congr rfl; intro T _
        rw [card_blockWord_pair n T (ne_of_lt hij)]
      rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, hsum_cT]
      push_cast; ring
    refine ⟨w, ?_, ?_, ?_⟩
    · intro x hx
      have hnot_star : x ∉ pureStar := fun h => hx (Finset.mem_union_left _ h)
      have hstar0 : wStar x = 0 := by simp [wStar, hnot_star]
      have hmix0 : wMix x = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hnot_blk : x ∉ blockSet T := fun h =>
          hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T, hT, h⟩))
        have hbc0 : blkCnt T x = 0 := by
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro p _ heq
          exact hnot_blk (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq⟩)
        have hne_mix : x ≠ mixOf T := by
          intro heq
          apply hnot_blk
          exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by rw [blockWord_zero, heq]⟩
        simp [wMixZ, hbc0, hne_mix]
      simp [w, hstar0, hmix0]
    · have hsum_w : (∑ x : X n, w x) = (∑ x : X n, wStar x) + ∑ x : X n, wMix x :=
        Finset.sum_add_distrib
      have hsum_wz : ((∑ x : X n, w x : Nat) : ℤ) + (b : ℤ) = (((n + 3) * D : Nat) : ℤ) := by
        rw [hsum_w, Nat.cast_add, hwStar_tot, hwMix_tot]
        push_cast; ring
      exact_mod_cast hsum_wz
    · intro e he_le
      have hvalid_iff :
          (∀ loss : X n → Nat, (∑ x, loss x) < D → ∀ (seeds : X n) (gates : Nat),
            (let L := (rawX n ∪ seeds.image negX).toList
             ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
               PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
               C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
                 ∀ x ∈ Finset.univ.filter (fun x : X n => loss x < w x + e x),
                   (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (let L := (rawX n ∪ seeds.image negX).toList
             ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
               PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
               C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
                 ∀ x ∈ (Finset.univ : Finset (X n)),
                   (C.wires (L.map (fun g => g x))).getD j false = f x)) ↔
          (∀ j : I n, D ≤ overlapX (fun x => w x + e x) j) ∧
          (∀ f ∈ target2 n, ∀ g ∈ target2 n, f ≠ g → D ≤ distX (fun x => w x + e x) f g) ∧
          (∀ f ∈ target2 n, ∀ g ∈ raw2 n, D ≤ distX (fun x => w x + e x) f g) :=
        valid_iff_dist hD_pos (fun x => w x + e x)
      have hbridge :
          (∀ loss : X n → Nat, (∑ x, loss x) < D → ∀ (seeds : X n) (gates : Nat),
            (let L := (rawX n ∪ seeds.image negX).toList
             ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
               PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
               C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
                 ∀ x ∈ Finset.univ.filter (fun x : X n => loss x < w x + e x),
                   (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (let L := (rawX n ∪ seeds.image negX).toList
             ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
               PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
               C.output < L.length + C.size ∧ C.size ≤ gates ∧ ∀ f ∈ needX n, ∃ j < L.length + C.size,
                 ∀ x ∈ (Finset.univ : Finset (X n)),
                   (C.wires (L.map (fun g => g x))).getD j false = f x)) ↔
          ((∑ x, e x) = b ∧
           (∀ x, 0 < e x → ∀ i : I n, (i, false) ∈ x ↔ (i, true) ∉ x) ∧
           (∀ i : I n, ((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x)).sum e = r i) ∧
           ∀ i j : I n, i < j →
             ((Finset.univ : Finset (X n)).filter (fun x => (i, true) ∈ x ∧ (j, true) ∈ x)).sum e = s i j) := by
        rw [hvalid_iff]
        let f0 : F2 n := fun _ => false
        let oz2 : I n → F2 n := fun i x => x (eV n (i, false)) && !(x (eV n (i, true)))
        let zo2 : I n → F2 n := fun i x => !(x (eV n (i, false))) && x (eV n (i, true))
        have hf0_raw : f0 ∈ raw2 n := by simp [raw2, f0]
        have hoz_tgt : ∀ i, oz2 i ∈ target2 n := fun i => by
          simp only [target2, Finset.mem_union, Finset.mem_image, edges2]
          exact Or.inl (Or.inr ⟨(eV n (i, false), eV n (i, true)), ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩)
        have hzo_tgt : ∀ i, zo2 i ∈ target2 n := fun i => by
          simp only [target2, Finset.mem_union, Finset.mem_image, edges2]
          exact Or.inr ⟨(eV n (i, false), eV n (i, true)), ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
        have hwStar_no_mix : ∀ (i : I n) (x : X n),
            (((i, false) ∈ x) ≠ ((i, true) ∈ x)) → wStar x = 0 := by
          intro i x hne
          have hnot : x ∉ pureStar := by
            intro hmem
            simp only [pureStar, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with rfl | ⟨j, rfl⟩
            · simp [pureOf] at hne
            · simp [pureOf] at hne
          simp [wStar, hnot]
        constructor
        · rintro ⟨_, hTT, hTR⟩
          have h_state : ∀ i : I n,
              ((Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x)).sum e = b - r i) ∧
              ((Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)).sum e = r i) ∧
              (∑ x, e x = b) := by
            intro i
            have hoz_d := hTR (oz2 i) (hoz_tgt i) f0 hf0_raw
            have hzo_d := hTR (zo2 i) (hzo_tgt i) f0 hf0_raw
            have hoz_filt : Finset.univ.filter (fun x : X n => val2 (oz2 i) (mapX n x) ≠ val2 f0 (mapX n x)) =
                Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x) := by
              ext x; simp [oz2, f0, mem_mapX]
            have hzo_filt : Finset.univ.filter (fun x : X n => val2 (zo2 i) (mapX n x) ≠ val2 f0 (mapX n x)) =
                Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x) := by
              ext x; simp [zo2, f0, mem_mapX]
            rw [distX, hoz_filt, Finset.sum_add_distrib] at hoz_d
            rw [distX, hzo_filt, Finset.sum_add_distrib] at hzo_d
            have hw10_eq : (Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x)).sum w =
                (Finset.univ.filter (fun x : X n => (i, false) ∈ x)).sum wMix := by
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro x _
              by_cases h1 : (i, false) ∈ x <;> by_cases h2 : (i, true) ∈ x
              · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, true_and]
                by_contra hne
                have := (hwMix_supp x (Nat.pos_of_ne_zero (Ne.symm hne)) i).mp h1
                exact this h2
              · have hs0 : wStar x = 0 := hwStar_no_mix i x (by simp [h1, h2])
                simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, hs0, zero_add]; rfl
              · simp [h1, h2]
              · simp [h1, h2]
            have hw01_eq : (Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)).sum w =
                (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix := by
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro x _
              by_cases h1 : (i, false) ∈ x <;> by_cases h2 : (i, true) ∈ x
              · simp only [h1, h2, not_true_eq_false, false_and, ↓reduceIte]
                by_contra hne
                have := (hwMix_supp x (Nat.pos_of_ne_zero (Ne.symm hne)) i).mp h1
                exact this h2
              · simp [h1, h2]
              · have hs0 : wStar x = 0 := hwStar_no_mix i x (by simp [h1, h2])
                simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, hs0, zero_add]; rfl
              · simp [h1, h2]
            rw [hw10_eq] at hoz_d
            rw [hw01_eq] at hzo_d
            have h10z := hwMix_10 i
            have h01z := hwMix_01 i
            have he10_ge : b - r i ≤ (Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x)).sum e := by
              have hri := hr i
              have hdz : (D : ℤ) ≤ (((Finset.univ.filter (fun x : X n => (i, false) ∈ x)).sum wMix : Nat) : ℤ) +
                  (((Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x)).sum e : Nat) : ℤ) := by
                exact_mod_cast hoz_d
              omega
            have he01_ge : r i ≤ (Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)).sum e := by
              have hdz : (D : ℤ) ≤ (((Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix : Nat) : ℤ) +
                  (((Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)).sum e : Nat) : ℤ) := by
                exact_mod_cast hzo_d
              omega
            have hdisj : Disjoint
                (Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x))
                (Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.1 h1.1
            have hsum_le : (Finset.univ.filter (fun x : X n => (i, false) ∈ x ∧ (i, true) ∉ x)).sum e +
                (Finset.univ.filter (fun x : X n => (i, false) ∉ x ∧ (i, true) ∈ x)).sum e ≤ ∑ x, e x := by
              rw [← Finset.sum_union hdisj]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            have hri := hr i
            omega
          have he_tot : ∑ x, e x = b := (h_state ⟨0, hn⟩).2.2
          have he_mix : ∀ x, 0 < e x → ∀ i : I n, (i, false) ∈ x ↔ (i, true) ∉ x := by
            intro x hx i
            have hst := h_state i
            have hdisj : Disjoint
                (Finset.univ.filter (fun y : X n => (i, false) ∈ y ∧ (i, true) ∉ y))
                (Finset.univ.filter (fun y : X n => (i, false) ∉ y ∧ (i, true) ∈ y)) := by
              rw [Finset.disjoint_left]; intro y h1 h2; simp at h1 h2; exact h2.1 h1.1
            let U := Finset.univ.filter (fun y : X n => (i, false) ∈ y ∧ (i, true) ∉ y) ∪
                     Finset.univ.filter (fun y : X n => (i, false) ∉ y ∧ (i, true) ∈ y)
            have hUsum : U.sum e = ∑ y, e y := by
              rw [Finset.sum_union hdisj, hst.1, hst.2.1, hst.2.2]
              have := hr i; omega
            have hcompl : (Finset.univ \ U).sum e = 0 := by
              have hadd := Finset.sum_sdiff (Finset.subset_univ U) (f := e)
              change (Finset.univ \ U).sum e + U.sum e = ∑ y, e y at hadd
              omega
            have hxU : x ∈ U := by
              by_contra hnot
              have hmem : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
              have h0 : e x = 0 := (Finset.sum_eq_zero_iff.mp hcompl) x hmem
              omega
            simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hxU
            rcases hxU with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          have he_bit : ∀ i : I n, (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum e = r i := by
            intro i
            rw [← (h_state i).2.1, Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro x _
            by_cases hex0 : e x = 0
            · simp [hex0]
            · have hiff := he_mix x (Nat.pos_of_ne_zero hex0) i
              by_cases ht : (i, true) ∈ x <;> simp [hiff, ht]
          refine ⟨he_tot, he_mix, he_bit, ?_⟩
          intro i j hij
          have hne1 : zo2 i ≠ zo2 j := by
            intro h
            have hv := congrFun h (fun t => decide (t = eV n (i, true)))
            have hne_if : eV n (i, false) ≠ eV n (i, true) := fun hc => by
              have := congrArg Prod.snd ((eV n).injective hc); simp at this
            have hne_jt : eV n (j, true) ≠ eV n (i, true) := fun hc =>
              (ne_of_lt hij).symm (congrArg Prod.fst ((eV n).injective hc))
            simp [zo2, hne_if, hne_jt] at hv
          have hne2 : zo2 i ≠ oz2 j := by
            intro h
            have hv := congrFun h (fun t => decide (t = eV n (i, true)))
            have hne_if : eV n (i, false) ≠ eV n (i, true) := fun hc => by
              have := congrArg Prod.snd ((eV n).injective hc); simp at this
            have hne_jf : eV n (j, false) ≠ eV n (i, true) := fun hc =>
              (ne_of_lt hij).symm (congrArg Prod.fst ((eV n).injective hc))
            simp [zo2, oz2, hne_if, hne_jf] at hv
          have hd1 := hTT (zo2 i) (hzo_tgt i) (zo2 j) (hzo_tgt j) hne1
          have hd2 := hTT (zo2 i) (hzo_tgt i) (oz2 j) (hoz_tgt j) hne2
          let uMix : X n → Nat := fun x => wMix x + e x
          have huMix_supp : ∀ x, 0 < uMix x → ∀ k : I n, (k, false) ∈ x ↔ (k, true) ∉ x := by
            intro x hx k
            dsimp only [uMix] at hx
            by_cases h1 : 0 < wMix x
            · exact hwMix_supp x h1 k
            · exact he_mix x (by omega) k
          have huMix_eq_dist : ∀ f g : F2 n, (∀ x ∈ pureStar, val2 f (mapX n x) = val2 g (mapX n x)) →
              distX (fun x => w x + e x) f g =
              (Finset.univ.filter (fun x : X n => val2 f (mapX n x) ≠ val2 g (mapX n x))).sum uMix := by
            intro f g hpure
            unfold distX
            rw [Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro x _
            by_cases hstar : x ∈ pureStar
            · simp [hpure x hstar]
            · simp only [w, wStar, hstar, ↓reduceIte, zero_add]
          have hd1' : D ≤ (Finset.univ.filter (fun x : X n => ((i, true) ∈ x) ≠ ((j, true) ∈ x))).sum uMix := by
            rw [huMix_eq_dist (zo2 i) (zo2 j)] at hd1
            · convert hd1 using 1
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro x _
              by_cases hu0 : uMix x = 0
              · dsimp only [uMix] at hu0; simp only [hu0, ite_self]
              · have hi := huMix_supp x (Nat.pos_of_ne_zero hu0) i
                have hj := huMix_supp x (Nat.pos_of_ne_zero hu0) j
                have hvi : val2 (zo2 i) (mapX n x) = decide ((i, true) ∈ x) := by
                  simp only [val2, zo2, mem_mapX]
                  by_cases hti : (i, true) ∈ x <;> simp [hi, hti]
                have hvj : val2 (zo2 j) (mapX n x) = decide ((j, true) ∈ x) := by
                  simp only [val2, zo2, mem_mapX]
                  by_cases htj : (j, true) ∈ x <;> simp [hj, htj]
                rw [hvi, hvj]
                by_cases hti : (i, true) ∈ x <;> by_cases htj : (j, true) ∈ x <;> simp [hti, htj]
            · intro x hx
              simp only [pureStar, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hx
              rcases hx with rfl | ⟨k, rfl⟩
              · simp [val2, zo2, mem_mapX, pureOf]
              · simp [val2, zo2, mem_mapX, pureOf]
          have hd2' : D ≤ (Finset.univ.filter (fun x : X n => ((i, true) ∈ x) = ((j, true) ∈ x))).sum uMix := by
            rw [huMix_eq_dist (zo2 i) (oz2 j)] at hd2
            · convert hd2 using 1
              rw [Finset.sum_filter, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro x _
              by_cases hu0 : uMix x = 0
              · dsimp only [uMix] at hu0; simp only [hu0, ite_self]
              · have hi := huMix_supp x (Nat.pos_of_ne_zero hu0) i
                have hj := huMix_supp x (Nat.pos_of_ne_zero hu0) j
                have hvi : val2 (zo2 i) (mapX n x) = decide ((i, true) ∈ x) := by
                  simp only [val2, zo2, mem_mapX]
                  by_cases hti : (i, true) ∈ x <;> simp [hi, hti]
                have hvj : val2 (oz2 j) (mapX n x) = !(decide ((j, true) ∈ x)) := by
                  simp only [val2, oz2, mem_mapX]
                  by_cases htj : (j, true) ∈ x <;> simp [hj, htj]
                rw [hvi, hvj]
                by_cases hti : (i, true) ∈ x <;> by_cases htj : (j, true) ∈ x <;> simp [hti, htj]
            · intro x hx
              simp only [pureStar, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hx
              rcases hx with rfl | ⟨k, rfl⟩
              · simp [val2, zo2, oz2, mem_mapX, pureOf]
              · simp [val2, zo2, oz2, mem_mapX, pureOf]
          let p11 := (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)).sum uMix
          let p10 := (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∉ x)).sum uMix
          let p01 := (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∈ x)).sum uMix
          let p00 := (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∉ x)).sum uMix
          have hu_tot : p11 + p10 + p01 + p00 = 2 * D := by
            have htot_u : (∑ x : X n, uMix x) = 2 * D := by
              have h1 : (∑ x : X n, uMix x) = (∑ x : X n, wMix x) + ∑ x : X n, e x := Finset.sum_add_distrib
              have hz : ((∑ x : X n, uMix x : Nat) : ℤ) = (2 * D : ℤ) := by
                rw [h1, Nat.cast_add, hwMix_tot, he_tot]; ring
              exact_mod_cast hz
            have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X n => (i, true) ∈ x) uMix
            have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (i, true) ∈ x))
              (fun x : X n => (j, true) ∈ x) uMix
            have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (i, true) ∉ x))
              (fun x : X n => (j, true) ∈ x) uMix
            simp only [Finset.filter_filter] at h2 h3
            change p11 + p10 = _ at h2
            change p01 + p00 = _ at h3
            omega
          have hu_i : p11 + p10 = D := by
            have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (i, true) ∈ x))
              (fun x : X n => (j, true) ∈ x) uMix
            simp only [Finset.filter_filter] at h2
            have hi_sum : (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix = D := by
              have hadd : (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix =
                  (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix +
                  (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum e := Finset.sum_add_distrib
              have hz : (((Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix : Nat) : ℤ) = (D : ℤ) := by
                rw [hadd, Nat.cast_add, hwMix_01 i, he_bit i]; ring
              exact_mod_cast hz
            change p11 + p10 = (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix at h2
            rw [hi_sum] at h2
            exact h2
          have hu_j : p11 + p01 = D := by
            have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (j, true) ∈ x))
              (fun x : X n => (i, true) ∈ x) uMix
            simp only [Finset.filter_filter] at h2
            have hj_sum : (Finset.univ.filter (fun x : X n => (j, true) ∈ x)).sum uMix = D := by
              have hadd : (Finset.univ.filter (fun x : X n => (j, true) ∈ x)).sum uMix =
                  (Finset.univ.filter (fun x : X n => (j, true) ∈ x)).sum wMix +
                  (Finset.univ.filter (fun x : X n => (j, true) ∈ x)).sum e := Finset.sum_add_distrib
              have hz : (((Finset.univ.filter (fun x : X n => (j, true) ∈ x)).sum uMix : Nat) : ℤ) = (D : ℤ) := by
                rw [hadd, Nat.cast_add, hwMix_01 j, he_bit j]; ring
              exact_mod_cast hz
            have hcomm1 : (Finset.univ.filter (fun x : X n => (j, true) ∈ x ∧ (i, true) ∈ x)).sum uMix = p11 := by
              congr 1; ext x; simp [and_comm]
            have hcomm2 : (Finset.univ.filter (fun x : X n => (j, true) ∈ x ∧ (i, true) ∉ x)).sum uMix = p01 := by
              congr 1; ext x; simp [and_comm]
            rw [hcomm1, hcomm2, hj_sum] at h2
            exact h2
          have hd1_eq : (Finset.univ.filter (fun x : X n => ((i, true) ∈ x) ≠ ((j, true) ∈ x))).sum uMix = p10 + p01 := by
            have hun : Finset.univ.filter (fun x : X n => ((i, true) ∈ x) ≠ ((j, true) ∈ x)) =
                Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∉ x) ∪
                Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∈ x) := by
              ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : (i, true) ∈ x <;> by_cases h2 : (j, true) ∈ x <;> simp [h1, h2]
            have hdj : Disjoint
                (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∉ x))
                (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∈ x)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.1 h1.1
            rw [hun, Finset.sum_union hdj]
          have hd2_eq : (Finset.univ.filter (fun x : X n => ((i, true) ∈ x) = ((j, true) ∈ x))).sum uMix = p11 + p00 := by
            have hun : Finset.univ.filter (fun x : X n => ((i, true) ∈ x) = ((j, true) ∈ x)) =
                Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x) ∪
                Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∉ x) := by
              ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : (i, true) ∈ x <;> by_cases h2 : (j, true) ∈ x <;> simp [h1, h2]
            have hdj : Disjoint
                (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x))
                (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∉ x)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.1 h1.1
            rw [hun, Finset.sum_union hdj]
          rw [hd1_eq] at hd1'
          rw [hd2_eq] at hd2'
          have h2p11 : 2 * p11 = D := by omega
          have hp11_eq : p11 = q0 * M := by
            have h2q : 2 * p11 = 2 * (q0 * M) := by rw [h2p11, hD_eq]; ring
            omega
          have hp11_add : p11 =
              (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)).sum wMix +
              (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)).sum e :=
            Finset.sum_add_distrib
          have hz : ((q0 * M : Nat) : ℤ) = ((q0 * M : ℤ) - (s i j : ℤ)) +
              (((Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)).sum e : Nat) : ℤ) := by
            have h := hwMix_01_01 hij
            have h1 : (p11 : ℤ) = ((q0 * M : Nat) : ℤ) := by exact_mod_cast hp11_eq
            rw [hp11_add, Nat.cast_add, h] at h1
            exact h1.symm
          omega
        · rintro ⟨he_tot, he_mix, he_bit, he_pair⟩
          let u : X n → Nat := fun x => w x + e x
          let uMix : X n → Nat := fun x => wMix x + e x
          have hu_eq : ∀ x, u x = wStar x + uMix x := fun x => by dsimp [u, w, uMix]; omega
          have huMix_supp : ∀ x, 0 < uMix x → ∀ k : I n, (k, false) ∈ x ↔ (k, true) ∉ x := by
            intro x hx k
            dsimp only [uMix] at hx
            by_cases h1 : 0 < wMix x
            · exact hwMix_supp x h1 k
            · exact he_mix x (by omega) k
          have huMix_tot : (∑ x : X n, uMix x) = 2 * D := by
            have h1 : (∑ x : X n, uMix x) = (∑ x : X n, wMix x) + ∑ x : X n, e x := Finset.sum_add_distrib
            have hz : ((∑ x : X n, uMix x : Nat) : ℤ) = (2 * D : ℤ) := by
              rw [h1, Nat.cast_add, hwMix_tot, he_tot]; ring
            exact_mod_cast hz
          have huMix_bit : ∀ i : I n,
              (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix = D ∧
              (Finset.univ.filter (fun x : X n => (i, true) ∉ x)).sum uMix = D := by
            intro i
            have h1 : (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix = D := by
              have hadd : (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix =
                  (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum wMix +
                  (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum e := Finset.sum_add_distrib
              have hz : (((Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix : Nat) : ℤ) = (D : ℤ) := by
                rw [hadd, Nat.cast_add, hwMix_01 i, he_bit i]; ring
              exact_mod_cast hz
            have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X n => (i, true) ∈ x) uMix
            rw [h1, huMix_tot] at hsp
            exact ⟨h1, by linarith⟩
          have huMix_quad : ∀ {i j : I n}, i ≠ j → ∀ (b1 b2 : Bool),
              (Finset.univ.filter (fun x : X n => decide ((i, true) ∈ x) = b1 ∧ decide ((j, true) ∈ x) = b2)).sum uMix = q0 * M := by
            intro i j hij b1 b2
            have h11 : (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∈ x)).sum uMix = q0 * M := by
              have hlt_case : ∀ {a b' : I n}, a < b' →
                  (Finset.univ.filter (fun x : X n => (a, true) ∈ x ∧ (b', true) ∈ x)).sum uMix = q0 * M := by
                intro a b' hab
                have hadd : (Finset.univ.filter (fun x : X n => (a, true) ∈ x ∧ (b', true) ∈ x)).sum uMix =
                    (Finset.univ.filter (fun x : X n => (a, true) ∈ x ∧ (b', true) ∈ x)).sum wMix +
                    (Finset.univ.filter (fun x : X n => (a, true) ∈ x ∧ (b', true) ∈ x)).sum e := Finset.sum_add_distrib
                have hz : (((Finset.univ.filter (fun x : X n => (a, true) ∈ x ∧ (b', true) ∈ x)).sum uMix : Nat) : ℤ) =
                    ((q0 * M : Nat) : ℤ) := by
                  rw [hadd, Nat.cast_add, hwMix_01_01 hab, he_pair a b' hab]; push_cast; ring
                exact_mod_cast hz
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · exact hlt_case hlt
              · convert hlt_case hgt using 2; ext x; simp [and_comm]
            have h10 : (Finset.univ.filter (fun x : X n => (i, true) ∈ x ∧ (j, true) ∉ x)).sum uMix = q0 * M := by
              have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (i, true) ∈ x))
                (fun x : X n => (j, true) ∈ x) uMix
              simp only [Finset.filter_filter] at hsp
              rw [h11, (huMix_bit i).1, hD_eq] at hsp
              have h2q : 2 * q0 * M = q0 * M + q0 * M := by ring
              linarith
            have h01 : (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∈ x)).sum uMix = q0 * M := by
              have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (j, true) ∈ x))
                (fun x : X n => (i, true) ∈ x) uMix
              simp only [Finset.filter_filter] at hsp
              have hc1 : (Finset.univ.filter (fun x : X n => (j, true) ∈ x ∧ (i, true) ∈ x)).sum uMix = q0 * M := by
                convert h11 using 2; ext x; simp [and_comm]
              have hc2 : (Finset.univ.filter (fun x : X n => (j, true) ∈ x ∧ (i, true) ∉ x)).sum uMix =
                  (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∈ x)).sum uMix := by
                congr 1; ext x; simp [and_comm]
              rw [hc1, hc2, (huMix_bit j).1, hD_eq] at hsp
              have h2q : 2 * q0 * M = q0 * M + q0 * M := by ring
              linarith
            have h00 : (Finset.univ.filter (fun x : X n => (i, true) ∉ x ∧ (j, true) ∉ x)).sum uMix = q0 * M := by
              have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : X n => (i, true) ∉ x))
                (fun x : X n => (j, true) ∈ x) uMix
              simp only [Finset.filter_filter] at hsp
              rw [h01, (huMix_bit i).2, hD_eq] at hsp
              have h2q : 2 * q0 * M = q0 * M + q0 * M := by ring
              linarith
            cases b1 <;> cases b2
            · convert h00 using 2; ext x; simp
            · convert h01 using 2; ext x; simp
            · convert h10 using 2; ext x; simp
            · convert h11 using 2; ext x; simp
          have hu_star_ge : ∀ x ∈ pureStar, D ≤ u x := fun x hx => by
            rw [hu_eq]; simp [wStar, hx]
          have hdist_ge_uMix : ∀ f g : F2 n,
              (Finset.univ.filter (fun x : X n => val2 f (mapX n x) ≠ val2 g (mapX n x))).sum uMix ≤ distX u f g := by
            intro f g
            apply Finset.sum_le_sum
            intro x _; dsimp [u, w, uMix]; omega
          have hdist_ge_pt : ∀ (f g : F2 n) (x : X n), x ∈ pureStar →
              val2 f (mapX n x) ≠ val2 g (mapX n x) → D ≤ distX u f g := by
            intro f g x hx hne
            have hmem : x ∈ Finset.univ.filter (fun y : X n => val2 f (mapX n y) ≠ val2 g (mapX n y)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
            exact (hu_star_ge x hx).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
          have hdist_all : ∀ f ∈ target2 n, ∀ g ∈ target2 n ∪ raw2 n, f ≠ g → D ≤ distX u f g := by
            let edgeFn : I n → (Bool → Bool → Bool) → F2 n :=
              fun i φ x => φ (x (eV n (i, false))) (x (eV n (i, true)))
            have hdecomp_tgt : ∀ f ∈ target2 n, ∃ (i : I n) (φ : Bool → Bool → Bool),
                f = edgeFn i φ ∧ φ true true = false ∧
                (φ false false = true ∨ φ true false = true ∨ φ false true = true) ∧
                (φ true false = false ∨ φ false true = false) := by
              intro f hf
              simp only [target2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, edges2] at hf
              rcases hf with (((⟨k, rfl⟩ | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩) | ⟨e, ⟨i, rfl⟩, rfl⟩)
              · obtain ⟨⟨i, b⟩, rfl⟩ := (eV n).surjective k
                cases b
                · exact ⟨i, fun a _ => !a, rfl, by decide, Or.inl rfl, Or.inl rfl⟩
                · exact ⟨i, fun _ b' => !b', rfl, by decide, Or.inl rfl, Or.inr rfl⟩
              · exact ⟨i, fun a b' => !a && !b', rfl, by decide, Or.inl rfl, Or.inl rfl⟩
              · exact ⟨i, fun a b' => a && !b', rfl, by decide, Or.inr (Or.inl rfl), Or.inr rfl⟩
              · exact ⟨i, fun a b' => !a && b', rfl, by decide, Or.inr (Or.inr rfl), Or.inl rfl⟩
            have hdecomp_any : ∀ g ∈ target2 n ∪ raw2 n, ∃ (j : I n) (ψ : Bool → Bool → Bool),
                g = edgeFn j ψ := by
              intro g hg
              simp only [Finset.mem_union, target2, raw2, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and, edges2] at hg
              rcases hg with ((((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) |
                ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩))
              · obtain ⟨⟨j, b⟩, rfl⟩ := (eV n).surjective k
                cases b
                · exact ⟨j, fun a _ => !a, rfl⟩
                · exact ⟨j, fun _ b' => !b', rfl⟩
              · exact ⟨j, fun a b' => !a && !b', rfl⟩
              · exact ⟨j, fun a b' => a && !b', rfl⟩
              · exact ⟨j, fun a b' => !a && b', rfl⟩
              · exact ⟨⟨0, hn⟩, fun _ _ => false, rfl⟩
              · exact ⟨⟨0, hn⟩, fun _ _ => true, rfl⟩
              · obtain ⟨⟨j, b⟩, rfl⟩ := (eV n).surjective k
                cases b
                · exact ⟨j, fun a _ => a, rfl⟩
                · exact ⟨j, fun _ b' => b', rfl⟩
              · exact ⟨j, fun a b' => a == b', rfl⟩
              · exact ⟨j, fun a b' => xor a b', rfl⟩
            intro f hf g hg hne
            obtain ⟨i, φ, rfl, hφ11, hor, hnot⟩ := hdecomp_tgt f hf
            obtain ⟨j, ψ, rfl⟩ := hdecomp_any g hg
            have hval_edge : ∀ (k : I n) (θ : Bool → Bool → Bool) (x : X n),
                val2 (edgeFn k θ) (mapX n x) = θ (decide ((k, false) ∈ x)) (decide ((k, true) ∈ x)) := by
              intro k θ x; simp only [val2, edgeFn, mem_mapX]
            by_cases hij : i = j
            · subst hij
              have hdiff : ∃ a b' : Bool, φ a b' ≠ ψ a b' := by
                by_contra h; push Not at h
                apply hne; funext x; exact h _ _
              obtain ⟨a, b', hab⟩ := hdiff
              cases a <;> cases b'
              · exact hdist_ge_pt _ _ (pureOf ∅) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                  (by simpa [hval_edge, pureOf] using hab)
              · calc
                  D = (Finset.univ.filter (fun x : X n => (i, true) ∈ x)).sum uMix := (huMix_bit i).1.symm
                  _ ≤ (Finset.univ.filter (fun x : X n => val2 (edgeFn i φ) (mapX n x) ≠ val2 (edgeFn i ψ) (mapX n x))).sum uMix := by
                    rw [Finset.sum_filter, Finset.sum_filter]
                    apply Finset.sum_le_sum; intro x _
                    by_cases hu0 : uMix x = 0
                    · dsimp only [uMix] at hu0; simp only [hu0, ite_self, le_refl]
                    · by_cases hti : (i, true) ∈ x
                      · have hfi : (i, false) ∉ x := by
                          have := huMix_supp x (Nat.pos_of_ne_zero hu0) i; simp [hti] at this; exact this
                        simp [hval_edge, hti, hfi, hab]
                      · simp [hti]
                  _ ≤ distX u (edgeFn i φ) (edgeFn i ψ) := hdist_ge_uMix _ _
              · calc
                  D = (Finset.univ.filter (fun x : X n => (i, true) ∉ x)).sum uMix := (huMix_bit i).2.symm
                  _ ≤ (Finset.univ.filter (fun x : X n => val2 (edgeFn i φ) (mapX n x) ≠ val2 (edgeFn i ψ) (mapX n x))).sum uMix := by
                    rw [Finset.sum_filter, Finset.sum_filter]
                    apply Finset.sum_le_sum; intro x _
                    by_cases hu0 : uMix x = 0
                    · dsimp only [uMix] at hu0; simp only [hu0, ite_self, le_refl]
                    · by_cases hti : (i, true) ∈ x
                      · simp [hti]
                      · have hfi : (i, false) ∈ x := (huMix_supp x (Nat.pos_of_ne_zero hu0) i).mpr hti
                        simp [hval_edge, hti, hfi, hab]
                  _ ≤ distX u (edgeFn i φ) (edgeFn i ψ) := hdist_ge_uMix _ _
              · exact hdist_ge_pt _ _ (pureOf {i})
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
                  (by simpa [hval_edge, pureOf] using hab)
            · let Bdiff : Finset (Bool × Bool) :=
                Finset.univ.filter (fun p : Bool × Bool => φ (!p.1) p.1 ≠ ψ (!p.2) p.2)
              by_cases hcard2 : 2 ≤ Bdiff.card
              · have hmix_ge : Bdiff.card * (q0 * M) ≤
                    (Finset.univ.filter (fun x : X n => val2 (edgeFn i φ) (mapX n x) ≠ val2 (edgeFn j ψ) (mapX n x))).sum uMix := by
                  let fiber : Bool × Bool → Finset (X n) := fun p =>
                    Finset.univ.filter (fun x : X n => decide ((i, true) ∈ x) = p.1 ∧ decide ((j, true) ∈ x) = p.2)
                  have hdisj : Set.PairwiseDisjoint (Bdiff : Set (Bool × Bool)) fiber := by
                    intro p1 _ p2 _ hne
                    rw [Function.onFun, Finset.disjoint_left]
                    intro x h1 h2
                    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
                  have hsum_bi : (Bdiff.biUnion fiber).sum uMix = Bdiff.card * (q0 * M) := by
                    rw [Finset.sum_biUnion hdisj]
                    have hcongr : Bdiff.sum (fun p => (fiber p).sum uMix) = Bdiff.sum (fun _ => q0 * M) :=
                      Finset.sum_congr rfl (fun p _ => huMix_quad hij p.1 p.2)
                    rw [hcongr, Finset.sum_const, smul_eq_mul]
                  rw [← hsum_bi]
                  have hsub_ite : (Bdiff.biUnion fiber).sum uMix =
                      ∑ x : X n, if x ∈ Bdiff.biUnion fiber then uMix x else 0 := by
                    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
                  rw [hsub_ite, Finset.sum_filter]
                  apply Finset.sum_le_sum; intro x _
                  by_cases hu0 : uMix x = 0
                  · simp [hu0]
                  · by_cases hmem : x ∈ Bdiff.biUnion fiber
                    · obtain ⟨p, hpB, hpf⟩ := Finset.mem_biUnion.mp hmem
                      have hpd : φ (!p.1) p.1 ≠ ψ (!p.2) p.2 := (Finset.mem_filter.mp hpB).2
                      have hpf' := (Finset.mem_filter.mp hpf).2
                      have hfi : decide ((i, false) ∈ x) = !p.1 := by
                        have := huMix_supp x (Nat.pos_of_ne_zero hu0) i
                        rw [← hpf'.1]; by_cases ht : (i, true) ∈ x <;> simp [this, ht]
                      have hfj : decide ((j, false) ∈ x) = !p.2 := by
                        have := huMix_supp x (Nat.pos_of_ne_zero hu0) j
                        rw [← hpf'.2]; by_cases ht : (j, true) ∈ x <;> simp [this, ht]
                      have hneq : val2 (edgeFn i φ) (mapX n x) ≠ val2 (edgeFn j ψ) (mapX n x) := by
                        rw [hval_edge, hval_edge, hfi, hfj, hpf'.1, hpf'.2]
                        exact hpd
                      simp [hmem, hneq, uMix]
                    · simp [hmem]
                have h2le : D ≤ Bdiff.card * (q0 * M) := by
                  rw [hD_eq, mul_assoc]; exact Nat.mul_le_mul_right (q0 * M) hcard2
                exact (h2le.trans hmix_ge).trans (hdist_ge_uMix _ _)
              · have hboth : φ true false = φ false true ∧ ψ true false = ψ false true ∧ φ true false = ψ true false := by
                  by_contra h
                  have hge := bool_diff_card_ge_two (φ true false) (φ false true) (ψ true false) (ψ false true) h
                  have hBeq : Bdiff = Finset.univ.filter (fun p : Bool × Bool =>
                      (if p.1 then φ false true else φ true false) ≠ (if p.2 then ψ false true else ψ true false)) := by
                    ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [Bdiff]
                  rw [← hBeq] at hge
                  exact hcard2 hge
                by_cases h00 : φ false false ≠ ψ false false
                · exact hdist_ge_pt _ _ (pureOf ∅) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                    (by simpa [hval_edge, pureOf] using h00)
                · by_cases h10 : φ true true ≠ ψ false false
                  · exact hdist_ge_pt _ _ (pureOf {i})
                      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
                      (by
                        have hji : j ≠ i := Ne.symm hij
                        simpa [hval_edge, pureOf, hji] using h10)
                  · by_cases h01 : φ false false ≠ ψ true true
                    · exact hdist_ge_pt _ _ (pureOf {j})
                        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
                        (by simpa [hval_edge, pureOf, hij] using h01)
                    · exfalso
                      push Not at h00 h10 h01
                      have hψ00 : ψ false false = false := h10.symm.trans hφ11
                      have hφ00 : φ false false = false := h00.trans hψ00
                      have hφ10 : φ true false = false := by
                        rcases hnot with h | h
                        · exact h
                        · exact hboth.1.trans h
                      have hφ01 : φ false true = false := hboth.1.symm.trans hφ10
                      rcases hor with h | h | h
                      · exact Bool.false_ne_true (hφ00.symm.trans h)
                      · exact Bool.false_ne_true (hφ10.symm.trans h)
                      · exact Bool.false_ne_true (hφ01.symm.trans h)
          refine ⟨?_, ?_, ?_⟩
          · intro j
            have hmem : pureOf ∅ ∈ Finset.univ.filter (fun x : X n => (j, false) ∉ x ∧ (j, true) ∉ x) := by
              simp [pureOf]
            have hunion : pureOf ∅ ∪ {(j, false), (j, true)} = pureOf {j} := by
              ext ⟨k, b'⟩
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, pureOf,
                Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_or, Prod.mk.injEq]
              cases b' <;> simp
            have hmin : D ≤ min (u (pureOf ∅)) (u (pureOf ∅ ∪ {(j, false), (j, true)})) := by
              rw [hunion]
              exact le_min (hu_star_ge _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
                (hu_star_ge _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            unfold overlapX
            exact hmin.trans (Finset.single_le_sum (f := fun x => min (u x) (u (x ∪ {(j, false), (j, true)}))) (fun _ _ => Nat.zero_le _) hmem)
          · intro f hf g hg hne
            exact hdist_all f hf g (Finset.mem_union_left _ hg) hne
          · intro f hf g hg
            exact hdist_all f hf g (Finset.mem_union_right _ hg) (target2_disjoint_raw2 n f hf g hg)
      convert hbridge

end

end PEqualNP.Outside.L_meta_60327

theorem PEqualNP.Outside.L_meta_60327 : (∀ (n b : Nat), 0 < n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let N := n
  let I := Fin n
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let S := 1+N+Nat.choose N 2
  let Q := 4 * 2^(Nat.log2 (N+1))
  let D := (Q/2)*(S + b*(1+N+2*Nat.choose N 2))
  ∃ G : Finset X, G.card ≤ N+1+Q*S ∧
    ∀ (r : I → Nat) (s : I → I → Nat),
      (∀ i, r i ≤ b) → (∀ i j, i < j → s i j ≤ b) →
      ∃ w : X → Nat, (∀ x, x ∉ G → w x = 0) ∧ (∑ x, w x) + b = (N+3)*D ∧
        ∀ e : X → Nat, (∑ x, e x) ≤ b →
          (valid D (fun x => w x + e x) ↔
            (∑ x, e x) = b ∧
            (∀ x, 0 < e x → ∀ i : I, (i,false) ∈ x ↔ (i,true) ∉ x) ∧
            (∀ i : I, ((Finset.univ : Finset X).filter (fun x => (i,true) ∈ x)).sum e = r i) ∧
            ∀ i j : I, i < j →
              ((Finset.univ : Finset X).filter (fun x => (i,true) ∈ x ∧ (j,true) ∈ x)).sum e = s i j)) :=
  PEqualNP.Outside.L_meta_60327.main_proof
