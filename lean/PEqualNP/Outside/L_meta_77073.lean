import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_77073

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepWires_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWires w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, stepWires, List.length_append]
    change w.length + 1 + gs.length = w.length + (gs.length + 1)
    omega

private lemma foldl_stepWires_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlen : i < (stepWires w g).length := by simp [stepWires]; omega
    rw [ih (stepWires w g) hlen]
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma gateOp_mono {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i, l1.getD i false = true → l2.getD i false = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h1 b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi1 : i < l1.length := by omega
    have h1i : l1.getD i false = true := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, h1 _ (List.getElem_mem hi1)]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hle i h1i
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
    have hi2 : i < l2.length := by omega
    have h1i : l1.getD i false = true := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hbi]
    refine ⟨l2[i], List.getElem_mem hi2, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using hle i h1i

private lemma foldl_mono {gs : List Gate}
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    {w1 w2 : List Bool} (hlen : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    ∀ i, (gs.foldl stepWires w1).getD i false = true →
         (gs.foldl stepWires w2).getD i false = true := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg := hm g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hm g' (by simp [hg'])
    simp only [List.foldl_cons]
    refine ih hgs (by simp [stepWires, hlen]) (fun i hi => ?_)
    by_cases hlt : i < w1.length
    · have hlt2 : i < w2.length := by omega
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        List.getElem?_append_left hlt2] at hi ⊢
      exact hle i (by simpa [List.getD_eq_getElem?_getD] using hi)
    · by_cases heq : i = w1.length
      · subst heq
        have hi' : g.op.eval (g.inputs.map fun j => w1.getD j false) = true := by
          simpa [stepWires, List.getD_eq_getElem?_getD] using hi
        have hgoal : (stepWires w2 g).getD w1.length false =
            g.op.eval (g.inputs.map fun j => w2.getD j false) := by
          simp [stepWires, List.getD_eq_getElem?_getD, hlen]
        rw [hgoal]
        refine gateOp_mono hg.1 (by simp) (fun j hj => ?_) hi'
        by_cases hjlt : j < g.inputs.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hjlt, Option.map_some, Option.getD_some] at hj ⊢
          exact hle g.inputs[j] hj
        · have hge : (g.inputs.map fun k => w1.getD k false).length ≤ j := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hj
          cases hj
      · have hgt : (stepWires w1 g).length ≤ i := by simp [stepWires]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt, Option.getD_none] at hi
        cases hi

private lemma circuit_mono {C : Circuit} (hC : Monotone2 C) {x1 x2 : List Bool}
    (hlen : x1.length = x2.length)
    (hle : ∀ i, x1.getD i false = true → x2.getD i false = true) :
    C.eval x1 = true → C.eval x2 = true :=
  foldl_mono hC hlen hle C.output

private def mergeComp (c : ℕ → ℕ) (m : ℕ) (g : Gate) : ℕ → ℕ :=
  match g.inputs.filter (fun u => decide (u < m)) with
  | [] => fun x => if x = m then m else c x
  | [u] => fun x => if x = m then c u else c x
  | u :: v :: _ => fun x =>
      if x = m then c u else if c x = c v then c u else c x

private def compsStep (p : ℕ × (ℕ → ℕ)) (g : Gate) : ℕ × (ℕ → ℕ) :=
  (p.1 + 1, mergeComp p.2 p.1 g)

private def compsOf (n : ℕ) (gs : List Gate) : ℕ → ℕ :=
  (gs.foldl compsStep (n, id)).2

private lemma mergeComp_pres (c : ℕ → ℕ) (m : ℕ) (g : Gate) {x y : ℕ}
    (hx : x < m) (hy : y < m) (hxy : c x = c y) :
    mergeComp c m g x = mergeComp c m g y := by
  have hx' : x ≠ m := by omega
  have hy' : y ≠ m := by omega
  unfold mergeComp
  cases g.inputs.filter (fun u => decide (u < m)) with
  | nil => simp [hx', hy', hxy]
  | cons u tl =>
    cases tl with
    | nil => simp [hx', hy', hxy]
    | cons v tl2 => simp [hx', hy', hxy]

private lemma mergeComp_inp (c : ℕ → ℕ) (m : ℕ) (g : Gate) (hlen : g.inputs.length ≤ 2)
    {u : ℕ} (hu : u ∈ g.inputs) (hum : u < m) :
    mergeComp c m g u = mergeComp c m g m := by
  have hmem : u ∈ g.inputs.filter (fun x => decide (x < m)) := by
    simp [List.mem_filter, hu, hum]
  have hflen : (g.inputs.filter (fun x => decide (x < m))).length ≤ 2 :=
    (List.length_filter_le _ _).trans hlen
  have hne : u ≠ m := by omega
  unfold mergeComp
  cases hf : g.inputs.filter (fun x => decide (x < m)) with
  | nil => rw [hf] at hmem; simp at hmem
  | cons a tl =>
    cases tl with
    | nil =>
      rw [hf] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [hne]
    | cons b tl2 =>
      cases tl2 with
      | nil =>
        rw [hf] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [hne]
      | cons _ _ =>
        rw [hf] at hflen; simp at hflen

private lemma mergeComp_card_ge (n m : ℕ) (hnm : n ≤ m) (c : ℕ → ℕ) (g : Gate) :
    (Finset.univ.image (fun i : Fin n => c i.val)).card ≤
      (Finset.univ.image (fun i : Fin n => mergeComp c m g i.val)).card + 1 := by
  have hlt : ∀ i : Fin n, i.val ≠ m := fun i => by omega
  unfold mergeComp
  cases g.inputs.filter (fun u => decide (u < m)) with
  | nil =>
    have heq : (Finset.univ.image (fun i : Fin n => if i.val = m then m else c i.val)) =
        Finset.univ.image (fun i : Fin n => c i.val) := by
      ext y; simp [hlt]
    rw [heq]; omega
  | cons u tl =>
    cases tl with
    | nil =>
      have heq : (Finset.univ.image (fun i : Fin n => if i.val = m then c u else c i.val)) =
          Finset.univ.image (fun i : Fin n => c i.val) := by
        ext y; simp [hlt]
      rw [heq]; omega
    | cons v tl2 =>
      let S := Finset.univ.image (fun i : Fin n => c i.val)
      let T := Finset.univ.image (fun i : Fin n => if i.val = m then c u else if c i.val = c v then c u else c i.val)
      have hsub : S.erase (c v) ⊆ T := by
        intro y hy
        rw [Finset.mem_erase] at hy
        obtain ⟨hyne, hyS⟩ := hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        simp [hlt i, hyne]
      have h1 : S.card - 1 ≤ (S.erase (c v)).card := Finset.pred_card_le_card_erase
      have h2 : (S.erase (c v)).card ≤ T.card := Finset.card_le_card hsub
      change S.card ≤ T.card + 1
      omega

private lemma compsOf_card_ge (n : ℕ) (gs : List Gate) :
    n ≤ (Finset.univ.image (fun i : Fin n => compsOf n gs i.val)).card + gs.length := by
  suffices ∀ (m : ℕ) (c : ℕ → ℕ), n ≤ m →
      (Finset.univ.image (fun i : Fin n => c i.val)).card ≤
        (Finset.univ.image (fun i : Fin n => (gs.foldl compsStep (m, c)).2 i.val)).card + gs.length by
    have h := this n id le_rfl
    have hid : (Finset.univ.image (fun i : Fin n => (id : ℕ → ℕ) i.val)).card = n := by
      have : (Finset.univ.image (fun i : Fin n => (id : ℕ → ℕ) i.val)) =
          Finset.univ.image (Fin.val : Fin n → ℕ) := rfl
      rw [this, Finset.card_image_of_injective _ Fin.val_injective]
      simp
    rw [hid] at h
    exact h
  induction gs with
  | nil => intro m c _; simp
  | cons g gs ih =>
    intro m c hnm
    simp only [List.foldl_cons, compsStep, List.length_cons]
    have h1 := mergeComp_card_ge n m hnm c g
    have h2 := ih (m + 1) (mergeComp c m g) (by omega)
    omega

private lemma comps_foldl_pres (gs : List Gate) :
    ∀ (m : ℕ) (c : ℕ → ℕ) (x y : ℕ), x < m → y < m → c x = c y →
      (gs.foldl compsStep (m, c)).2 x = (gs.foldl compsStep (m, c)).2 y := by
  induction gs with
  | nil => intro m c x y _ _ hxy; exact hxy
  | cons g gs ih =>
    intro m c x y hx hy hxy
    simp only [List.foldl_cons, compsStep]
    exact ih (m + 1) (mergeComp c m g) x y (by omega) (by omega) (mergeComp_pres c m g hx hy hxy)

private lemma compsOf_dep (n : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (w1 w2 : List Bool) (hw1 : w1.length = n) (hw2 : w2.length = n) :
    ∀ w, (∀ i : Fin n, compsOf n gs i.val = compsOf n gs w → w1.getD i.val false = w2.getD i.val false) →
      (gs.foldl stepWires w1).getD w false = (gs.foldl stepWires w2).getD w false := by
  suffices ∀ (m : ℕ) (c : ℕ → ℕ) (u1 u2 : List Bool),
      n ≤ m → u1.length = m → u2.length = m →
      (∀ w, (∀ i : Fin n, c i.val = c w → u1.getD i.val false = u2.getD i.val false) →
        u1.getD w false = u2.getD w false) →
      let c' := (gs.foldl compsStep (m, c)).2
      ∀ w, (∀ i : Fin n, c' i.val = c' w → u1.getD i.val false = u2.getD i.val false) →
        (gs.foldl stepWires u1).getD w false = (gs.foldl stepWires u2).getD w false by
    refine this n id w1 w2 le_rfl hw1 hw2 (fun w hw => ?_)
    by_cases hlt : w < n
    · exact hw ⟨w, hlt⟩ rfl
    · have h1 : w1.length ≤ w := by omega
      have h2 : w2.length ≤ w := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  induction gs with
  | nil =>
    intro m c u1 u2 _ _ _ hbase
    dsimp only
    intro w hw
    exact hbase w hw
  | cons g gs ih =>
    intro m c u1 u2 hnm hu1 hu2 hbase
    have hg : g.inputs.length ≤ 2 := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, g'.inputs.length ≤ 2 := fun g' hg' => hgs g' (by simp [hg'])
    simp only [List.foldl_cons, compsStep]
    let c1 := mergeComp c m g
    have hbase1 : ∀ w, (∀ i : Fin n, c1 i.val = c1 w →
        (stepWires u1 g).getD i.val false = (stepWires u2 g).getD i.val false) →
        (stepWires u1 g).getD w false = (stepWires u2 g).getD w false := by
      intro w hw
      have hread_i : ∀ i : Fin n, (stepWires u1 g).getD i.val false = u1.getD i.val false ∧
          (stepWires u2 g).getD i.val false = u2.getD i.val false := by
        intro i
        have hi1 : i.val < u1.length := by omega
        have hi2 : i.val < u2.length := by omega
        exact ⟨by simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi1],
               by simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi2]⟩
      by_cases hlt : w < m
      · have hlt1 : w < u1.length := by omega
        have hlt2 : w < u2.length := by omega
        simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
          List.getElem?_append_left hlt2]
        apply hbase w
        intro i hci
        have h1 := hw i (mergeComp_pres c m g (by omega) hlt hci)
        rw [(hread_i i).1, (hread_i i).2] at h1
        exact h1
      · by_cases heq : w = m
        · subst heq
          have hev1 : (stepWires u1 g).getD w false = g.op.eval (g.inputs.map fun u => u1.getD u false) := by
            simp [stepWires, List.getD_eq_getElem?_getD, ← hu1]
          have hev2 : (stepWires u2 g).getD w false = g.op.eval (g.inputs.map fun u => u2.getD u false) := by
            simp [stepWires, List.getD_eq_getElem?_getD, ← hu2]
          rw [hev1, hev2]
          congr 1
          refine List.map_congr_left fun u hu => ?_
          by_cases hum : u < w
          · apply hbase u
            intro i hci
            have hci1 : c1 i.val = c1 u := mergeComp_pres c w g (by omega) hum hci
            have hcu1 : c1 u = c1 w := mergeComp_inp c w g hg hu hum
            have h1 := hw i (hci1.trans hcu1)
            rw [(hread_i i).1, (hread_i i).2] at h1
            exact h1
          · have h1 : u1.length ≤ u := by omega
            have h2 : u2.length ≤ u := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
        · have h1 : (stepWires u1 g).length ≤ w := by simp [stepWires, hu1]; omega
          have h2 : (stepWires u2 g).length ≤ w := by simp [stepWires, hu2]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    intro w hw
    apply ih hgs' (m + 1) c1 (stepWires u1 g) (stepWires u2 g) (by omega)
      (by simp [stepWires, hu1]) (by simp [stepWires, hu2]) hbase1 w
    intro i hci
    have hi1 : i.val < u1.length := by omega
    have hi2 : i.val < u2.length := by omega
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
      List.getElem?_append_left hi2]
    exact hw i hci

private lemma mono_sum_le {n k : ℕ} (c : Fin n → ℕ) (A : Fin k → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hmono : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, c x = c y) :
    (Finset.univ.sum (fun j => (A j).card - 1)) ≤ n - (Finset.univ.image c).card := by
  classical
  let img := Finset.univ.image c
  have hpart : ∀ j : Fin k, (A j).Nonempty → ∃ col ∈ img, ∀ x ∈ A j, c x = col := by
    intro j ⟨x0, hx0⟩
    exact ⟨c x0, Finset.mem_image.mpr ⟨x0, Finset.mem_univ _, rfl⟩, fun x hx => hmono j x hx x0 hx0⟩
  let colOf : Fin k → ℕ := fun j =>
    if h : (A j).Nonempty then c h.choose else 0
  have hcol_mem : ∀ j, (A j).Nonempty → colOf j ∈ img := by
    intro j hj
    simp only [colOf, dif_pos hj]
    exact Finset.mem_image.mpr ⟨hj.choose, Finset.mem_univ _, rfl⟩
  have hcol_eq : ∀ j, ∀ x ∈ A j, c x = colOf j := by
    intro j x hx
    have hj : (A j).Nonempty := ⟨x, hx⟩
    simp only [colOf, dif_pos hj]
    exact hmono j x hx hj.choose hj.choose_spec
  let J := Finset.univ.filter (fun j : Fin k => (A j).Nonempty)
  have hsumJ : Finset.univ.sum (fun j => (A j).card - 1) = J.sum (fun j => (A j).card - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hj
    simp [hj]
  rw [hsumJ]
  have hfib : J.sum (fun j => (A j).card - 1) =
      img.sum (fun col => (J.filter (fun j => colOf j = col)).sum (fun j => (A j).card - 1)) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun j hj => hcol_mem j (Finset.mem_filter.mp hj).2)]
  rw [hfib]
  have hle_col : ∀ col ∈ img,
      (J.filter (fun j => colOf j = col)).sum (fun j => (A j).card - 1) ≤
        (Finset.univ.filter (fun i : Fin n => c i = col)).card - 1 := by
    intro col _
    let Jc := J.filter (fun j => colOf j = col)
    by_cases hJc : Jc.Nonempty
    · have hsub : Jc.biUnion A ⊆ Finset.univ.filter (fun i : Fin n => c i = col) := by
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        have hcj : colOf j = col := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcol_eq j x hxj, hcj]
      have hcard_u : (Jc.biUnion A).card = Jc.sum (fun j => (A j).card) :=
        Finset.card_biUnion (fun j1 _ j2 _ hne => hdisj j1 j2 hne)
      have hge1 : ∀ j ∈ Jc, 1 ≤ (A j).card := by
        intro j hj
        have hne : (A j).Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        exact Finset.card_pos.mpr hne
      have hsum_sub : Jc.sum (fun j => (A j).card - 1) + Jc.card = Jc.sum (fun j => (A j).card) := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := hge1 j hj
        omega
      have hJc1 : 1 ≤ Jc.card := Finset.card_pos.mpr hJc
      have hle_u : Jc.sum (fun j => (A j).card) ≤ (Finset.univ.filter (fun i : Fin n => c i = col)).card := by
        rw [← hcard_u]; exact Finset.card_le_card hsub
      change Jc.sum (fun j => (A j).card - 1) ≤ (Finset.univ.filter (fun i : Fin n => c i = col)).card - 1
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hJc
      simp [Jc, hJc]
  have hsum_le : img.sum (fun col => (J.filter (fun j => colOf j = col)).sum (fun j => (A j).card - 1)) ≤
      img.sum (fun col => (Finset.univ.filter (fun i : Fin n => c i = col)).card - 1) :=
    Finset.sum_le_sum hle_col
  have himg_pos : ∀ col ∈ img, 1 ≤ (Finset.univ.filter (fun i : Fin n => c i = col)).card := by
    intro col hcol
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcol
    exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hsum_tot : img.sum (fun col => (Finset.univ.filter (fun i : Fin n => c i = col)).card) = n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (f := c) (t := img) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simpa using this.symm
  have hsum_minus : img.sum (fun col => (Finset.univ.filter (fun i : Fin n => c i = col)).card - 1) + img.card = n := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    trans img.sum (fun col => (Finset.univ.filter (fun i : Fin n => c i = col)).card)
    · refine Finset.sum_congr rfl fun col hcol => ?_
      have := himg_pos col hcol
      omega
    · exact hsum_tot
  have hcard_eq : img.card = (Finset.univ.image c).card := rfl
  omega

private def mapWire (n m0 f0 cur : ℕ) (w : ℕ) : ℕ :=
  if w < n then w else if w < cur then m0 + 2 + (w - n) else f0

private def embedGatesAux (n m0 f0 : ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | cur, g :: gs =>
      ⟨g.op, g.inputs.map (mapWire n m0 f0 cur)⟩ :: embedGatesAux n m0 f0 (cur + 1) gs

private lemma embedGatesAux_length (n m0 f0 cur : ℕ) (gs : List Gate) :
    (embedGatesAux n m0 f0 cur gs).length = gs.length := by
  induction gs generalizing cur with
  | nil => rfl
  | cons g gs ih => simp [embedGatesAux, ih]

private lemma embedGatesAux_mono (n m0 f0 cur : ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ embedGatesAux n m0 f0 cur gs,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing cur with
  | nil => simp [embedGatesAux]
  | cons g gs ih =>
    intro g' hg'
    simp only [embedGatesAux, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · have h := hm g (by simp)
      exact ⟨h.1, by simp [h.2]⟩
    · exact ih (cur + 1) (fun x hx => hm x (by simp [hx])) g' hg'

private lemma embedGatesAux_eval (n m0 f0 : ℕ) (hnm0 : n ≤ m0) (hf0lt : f0 < m0 + 2) (gs : List Gate) :
    ∀ (u v : List Bool),
      n ≤ u.length →
      v.length = m0 + 2 + (u.length - n) →
      v.getD f0 false = false →
      (∀ i < n, v.getD i false = u.getD i false) →
      (∀ j < u.length - n, v.getD (m0 + 2 + j) false = u.getD (n + j) false) →
      let u' := gs.foldl stepWires u
      let v' := (embedGatesAux n m0 f0 u.length gs).foldl stepWires v
      (∀ i < n, v'.getD i false = u'.getD i false) ∧
      (∀ j < u'.length - n, v'.getD (m0 + 2 + j) false = u'.getD (n + j) false) := by
  induction gs with
  | nil =>
    intro u v _ _ _ h1 h2
    exact ⟨h1, h2⟩
  | cons g gs ih =>
    intro u v hnu hvlen hf0 h1 h2
    simp only [embedGatesAux, List.foldl_cons]
    let g' : Gate := ⟨g.op, g.inputs.map (mapWire n m0 f0 u.length)⟩
    have hval : g'.op.eval (g'.inputs.map fun i => v.getD i false) =
        g.op.eval (g.inputs.map fun i => u.getD i false) := by
      simp only [g', List.map_map]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp_def, mapWire]
      split_ifs with hw1 hw2
      · exact h1 w hw1
      · have hsub : w - n < u.length - n := by omega
        have heq := h2 (w - n) hsub
        rwa [show n + (w - n) = w by omega] at heq
      · rw [hf0]
        have hge : u.length ≤ w := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    have hf0' : (stepWires v g').getD f0 false = false := by
      have hlt : f0 < v.length := by omega
      simpa [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hf0
    have hstep1 : ∀ i < n, (stepWires v g').getD i false = (stepWires u g).getD i false := by
      intro i hi
      have hiv : i < v.length := by omega
      have hiu : i < u.length := by omega
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hiv,
        List.getElem?_append_left hiu]
      exact h1 i hi
    have hstep2 : ∀ j < (stepWires u g).length - n,
        (stepWires v g').getD (m0 + 2 + j) false = (stepWires u g).getD (n + j) false := by
      intro j hj
      have hulen : (stepWires u g).length = u.length + 1 := by simp [stepWires]
      by_cases hjlt : j < u.length - n
      · have h1v : m0 + 2 + j < v.length := by omega
        have h1u : n + j < u.length := by omega
        simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left h1v,
          List.getElem?_append_left h1u]
        exact h2 j hjlt
      · have hjeq : j = u.length - n := by omega
        subst hjeq
        have h1v : m0 + 2 + (u.length - n) = v.length := hvlen.symm
        have h1u : n + (u.length - n) = u.length := by omega
        rw [h1v, h1u]
        have hl : (stepWires v g').getD v.length false =
            g'.op.eval (g'.inputs.map fun i => v.getD i false) := by
          simp [stepWires, List.getD_eq_getElem?_getD]
        have hr : (stepWires u g).getD u.length false =
            g.op.eval (g.inputs.map fun i => u.getD i false) := by
          simp [stepWires, List.getD_eq_getElem?_getD]
        rw [hl, hr, hval]
    have hulen' : (stepWires u g).length = u.length + 1 := by simp [stepWires]
    rw [← hulen']
    exact ih (stepWires u g) (stepWires v g') (by omega)
      (by simp [stepWires, hvlen]; omega) hf0' hstep1 hstep2

private def chainOp (op : GateOp) (base : ℕ) (acc : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], acc)
  | w :: ws =>
      let (gs, out) := chainOp op (base + 1) base ws
      (⟨op, [acc, w]⟩ :: gs, out)

private lemma chainOp_length (op : GateOp) (base acc : ℕ) (ws : List ℕ) :
    (chainOp op base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons w ws ih => simp [chainOp, ih]

private lemma chainOp_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (base acc : ℕ) (ws : List ℕ) :
    ∀ g ∈ (chainOp op base acc ws).1,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base acc with
  | nil => simp [chainOp]
  | cons w ws ih =>
    intro g hg
    simp only [chainOp, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨hop, by simp⟩
    · exact ih (base + 1) base g hg

private lemma chainOp_out_lt (op : GateOp) (base acc : ℕ) (ws : List ℕ) (hacc : acc < base) :
    (chainOp op base acc ws).2 < base + ws.length := by
  induction ws generalizing base acc with
  | nil => simpa [chainOp] using hacc
  | cons w ws ih =>
    simp only [chainOp, List.length_cons]
    have h := ih (base + 1) base (by omega)
    omega

private lemma chainOp_eval_and (base acc : ℕ) (ws : List ℕ) :
    ∀ (v : List Bool), v.length = base → acc < base → (∀ w ∈ ws, w < base) →
      let res := chainOp GateOp.and base acc ws
      ((res.1.foldl stepWires v).getD res.2 false =
        (v.getD acc false && ws.all (fun w => v.getD w false))) := by
  induction ws generalizing base acc with
  | nil =>
    intro v _ _ _
    simp [chainOp]
  | cons w ws ih =>
    intro v hv hacc hws
    simp only [chainOp, List.foldl_cons, List.all_cons]
    have hw : w < v.length := by rw [hv]; exact hws w (by simp)
    let v1 := stepWires v ⟨GateOp.and, [acc, w]⟩
    have hv1_len : v1.length = base + 1 := by simp [v1, stepWires, hv]
    have hv1_base : v1.getD base false = (v.getD acc false && v.getD w false) := by
      simp [v1, stepWires, List.getD_eq_getElem?_getD, hv, GateOp.eval]
    have hih := ih (base + 1) base v1 hv1_len (by omega) (fun u hu => by have := hws u (by simp [hu]); omega)
    rw [hih, hv1_base]
    have hall : ws.all (fun u => v1.getD u false) = ws.all (fun u => v.getD u false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
      · have hu' : u < v.length := by rw [hv]; exact hws u (by simp [hu])
        simpa [v1, stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hu'] using h u hu
      · have hu' : u < v.length := by rw [hv]; exact hws u (by simp [hu])
        simpa [v1, stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hu'] using h u hu
    rw [hall, Bool.and_assoc]

private lemma chainOp_eval_or (base acc : ℕ) (ws : List ℕ) :
    ∀ (v : List Bool), v.length = base → acc < base → (∀ w ∈ ws, w < base) →
      let res := chainOp GateOp.or base acc ws
      ((res.1.foldl stepWires v).getD res.2 false =
        (v.getD acc false || ws.any (fun w => v.getD w false))) := by
  induction ws generalizing base acc with
  | nil =>
    intro v _ _ _
    simp [chainOp]
  | cons w ws ih =>
    intro v hv hacc hws
    simp only [chainOp, List.foldl_cons, List.any_cons]
    let v1 := stepWires v ⟨GateOp.or, [acc, w]⟩
    have hv1_len : v1.length = base + 1 := by simp [v1, stepWires, hv]
    have hv1_base : v1.getD base false = (v.getD acc false || v.getD w false) := by
      simp [v1, stepWires, List.getD_eq_getElem?_getD, hv, GateOp.eval]
    have hih := ih (base + 1) base v1 hv1_len (by omega) (fun u hu => by have := hws u (by simp [hu]); omega)
    rw [hih, hv1_base]
    have hany : ws.any (fun u => v1.getD u false) = ws.any (fun u => v.getD u false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      refine ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, ?_⟩⟩
      · have hu' : u < v.length := by rw [hv]; exact hws u (by simp [hu])
        simpa [v1, stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hu'] using h
      · have hu' : u < v.length := by rw [hv]; exact hws u (by simp [hu])
        simpa [v1, stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hu'] using h
    rw [hany, Bool.or_assoc]

private def foldOp (op : GateOp) (emptyW base : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], emptyW)
  | w :: ws => chainOp op base w ws

private lemma foldOp_length (op : GateOp) (emptyW base : ℕ) (ws : List ℕ) :
    (foldOp op emptyW base ws).1.length = ws.length - 1 := by
  cases ws with
  | nil => rfl
  | cons w ws => simp [foldOp, chainOp_length]

private lemma foldOp_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (emptyW base : ℕ) (ws : List ℕ) :
    ∀ g ∈ (foldOp op emptyW base ws).1,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  cases ws with
  | nil => simp [foldOp]
  | cons w ws => exact chainOp_mono op hop base w ws

private lemma foldOp_out_lt (op : GateOp) (emptyW base : ℕ) (ws : List ℕ)
    (hemp : emptyW < base) (hws : ∀ w ∈ ws, w < base) :
    (foldOp op emptyW base ws).2 < base + (foldOp op emptyW base ws).1.length := by
  cases ws with
  | nil => simpa [foldOp] using hemp
  | cons w ws =>
    simp only [foldOp, chainOp_length]
    exact chainOp_out_lt op base w ws (hws w (by simp))

private lemma foldOp_eval_and (emptyW base : ℕ) (ws : List ℕ) (v : List Bool)
    (hv : v.length = base) (hemp : v.getD emptyW false = true) (hws : ∀ w ∈ ws, w < base) :
    ((foldOp GateOp.and emptyW base ws).1.foldl stepWires v).getD
      (foldOp GateOp.and emptyW base ws).2 false =
      ws.all (fun w => v.getD w false) := by
  cases ws with
  | nil => simpa [foldOp] using hemp
  | cons w ws =>
    simpa [foldOp, List.all_cons] using
      chainOp_eval_and base w ws v hv (hws w (by simp)) (fun u hu => hws u (by simp [hu]))

private lemma foldOp_eval_or (emptyW base : ℕ) (ws : List ℕ) (v : List Bool)
    (hv : v.length = base) (hemp : v.getD emptyW false = false) (hws : ∀ w ∈ ws, w < base) :
    ((foldOp GateOp.or emptyW base ws).1.foldl stepWires v).getD
      (foldOp GateOp.or emptyW base ws).2 false =
      ws.any (fun w => v.getD w false) := by
  cases ws with
  | nil => simpa [foldOp] using hemp
  | cons w ws =>
    simpa [foldOp, List.any_cons] using
      chainOp_eval_or base w ws v hv (hws w (by simp)) (fun u hu => hws u (by simp [hu]))

private def buildPAux (op : GateOp) (n oob : ℕ) :
    (m : ℕ) → (Fin m → List ℕ) → List Gate × (Fin m → ℕ)
  | 0, _ => ([], fun j => Fin.elim0 j)
  | m + 1, L =>
      let (gs0, tap0) := buildPAux op n oob m (fun j => L j.castSucc)
      let res := foldOp op oob (n + gs0.length) (L (Fin.last m))
      (gs0 ++ res.1, Fin.snoc tap0 res.2)

private lemma buildPAux_length (op : GateOp) (n oob : ℕ) :
    ∀ (m : ℕ) (L : Fin m → List ℕ),
      (buildPAux op n oob m L).1.length = Finset.univ.sum (fun j : Fin m => (L j).length - 1)
  | 0, _ => by simp [buildPAux]
  | m + 1, L => by
      simp only [buildPAux, List.length_append, foldOp_length,
        buildPAux_length op n oob m (fun j => L j.castSucc), Fin.sum_univ_castSucc]

private lemma buildPAux_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (n oob : ℕ) :
    ∀ (m : ℕ) (L : Fin m → List ℕ),
      ∀ g ∈ (buildPAux op n oob m L).1,
        g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
  | 0, _ => by simp [buildPAux]
  | m + 1, L => by
      intro g hg
      simp only [buildPAux, List.mem_append] at hg
      rcases hg with hg | hg
      · exact buildPAux_mono op hop n oob m (fun j => L j.castSucc) g hg
      · exact foldOp_mono op hop oob _ _ g hg

private lemma buildPAux_tap_lt (op : GateOp) (n oob : ℕ) :
    ∀ (m : ℕ) (L : Fin m → List ℕ),
      (∀ j, ∀ w ∈ L j, w < n) →
      ∀ j, L j ≠ [] → (buildPAux op n oob m L).2 j < n + (buildPAux op n oob m L).1.length
  | 0, _, _, j => Fin.elim0 j
  | m + 1, L, hL, j => by
      refine Fin.lastCases ?_ ?_ j
      · intro hj
        simp only [buildPAux, Fin.snoc_last, List.length_append]
        cases hEq : L (Fin.last m) with
        | nil => exact absurd hEq hj
        | cons w ws =>
          simp only [foldOp, chainOp_length]
          have hlt := chainOp_out_lt op (n + (buildPAux op n oob m (fun i => L i.castSucc)).1.length) w ws
            (by have := hL (Fin.last m) w (by simp [hEq]); omega)
          omega
      · intro i hj
        simp only [buildPAux, Fin.snoc_castSucc, List.length_append]
        have hi := buildPAux_tap_lt op n oob m (fun r => L r.castSucc) (fun r => hL r.castSucc) i hj
        omega

private lemma buildPAux_tap_nil (op : GateOp) (n oob : ℕ) :
    ∀ (m : ℕ) (L : Fin m → List ℕ) (j : Fin m),
      L j = [] → (buildPAux op n oob m L).2 j = oob
  | 0, _, j => Fin.elim0 j
  | m + 1, L, j => by
      refine Fin.lastCases ?_ ?_ j
      · intro hnil
        simp [buildPAux, hnil, foldOp]
      · intro i hnil
        simp only [buildPAux, Fin.snoc_castSucc]
        exact buildPAux_tap_nil op n oob m (fun r => L r.castSucc) i hnil

private lemma buildPAux_eval (op : GateOp) (n oob : ℕ) :
    ∀ (m : ℕ) (L : Fin m → List ℕ) (x : List Bool),
      x.length = n →
      n + Finset.univ.sum (fun j : Fin m => (L j).length - 1) ≤ oob →
      (∀ j, ∀ w ∈ L j, w < n) →
      ∀ j,
        let res := buildPAux op n oob m L
        let w := res.1.foldl stepWires x
        (L j = [] → w.getD (res.2 j) false = false) ∧
        (L j ≠ [] →
          (op = GateOp.and → w.getD (res.2 j) false = (L j).all (fun u => x.getD u false)) ∧
          (op = GateOp.or → w.getD (res.2 j) false = (L j).any (fun u => x.getD u false)))
  | 0, _, _, _, _, _, j => Fin.elim0 j
  | m + 1, L, x, hx, hoob, hL, j => by
      have hoob0 : n + Finset.univ.sum (fun i : Fin m => (L i.castSucc).length - 1) ≤ oob := by
        rw [Fin.sum_univ_castSucc] at hoob; omega
      let p0 := buildPAux op n oob m (fun i => L i.castSucc)
      let rlast := foldOp op oob (n + p0.1.length) (L (Fin.last m))
      let w0 := p0.1.foldl stepWires x
      have hw0_len : w0.length = n + p0.1.length := by
        rw [foldl_stepWires_length, hx]
      have hw_eq : (buildPAux op n oob (m + 1) L).1.foldl stepWires x = rlast.1.foldl stepWires w0 := by
        simp [buildPAux, p0, rlast, w0, List.foldl_append]
      have hw_len : (rlast.1.foldl stepWires w0).length ≤ oob := by
        rw [foldl_stepWires_length, hw0_len, buildPAux_length, foldOp_length]
        rw [Fin.sum_univ_castSucc] at hoob
        omega
      refine Fin.lastCases ?_ ?_ j
      · dsimp only [buildPAux, Fin.snoc_last]
        rw [show (p0.1 ++ rlast.1).foldl stepWires x = rlast.1.foldl stepWires w0 from hw_eq]
        constructor
        · intro hnil
          simp only [rlast, hnil, foldOp, List.foldl_nil]
          have hge : w0.length ≤ oob := by
            rw [hw0_len, buildPAux_length]; exact hoob0
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        · intro hne
          cases hEq : L (Fin.last m) with
          | nil => exact absurd hEq hne
          | cons u us =>
            have hws0 : ∀ q ∈ u :: us, q < n + p0.1.length := fun q hq => by
              have := hL (Fin.last m) q (by rw [hEq]; exact hq); omega
            have hpref : ∀ q ∈ u :: us, w0.getD q false = x.getD q false := fun q hq => by
              have hqn : q < x.length := by rw [hx]; exact hL (Fin.last m) q (by rw [hEq]; exact hq)
              exact foldl_stepWires_prefix p0.1 x q hqn
            constructor
            · rintro rfl
              have hev := chainOp_eval_and (n + p0.1.length) u us w0 hw0_len
                (hws0 u (by simp)) (fun q hq => hws0 q (by simp [hq]))
              simp only [rlast, hEq, foldOp, Fin.snoc_last]
              change (List.foldl stepWires w0 (chainOp GateOp.and (n + p0.1.length) u us).1).getD
                (chainOp GateOp.and (n + p0.1.length) u us).2 false = _
              rw [hev, hpref u (by simp)]
              have hall : us.all (fun q => w0.getD q false) = us.all (fun q => x.getD q false) := by
                apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
                exact ⟨fun h q hq => by rw [← hpref q (by simp [hq])]; exact h q hq,
                       fun h q hq => by rw [hpref q (by simp [hq])]; exact h q hq⟩
              rw [hall]; simp [List.all_cons]
            · rintro rfl
              have hev := chainOp_eval_or (n + p0.1.length) u us w0 hw0_len
                (hws0 u (by simp)) (fun q hq => hws0 q (by simp [hq]))
              simp only [rlast, hEq, foldOp, Fin.snoc_last]
              change (List.foldl stepWires w0 (chainOp GateOp.or (n + p0.1.length) u us).1).getD
                (chainOp GateOp.or (n + p0.1.length) u us).2 false = _
              rw [hev, hpref u (by simp)]
              have hany : us.any (fun q => w0.getD q false) = us.any (fun q => x.getD q false) := by
                apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
                exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, by rw [← hpref q (by simp [hq])]; exact h⟩,
                       fun ⟨q, hq, h⟩ => ⟨q, hq, by rw [hpref q (by simp [hq])]; exact h⟩⟩
              rw [hany]; simp [List.any_cons]
      · intro i
        dsimp only [buildPAux, Fin.snoc_castSucc]
        rw [show (p0.1 ++ rlast.1).foldl stepWires x = rlast.1.foldl stepWires w0 from hw_eq]
        have hih := buildPAux_eval op n oob m (fun r => L r.castSucc) x hx hoob0 (fun r => hL r.castSucc) i
        constructor
        · intro hnil
          have h1 : p0.2 i = oob :=
            buildPAux_tap_nil op n oob m (fun r => L r.castSucc) i hnil
          have hge : (rlast.1.foldl stepWires w0).length ≤ p0.2 i := by omega
          simpa [p0] using show (rlast.1.foldl stepWires w0).getD (p0.2 i) false = false by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        · intro hne
          have hlt : p0.2 i < w0.length := by
            rw [hw0_len]
            exact buildPAux_tap_lt op n oob m (fun r => L r.castSucc) (fun r => hL r.castSucc) i hne
          simp only [Fin.snoc_castSucc]
          change (op = GateOp.and → (rlast.1.foldl stepWires w0).getD (p0.2 i) false = _) ∧
                 (op = GateOp.or → (rlast.1.foldl stepWires w0).getD (p0.2 i) false = _)
          rw [foldl_stepWires_prefix rlast.1 w0 (p0.2 i) hlt]
          exact hih.2 hne

private lemma main_proof_clean :
    ∀ (n k p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.MetaComplexity.Monotone2 C →
      let W := Finset (Fin n)
      let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
      let target := fun X : W => C.eval (raw X)
      ∀ (M : Fin k → W) (Q : Finset W) (s : Nat), C.size+n+k+4 ≤ s →
        let crit := fun X : W =>
          if target X then X.filter (fun i => target (X.erase i) = true)
          else ((Finset.univ : W) \ X).filter (fun i => target (insert i X) = false)
        let canSplit := fun U : W => ∃ A : Fin k → W,
          (∀ j, A j ⊆ M j) ∧ (Finset.univ.biUnion A = U) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p
        (∀ (P D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat),
          PEqualNP.MetaComplexity.Monotone2 P → P.size ≤ p →
          PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ s →
          let ws := fun X : W => P.wires (raw X)
          let bit := fun (X : W) (j : Fin k) => (ws X).getD (tap j) false
          (∀ (j : Fin k) (X Y : W), X ∩ M j = Y ∩ M j → bit X j = bit Y j) →
          let result := fun X : W => D.eval (ws X ++ List.ofFn (fun j => !(bit X j)))
          (∀ X ∈ Q, result X = target X) → ∀ X : W, result X = target X) ↔
        ∀ X : W, canSplit (crit X) → X ∈ Q := by
  classical
  intro n k p C hC W raw target M Q s hs crit canSplit
  have hraw_len : ∀ X : W, (raw X).length = n := fun X => by simp [raw]
  have hraw_get : ∀ (X : W) (i : Fin n), (raw X).getD i.val false = decide (i ∈ X) := fun X i => by
    simp [raw, List.getD_eq_getElem?_getD]
  have htarget_mono : ∀ {X Y : W}, X ⊆ Y → target X = true → target Y = true := by
    intro X Y hsub hX
    refine circuit_mono hC (by rw [hraw_len, hraw_len]) (fun i hi => ?_) hX
    by_cases hlt : i < n
    · have hi' : (⟨i, hlt⟩ : Fin n) ∈ X := by
        have h1 := hraw_get X ⟨i, hlt⟩
        rw [h1] at hi
        exact of_decide_eq_true hi
      have h2 := hraw_get Y ⟨i, hlt⟩
      rw [h2]
      exact decide_eq_true (hsub hi')
    · have hge : (raw X).length ≤ i := by rw [hraw_len]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi
  constructor
  · -- Direction 1: (∀ P D tap, ...) → ∀ X, canSplit (crit X) → X ∈ Q
    intro hall X hsplit
    by_contra hXnQ
    obtain ⟨A, hAM, hAU, hAdisj, hAsum⟩ := hsplit
    let L : Fin k → List ℕ := fun j => (A j).toList.map Fin.val
    have hLlen : ∀ j, (L j).length = (A j).card := fun j => by
      simp [L, Finset.length_toList]
    have hLlt : ∀ j, ∀ w ∈ L j, w < n := by
      intro j w hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact i.isLt
    have hLmem : ∀ j (i : Fin n), i.val ∈ L j ↔ i ∈ A j := by
      intro j i
      simp [L, Fin.val_injective.eq_iff]
    let oob : ℕ := n + p + 1
    have hoob : n + Finset.univ.sum (fun j : Fin k => (L j).length - 1) ≤ oob := by
      simp_rw [hLlen]; omega
    let activeJ : List ℕ := ((Finset.univ.filter (fun j : Fin k => (A j).Nonempty)).toList).map Fin.val
    have hactiveJ_len : activeJ.length ≤ k := by
      have h1 : activeJ.length = (Finset.univ.filter (fun j : Fin k => (A j).Nonempty)).card := by
        simp [activeJ, Finset.length_toList]
      rw [h1]
      exact (Finset.card_filter_le _ _).trans (by simp)
    cases htX : target X
    · -- Case 1B: target X = false
      let pRes := buildPAux GateOp.or n oob k L
      let P : Circuit := ⟨pRes.1, 0⟩
      let tap : Fin k → ℕ := pRes.2
      have hPmono : Monotone2 P := buildPAux_mono GateOp.or (Or.inr rfl) n oob k L
      have hPsize : P.size ≤ p := by
        change pRes.1.length ≤ p
        rw [buildPAux_length]
        simp_rw [hLlen]; exact hAsum
      let ws := fun Y : W => P.wires (raw Y)
      let bit := fun (Y : W) (j : Fin k) => (ws Y).getD (tap j) false
      have hbit_spec : ∀ (Y : W) (j : Fin k), bit Y j = decide (∃ i ∈ A j, i ∈ Y) := by
        intro Y j
        have hev := buildPAux_eval GateOp.or n oob k L (raw Y) (hraw_len Y) hoob hLlt j
        by_cases hne : L j = []
        · have hAemp : A j = ∅ := by
            have h0 : (A j).card = 0 := by rw [← hLlen j, hne]; rfl
            exact Finset.card_eq_zero.mp h0
          have hbit0 : bit Y j = false := hev.1 hne
          rw [hbit0, hAemp]
          symm
          exact decide_eq_false (by rintro ⟨i, hi, _⟩; exact Finset.notMem_empty i hi)
        · have heq : bit Y j = (L j).any (fun u => (raw Y).getD u false) := hev.2 hne |>.2 rfl
          rw [heq]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨u, hu, hru⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            refine ⟨i, Finset.mem_toList.mp hi, ?_⟩
            rw [hraw_get Y i] at hru
            exact of_decide_eq_true hru
          · rintro ⟨i, hiA, hiY⟩
            refine ⟨i.val, (hLmem j i).mpr hiA, ?_⟩
            rw [hraw_get Y i]
            exact decide_eq_true hiY
      have hbit_dep : ∀ (j : Fin k) (Y1 Y2 : W), Y1 ∩ M j = Y2 ∩ M j → bit Y1 j = bit Y2 j := by
        intro j Y1 Y2 heq
        rw [hbit_spec Y1 j, hbit_spec Y2 j]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor <;> rintro ⟨i, hiA, hiY⟩
        · have hiM : i ∈ M j := hAM j hiA
          have hmem : i ∈ Y2 ∩ M j := heq ▸ Finset.mem_inter.mpr ⟨hiY, hiM⟩
          exact ⟨i, hiA, (Finset.mem_inter.mp hmem).1⟩
        · have hiM : i ∈ M j := hAM j hiA
          have hmem : i ∈ Y1 ∩ M j := heq.symm ▸ Finset.mem_inter.mpr ⟨hiY, hiM⟩
          exact ⟨i, hiA, (Finset.mem_inter.mp hmem).1⟩
      -- Build D for Case 1B
      let m0 : ℕ := n + P.size + k
      let f0 : ℕ := m0
      let t0 : ℕ := m0 + 1
      let gC : List Gate := embedGatesAux n m0 f0 n C.gates
      let cOut : ℕ := mapWire n m0 f0 (n + C.size) C.output
      let base1 : ℕ := m0 + 2 + C.size
      let xList : List ℕ := X.toList.map Fin.val
      let r1 := foldOp GateOp.and t0 base1 xList
      let base2 : ℕ := base1 + r1.1.length
      let negList : List ℕ := activeJ.map (fun j => n + P.size + j)
      let r2 := foldOp GateOp.and t0 base2 negList
      let base3 : ℕ := base2 + r2.1.length
      let gHit : Gate := ⟨GateOp.and, [r1.2, r2.2]⟩
      let gRes : Gate := ⟨GateOp.or, [cOut, base3]⟩
      let D : Circuit := ⟨[⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] ++ gC ++ r1.1 ++ r2.1 ++ [gHit, gRes], base3 + 1⟩
      have hDmono : Monotone2 D := by
        intro g hg
        simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((((rfl | rfl) | hg) | hg) | hg) | (rfl | rfl)
        · exact ⟨Or.inr rfl, by simp⟩
        · exact ⟨Or.inl rfl, by simp⟩
        · exact embedGatesAux_mono n m0 f0 n C.gates hC g hg
        · exact foldOp_mono GateOp.and (Or.inl rfl) t0 base1 xList g hg
        · exact foldOp_mono GateOp.and (Or.inl rfl) t0 base2 negList g hg
        · exact ⟨Or.inl rfl, by simp [gHit]⟩
        · exact ⟨Or.inr rfl, by simp [gRes]⟩
      have hDsize : D.size ≤ s := by
        have hxlen : xList.length ≤ n := by
          have : xList.length = X.card := by simp [xList, Finset.length_toList]
          rw [this]; exact (Finset.card_le_univ X).trans (by simp)
        have hDlen : D.size = 2 + C.size + (xList.length - 1) + (negList.length - 1) + 2 := by
          simp [D, Circuit.size, gC, embedGatesAux_length, r1, r2, foldOp_length]
          omega
        have hneglen : negList.length ≤ k := by simpa [negList] using hactiveJ_len
        omega
      let result := fun Y : W => D.eval (ws Y ++ List.ofFn (fun j => !(bit Y j)))
      have hres_eval : ∀ Y : W, result Y =
          (target Y || (decide (X ⊆ Y) && decide (∀ j : Fin k, (A j).Nonempty → bit Y j = false))) := by
        intro Y
        let inp : List Bool := ws Y ++ List.ofFn (fun j => !(bit Y j))
        have hws_len : (ws Y).length = n + P.size := by
          change (P.gates.foldl stepWires (raw Y)).length = n + P.gates.length
          rw [foldl_stepWires_length, hraw_len Y]
        have hinp_len : inp.length = m0 := by simp [inp, hws_len, m0]
        let v0 : List Bool := ([⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] : List Gate).foldl stepWires inp
        have hv0_len : v0.length = m0 + 2 := by simp [v0, stepWires, hinp_len]
        have hv0_f0 : v0.getD f0 false = false := by
          simp [v0, stepWires, f0, hinp_len, List.getD_eq_getElem?_getD, GateOp.eval]
        have hv0_t0 : v0.getD t0 false = true := by
          simp [v0, stepWires, t0, hinp_len, List.getD_eq_getElem?_getD, GateOp.eval]
        have hv0_raw : ∀ i < n, v0.getD i false = (raw Y).getD i false := by
          intro i hi
          have h1 : i < inp.length := by omega
          have h2 : i < (ws Y).length := by omega
          have h3 : i < (raw Y).length := by rw [hraw_len Y]; exact hi
          rw [foldl_stepWires_prefix _ inp i h1]
          simp only [inp, List.getD_eq_getElem?_getD, List.getElem?_append_left h2]
          exact foldl_stepWires_prefix P.gates (raw Y) i h3
        have hv0_neg : ∀ j : Fin k, v0.getD (n + P.size + j.val) false = !(bit Y j) := by
          intro j
          have h1 : n + P.size + j.val < inp.length := by omega
          rw [foldl_stepWires_prefix _ inp (n + P.size + j.val) h1]
          simp [inp, List.getD_eq_getElem?_getD, hws_len]
        let v1 : List Bool := gC.foldl stepWires v0
        have hv1_len : v1.length = base1 := by
          rw [foldl_stepWires_length, hv0_len, embedGatesAux_length]; rfl
        have hv1_cOut : v1.getD cOut false = target Y := by
          have he := embedGatesAux_eval n m0 f0 (by omega) (by omega) C.gates (raw Y) v0
            (by rw [hraw_len Y]) (by rw [hv0_len, hraw_len Y]; simp) hv0_f0 hv0_raw (by intro j hj; rw [hraw_len Y] at hj; omega)
          rw [hraw_len Y] at he
          have hClen : (C.gates.foldl stepWires (raw Y)).length = n + C.size := by
            rw [foldl_stepWires_length, hraw_len Y]; rfl
          simp only [cOut, mapWire]
          split_ifs with h1 h2
          · exact he.1 C.output h1
          · have hsub : C.output - n < (C.gates.foldl stepWires (raw Y)).length - n := by omega
            have h := he.2 (C.output - n) hsub
            rwa [show n + (C.output - n) = C.output by omega] at h
          · have hf0_v1 : v1.getD f0 false = false := by
              rw [foldl_stepWires_prefix gC v0 f0 (by omega)]; exact hv0_f0
            rw [hf0_v1]
            have hge : (C.gates.foldl stepWires (raw Y)).length ≤ C.output := by omega
            symm; change (C.gates.foldl stepWires (raw Y)).getD C.output false = false
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        let v2 : List Bool := r1.1.foldl stepWires v1
        have hv2_len : v2.length = base2 := by rw [foldl_stepWires_length, hv1_len]
        have hv1_t0 : v1.getD t0 false = true := by
          rw [foldl_stepWires_prefix gC v0 t0 (by omega)]; exact hv0_t0
        have hv2_r1 : v2.getD r1.2 false = decide (X ⊆ Y) := by
          have hxlt : ∀ w ∈ xList, w < base1 := by
            intro w hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; omega
          have hev := foldOp_eval_and t0 base1 xList v1 hv1_len hv1_t0 hxlt
          rw [hev]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, decide_eq_true_eq, Finset.subset_iff]
          constructor
          · intro h i hiX
            have hw : i.val ∈ xList := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiX, rfl⟩
            have hval := h i.val hw
            rw [foldl_stepWires_prefix gC v0 i.val (by omega), hv0_raw i.val i.isLt, hraw_get Y i] at hval
            simpa using hval
          · intro hsub w hw
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
            rw [foldl_stepWires_prefix gC v0 i.val (by omega), hv0_raw i.val i.isLt, hraw_get Y i]
            simpa using hsub (Finset.mem_toList.mp hi)
        let v3 : List Bool := r2.1.foldl stepWires v2
        have hv3_len : v3.length = base3 := by rw [foldl_stepWires_length, hv2_len]
        have hv2_t0 : v2.getD t0 false = true := by
          rw [foldl_stepWires_prefix r1.1 v1 t0 (by omega)]; exact hv1_t0
        have hv3_r2 : v3.getD r2.2 false = decide (∀ j : Fin k, (A j).Nonempty → bit Y j = false) := by
          have hneglt : ∀ w ∈ negList, w < base2 := by
            intro w hw
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
            obtain ⟨jf, _, rfl⟩ := List.mem_map.mp hj
            omega
          have hev := foldOp_eval_and t0 base2 negList v2 hv2_len hv2_t0 hneglt
          rw [hev]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, decide_eq_true_eq]
          constructor
          · intro h j hjne
            have hw : n + P.size + j.val ∈ negList := by
              refine List.mem_map.mpr ⟨j.val, ?_, rfl⟩
              refine List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (by simp [hjne]), rfl⟩
            have hval := h _ hw
            have hlt1 : n + P.size + j.val < v1.length := by omega
            have hlt0 : n + P.size + j.val < v0.length := by omega
            rw [foldl_stepWires_prefix r1.1 v1 _ hlt1, foldl_stepWires_prefix gC v0 _ hlt0, hv0_neg j] at hval
            simpa using hval
          · intro hall w hw
            obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp hw
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjv
            have hjne : (A j).Nonempty := by simpa using Finset.mem_toList.mp hj
            have hlt1 : n + P.size + j.val < v1.length := by omega
            have hlt0 : n + P.size + j.val < v0.length := by omega
            rw [foldl_stepWires_prefix r1.1 v1 _ hlt1, foldl_stepWires_prefix gC v0 _ hlt0, hv0_neg j]
            simp [hall j hjne]
        have hr1_lt : r1.2 < base2 := by
          exact foldOp_out_lt GateOp.and t0 base1 xList (by omega)
            (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; omega)
        have hr2_lt : r2.2 < base3 := by
          exact foldOp_out_lt GateOp.and t0 base2 negList (by omega)
            (fun w hw => by obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp hw; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hjv; omega)
        have hcOut_lt : cOut < base1 := by
          simp only [cOut, mapWire]; split_ifs <;> omega
        have hv3_cOut : v3.getD cOut false = target Y := by
          rw [foldl_stepWires_prefix r2.1 v2 cOut (by omega),
              foldl_stepWires_prefix r1.1 v1 cOut (by omega), hv1_cOut]
        have hv3_r1 : v3.getD r1.2 false = decide (X ⊆ Y) := by
          rw [foldl_stepWires_prefix r2.1 v2 r1.2 (by omega), hv2_r1]
        have hstep_eq : D.wires inp = stepWires (stepWires v3 gHit) gRes := by
          simp only [D, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rfl
        change (D.wires inp).getD (base3 + 1) false = _
        rw [hstep_eq]
        have hv4_len : (stepWires v3 gHit).length = base3 + 1 := by simp [stepWires, hv3_len]
        have hv4_hit : (stepWires v3 gHit).getD base3 false =
            (decide (X ⊆ Y) && decide (∀ j : Fin k, (A j).Nonempty → bit Y j = false)) := by
          have h1 : (stepWires v3 gHit).getD base3 false =
              gHit.op.eval (gHit.inputs.map fun i => v3.getD i false) := by
            rw [← hv3_len]; simp [stepWires, List.getD_eq_getElem?_getD]
          rw [h1]
          simp only [gHit, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
            id_eq, Bool.and_true, hv3_r1, hv3_r2]
        have hv4_cOut : (stepWires v3 gHit).getD cOut false = target Y := by
          rw [show (stepWires v3 gHit).getD cOut false = v3.getD cOut false by
            simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : cOut < v3.length)]]
          exact hv3_cOut
        have hres1 : (stepWires (stepWires v3 gHit) gRes).getD (base3 + 1) false =
            gRes.op.eval (gRes.inputs.map fun i => (stepWires v3 gHit).getD i false) := by
          rw [← hv4_len]; simp [stepWires, List.getD_eq_getElem?_getD]
        rw [hres1]
        simp only [gRes, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
          id_eq, Bool.or_false, hv4_cOut, hv4_hit]
      have hagQ : ∀ Y ∈ Q, result Y = target Y := by
        intro Y hYQ
        have hYX : Y ≠ X := fun heq => hXnQ (heq ▸ hYQ)
        rw [hres_eval Y]
        cases htY : target Y
        · simp only [Bool.false_or]
          by_cases hsub : X ⊆ Y
          · have hdiff : (Y \ X).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
              exact hYX (Finset.Subset.antisymm hemp hsub)
            obtain ⟨i, hi⟩ := hdiff
            have hiY : i ∈ Y := (Finset.mem_sdiff.mp hi).1
            have hiX : i ∉ X := (Finset.mem_sdiff.mp hi).2
            have htins : target (insert i X) = false := by
              cases h : target (insert i X)
              · rfl
              · have hsub2 : insert i X ⊆ Y := Finset.insert_subset_iff.mpr ⟨hiY, hsub⟩
                have := htarget_mono hsub2 h
                rw [htY] at this; cases this
            have hicrit : i ∈ crit X := by
              simp [crit, htX, hiX, htins]
            rw [← hAU] at hicrit
            obtain ⟨j, _, hiAj⟩ := Finset.mem_biUnion.mp hicrit
            have hbit1 : bit Y j = true := by
              rw [hbit_spec Y j]; exact decide_eq_true ⟨i, hiAj, hiY⟩
            have hfalse : ¬ (∀ j : Fin k, (A j).Nonempty → bit Y j = false) := by
              intro h
              have := h j ⟨i, hiAj⟩
              rw [hbit1] at this; cases this
            simp [hsub, hfalse]
          · simp [hsub]
        · simp
      have hbad : result X = target X := hall P D tap hPmono hPsize hDmono hDsize hbit_dep hagQ X
      rw [hres_eval X, htX] at hbad
      have hall0 : ∀ j : Fin k, (A j).Nonempty → bit X j = false := by
        intro j _
        rw [hbit_spec X j]
        apply decide_eq_false
        rintro ⟨i, hiA, hiX⟩
        have hicrit : i ∈ crit X := hAU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hiA⟩
        simp [crit, htX, hiX] at hicrit
      simp at hbad
      rcases hbad with ⟨j, hjne, h1⟩
      have h0 := hall0 j hjne
      rw [h0] at h1
      cases h1
    · -- Case 1A: target X = true
      let pRes := buildPAux GateOp.and n oob k L
      let P : Circuit := ⟨pRes.1, 0⟩
      let tap : Fin k → ℕ := pRes.2
      have hPmono : Monotone2 P := buildPAux_mono GateOp.and (Or.inl rfl) n oob k L
      have hPsize : P.size ≤ p := by
        change pRes.1.length ≤ p
        rw [buildPAux_length]
        simp_rw [hLlen]; exact hAsum
      let ws := fun Y : W => P.wires (raw Y)
      let bit := fun (Y : W) (j : Fin k) => (ws Y).getD (tap j) false
      have hbit_spec : ∀ (Y : W) (j : Fin k), bit Y j = decide ((A j).Nonempty ∧ A j ⊆ Y) := by
        intro Y j
        have hev := buildPAux_eval GateOp.and n oob k L (raw Y) (hraw_len Y) hoob hLlt j
        by_cases hne : L j = []
        · have hAemp : A j = ∅ := by
            have h0 : (A j).card = 0 := by rw [← hLlen j, hne]; rfl
            exact Finset.card_eq_zero.mp h0
          have hbit0 : bit Y j = false := hev.1 hne
          rw [hbit0, hAemp]
          symm
          exact decide_eq_false (by rintro ⟨⟨i, hi⟩, _⟩; exact Finset.notMem_empty i hi)
        · have hAne : (A j).Nonempty := by
            apply Finset.card_pos.mp
            rw [← hLlen j]
            exact List.length_pos_iff.mpr hne
          have heq : bit Y j = (L j).all (fun u => (raw Y).getD u false) := hev.2 hne |>.1 rfl
          rw [heq]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, decide_eq_true_eq, hAne, true_and, Finset.subset_iff]
          constructor
          · intro hall i hiA
            have hval := hall i.val ((hLmem j i).mpr hiA)
            rw [hraw_get Y i] at hval
            exact of_decide_eq_true hval
          · intro hsub u hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            rw [hraw_get Y i]
            exact decide_eq_true (hsub (Finset.mem_toList.mp hi))
      have hbit_dep : ∀ (j : Fin k) (Y1 Y2 : W), Y1 ∩ M j = Y2 ∩ M j → bit Y1 j = bit Y2 j := by
        intro j Y1 Y2 heq
        rw [hbit_spec Y1 j, hbit_spec Y2 j]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor <;> rintro ⟨hne, hsub⟩
        · refine ⟨hne, fun i hiA => ?_⟩
          have hmem : i ∈ Y2 ∩ M j := heq ▸ Finset.mem_inter.mpr ⟨hsub hiA, hAM j hiA⟩
          exact (Finset.mem_inter.mp hmem).1
        · refine ⟨hne, fun i hiA => ?_⟩
          have hmem : i ∈ Y1 ∩ M j := heq.symm ▸ Finset.mem_inter.mpr ⟨hsub hiA, hAM j hiA⟩
          exact (Finset.mem_inter.mp hmem).1
      -- Build D for Case 1A
      let m0 : ℕ := n + P.size + k
      let f0 : ℕ := m0
      let t0 : ℕ := m0 + 1
      let gC : List Gate := embedGatesAux n m0 f0 n C.gates
      let cOut : ℕ := mapWire n m0 f0 (n + C.size) C.output
      let base1 : ℕ := m0 + 2 + C.size
      let outList : List ℕ := ((Finset.univ : W) \ X).toList.map Fin.val
      let r1 := foldOp GateOp.or f0 base1 outList
      let base2 : ℕ := base1 + r1.1.length
      let negList : List ℕ := activeJ.map (fun j => n + P.size + j)
      let r2 := foldOp GateOp.or f0 base2 negList
      let base3 : ℕ := base2 + r2.1.length
      let gKeep : Gate := ⟨GateOp.or, [r1.2, r2.2]⟩
      let gRes : Gate := ⟨GateOp.and, [cOut, base3]⟩
      let D : Circuit := ⟨[⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] ++ gC ++ r1.1 ++ r2.1 ++ [gKeep, gRes], base3 + 1⟩
      have hDmono : Monotone2 D := by
        intro g hg
        simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((((rfl | rfl) | hg) | hg) | hg) | (rfl | rfl)
        · exact ⟨Or.inr rfl, by simp⟩
        · exact ⟨Or.inl rfl, by simp⟩
        · exact embedGatesAux_mono n m0 f0 n C.gates hC g hg
        · exact foldOp_mono GateOp.or (Or.inr rfl) f0 base1 outList g hg
        · exact foldOp_mono GateOp.or (Or.inr rfl) f0 base2 negList g hg
        · exact ⟨Or.inr rfl, by simp [gKeep]⟩
        · exact ⟨Or.inl rfl, by simp [gRes]⟩
      have hDsize : D.size ≤ s := by
        have houtlen : outList.length ≤ n := by
          have : outList.length = ((Finset.univ : W) \ X).card := by simp [outList, Finset.length_toList]
          rw [this]; exact (Finset.card_le_univ _).trans (by simp)
        have hDlen : D.size = 2 + C.size + (outList.length - 1) + (negList.length - 1) + 2 := by
          simp [D, Circuit.size, gC, embedGatesAux_length, r1, r2, foldOp_length]
          omega
        have hneglen : negList.length ≤ k := by simpa [negList] using hactiveJ_len
        omega
      let result := fun Y : W => D.eval (ws Y ++ List.ofFn (fun j => !(bit Y j)))
      have hres_eval : ∀ Y : W, result Y =
          (target Y && (decide (∃ i, i ∉ X ∧ i ∈ Y) || decide (∃ j : Fin k, (A j).Nonempty ∧ bit Y j = false))) := by
        intro Y
        let inp : List Bool := ws Y ++ List.ofFn (fun j => !(bit Y j))
        have hws_len : (ws Y).length = n + P.size := by
          change (P.gates.foldl stepWires (raw Y)).length = n + P.gates.length
          rw [foldl_stepWires_length, hraw_len Y]
        have hinp_len : inp.length = m0 := by simp [inp, hws_len, m0]
        let v0 : List Bool := ([⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩] : List Gate).foldl stepWires inp
        have hv0_len : v0.length = m0 + 2 := by simp [v0, stepWires, hinp_len]
        have hv0_f0 : v0.getD f0 false = false := by
          simp [v0, stepWires, f0, hinp_len, List.getD_eq_getElem?_getD, GateOp.eval]
        have hv0_raw : ∀ i < n, v0.getD i false = (raw Y).getD i false := by
          intro i hi
          have h1 : i < inp.length := by omega
          have h2 : i < (ws Y).length := by omega
          have h3 : i < (raw Y).length := by rw [hraw_len Y]; exact hi
          rw [foldl_stepWires_prefix _ inp i h1]
          simp only [inp, List.getD_eq_getElem?_getD, List.getElem?_append_left h2]
          exact foldl_stepWires_prefix P.gates (raw Y) i h3
        have hv0_neg : ∀ j : Fin k, v0.getD (n + P.size + j.val) false = !(bit Y j) := by
          intro j
          have h1 : n + P.size + j.val < inp.length := by omega
          rw [foldl_stepWires_prefix _ inp (n + P.size + j.val) h1]
          simp [inp, List.getD_eq_getElem?_getD, hws_len]
        let v1 : List Bool := gC.foldl stepWires v0
        have hv1_len : v1.length = base1 := by
          rw [foldl_stepWires_length, hv0_len, embedGatesAux_length]; rfl
        have hv1_f0 : v1.getD f0 false = false := by
          rw [foldl_stepWires_prefix gC v0 f0 (by omega)]; exact hv0_f0
        have hv1_cOut : v1.getD cOut false = target Y := by
          have he := embedGatesAux_eval n m0 f0 (by omega) (by omega) C.gates (raw Y) v0
            (by rw [hraw_len Y]) (by rw [hv0_len, hraw_len Y]; simp) hv0_f0 hv0_raw (by intro j hj; rw [hraw_len Y] at hj; omega)
          rw [hraw_len Y] at he
          have hClen : (C.gates.foldl stepWires (raw Y)).length = n + C.size := by
            rw [foldl_stepWires_length, hraw_len Y]; rfl
          simp only [cOut, mapWire]
          split_ifs with h1 h2
          · exact he.1 C.output h1
          · have hsub : C.output - n < (C.gates.foldl stepWires (raw Y)).length - n := by omega
            have h := he.2 (C.output - n) hsub
            rwa [show n + (C.output - n) = C.output by omega] at h
          · rw [hv1_f0]
            have hge : (C.gates.foldl stepWires (raw Y)).length ≤ C.output := by omega
            symm; change (C.gates.foldl stepWires (raw Y)).getD C.output false = false
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        let v2 : List Bool := r1.1.foldl stepWires v1
        have hv2_len : v2.length = base2 := by rw [foldl_stepWires_length, hv1_len]
        have hv2_f0 : v2.getD f0 false = false := by
          rw [foldl_stepWires_prefix r1.1 v1 f0 (by omega)]; exact hv1_f0
        have hv2_r1 : v2.getD r1.2 false = decide (∃ i, i ∉ X ∧ i ∈ Y) := by
          have houtlt : ∀ w ∈ outList, w < base1 := by
            intro w hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; omega
          have hev := foldOp_eval_or f0 base1 outList v1 hv1_len hv1_f0 houtlt
          rw [hev]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw, hval⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
            have hiX : i ∉ X := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
            rw [foldl_stepWires_prefix gC v0 i.val (by omega), hv0_raw i.val i.isLt, hraw_get Y i] at hval
            exact ⟨i, hiX, by simpa using hval⟩
          · rintro ⟨i, hiX, hiY⟩
            refine ⟨i.val, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (by simp [hiX]), rfl⟩, ?_⟩
            rw [foldl_stepWires_prefix gC v0 i.val (by omega), hv0_raw i.val i.isLt, hraw_get Y i]
            simpa using hiY
        let v3 : List Bool := r2.1.foldl stepWires v2
        have hv3_len : v3.length = base3 := by rw [foldl_stepWires_length, hv2_len]
        have hv3_r2 : v3.getD r2.2 false = decide (∃ j : Fin k, (A j).Nonempty ∧ bit Y j = false) := by
          have hneglt : ∀ w ∈ negList, w < base2 := by
            intro w hw
            obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp hw
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hjv
            omega
          have hev := foldOp_eval_or f0 base2 negList v2 hv2_len hv2_f0 hneglt
          rw [hev]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw, hval⟩
            obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp hw
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hjv
            have hjne : (A j).Nonempty := by simpa using Finset.mem_toList.mp hj
            have hlt1 : n + P.size + j.val < v1.length := by omega
            have hlt0 : n + P.size + j.val < v0.length := by omega
            rw [foldl_stepWires_prefix r1.1 v1 _ hlt1, foldl_stepWires_prefix gC v0 _ hlt0, hv0_neg j] at hval
            exact ⟨j, hjne, by simpa using hval⟩
          · rintro ⟨j, hjne, hbit0⟩
            refine ⟨n + P.size + j.val, List.mem_map.mpr ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (by simp [hjne]), rfl⟩, rfl⟩, ?_⟩
            have hlt1 : n + P.size + j.val < v1.length := by omega
            have hlt0 : n + P.size + j.val < v0.length := by omega
            rw [foldl_stepWires_prefix r1.1 v1 _ hlt1, foldl_stepWires_prefix gC v0 _ hlt0, hv0_neg j]
            simp [hbit0]
        have hr1_lt : r1.2 < base2 := by
          exact foldOp_out_lt GateOp.or f0 base1 outList (by omega)
            (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; omega)
        have hr2_lt : r2.2 < base3 := by
          exact foldOp_out_lt GateOp.or f0 base2 negList (by omega)
            (fun w hw => by obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp hw; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hjv; omega)
        have hcOut_lt : cOut < base1 := by
          simp only [cOut, mapWire]; split_ifs <;> omega
        have hv3_cOut : v3.getD cOut false = target Y := by
          rw [foldl_stepWires_prefix r2.1 v2 cOut (by omega),
              foldl_stepWires_prefix r1.1 v1 cOut (by omega), hv1_cOut]
        have hv3_r1 : v3.getD r1.2 false = decide (∃ i, i ∉ X ∧ i ∈ Y) := by
          rw [foldl_stepWires_prefix r2.1 v2 r1.2 (by omega), hv2_r1]
        have hstep_eq : D.wires inp = stepWires (stepWires v3 gKeep) gRes := by
          simp only [D, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rfl
        change (D.wires inp).getD (base3 + 1) false = _
        rw [hstep_eq]
        have hv4_len : (stepWires v3 gKeep).length = base3 + 1 := by simp [stepWires, hv3_len]
        have hv4_keep : (stepWires v3 gKeep).getD base3 false =
            (decide (∃ i, i ∉ X ∧ i ∈ Y) || decide (∃ j : Fin k, (A j).Nonempty ∧ bit Y j = false)) := by
          have h1 : (stepWires v3 gKeep).getD base3 false =
              gKeep.op.eval (gKeep.inputs.map fun i => v3.getD i false) := by
            rw [← hv3_len]; simp [stepWires, List.getD_eq_getElem?_getD]
          rw [h1]
          simp only [gKeep, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hv3_r1, hv3_r2]
        have hv4_cOut : (stepWires v3 gKeep).getD cOut false = target Y := by
          rw [show (stepWires v3 gKeep).getD cOut false = v3.getD cOut false by
            simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : cOut < v3.length)]]
          exact hv3_cOut
        have hres1 : (stepWires (stepWires v3 gKeep) gRes).getD (base3 + 1) false =
            gRes.op.eval (gRes.inputs.map fun i => (stepWires v3 gKeep).getD i false) := by
          rw [← hv4_len]; simp [stepWires, List.getD_eq_getElem?_getD]
        rw [hres1]
        simp only [gRes, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, hv4_cOut, hv4_keep]
      have hagQ : ∀ Y ∈ Q, result Y = target Y := by
        intro Y hYQ
        have hYX : Y ≠ X := fun heq => hXnQ (heq ▸ hYQ)
        rw [hres_eval Y]
        cases htY : target Y
        · simp
        · simp only [Bool.true_and]
          by_cases hsub : Y ⊆ X
          · have hdiff : (X \ Y).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
              exact hYX (Finset.Subset.antisymm hsub hemp)
            obtain ⟨i, hi⟩ := hdiff
            have hiX : i ∈ X := (Finset.mem_sdiff.mp hi).1
            have hiY : i ∉ Y := (Finset.mem_sdiff.mp hi).2
            have hter : target (X.erase i) = true :=
              htarget_mono (Finset.subset_erase.mpr ⟨hsub, hiY⟩) htY
            have hicrit : i ∈ crit X := by simp [crit, htX, hiX, hter]
            rw [← hAU] at hicrit
            obtain ⟨j, _, hiAj⟩ := Finset.mem_biUnion.mp hicrit
            have hbit0 : bit Y j = false := by
              rw [hbit_spec Y j]
              apply decide_eq_false
              rintro ⟨_, hAsub⟩
              exact hiY (hAsub hiAj)
            have hex : ∃ j : Fin k, (A j).Nonempty ∧ bit Y j = false := ⟨j, ⟨i, hiAj⟩, hbit0⟩
            simp [hex]
          · rw [Finset.not_subset] at hsub
            obtain ⟨i, hiY, hiX⟩ := hsub
            have hex : ∃ i, i ∉ X ∧ i ∈ Y := ⟨i, hiX, hiY⟩
            simp [hex]
      have hbad : result X = target X := hall P D tap hPmono hPsize hDmono hDsize hbit_dep hagQ X
      rw [hres_eval X, htX] at hbad
      have hno1 : ¬ (∃ i, i ∉ X ∧ i ∈ X) := fun ⟨_, h1, h2⟩ => h1 h2
      have hno2 : ¬ (∃ j : Fin k, (A j).Nonempty ∧ bit X j = false) := by
        rintro ⟨j, hjne, hbit0⟩
        have hAsub : A j ⊆ X := by
          intro i hiA
          have hicrit : i ∈ crit X := hAU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hiA⟩
          simp only [crit, htX, ↓reduceIte, Finset.mem_filter] at hicrit
          exact hicrit.1
        rw [hbit_spec X j] at hbit0
        simp [hjne, hAsub] at hbit0
      simp [hno1, hno2] at hbad
  · -- Direction 2: (∀ X, canSplit (crit X) → X ∈ Q) → ∀ P D tap, ...
    intro hQ P D tap hPmono hPsize hDmono hDsize ws bit hbit_dep result hagQ
    by_contra hnot
    push_neg at hnot
    obtain ⟨X0, hX0ne⟩ := hnot
    let comp := compsOf n P.gates
    have hcomp_card : n ≤ (Finset.univ.image (fun i : Fin n => comp i.val)).card + P.size :=
      compsOf_card_ge n P.gates
    have hP2 : ∀ g ∈ P.gates, g.inputs.length ≤ 2 := fun g hg => (hPmono g hg).2
    have hws_mono : ∀ {X Y : W}, X ⊆ Y → ∀ u, (ws X).getD u false = true → (ws Y).getD u false = true := by
      intro X Y hsub
      refine foldl_mono hPmono (by rw [hraw_len, hraw_len]) (fun i hi => ?_)
      by_cases hlt : i < n
      · have hi' : (⟨i, hlt⟩ : Fin n) ∈ X := by
          have h1 := hraw_get X ⟨i, hlt⟩
          rw [h1] at hi
          exact of_decide_eq_true hi
        have h2 := hraw_get Y ⟨i, hlt⟩
        rw [h2]
        exact decide_eq_true (hsub hi')
      · have hge : (raw X).length ≤ i := by rw [hraw_len]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi
    have hws_len : ∀ X : W, (ws X).length = n + P.size := fun X => by
      change (P.gates.foldl stepWires (raw X)).length = n + P.gates.length
      rw [foldl_stepWires_length, hraw_len X]
    let B1 : Finset W := Finset.univ.filter (fun X => target X = true ∧ result X = false)
    let B2 : Finset W := Finset.univ.filter (fun X => target X = false ∧ result X = true)
    have hB : B1.Nonempty ∨ B2.Nonempty := by
      cases h1 : target X0 <;> cases h2 : result X0
      · exact absurd (h2.trans h1.symm) hX0ne
      · right; exact ⟨X0, by simp [B2, h1, h2]⟩
      · left; exact ⟨X0, by simp [B1, h1, h2]⟩
      · exact absurd (h2.trans h1.symm) hX0ne
    rcases hB with hB1 | hB2
    · -- Case 2A: minimal X in B1
      obtain ⟨X, hXB1, hXmin⟩ := Finset.exists_min_image B1 Finset.card hB1
      have htX : target X = true := (Finset.mem_filter.mp hXB1).2.1
      have hrX : result X = false := (Finset.mem_filter.mp hXB1).2.2
      have hXnQ : X ∉ Q := fun hXQ => by
        have := hagQ X hXQ; rw [hrX, htX] at this; cases this
      have hex_j : ∀ i ∈ crit X, ∃ j : Fin k, i ∈ M j ∧ comp i.val = comp (tap j) := by
        intro i hicrit
        simp only [crit, htX, ↓reduceIte, Finset.mem_filter] at hicrit
        rcases hicrit with ⟨hiX, hter⟩
        have hrer : result (X.erase i) = true := by
          by_contra hne
          have hf : result (X.erase i) = false := by cases h : result (X.erase i) <;> simp_all
          have hmem : X.erase i ∈ B1 := by simp [B1, hter, hf]
          have hle := hXmin (X.erase i) hmem
          have hlt := Finset.card_erase_lt_of_mem hiX
          omega
        have hex_bit : ∃ j : Fin k, bit (X.erase i) j = false ∧ bit X j = true := by
          by_contra hno
          push_neg at hno
          have hmonoD := circuit_mono hDmono
            (x1 := ws (X.erase i) ++ List.ofFn (fun j => !(bit (X.erase i) j)))
            (x2 := ws X ++ List.ofFn (fun j => !(bit X j)))
            (by simp [hws_len]) (fun u hu => ?_) hrer
          · rw [show result X = D.eval (ws X ++ List.ofFn (fun j => !(bit X j))) from rfl] at hrX
            rw [hrX] at hmonoD; cases hmonoD
          · by_cases hlt : u < n + P.size
            · have hlt1 : u < (ws (X.erase i)).length := by rw [hws_len]; exact hlt
              have hlt2 : u < (ws X).length := by rw [hws_len]; exact hlt
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                List.getElem?_append_left hlt2] at hu ⊢
              exact hws_mono (Finset.erase_subset i X) u (by simpa [List.getD_eq_getElem?_getD] using hu)
            · by_cases hlt2 : u < n + P.size + k
              · let j : Fin k := ⟨u - (n + P.size), by omega⟩
                have hge1 : (ws (X.erase i)).length ≤ u := by rw [hws_len]; omega
                have hge2 : (ws X).length ≤ u := by rw [hws_len]; omega
                have h1 : (ws (X.erase i) ++ List.ofFn (fun j => !(bit (X.erase i) j))).getD u false =
                    !(bit (X.erase i) j) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, hws_len,
                    List.getElem?_ofFn, show u - (n + P.size) < k by omega, ↓reduceDIte, Option.getD_some]
                  rfl
                have h2 : (ws X ++ List.ofFn (fun j => !(bit X j))).getD u false = !(bit X j) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge2, hws_len,
                    List.getElem?_ofFn, show u - (n + P.size) < k by omega, ↓reduceDIte, Option.getD_some]
                  rfl
                rw [h1] at hu; rw [h2]
                have hb0 : bit (X.erase i) j = false := by simpa using hu
                have hb1 := hno j hb0
                have hbf : bit X j = false := by cases h : bit X j <;> simp_all
                simp [hbf]
              · have hge : (ws (X.erase i) ++ List.ofFn (fun j => !(bit (X.erase i) j))).length ≤ u := by
                  simp [hws_len]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hu
        obtain ⟨j, hbj0, hbj1⟩ := hex_bit
        have hiMj : i ∈ M j := by
          by_contra hiM
          have hinter : (X.erase i) ∩ M j = X ∩ M j := by
            ext r
            change r ∈ (X.erase i) ∩ M j ↔ r ∈ X ∩ M j
            rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_erase]
            refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun heq => hiM (heq ▸ h.2), h.1⟩, h.2⟩⟩
          have heq := hbit_dep j (X.erase i) X hinter
          rw [hbj0, hbj1] at heq; cases heq
        have hcomp_eq : comp i.val = comp (tap j) := by
          by_contra hne
          have heq := compsOf_dep n P.gates hP2 (raw (X.erase i)) (raw X) (hraw_len _) (hraw_len _) (tap j)
            (fun r hr => by
              have hri : r ≠ i := fun h => hne (h ▸ hr)
              rw [hraw_get (X.erase i) r, hraw_get X r]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              change r ∈ X.erase i ↔ r ∈ X
              rw [Finset.mem_erase]
              exact ⟨fun h => h.2, fun h => ⟨hri, h⟩⟩)
          change bit (X.erase i) j = bit X j at heq
          rw [hbj0, hbj1] at heq; cases heq
        exact ⟨j, hiMj, hcomp_eq⟩
      let pickJ : Fin n → Option (Fin k) := fun i =>
        if h : i ∈ crit X then some (hex_j i h).choose else none
      let A : Fin k → W := fun j => (crit X).filter (fun i => pickJ i = some j)
      have hcan : canSplit (crit X) := by
        refine ⟨A, ?_, ?_, ?_, ?_⟩
        · intro j i hi
          have hi' := Finset.mem_filter.mp hi
          rcases hi' with ⟨hic, hp⟩
          simp only [pickJ, dif_pos hic, Option.some.injEq] at hp
          rw [← hp]
          exact (hex_j i hic).choose_spec.1
        · ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter]
          constructor
          · rintro ⟨_, hic, _⟩; exact hic
          · intro hic
            exact ⟨(hex_j i hic).choose, hic, by simp [pickJ, hic]⟩
        · intro j1 j2 hne
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          exact hne (Option.some.inj (h1.symm.trans h2))
        · have hmonoA : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, comp x.val = comp y.val := by
            intro j x hx y hy
            have hx' := Finset.mem_filter.mp hx
            have hy' := Finset.mem_filter.mp hy
            have hpx : (hex_j x hx'.1).choose = j := by
              have h := hx'.2
              simp only [pickJ, dif_pos hx'.1, Option.some.injEq] at h
              exact h
            have hpy : (hex_j y hy'.1).choose = j := by
              have h := hy'.2
              simp only [pickJ, dif_pos hy'.1, Option.some.injEq] at h
              exact h
            have h1 := (hex_j x hx'.1).choose_spec.2
            have h2 := (hex_j y hy'.1).choose_spec.2
            rw [hpx] at h1; rw [hpy] at h2
            exact h1.trans h2.symm
          have hle := mono_sum_le (fun i : Fin n => comp i.val) A
            (fun j1 j2 hne => by
              rw [Finset.disjoint_left]; intro i hi1 hi2
              have h1 := (Finset.mem_filter.mp hi1).2
              have h2 := (Finset.mem_filter.mp hi2).2
              exact hne (Option.some.inj (h1.symm.trans h2))) hmonoA
          omega
      exact hXnQ (hQ X hcan)
    · -- Case 2B: maximal X in B2
      obtain ⟨X, hXB2, hXmax⟩ := Finset.exists_max_image B2 Finset.card hB2
      have htX : target X = false := (Finset.mem_filter.mp hXB2).2.1
      have hrX : result X = true := (Finset.mem_filter.mp hXB2).2.2
      have hXnQ : X ∉ Q := fun hXQ => by
        have := hagQ X hXQ; rw [hrX, htX] at this; cases this
      have hex_j : ∀ i ∈ crit X, ∃ j : Fin k, i ∈ M j ∧ comp i.val = comp (tap j) := by
        intro i hicrit
        simp only [crit, htX, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hicrit
        rcases hicrit with ⟨hiX, htins⟩
        have hrins : result (insert i X) = false := by
          by_contra hne
          have ht : result (insert i X) = true := by cases h : result (insert i X) <;> simp_all
          have hmem : insert i X ∈ B2 := by simp [B2, htins, ht]
          have hle := hXmax (insert i X) hmem
          rw [Finset.card_insert_of_notMem hiX] at hle
          omega
        have hex_bit : ∃ j : Fin k, bit X j = false ∧ bit (insert i X) j = true := by
          by_contra hno
          push_neg at hno
          have hmonoD := circuit_mono hDmono
            (x1 := ws X ++ List.ofFn (fun j => !(bit X j)))
            (x2 := ws (insert i X) ++ List.ofFn (fun j => !(bit (insert i X) j)))
            (by simp [hws_len]) (fun u hu => ?_) hrX
          · change result (insert i X) = true at hmonoD
            rw [hrins] at hmonoD; cases hmonoD
          · by_cases hlt : u < n + P.size
            · have hlt1 : u < (ws X).length := by rw [hws_len]; exact hlt
              have hlt2 : u < (ws (insert i X)).length := by rw [hws_len]; exact hlt
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
                List.getElem?_append_left hlt2] at hu ⊢
              exact hws_mono (Finset.subset_insert i X) u (by simpa [List.getD_eq_getElem?_getD] using hu)
            · by_cases hlt2 : u < n + P.size + k
              · let j : Fin k := ⟨u - (n + P.size), by omega⟩
                have hge1 : (ws X).length ≤ u := by rw [hws_len]; omega
                have hge2 : (ws (insert i X)).length ≤ u := by rw [hws_len]; omega
                have h1 : (ws X ++ List.ofFn (fun j => !(bit X j))).getD u false = !(bit X j) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1, hws_len,
                    List.getElem?_ofFn, show u - (n + P.size) < k by omega, ↓reduceDIte, Option.getD_some]
                  rfl
                have h2 : (ws (insert i X) ++ List.ofFn (fun j => !(bit (insert i X) j))).getD u false =
                    !(bit (insert i X) j) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge2, hws_len,
                    List.getElem?_ofFn, show u - (n + P.size) < k by omega, ↓reduceDIte, Option.getD_some]
                  rfl
                rw [h1] at hu; rw [h2]
                have hb0 : bit X j = false := by simpa using hu
                have hb1 := hno j hb0
                have hbf : bit (insert i X) j = false := by cases h : bit (insert i X) j <;> simp_all
                simp [hbf]
              · have hge : (ws X ++ List.ofFn (fun j => !(bit X j))).length ≤ u := by
                  simp [hws_len]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hu
        obtain ⟨j, hbj0, hbj1⟩ := hex_bit
        have hiMj : i ∈ M j := by
          by_contra hiM
          have hinter : X ∩ M j = (insert i X) ∩ M j := by
            ext r
            change r ∈ X ∩ M j ↔ r ∈ (insert i X) ∩ M j
            rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_insert]
            constructor
            · intro h; exact ⟨Or.inr h.1, h.2⟩
            · intro h
              rcases h.1 with rfl | hrX
              · exact absurd h.2 hiM
              · exact ⟨hrX, h.2⟩
          have heq := hbit_dep j X (insert i X) hinter
          rw [hbj0, hbj1] at heq; cases heq
        have hcomp_eq : comp i.val = comp (tap j) := by
          by_contra hne
          have heq := compsOf_dep n P.gates hP2 (raw X) (raw (insert i X)) (hraw_len _) (hraw_len _) (tap j)
            (fun r hr => by
              have hri : r ≠ i := fun h => hne (h ▸ hr)
              rw [hraw_get X r, hraw_get (insert i X) r]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              change r ∈ X ↔ r ∈ insert i X
              rw [Finset.mem_insert]
              exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => absurd he hri) id⟩)
          change bit X j = bit (insert i X) j at heq
          rw [hbj0, hbj1] at heq; cases heq
        exact ⟨j, hiMj, hcomp_eq⟩
      let pickJ : Fin n → Option (Fin k) := fun i =>
        if h : i ∈ crit X then some (hex_j i h).choose else none
      let A : Fin k → W := fun j => (crit X).filter (fun i => pickJ i = some j)
      have hcan : canSplit (crit X) := by
        refine ⟨A, ?_, ?_, ?_, ?_⟩
        · intro j i hi
          have hi' := Finset.mem_filter.mp hi
          rcases hi' with ⟨hic, hp⟩
          simp only [pickJ, dif_pos hic, Option.some.injEq] at hp
          rw [← hp]
          exact (hex_j i hic).choose_spec.1
        · ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter]
          constructor
          · rintro ⟨_, hic, _⟩; exact hic
          · intro hic
            exact ⟨(hex_j i hic).choose, hic, by simp [pickJ, hic]⟩
        · intro j1 j2 hne
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          exact hne (Option.some.inj (h1.symm.trans h2))
        · have hmonoA : ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, comp x.val = comp y.val := by
            intro j x hx y hy
            have hx' := Finset.mem_filter.mp hx
            have hy' := Finset.mem_filter.mp hy
            have hpx : (hex_j x hx'.1).choose = j := by
              have h := hx'.2
              simp only [pickJ, dif_pos hx'.1, Option.some.injEq] at h
              exact h
            have hpy : (hex_j y hy'.1).choose = j := by
              have h := hy'.2
              simp only [pickJ, dif_pos hy'.1, Option.some.injEq] at h
              exact h
            have h1 := (hex_j x hx'.1).choose_spec.2
            have h2 := (hex_j y hy'.1).choose_spec.2
            rw [hpx] at h1; rw [hpy] at h2
            exact h1.trans h2.symm
          have hle := mono_sum_le (fun i : Fin n => comp i.val) A
            (fun j1 j2 hne => by
              rw [Finset.disjoint_left]; intro i hi1 hi2
              have h1 := (Finset.mem_filter.mp hi1).2
              have h2 := (Finset.mem_filter.mp hi2).2
              exact hne (Option.some.inj (h1.symm.trans h2))) hmonoA
          omega
      exact hXnQ (hQ X hcan)

private lemma main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n k p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.MetaComplexity.Monotone2 C →
      let W := Finset (Fin n)
      let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
      let target := fun X : W => C.eval (raw X)
      ∀ (M : Fin k → W) (Q : Finset W) (s : Nat), C.size+n+k+4 ≤ s →
        let crit := fun X : W =>
          if target X then X.filter (fun i => target (X.erase i) = true)
          else ((Finset.univ : W) \ X).filter (fun i => target (insert i X) = false)
        let canSplit := fun U : W => ∃ A : Fin k → W,
          (∀ j, A j ⊆ M j) ∧ (Finset.univ.biUnion A = U) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p
        (∀ (P D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat),
          PEqualNP.MetaComplexity.Monotone2 P → P.size ≤ p →
          PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ s →
          let ws := fun X : W => P.wires (raw X)
          let bit := fun (X : W) (j : Fin k) => (ws X).getD (tap j) false
          (∀ (j : Fin k) (X Y : W), X ∩ M j = Y ∩ M j → bit X j = bit Y j) →
          let result := fun X : W => D.eval (ws X ++ List.ofFn (fun j => !(bit X j)))
          (∀ X ∈ Q, result X = target X) → ∀ X : W, result X = target X) ↔
        ∀ X : W, canSplit (crit X) → X ∈ Q := by
  intro n k p C hC W raw target M Q s hs
  have h := main_proof_clean n k p C hC M Q s hs
  have hraw : ∀ X : Finset (Fin n), raw X = List.ofFn (fun i : Fin n => @decide (i ∈ X) inferInstance) := by
    intro X
    apply List.ext_getElem
    · simp [raw]
    · intro i h1 h2
      simp only [raw, List.getElem_ofFn]
      exact Bool.eq_iff_iff.mpr (by simp)
  have htgt : ∀ X : Finset (Fin n), target X = C.eval (List.ofFn (fun i : Fin n => @decide (i ∈ X) inferInstance)) :=
    fun X => by dsimp only [target]; rw [hraw X]
  have hinter_iff : ∀ (j : Fin k) (X1 X2 : Finset (Fin n)),
      (@min (Finset (Fin n)) (@Finset.instMin (Fin n) (fun a b => Classical.propDecidable (a = b))) X1 (M j) =
       @min (Finset (Fin n)) (@Finset.instMin (Fin n) (fun a b => Classical.propDecidable (a = b))) X2 (M j)) ↔
      (X1 ∩ M j = X2 ∩ M j) := by
    intro j X1 X2
    constructor <;> intro heq <;> ext x
    · have := congrArg (fun S => x ∈ S) heq
      simpa [Finset.mem_inter] using this
    · have := congrArg (fun S => x ∈ S) heq
      simpa [Finset.mem_inter] using this
  have hbiU : ∀ (A : Fin k → Finset (Fin n)),
      @Finset.biUnion (Fin k) (Fin n) (fun a b => Classical.propDecidable (a = b)) Finset.univ A =
      Finset.univ.biUnion A := fun A => by
    ext x; simp [Finset.mem_biUnion]
  have hcrit_eq : ∀ X : Finset (Fin n),
      (if target X then @Finset.filter _ (fun i => target (@Finset.erase _ (fun a b => Classical.propDecidable (a = b)) X i) = true) (fun _ => Classical.propDecidable _) X
       else @Finset.filter _ (fun i => target (@insert _ _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) i X) = false) (fun _ => Classical.propDecidable _) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) (Finset.univ : Finset (Fin n)) X)) =
      (if C.eval (List.ofFn (fun i : Fin n => @decide (i ∈ X) inferInstance)) then
        X.filter (fun i => C.eval (List.ofFn (fun j : Fin n => @decide (j ∈ X.erase i) inferInstance)) = true)
       else ((Finset.univ : Finset (Fin n)) \ X).filter (fun i => C.eval (List.ofFn (fun j : Fin n => @decide (j ∈ insert i X) inferInstance)) = false)) := by
    intro X
    have her : ∀ i : Fin n, @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) X i = X.erase i :=
      fun i => by ext y; simp [Finset.mem_erase]
    have hins : ∀ i : Fin n, @insert _ _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) i X = insert i X :=
      fun i => by ext y; simp [Finset.mem_insert]
    have hsdiff : @SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) (Finset.univ : Finset (Fin n)) X = (Finset.univ : Finset (Fin n)) \ X := by
      ext y; simp [Finset.mem_sdiff]
    cases h1 : C.eval (List.ofFn (fun i : Fin n => @decide (i ∈ X) inferInstance))
    · have h2 : target X = false := (htgt X).trans h1
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      ext i
      simp only [Finset.mem_filter, hsdiff, hins, htgt]
    · have h2 : target X = true := (htgt X).trans h1
      simp only [h2, ↓reduceIte]
      ext i
      simp only [Finset.mem_filter, her, htgt]
  dsimp only at h ⊢
  constructor
  · intro hL X ⟨A, hAM, hAU, hAd, hAs⟩
    apply h.mp
    · intro P D tap hP hPs hD hDs hdep hag Y
      have h1 := hL P D tap hP hPs hD hDs
        (fun j X1 X2 heq => by
          have heq' := (hinter_iff j X1 X2).mp heq
          simpa only [hraw] using hdep j X1 X2 heq')
        (fun Z hZ => by simpa only [hraw, htgt] using hag Z hZ) Y
      simpa only [hraw, htgt] using h1
    · refine ⟨A, hAM, ?_, hAd, hAs⟩
      rw [← hbiU A, hAU]
      trans (if target X then @Finset.filter _ (fun i => target (@Finset.erase _ (fun a b => Classical.propDecidable (a = b)) X i) = true) (fun _ => Classical.propDecidable _) X
       else @Finset.filter _ (fun i => target (@insert _ _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) i X) = false) (fun _ => Classical.propDecidable _) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) (Finset.univ : Finset (Fin n)) X))
      · split_ifs <;> rfl
      · exact hcrit_eq X
  · intro hR P D tap hP hPs hD hDs hdep hag Y
    have h1 := h.mpr (fun X ⟨A, hAM, hAU, hAd, hAs⟩ => hR X ⟨A, hAM, by
        rw [hbiU A, hAU, ← hcrit_eq X]
        split_ifs <;> rfl, hAd, hAs⟩)
      P D tap hP hPs hD hDs
      (fun j X1 X2 heq => by
        have heq' := (hinter_iff j X1 X2).mpr heq
        simpa only [hraw] using hdep j X1 X2 heq')
      (fun Z hZ => by simpa only [hraw, htgt] using hag Z hZ) Y
    simpa only [hraw, htgt] using h1

end PEqualNP.Outside.L_meta_77073

theorem PEqualNP.Outside.L_meta_77073 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 C →
  let W := Finset (Fin n)
  let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
  let target := fun X : W => C.eval (raw X)
  ∀ (M : Fin k → W) (Q : Finset W) (s : Nat), C.size+n+k+4 ≤ s →
    let crit := fun X : W =>
      if target X then X.filter (fun i => target (X.erase i) = true)
      else ((Finset.univ : W) \ X).filter (fun i => target (insert i X) = false)
    let canSplit := fun U : W => ∃ A : Fin k → W,
      (∀ j, A j ⊆ M j) ∧ (Finset.univ.biUnion A = U) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p
    (∀ (P D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat),
      PEqualNP.MetaComplexity.Monotone2 P → P.size ≤ p →
      PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ s →
      let ws := fun X : W => P.wires (raw X)
      let bit := fun (X : W) (j : Fin k) => (ws X).getD (tap j) false
      (∀ (j : Fin k) (X Y : W), X ∩ M j = Y ∩ M j → bit X j = bit Y j) →
      let result := fun X : W => D.eval (ws X ++ List.ofFn (fun j => !(bit X j)))
      (∀ X ∈ Q, result X = target X) → ∀ X : W, result X = target X) ↔
    ∀ X : W, canSplit (crit X) → X ∈ Q :=
  PEqualNP.Outside.L_meta_77073.main_proof
