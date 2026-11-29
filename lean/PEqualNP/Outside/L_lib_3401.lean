import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3401_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def runG (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma runG_nil (w : List Bool) : runG [] w = w := rfl

lemma runG_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runG (g :: gs) w = runG gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma runG_append (gs1 gs2 : List Gate) (w : List Bool) :
    runG (gs1 ++ gs2) w = runG gs2 (runG gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih _

lemma runG_length (gs : List Gate) (w : List Bool) :
    (runG gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runG]
  | cons g gs ih =>
    rw [runG_cons, ih]
    simp
    omega

lemma runG_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runG gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runG_cons, ih _ (by simp; omega)]
    rw [List.getD_append _ _ _ _ hi]

lemma getD_append_lt {α : Type} (l1 l2 : List α) (d : α) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d :=
  List.getD_append l1 l2 d i hi

lemma getD_append_ge {α : Type} (l1 l2 : List α) (d : α) (i : ℕ) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d :=
  List.getD_append_right l1 l2 d i hi

lemma getD_snoc_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [getD_append_ge _ _ _ _ le_rfl, Nat.sub_self]
  rfl

lemma getD_out {α : Type} (l : List α) (d : α) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i d = d :=
  List.getD_eq_default l d hi

lemma gate_mono (g : Gate) (hg : g.op = .and ∨ g.op = .or) (u v : ℕ → Bool)
    (h : ∀ i, u i = true → v i = true) :
    g.op.eval (g.inputs.map u) = true → g.op.eval (g.inputs.map v) = true := by
  rcases hg with he | he
  · rw [he]
    simp only [GateOp.eval, List.all_map, Function.comp_def, id_eq, List.all_eq_true]
    intro hu i hi
    exact h i (hu i hi)
  · rw [he]
    simp only [GateOp.eval, List.any_map, Function.comp_def, id_eq, List.any_eq_true]
    rintro ⟨i, hi, hui⟩
    exact ⟨i, hi, h i hui⟩

lemma runG_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (w1 w2 : List Bool) (hl : w1.length = w2.length)
    (h : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    ∀ i, (runG gs w1).getD i false = true → (runG gs w2).getD i false = true := by
  induction gs generalizing w1 w2 with
  | nil => exact h
  | cons g gs ih =>
    rw [runG_cons, runG_cons]
    apply ih (fun q hq => hm q (List.mem_cons_of_mem g hq))
    · simp [hl]
    · intro i hi
      by_cases hlt : i < w1.length
      · rw [getD_append_lt _ _ _ _ hlt] at hi
        rw [getD_append_lt _ _ _ _ (hl ▸ hlt)]
        exact h i hi
      · by_cases heq : i = w1.length
        · subst heq
          rw [getD_snoc_eq] at hi
          rw [hl, getD_snoc_eq]
          exact gate_mono g (hm g (List.mem_cons_self)) _ _ h hi
        · rw [getD_out _ _ _ (by simp; omega)] at hi
          simp at hi

lemma eval_mono (D : Circuit) (hm : Monotone2 D) (w1 w2 : List Bool)
    (hl : w1.length = w2.length)
    (h : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    D.eval w1 = true → D.eval w2 = true :=
  runG_mono D.gates (fun g hg => (hm g hg).1) w1 w2 hl h D.output

def coneBack : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _, [], S => S
  | len, g :: gs, S =>
    let S' := coneBack (len + 1) gs S
    if len ∈ S' then (S'.erase len) ∪ (g.inputs.filter (· < len)).toFinset else S'

lemma coneBack_lt (len : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < len + gs.length) :
    ∀ u ∈ coneBack len gs S, u < len := by
  induction gs generalizing len S with
  | nil =>
    simpa [coneBack] using hS
  | cons g gs ih =>
    have hS' : ∀ u ∈ coneBack (len + 1) gs S, u < len + 1 :=
      ih (len + 1) S (fun u hu => by have := hS u hu; simp at this; omega)
    dsimp only [coneBack]
    split_ifs with hmem
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · have hne := (Finset.mem_erase.mp h1).1
        have hlt := hS' u (Finset.mem_erase.mp h1).2
        omega
      · have := List.mem_filter.mp (List.mem_toFinset.mp h2)
        simpa using this.2
    · intro u hu
      have hlt := hS' u hu
      have hne : u ≠ len := fun he => hmem (he ▸ hu)
      omega

lemma coneBack_card_le (len : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (coneBack len gs S).card ≤ S.card + gs.length := by
  induction gs generalizing len S with
  | nil => simp [coneBack]
  | cons g gs ih =>
    have hih := ih (len + 1) S (fun q hq => hfan q (List.mem_cons_of_mem g hq))
    dsimp only [coneBack]
    split_ifs with hmem
    · have h1 : ((coneBack (len + 1) gs S).erase len ∪ (g.inputs.filter (· < len)).toFinset).card ≤
          ((coneBack (len + 1) gs S).erase len).card + (g.inputs.filter (· < len)).toFinset.card :=
        Finset.card_union_le _ _
      have h2 : ((coneBack (len + 1) gs S).erase len).card + 1 = (coneBack (len + 1) gs S).card :=
        Finset.card_erase_add_one hmem
      have h3 : (g.inputs.filter (· < len)).toFinset.card ≤ 2 := by
        calc (g.inputs.filter (· < len)).toFinset.card
            ≤ (g.inputs.filter (· < len)).length := List.toFinset_card_le _
          _ ≤ g.inputs.length := List.length_filter_le _ _
          _ ≤ 2 := hfan g (List.mem_cons_self)
      simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

lemma runG_agree_of_coneBack (len : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < len + gs.length)
    (w1 w2 : List Bool) (hl1 : w1.length = len) (hl2 : w2.length = len)
    (hag : ∀ u ∈ coneBack len gs S, w1.getD u false = w2.getD u false) :
    ∀ u ∈ S, (runG gs w1).getD u false = (runG gs w2).getD u false := by
  induction gs generalizing len w1 w2 with
  | nil =>
    simpa [runG, coneBack] using hag
  | cons g gs ih =>
    have hS' : ∀ u ∈ coneBack (len + 1) gs S, u < len + 1 :=
      coneBack_lt (len + 1) gs S (fun u hu => by have := hS u hu; simp at this; omega)
    rw [runG_cons, runG_cons]
    apply ih (len + 1) (fun u hu => by have := hS u hu; simp at this; omega)
      _ _ (by simp [hl1]) (by simp [hl2])
    intro u hu
    by_cases hulen : u = len
    · rw [hulen]
      rw [← hl1, getD_snoc_eq, hl1, ← hl2, getD_snoc_eq]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      by_cases hklt : k < len
      · apply hag
        dsimp only [coneBack]
        simp only [hulen ▸ hu, ↓reduceIte]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hk, by simpa using hklt⟩))
      · rw [getD_out w1 false k (by omega), getD_out w2 false k (by omega)]
    · have hult : u < len := by have := hS' u hu; omega
      rw [getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega)]
      apply hag
      dsimp only [coneBack]
      split_ifs with hmem
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hulen, hu⟩)
      · exact hu

lemma flatMap_pair_length {α : Type} (l : List α) (f : α → Bool × Bool) :
    (l.flatMap fun x => [(f x).1, (f x).2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

lemma flatMap_pair_getD {α : Type} (l : List α) (f : α → Bool × Bool) (k : ℕ) (hk : k < l.length) :
    (l.flatMap fun x => [(f x).1, (f x).2]).getD (2 * k) false = (f (l[k]'hk)).1 ∧
    (l.flatMap fun x => [(f x).1, (f x).2]).getD (2 * k + 1) false = (f (l[k]'hk)).2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      simp [List.flatMap_cons]
    | succ k' =>
      have hk' : k' < l.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have h2 : 2 * (k' + 1) + 1 = 2 + (2 * k' + 1) := by omega
      have h1 : 2 * (k' + 1) = 2 + 2 * k' := by omega
      rw [h2, h1]
      have ha : [(f a).1, (f a).2].length = 2 := rfl
      refine ⟨?_, ?_⟩
      · rw [getD_append_ge _ _ _ _ (by rw [ha]; omega), ha, Nat.add_sub_cancel_left]
        exact (ih k' hk').1
      · rw [getD_append_ge _ _ _ _ (by rw [ha]; omega), ha, Nat.add_sub_cancel_left]
        exact (ih k' hk').2

def orChain (base cur : ℕ) : List ℕ → List Gate
  | [] => []
  | w :: ws => ⟨.or, [cur, w]⟩ :: orChain (base + 1) base ws

lemma orChain_length (base cur : ℕ) (ws : List ℕ) :
    (orChain base cur ws).length = ws.length := by
  induction ws generalizing base cur with
  | nil => rfl
  | cons w ws ih => simp [orChain, ih]

lemma orChain_monotone (base cur : ℕ) (ws : List ℕ) :
    ∀ g ∈ orChain base cur ws, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base cur with
  | nil => intro g hg; simp [orChain] at hg
  | cons w ws ih =>
    intro g hg
    simp only [orChain, List.mem_cons] at hg
    rcases hg with rfl | htail
    · exact ⟨Or.inr rfl, le_rfl⟩
    · exact ih (base + 1) base g htail

lemma orChain_eval (base cur : ℕ) (ws : List ℕ) (w : List Bool)
    (hlen : w.length = base) (hcur : cur < base) (hws : ∀ u ∈ ws, u < base) :
    (runG (orChain base cur ws) w).getD (if ws.length = 0 then cur else base + ws.length - 1) false =
      (w.getD cur false || ws.any (fun u => w.getD u false)) := by
  induction ws generalizing base cur w with
  | nil =>
    simp [orChain, runG]
  | cons u ws ih =>
    simp only [orChain, runG_cons]
    let v : Bool := w.getD cur false || w.getD u false
    have hgate : (GateOp.or.eval ([cur, u].map fun i => w.getD i false)) = v := by
      simp [GateOp.eval, v]
    rw [hgate]
    have hih := ih (base + 1) base (w ++ [v]) (by simp [hlen]) (by omega)
      (fun z hz => by have := hws z (List.mem_cons_of_mem u hz); omega)
    have hidx : (if (u :: ws).length = 0 then cur else base + (u :: ws).length - 1) =
        (if ws.length = 0 then base else base + 1 + ws.length - 1) := by
      cases ws <;> simp <;> omega
    rw [hidx, hih]
    have hv_at : (w ++ [v]).getD base false = v := by
      rw [← hlen, getD_snoc_eq]
    have hany : ws.any (fun z => (w ++ [v]).getD z false) = ws.any (fun z => w.getD z false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      refine exists_congr fun z => and_congr_right fun hz => ?_
      have hzlt : z < w.length := by rw [hlen]; exact hws z (List.mem_cons_of_mem u hz)
      rw [getD_append_lt _ _ _ _ hzlt]
    rw [hv_at, hany]
    simp [v, Bool.or_assoc]

def guardCircuit (m : ℕ) (ws : List ℕ) : Circuit :=
  let M := 2 * m + 3
  let chain := orChain M (2 * m + 2) ws
  let wOr := if ws.length = 0 then 2 * m + 2 else M + ws.length - 1
  let gXY : Gate := ⟨.and, [0, 1]⟩
  let gOut : Gate := ⟨.and, [M + ws.length, wOr]⟩
  ⟨chain ++ [gXY, gOut], M + ws.length + 1⟩

lemma guardCircuit_monotone (m : ℕ) (ws : List ℕ) : Monotone2 (guardCircuit m ws) := by
  intro g hg
  simp only [guardCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h1 | rfl | rfl
  · exact orChain_monotone _ _ _ g h1
  · exact ⟨Or.inl rfl, le_rfl⟩
  · exact ⟨Or.inl rfl, le_rfl⟩

lemma guardCircuit_size (m : ℕ) (ws : List ℕ) : (guardCircuit m ws).size = ws.length + 2 := by
  simp [guardCircuit, Circuit.size, orChain_length]

lemma guardCircuit_eval (m : ℕ) (ws : List ℕ) (inp : List Bool)
    (hlen : inp.length = 2 * m + 3) (hws : ∀ u ∈ ws, u < 2 * m + 3) :
    (guardCircuit m ws).eval inp =
      ((inp.getD 0 false && inp.getD 1 false) &&
       (inp.getD (2 * m + 2) false || ws.any (fun u => inp.getD u false))) := by
  let M := 2 * m + 3
  let wOr := if ws.length = 0 then 2 * m + 2 else M + ws.length - 1
  let w1 := runG (orChain M (2 * m + 2) ws) inp
  have hw1_len : w1.length = M + ws.length := by
    simp [w1, runG_length, hlen, orChain_length, M]
  have hw1_or : w1.getD wOr false = (inp.getD (2 * m + 2) false || ws.any (fun u => inp.getD u false)) :=
    orChain_eval M (2 * m + 2) ws inp hlen (by omega) hws
  have hw1_0 : w1.getD 0 false = inp.getD 0 false := runG_prefix _ _ 0 (by omega)
  have hw1_1 : w1.getD 1 false = inp.getD 1 false := runG_prefix _ _ 1 (by omega)
  have hwOr_lt : wOr < w1.length := by
    rw [hw1_len]
    dsimp only [wOr]
    split_ifs with h0
    · omega
    · omega
  change (runG (orChain M (2 * m + 2) ws ++ [⟨.and, [0, 1]⟩, ⟨.and, [M + ws.length, wOr]⟩]) inp).getD (M + ws.length + 1) false = _
  rw [runG_append]
  change (runG [⟨.and, [0, 1]⟩, ⟨.and, [M + ws.length, wOr]⟩] w1).getD (M + ws.length + 1) false = _
  rw [runG_cons, runG_cons, runG_nil]
  have hxy : GateOp.and.eval ([0, 1].map fun i => w1.getD i false) = (inp.getD 0 false && inp.getD 1 false) := by
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
    rw [hw1_0, hw1_1]; rfl
  rw [hxy]
  set vxy := inp.getD 0 false && inp.getD 1 false
  have hlen2 : (w1 ++ [vxy]).length = M + ws.length + 1 := by simp [hw1_len]
  rw [← hlen2, getD_snoc_eq]
  have hg1 : (w1 ++ [vxy]).getD (M + ws.length) false = vxy := by
    rw [← hw1_len, getD_snoc_eq]
  have hg2 : (w1 ++ [vxy]).getD wOr false = w1.getD wOr false :=
    getD_append_lt _ _ _ _ hwOr_lt
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  rw [hg1, hg2, hw1_or]; rfl

lemma main_equiv (m t a : ℕ) (hm : 1 ≤ m)
    (hit : Finset (Fin m × Bool) → Bool)
    (inp : Bool → Bool → Finset (Fin m × Bool) → List Bool)
    (hhit : ∀ X : Finset (Fin m × Bool), hit X = true ↔ ∀ i : Fin m, (i, false) ∈ X ∨ (i, true) ∈ X)
    (hlen : ∀ x y X, (inp x y X).length = 2 * m + 3)
    (hinp0 : ∀ x y X, (inp x y X).getD 0 false = x)
    (hinp1 : ∀ x y X, (inp x y X).getD 1 false = y)
    (hinpz : ∀ x y X (i : Fin m) (b : Bool),
      (inp x y X).getD (2 + 2 * i.val + if b then 1 else 0) false = true ↔ (i, b) ∈ X)
    (hinpf : ∀ x y X, (inp x y X).getD (2 * m + 2) false = !(hit X)) :
    (∃ A : Finset (Finset (Fin m × Bool)), A.card ≤ a ∧ (∀ X ∈ A, hit X = true) ∧
      ∀ D : Circuit, Monotone2 D → D.size ≤ t + 2 → D.eval (inp true true ∅) = true →
        (∀ p : Bool, D.eval (inp p (!p) Finset.univ) = false ∧
          ∀ i : Fin m, D.eval (inp p (!p) (Finset.univ \ {(i, false), (i, true)})) = false) →
        (∀ X ∈ A, D.eval (inp true true X) = true) →
        ∀ x y X, D.eval (inp x y X) = (x && y)) ↔
    ∃ rows : Fin a → Fin m → Bool,
      ∀ (J : Finset (Fin m)) (v : Fin m → Bool), J.card ≤ t →
        ∃ r : Fin a, ∀ i ∈ J, rows r i = v i := by
  have hhit_empty : hit ∅ = false := by
    cases h : hit ∅ with
    | false => rfl
    | true =>
      exfalso
      have := (hhit ∅).mp h ⟨0, hm⟩
      simp at this
  have hhit_univ : hit Finset.univ = true :=
    (hhit Finset.univ).mpr fun i => Or.inl (Finset.mem_univ _)
  have hhit_sub : ∀ i : Fin m, hit (Finset.univ \ {(i, false), (i, true)}) = false := by
    intro i
    cases h : hit (Finset.univ \ {(i, false), (i, true)}) with
    | false => rfl
    | true =>
      exfalso
      have := (hhit _).mp h i
      simp at this
  have hbit_eq : ∀ x y X (i : Fin m) (b : Bool),
      (inp x y X).getD (2 + 2 * i.val + if b then 1 else 0) false = false ↔ (i, b) ∉ X := by
    intro x y X i b
    constructor
    · intro hf hm'; have := (hinpz x y X i b).mpr hm'; rw [hf] at this; exact Bool.false_ne_true this
    · intro hnm
      cases hv : (inp x y X).getD (2 + 2 * i.val + if b then 1 else 0) false with
      | false => rfl
      | true => exact absurd ((hinpz x y X i b).mp hv) hnm
  constructor
  · rintro ⟨A, hAcard, hAhit, hAguard⟩
    have hAne : A.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      let D0 := guardCircuit m []
      have hev : ∀ x y X, D0.eval (inp x y X) = ((x && y) && !(hit X)) := by
        intro x y X
        have hgc := guardCircuit_eval m [] (inp x y X) (hlen x y X) (by simp)
        rw [hinp0, hinp1, hinpf] at hgc
        simpa [D0] using hgc
      have hall := hAguard D0 (guardCircuit_monotone m []) (by rw [guardCircuit_size]; simp)
        (by rw [hev, hhit_empty]; rfl)
        (fun p => ⟨by rw [hev]; cases p <;> rfl, fun i => by rw [hev]; cases p <;> rfl⟩)
        (fun X hX => by rw [hne] at hX; simp at hX)
      have hbad := hall true true Finset.univ
      rw [hev, hhit_univ] at hbad
      simp at hbad
    obtain ⟨X0, hX0⟩ := hAne
    have hapos : 0 < a := lt_of_lt_of_le (Finset.card_pos.mpr ⟨X0, hX0⟩) hAcard
    let listA := A.toList
    have hlenA : listA.length = A.card := Finset.length_toList A
    let pickX : Fin a → Finset (Fin m × Bool) := fun r => listA.getD r.val X0
    have hpick_mem : ∀ r : Fin a, pickX r ∈ A := by
      intro r
      dsimp only [pickX]
      by_cases hr : r.val < listA.length
      · have : listA.getD r.val X0 = listA[r.val]'hr := by simp [List.getD_eq_getElem?_getD, hr]
        rw [this]
        exact Finset.mem_toList.mp (List.getElem_mem hr)
      · rw [getD_out listA X0 r.val (by omega)]
        exact hX0
    have hpick_surj : ∀ X ∈ A, ∃ r : Fin a, pickX r = X := by
      intro X hX
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hX)
      have hka : k < a := lt_of_lt_of_le (by rwa [hlenA] at hk) hAcard
      refine ⟨⟨k, hka⟩, ?_⟩
      dsimp only [pickX, listA]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
    let shrink (X : Finset (Fin m × Bool)) (i : Fin m) : Bool :=
      @decide ((i, true) ∈ X) (Classical.propDecidable _)
    have hshrink_mem : ∀ X ∈ A, ∀ i : Fin m, (i, shrink X i) ∈ X := by
      intro X hX i
      dsimp only [shrink]
      by_cases ht : (i, true) ∈ X
      · simp [ht]
      · simp only [decide_eq_false_iff_not.mpr ht]
        exact ((hhit X).mp (hAhit X hX) i).resolve_right ht
    refine ⟨fun r i => shrink (pickX r) i, ?_⟩
    intro J v hJt
    by_contra hno
    push Not at hno
    have hall_miss : ∀ X ∈ A, ∃ i ∈ J, (i, !(v i)) ∈ X := by
      intro X hX
      obtain ⟨r, hr⟩ := hpick_surj X hX
      obtain ⟨i, hiJ, hne⟩ := hno r
      rw [hr] at hne
      have hmem := hshrink_mem X hX i
      have heq : shrink X i = !(v i) := by
        cases h1 : shrink X i <;> cases h2 : v i <;> simp_all
      exact ⟨i, hiJ, heq ▸ hmem⟩
    let ws : List ℕ := J.toList.map fun i => 2 + 2 * i.val + if !(v i) then 1 else 0
    have hws_len : ws.length = J.card := by simp [ws, Finset.length_toList]
    have hws_lt : ∀ u ∈ ws, u < 2 * m + 3 := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      have hi := i.isLt
      split_ifs <;> omega
    let D := guardCircuit m ws
    have hev : ∀ x y X, D.eval (inp x y X) =
        ((x && y) && (!(hit X) || ws.any (fun u => (inp x y X).getD u false))) := by
      intro x y X
      have hgc := guardCircuit_eval m ws (inp x y X) (hlen x y X) hws_lt
      rw [hinp0, hinp1, hinpf] at hgc
      exact hgc
    have hall := hAguard D (guardCircuit_monotone m ws)
      (by rw [guardCircuit_size, hws_len]; omega)
      (by rw [hev, hhit_empty]; rfl)
      (fun p => ⟨by rw [hev]; cases p <;> rfl, fun i => by rw [hev]; cases p <;> rfl⟩)
      (fun X hX => by
        rw [hev]
        obtain ⟨i, hiJ, hmem⟩ := hall_miss X hX
        have hany : ws.any (fun u => (inp true true X).getD u false) = true := by
          rw [List.any_eq_true]
          refine ⟨2 + 2 * i.val + if !(v i) then 1 else 0,
            List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiJ, rfl⟩,
            (hinpz true true X i (!(v i))).mpr hmem⟩
        rw [hany]; simp)
    let Xv : Finset (Fin m × Bool) := Finset.univ.image fun i : Fin m => (i, v i)
    have hXv_hit : hit Xv = true := by
      rw [hhit]
      intro i
      have hm' : (i, v i) ∈ Xv := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      cases hv : v i
      · exact Or.inl (hv ▸ hm')
      · exact Or.inr (hv ▸ hm')
    have hXv_any : ws.any (fun u => (inp true true Xv).getD u false) = false := by
      cases h : ws.any (fun u => (inp true true Xv).getD u false) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨u, hu, htrue⟩ := List.any_eq_true.mp h
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        have hmem := (hinpz true true Xv i (!(v i))).mp htrue
        obtain ⟨j, _, hpair⟩ := Finset.mem_image.mp hmem
        have hj : j = i := congrArg Prod.fst hpair
        have hb : v j = !(v i) := congrArg Prod.snd hpair
        subst hj
        cases hvi : v j <;> simp [hvi] at hb
    have hbad := hall true true Xv
    rw [hev, hXv_hit, hXv_any] at hbad
    simp at hbad
  · rintro ⟨rows, hcov⟩
    let rep : Fin a → Finset (Fin m × Bool) := fun r => Finset.univ.image fun i : Fin m => (i, rows r i)
    let A : Finset (Finset (Fin m × Bool)) := Finset.univ.image rep
    have hrep_hit : ∀ r : Fin a, hit (rep r) = true := by
      intro r
      rw [hhit]
      intro i
      have hm' : (i, rows r i) ∈ rep r := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      cases hr : rows r i
      · exact Or.inl (hr ▸ hm')
      · exact Or.inr (hr ▸ hm')
    refine ⟨A, ?_, ?_, ?_⟩
    · calc A.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
        _ = a := Fintype.card_fin a
    · intro X hX
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hX
      exact hrep_hit r
    · intro D hmono hsize h0 hneg hA x y X
      have hcoord_le : ∀ (x1 y1 x2 y2 : Bool) (X1 X2 : Finset (Fin m × Bool)),
          (x1 = true → x2 = true) → (y1 = true → y2 = true) →
          X1 ⊆ X2 → (!(hit X1) = true → !(hit X2) = true) →
          ∀ u, (inp x1 y1 X1).getD u false = true → (inp x2 y2 X2).getD u false = true := by
        intro x1 y1 x2 y2 X1 X2 hx hy hsub hfl u hu
        have hult : u < 2 * m + 3 := by
          by_contra hge
          rw [getD_out _ _ _ (by rw [hlen]; omega)] at hu
          simp at hu
        by_cases hu0 : u = 0
        · subst hu0; rw [hinp0] at hu ⊢; exact hx hu
        · by_cases hu1 : u = 1
          · subst hu1; rw [hinp1] at hu ⊢; exact hy hu
          · by_cases huf : u = 2 * m + 2
            · subst huf; rw [hinpf] at hu ⊢; exact hfl hu
            · let i : Fin m := ⟨(u - 2) / 2, by omega⟩
              let b : Bool := decide ((u - 2) % 2 = 1)
              have hueq : u = 2 + 2 * i.val + if b then 1 else 0 := by
                dsimp only [i, b]
                by_cases hmod : (u - 2) % 2 = 1
                · simp only [decide_eq_true_eq.mpr hmod, ↓reduceIte]; omega
                · simp only [decide_eq_false_iff_not.mpr hmod, Bool.false_eq_true, ↓reduceIte]; omega
              rw [hueq] at hu ⊢
              exact (hinpz x2 y2 X2 i b).mpr (hsub ((hinpz x1 y1 X1 i b).mp hu))
      cases hx : x <;> cases hy : y
      · cases hh : hit X
        · have hdisj : ∃ i : Fin m, (i, false) ∉ X ∧ (i, true) ∉ X := by
            by_contra hall
            push Not at hall
            have ht : hit X = true := (hhit X).mpr fun i => by
              by_cases h1 : (i, false) ∈ X
              · exact Or.inl h1
              · exact Or.inr (hall i h1)
            rw [hh] at ht; exact Bool.false_ne_true ht
          obtain ⟨i, hf, ht⟩ := hdisj
          have hsub : X ⊆ Finset.univ \ {(i, false), (i, true)} := by
            intro p hp
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hf hp
            · exact ht hp
          cases hd : D.eval (inp false false X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp false false X) (inp false true (Finset.univ \ {(i, false), (i, true)}))
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) hsub (by rw [hh, hhit_sub]; simp)) hd
            have := (hneg false).2 i
            simp only [Bool.not_false] at this
            rw [this] at hle; exact Bool.false_ne_true hle
        · cases hd : D.eval (inp false false X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp false false X) (inp false true Finset.univ)
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) (Finset.subset_univ X) (by rw [hh, hhit_univ]; simp)) hd
            have := (hneg false).1
            simp only [Bool.not_false] at this
            rw [this] at hle; exact Bool.false_ne_true hle
      · cases hh : hit X
        · have hdisj : ∃ i : Fin m, (i, false) ∉ X ∧ (i, true) ∉ X := by
            by_contra hall; push Not at hall
            have ht : hit X = true := (hhit X).mpr fun i => by
              by_cases h1 : (i, false) ∈ X
              · exact Or.inl h1
              · exact Or.inr (hall i h1)
            rw [hh] at ht; exact Bool.false_ne_true ht
          obtain ⟨i, hf, ht⟩ := hdisj
          have hsub : X ⊆ Finset.univ \ {(i, false), (i, true)} := by
            intro p hp; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hf hp
            · exact ht hp
          cases hd : D.eval (inp false true X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp false true X) (inp false true (Finset.univ \ {(i, false), (i, true)}))
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) hsub (by rw [hh, hhit_sub]; simp)) hd
            have := (hneg false).2 i
            simp only [Bool.not_false] at this
            rw [this] at hle; exact Bool.false_ne_true hle
        · cases hd : D.eval (inp false true X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp false true X) (inp false true Finset.univ)
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) (Finset.subset_univ X) (by rw [hh, hhit_univ]; simp)) hd
            have := (hneg false).1
            simp only [Bool.not_false] at this
            rw [this] at hle; exact Bool.false_ne_true hle
      · cases hh : hit X
        · have hdisj : ∃ i : Fin m, (i, false) ∉ X ∧ (i, true) ∉ X := by
            by_contra hall; push Not at hall
            have ht : hit X = true := (hhit X).mpr fun i => by
              by_cases h1 : (i, false) ∈ X
              · exact Or.inl h1
              · exact Or.inr (hall i h1)
            rw [hh] at ht; exact Bool.false_ne_true ht
          obtain ⟨i, hf, ht⟩ := hdisj
          have hsub : X ⊆ Finset.univ \ {(i, false), (i, true)} := by
            intro p hp; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hf hp
            · exact ht hp
          cases hd : D.eval (inp true false X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp true false X) (inp true false (Finset.univ \ {(i, false), (i, true)}))
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) hsub (by rw [hh, hhit_sub]; simp)) hd
            have := (hneg true).2 i
            simp only [Bool.not_true] at this
            rw [this] at hle; exact Bool.false_ne_true hle
        · cases hd : D.eval (inp true false X) with
          | false => rfl
          | true =>
            exfalso
            have hle := eval_mono D hmono (inp true false X) (inp true false Finset.univ)
              (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) (Finset.subset_univ X) (by rw [hh, hhit_univ]; simp)) hd
            have := (hneg true).1
            simp only [Bool.not_true] at this
            rw [this] at hle; exact Bool.false_ne_true hle
      · simp only [Bool.and_self]
        cases hh : hit X
        · exact eval_mono D hmono (inp true true ∅) (inp true true X) (by rw [hlen, hlen])
            (hcoord_le _ _ _ _ _ _ (by simp) (by simp) (Finset.empty_subset X) (by rw [hh, hhit_empty]; simp)) h0
        · by_contra hbad
          have hfalse : D.eval (inp true true X) = false := by
            cases hd : D.eval (inp true true X) with
            | false => rfl
            | true => exact absurd hd hbad
          obtain ⟨r0, _⟩ := hcov ∅ (fun _ => false) (by simp)
          have hrep0_true : D.eval (inp true true (rep r0)) = true :=
            hA (rep r0) (Finset.mem_image.mpr ⟨r0, Finset.mem_univ r0, rfl⟩)
          have huniv_true : D.eval (inp true true Finset.univ) = true :=
            eval_mono D hmono (inp true true (rep r0)) (inp true true Finset.univ) (by rw [hlen, hlen])
              (hcoord_le _ _ _ _ _ _ (by simp) (by simp) (Finset.subset_univ _) (by rw [hrep_hit r0, hhit_univ]; simp))
              hrep0_true
          have hout_lt : D.output < (2 * m + 3) + D.gates.length := by
            by_contra hge
            have : D.eval (inp true true ∅) = false := by
              change (runG D.gates (inp true true ∅)).getD D.output false = false
              rw [getD_out _ _ _ (by rw [runG_length, hlen]; omega)]
            rw [this] at h0; exact Bool.false_ne_true h0
          let W := coneBack (2 * m + 3) D.gates {D.output}
          have hW_lt : ∀ u ∈ W, u < 2 * m + 3 :=
            coneBack_lt (2 * m + 3) D.gates {D.output} (fun u hu => by
              rw [Finset.mem_singleton.mp hu]; exact hout_lt)
          have hW_card : W.card ≤ t + 3 := by
            have h1 := coneBack_card_le (2 * m + 3) D.gates {D.output} (fun g hg => (hmono g hg).2)
            simp only [Finset.card_singleton] at h1
            change D.gates.length ≤ t + 2 at hsize
            dsimp only [W]
            omega
          have hW_agree : ∀ w1 w2 : List Bool, w1.length = 2 * m + 3 → w2.length = 2 * m + 3 →
              (∀ u ∈ W, w1.getD u false = w2.getD u false) → D.eval w1 = D.eval w2 := by
            intro w1 w2 hl1 hl2 hag
            exact runG_agree_of_coneBack (2 * m + 3) D.gates {D.output}
              (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hout_lt)
              w1 w2 hl1 hl2 hag D.output (Finset.mem_singleton_self _)
          have h0_mem : 0 ∈ W := by
            by_contra h0n
            have heq := hW_agree (inp false true Finset.univ) (inp true true Finset.univ) (hlen _ _ _) (hlen _ _ _)
              (fun u hu => by
                have hne0 : u ≠ 0 := fun h => h0n (h ▸ hu)
                have hult := hW_lt u hu
                by_cases hu1 : u = 1
                · subst hu1; rw [hinp1, hinp1]
                · by_cases huf : u = 2 * m + 2
                  · subst huf; rw [hinpf, hinpf]
                  · let i : Fin m := ⟨(u - 2) / 2, by omega⟩
                    let b : Bool := decide ((u - 2) % 2 = 1)
                    have hueq : u = 2 + 2 * i.val + if b then 1 else 0 := by
                      dsimp only [i, b]
                      by_cases hmod : (u - 2) % 2 = 1
                      · simp only [decide_eq_true_eq.mpr hmod, ↓reduceIte]; omega
                      · simp only [decide_eq_false_iff_not.mpr hmod, Bool.false_eq_true, ↓reduceIte]; omega
                    rw [hueq]
                    rw [(hinpz false true Finset.univ i b).mpr (Finset.mem_univ _),
                        (hinpz true true Finset.univ i b).mpr (Finset.mem_univ _)])
            have hft := (hneg false).1
            simp only [Bool.not_false] at hft
            rw [hft, huniv_true] at heq
            exact Bool.false_ne_true heq
          have h1_mem : 1 ∈ W := by
            by_contra h1n
            have heq := hW_agree (inp true false Finset.univ) (inp true true Finset.univ) (hlen _ _ _) (hlen _ _ _)
              (fun u hu => by
                have hne1 : u ≠ 1 := fun h => h1n (h ▸ hu)
                have hult := hW_lt u hu
                by_cases hu0 : u = 0
                · subst hu0; rw [hinp0, hinp0]
                · by_cases huf : u = 2 * m + 2
                  · subst huf; rw [hinpf, hinpf]
                  · let i : Fin m := ⟨(u - 2) / 2, by omega⟩
                    let b : Bool := decide ((u - 2) % 2 = 1)
                    have hueq : u = 2 + 2 * i.val + if b then 1 else 0 := by
                      dsimp only [i, b]
                      by_cases hmod : (u - 2) % 2 = 1
                      · simp only [decide_eq_true_eq.mpr hmod, ↓reduceIte]; omega
                      · simp only [decide_eq_false_iff_not.mpr hmod, Bool.false_eq_true, ↓reduceIte]; omega
                    rw [hueq]
                    rw [(hinpz true false Finset.univ i b).mpr (Finset.mem_univ _),
                        (hinpz true true Finset.univ i b).mpr (Finset.mem_univ _)])
            have htf := (hneg true).1
            simp only [Bool.not_true] at htf
            rw [htf, huniv_true] at heq
            exact Bool.false_ne_true heq
          have hf_mem : 2 * m + 2 ∈ W := by
            by_contra hfn
            let wXflag : List Bool := List.ofFn fun k : Fin (2 * m + 3) =>
              if k.val = 2 * m + 2 then true else (inp true true X).getD k.val false
            have hwX_len : wXflag.length = 2 * m + 3 := List.length_ofFn
            have hwX_get : ∀ u < 2 * m + 3, wXflag.getD u false =
                if u = 2 * m + 2 then true else (inp true true X).getD u false := by
              intro u hu
              rw [List.getD_eq_getElem?_getD]
              dsimp only [wXflag]
              simp only [List.getElem?_ofFn, hu, ↓reduceDIte]
              rfl
            have hwX_true : D.eval wXflag = true := by
              refine eval_mono D hmono (inp true true ∅) wXflag (by rw [hlen, hwX_len]) ?_ h0
              intro u hu
              have hult : u < 2 * m + 3 := by
                by_contra hge
                rw [getD_out _ _ _ (by rw [hlen]; omega)] at hu; simp at hu
              rw [hwX_get u hult]
              by_cases huf : u = 2 * m + 2
              · simp [huf]
              · simp only [huf, ↓reduceIte]
                by_cases hu0 : u = 0
                · subst hu0; exact hinp0 true true X
                · by_cases hu1 : u = 1
                  · subst hu1; exact hinp1 true true X
                  · let i : Fin m := ⟨(u - 2) / 2, by omega⟩
                    let b : Bool := decide ((u - 2) % 2 = 1)
                    have hueq : u = 2 + 2 * i.val + if b then 1 else 0 := by
                      dsimp only [i, b]
                      by_cases hmod : (u - 2) % 2 = 1
                      · simp only [decide_eq_true_eq.mpr hmod, ↓reduceIte]; omega
                      · simp only [decide_eq_false_iff_not.mpr hmod, Bool.false_eq_true, ↓reduceIte]; omega
                    rw [hueq] at hu
                    have hmem := (hinpz true true ∅ i b).mp hu
                    simp at hmem
            have heq := hW_agree wXflag (inp true true X) hwX_len (hlen _ _ _)
              (fun u hu => by
                have hne : u ≠ 2 * m + 2 := fun h => hfn (h ▸ hu)
                rw [hwX_get u (hW_lt u hu)]; simp only [hne, ↓reduceIte])
            rw [hwX_true, hfalse] at heq
            exact Bool.false_ne_true heq.symm
          let idxOf : Fin m × Bool → ℕ := fun p => 2 + 2 * p.1.val + if p.2 then 1 else 0
          have hidx_inj : Function.Injective idxOf := by
            intro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
            dsimp only [idxOf] at heq
            have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at heq ⊢ <;> omega
            subst hb
            have hi : i1.val = i2.val := by cases b1 <;> simp at heq <;> omega
            exact Prod.ext (Fin.ext hi) rfl
          let Zused : Finset (Fin m × Bool) := Finset.univ.filter fun p => idxOf p ∈ W
          have hZ_card : Zused.card ≤ t := by
            let W3 : Finset ℕ := {0, 1, 2 * m + 2}
            have hW3_card : W3.card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp),
                  Finset.card_insert_of_notMem (by simp),
                  Finset.card_singleton]
            have hW3_sub : W3 ⊆ W := by
              intro u hu
              simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact h0_mem
              · exact h1_mem
              · exact hf_mem
            have hdisj : Disjoint (Zused.image idxOf) W3 := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hu1
              simp only [W3, idxOf, Finset.mem_insert, Finset.mem_singleton] at hu2
              have hi := i.isLt
              cases b <;> simp at hu2 <;> omega
            have hunion_sub : Zused.image idxOf ∪ W3 ⊆ W := by
              refine Finset.union_subset ?_ hW3_sub
              intro u hu
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
              exact (Finset.mem_filter.mp hp).2
            have hcard_le : (Zused.image idxOf).card + W3.card ≤ W.card := by
              rw [← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card hunion_sub
            rw [Finset.card_image_of_injective Zused hidx_inj, hW3_card] at hcard_le
            omega
          let S : Finset (Fin m × Bool) := Zused \ X
          let J : Finset (Fin m) := S.image Prod.fst
          have hJ_card : J.card ≤ t := by
            calc J.card ≤ S.card := Finset.card_image_le
              _ ≤ Zused.card := Finset.card_le_card Finset.sdiff_subset
              _ ≤ t := hZ_card
          let v : Fin m → Bool := fun i => !(decide ((i, true) ∈ S))
          have hv_not_S : ∀ i ∈ J, (i, v i) ∉ S := by
            intro i hiJ hmemS
            dsimp only [v] at hmemS
            by_cases ht : (i, true) ∈ S
            · simp only [decide_eq_true_eq.mpr ht, Bool.not_true] at hmemS
              have hnf : (i, false) ∉ X := (Finset.mem_sdiff.mp hmemS).2
              have hnt : (i, true) ∉ X := (Finset.mem_sdiff.mp ht).2
              rcases (hhit X).mp hh i with h1 | h2
              · exact hnf h1
              · exact hnt h2
            · simp only [decide_eq_false_iff_not.mpr ht, Bool.not_false] at hmemS
              exact ht hmemS
          obtain ⟨r, hr⟩ := hcov J v hJ_card
          let wStar : List Bool := List.ofFn fun k : Fin (2 * m + 3) =>
            if k.val ∈ W then (inp true true (rep r)).getD k.val false else false
          have hwS_len : wStar.length = 2 * m + 3 := List.length_ofFn
          have hwS_get : ∀ u < 2 * m + 3, wStar.getD u false =
              if u ∈ W then (inp true true (rep r)).getD u false else false := by
            intro u hu
            rw [List.getD_eq_getElem?_getD]
            dsimp only [wStar]
            simp only [List.getElem?_ofFn, hu, ↓reduceDIte]
            rfl
          have hwS_true : D.eval wStar = true := by
            have heq := hW_agree wStar (inp true true (rep r)) hwS_len (hlen _ _ _)
              (fun u hu => by rw [hwS_get u (hW_lt u hu)]; simp only [hu, ↓reduceIte])
            rw [heq]
            exact hA (rep r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
          have hwS_le_X : ∀ u, wStar.getD u false = true → (inp true true X).getD u false = true := by
            intro u hu
            have hult : u < 2 * m + 3 := by
              by_contra hge
              rw [getD_out _ _ _ (by rw [hwS_len]; omega)] at hu; simp at hu
            rw [hwS_get u hult] at hu
            by_cases huW : u ∈ W
            · simp only [huW, ↓reduceIte] at hu
              by_cases hu0 : u = 0
              · subst hu0; exact hinp0 true true X
              · by_cases hu1 : u = 1
                · subst hu1; exact hinp1 true true X
                · by_cases huf : u = 2 * m + 2
                  · subst huf; rw [hinpf, hrep_hit r] at hu; simp at hu
                  · let i : Fin m := ⟨(u - 2) / 2, by omega⟩
                    let b : Bool := decide ((u - 2) % 2 = 1)
                    have hueq : u = idxOf (i, b) := by
                      dsimp only [idxOf, i, b]
                      by_cases hmod : (u - 2) % 2 = 1
                      · simp only [decide_eq_true_eq.mpr hmod, ↓reduceIte]; omega
                      · simp only [decide_eq_false_iff_not.mpr hmod, Bool.false_eq_true, ↓reduceIte]; omega
                    rw [hueq] at hu huW ⊢
                    have hmem_rep := (hinpz true true (rep r) i b).mp hu
                    obtain ⟨j, _, hpair⟩ := Finset.mem_image.mp hmem_rep
                    have hj : j = i := congrArg Prod.fst hpair
                    have hb : rows r j = b := congrArg Prod.snd hpair
                    rw [hj] at hb
                    apply (hinpz true true X i b).mpr
                    by_contra hnotX
                    have hmemS : (i, b) ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huW⟩, hnotX⟩
                    have hiJ : i ∈ J := Finset.mem_image.mpr ⟨(i, b), hmemS, rfl⟩
                    have hrv : rows r i = v i := hr i hiJ
                    rw [← hb, hrv] at hmemS
                    exact hv_not_S i hiJ hmemS
            · simp only [huW, ↓reduceIte] at hu; exact False.elim (Bool.false_ne_true hu)
          have hcontra := eval_mono D hmono wStar (inp true true X) (by rw [hwS_len, hlen]) hwS_le_X hwS_true
          rw [hfalse] at hcontra
          exact Bool.false_ne_true hcontra


lemma hit_iff_mem {m : Nat} (pair : Fin m → Finset (Fin m × Bool))
    (hpair : ∀ i p, p ∈ pair i ↔ p = (i, false) ∨ p = (i, true))
    (X : Finset (Fin m × Bool)) :
    (∀ i : Fin m, ¬ Disjoint (pair i) X) ↔
    ∀ i : Fin m, (i, false) ∈ X ∨ (i, true) ∈ X := by
  refine forall_congr' fun i => ?_
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rcases (hpair i p).1 hp1 with rfl | rfl
    · exact Or.inl hp2
    · exact Or.inr hp2
  · rintro (h | h)
    · exact ⟨(i, false), (hpair i _).2 (Or.inl rfl), h⟩
    · exact ⟨(i, true), (hpair i _).2 (Or.inr rfl), h⟩

def stdPairCompl {m : Nat} (i : Fin m) : Finset (Fin m × Bool) :=
  Finset.univ \ ({(i, false), (i, true)} : Finset (Fin m × Bool))

lemma sdiff_pair_eq {m : Nat} {d1 d2 : DecidableEq (Fin m × Bool)} (i : Fin m) :
    @SDiff.sdiff (Finset (Fin m × Bool)) (@Finset.instSDiff _ d1) Finset.univ
      (@insert (Fin m × Bool) (Finset (Fin m × Bool)) (@Finset.instInsert _ d2) (i, false) {(i, true)}) =
    stdPairCompl i := by
  ext p
  simp only [stdPairCompl, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]

lemma inp_specs (m : Nat)
    (hit : Finset (Fin m × Bool) → Bool)
    (memB : Finset (Fin m × Bool) → Fin m → Bool → Bool)
    (hmem : ∀ X i b, memB X i b = true ↔ (i, b) ∈ X) :
    let inp : Bool → Bool → Finset (Fin m × Bool) → List Bool := fun x y X =>
      [x, y] ++ (List.finRange m).flatMap (fun i => [memB X i false, memB X i true]) ++ [!(hit X)]
    (∀ x y X, (inp x y X).length = 2 * m + 3) ∧
    (∀ x y X, (inp x y X).getD 0 false = x) ∧
    (∀ x y X, (inp x y X).getD 1 false = y) ∧
    (∀ x y X (i : Fin m) (b : Bool),
      (inp x y X).getD (2 + 2 * i.val + if b then 1 else 0) false = true ↔ (i, b) ∈ X) ∧
    (∀ x y X, (inp x y X).getD (2 * m + 2) false = !(hit X)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y X
    rw [List.length_append, List.length_append]
    have hf := flatMap_pair_length (List.finRange m) (fun i => (memB X i false, memB X i true))
    simp only [List.length_finRange] at hf
    simp only [List.length_cons, List.length_nil]
    rw [hf]
    omega
  · intro x y X; rfl
  · intro x y X; rfl
  · intro x y X i b
    have hfl := flatMap_pair_length (List.finRange m) (fun j => (memB X j false, memB X j true))
    simp only [List.length_finRange] at hfl
    have hlt1 : 2 + 2 * i.val + (if b then 1 else 0) <
        ([x, y] ++ (List.finRange m).flatMap (fun j => [memB X j false, memB X j true])).length := by
      rw [List.length_append, hfl]
      have hi := i.isLt
      simp only [List.length_cons, List.length_nil]
      split_ifs <;> omega
    rw [getD_append_lt _ _ _ _ hlt1]
    have hge2 : [x, y].length ≤ 2 + 2 * i.val + (if b then 1 else 0) := by
      simp only [List.length_cons, List.length_nil]; omega
    rw [getD_append_ge _ _ _ _ hge2]
    have hsub : 2 + 2 * i.val + (if b then 1 else 0) - [x, y].length = 2 * i.val + (if b then 1 else 0) := by
      simp only [List.length_cons, List.length_nil]; omega
    rw [hsub]
    have hfg := flatMap_pair_getD (List.finRange m) (fun j => (memB X j false, memB X j true)) i.val (by simp)
    have hget_fin : (List.finRange m)[i.val]'(by simp) = i := List.getElem_finRange (by simp)
    rw [hget_fin] at hfg
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hfg.1]
      exact hmem X i false
    · simp only [↓reduceIte]
      rw [hfg.2]
      exact hmem X i true
  · intro x y X
    have hfl := flatMap_pair_length (List.finRange m) (fun j => (memB X j false, memB X j true))
    simp only [List.length_finRange] at hfl
    have hlen1 : ([x, y] ++ (List.finRange m).flatMap (fun j => [memB X j false, memB X j true])).length = 2 * m + 2 := by
      rw [List.length_append, hfl]; simp only [List.length_cons, List.length_nil]; omega
    rw [← hlen1, getD_snoc_eq]

end PEqualNP.Outside.L_lib_3401_aux

theorem PEqualNP.Outside.L_lib_3401 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m t a : Nat), 1 ≤ m → t ≤ m →
  let W := Finset (Fin m × Bool)
  let V := (Finset.univ : W)
  let pair := fun i : Fin m => ({(i,false),(i,true)} : W)
  let hit := fun X : W => decide (∀ i : Fin m, ¬ Disjoint (pair i) X)
  let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (x y : Bool) (X : W) =>
    D.eval ([x,y] ++ (List.finRange m).flatMap (fun i =>
      [decide ((i,false) ∈ X), decide ((i,true) ∈ X)]) ++ [!(hit X)])
  (∃ A : Finset W, A.card ≤ a ∧ (∀ X ∈ A, hit X = true) ∧
    ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
      D.size ≤ t+2 → read D true true ∅ = true →
      (∀ p : Bool, read D p (!p) V = false ∧
        ∀ i : Fin m, read D p (!p) (V \ pair i) = false) →
      (∀ X ∈ A, read D true true X = true) →
      ∀ x y X, read D x y X = (x && y)) ↔
  ∃ rows : Fin a → Fin m → Bool,
    ∀ (J : Finset (Fin m)) (v : Fin m → Bool), J.card ≤ t →
      ∃ r : Fin a, ∀ i ∈ J, rows r i = v i := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m t a hm _ht
  intro W V pair hit read
  have hpair : ∀ (i : Fin m) (p : Fin m × Bool), p ∈ pair i ↔ p = (i, false) ∨ p = (i, true) := by
    intro i p
    simp only [pair, W, Finset.mem_insert, Finset.mem_singleton]
  have hhit : ∀ X : Finset (Fin m × Bool),
      hit X = true ↔ ∀ i : Fin m, (i, false) ∈ X ∨ (i, true) ∈ X :=
    fun X => decide_eq_true_iff.trans (PEqualNP.Outside.L_lib_3401_aux.hit_iff_mem pair hpair X)
  have hspecs := PEqualNP.Outside.L_lib_3401_aux.inp_specs m hit
    (fun X i b => decide ((i, b) ∈ X))
    (fun X i b => decide_eq_true_iff)
  dsimp only [read, V, pair, W]
  simp_rw [PEqualNP.Outside.L_lib_3401_aux.sdiff_pair_eq]
  exact PEqualNP.Outside.L_lib_3401_aux.main_equiv m t a hm hit _ hhit
    hspecs.1 hspecs.2.1 hspecs.2.2.1 hspecs.2.2.2.1 hspecs.2.2.2.2
