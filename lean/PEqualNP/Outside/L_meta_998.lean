import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_998_aux
open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem bool_step (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (f h : ℕ → Bool) (hm : ∀ i ∈ g.inputs, f i = true → h i = true) :
    g.op.eval (g.inputs.map f) = true → g.op.eval (g.inputs.map h) = true := by
  rcases hg with hg | hg
  · simp [hg, GateOp.eval] at *
    aesop
  · simp [hg, GateOp.eval] at *
    aesop

def val (gs : List Gate) (x : List Bool) (t : ℕ) := (W gs x).getD t false

theorem val_mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length)
    (hm : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ t, val gs x t = true → val gs y t = true := by
  induction gs using List.reverseRecOn with
  | nil => exact hm
  | append_singleton gs g ih =>
    have hp := ih (fun a ha => hg a (List.mem_append_left _ ha))
    intro t
    unfold val
    rcases lt_trichotomy t (x.length + gs.length) with h | rfl | h
    · rw [W_getD_prefix _ _ _ _ h, W_getD_prefix _ _ _ _ (by omega)]
      exact hp t
    · rw [W_last, hl, W_last]
      exact bool_step _ (hg _ (by simp)) _ _ (fun i _ => hp i)
    · rw [W_beyond _ x t (by simp; omega)]
      simp

def Pred (n : ℕ) (gs : List Gate) (t : ℕ) : Finset ℕ :=
  match gs[t - n]? with
  | some g => g.inputs.toFinset.filter (· < t)
  | none => ∅

theorem pred_step (n : ℕ) (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (t : ℕ) (ht : n ≤ t) :
    (Pred n gs t).card ≤ 2 ∧ (∀ i ∈ Pred n gs t, i < t) ∧
    ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i ∈ Pred n gs t, val gs x i = true → val gs y i = true) →
        val gs x t = true → val gs y t = true := by
  by_cases hj : t - n < gs.length
  · let a := gs.take (t-n)
    let g := gs[t-n]
    let b := gs.drop (t-n+1)
    have he : gs = (a ++ [g]) ++ b := by
      simp [a, b, g]
    have ha : a.length = t-n := by simp [a, Nat.min_eq_left (Nat.le_of_lt hj)]
    have hgr := hg g (List.getElem_mem ..)
    have hd : Pred n gs t = g.inputs.toFinset.filter (· < t) := by simp [Pred, hj, g]
    refine ⟨hd ▸ (Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans hgr.2), ?_, ?_⟩
    · intro i hi; rw [hd] at hi; exact (Finset.mem_filter.mp hi).2
    · intro x y hx hy hm
      have ex (z : List Bool) (hz : z.length = n) : val gs z t =
          g.op.eval (g.inputs.map fun i => (W a z).getD i false) := by
        rw [val, he, W_getD_prefix _ _ _ _ (by simp; omega)]
        convert W_last a g z using 2; omega
      rw [ex x hx, ex y hy]
      apply bool_step _ hgr.1
      intro i hi
      by_cases hi' : i < t
      · have h := hm i (hd ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hi'⟩)
        unfold val at h
        rw [he, List.append_assoc, W_getD_prefix _ _ _ _ (by omega),
          W_getD_prefix _ _ _ _ (by omega)] at h
        exact h
      · rw [W_beyond _ _ _ (by omega)]
        simp
  · have ht' : n + gs.length ≤ t := by omega
    simp [Pred, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    intro x y hx hy
    change (W gs x).getD t false = true → _
    rw [W_beyond _ _ _ (by omega)]
    simp

theorem cut_cost {β : Type} (pred : ℕ → Finset ℕ) (pay D : Finset ℕ)
    (hd : ∀ t ∈ D, (pred t).card ≤ 1 + (if t ∈ pay then 1 else 0) ∧ ∀ i ∈ pred t, i < t)
    (R : β → ℕ → Prop) (hr : ∀ t ∈ D, ∀ z, (∀ i ∈ pred t, R z i) → R z t)
    (O : Finset ℕ) :
    ∃ F : Finset ℕ, Disjoint F D ∧ F.card ≤ O.card + (D ∩ pay).card ∧
      (∀ i ∈ F, i ∈ O ∨ ∃ t ∈ D, i < t) ∧ (∀ z, (∀ i ∈ F, R z i) → ∀ i ∈ O, R z i) := by
  classical
  induction D using Finset.induction_on_max generalizing O with
  | empty => exact ⟨O, by simp, by simp, fun i hi => Or.inl hi, fun _ => id⟩
  | insert t D hmax ih =>
    have ht : t ∉ D := fun h => (lt_irrefl t) (hmax t h)
    have hp := hd t (Finset.mem_insert_self ..)
    let U := if t ∈ O then O.erase t ∪ pred t else O
    have hut : t ∉ U := by
      dsimp [U]; split_ifs with h
      · simp only [Finset.mem_union, Finset.notMem_erase _ _, false_or]
        exact fun e => (lt_irrefl _) (hp.2 _ e)
      · assumption
    obtain ⟨F, hf, hc, hb, hs⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hr i (Finset.mem_insert_of_mem hi)) U
    refine ⟨F, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
    · intro i hi h
      rcases Finset.mem_insert.mp h with rfl | hm
      · rcases hb _ hi with h | ⟨j, hj, h⟩
        · exact hut h
        · exact (lt_asymm h (hmax _ hj))
      · exact Finset.disjoint_left.mp hf hi hm
    · have eq : (insert t D ∩ pay).card = (D ∩ pay).card + (if t ∈ pay then 1 else 0) := by
        by_cases h : t ∈ pay
        · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (fun hi => ht (Finset.mem_inter.mp hi).1)]
          simp [h]
        · rw [Finset.insert_inter_of_notMem h]
          simp [h]
      rw [eq]
      by_cases h : t ∈ O
      · have h1 := Finset.card_union_le (O.erase t) (pred t)
        have h2 := Finset.card_erase_add_one h
        simp only [U, ite_eq_left h] at hc
        omega
      · simp only [U, ite_eq_right h] at hc; omega
    · intro i hi
      rcases hb _ hi with hu | ⟨j, hj, hij⟩
      · dsimp [U] at hu
        split_ifs at hu with h
        · rcases Finset.mem_union.mp hu with e | e
          · exact Or.inl (Finset.mem_erase.mp e).2
          · exact Or.inr ⟨t, Finset.mem_insert_self .., hp.2 _ e⟩
        · exact Or.inl hu
      · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hij⟩
    · intro z h i hi
      have h' := hs z h
      by_cases htO : t ∈ O
      · simp only [U, ite_eq_left htO] at h'
        by_cases hit : i = t
        · subst i; exact hr _ (Finset.mem_insert_self ..) z (fun j hj => h' _ (Finset.mem_union_right _ hj))
        · exact h' _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hit, hi⟩))
      · exact h' _ (by simpa [U, htO] using hi)

def sig {n : ℕ} (gs : List Gate) (xs : Fin n → List Bool) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => val gs (xs p) t = true

def inp {n : ℕ} (Y : Finset (Fin n)) := List.ofFn fun p : Fin n => decide (p ∈ Y)

theorem inp_len {n : ℕ} (Y : Finset (Fin n)) : (inp Y).length = n := by simp [inp]

theorem inp_read {n : ℕ} (Y : Finset (Fin n)) (i : ℕ) :
    (inp Y).getD i false = decide (∃ p ∈ Y, p.val = i) := by
  by_cases hi : i < n
  · let p : Fin n := ⟨i, hi⟩
    have hh : (∃ p ∈ Y, p.val = i) ↔ p ∈ Y := by
      constructor
      · rintro ⟨v, hv, he⟩
        exact (show v = p from Fin.ext he) ▸ hv
      · exact fun h => ⟨p, h, rfl⟩
    simp [inp, List.getD_eq_getElem?_getD, hi, hh, p]
  · have h : ¬ ∃ p ∈ Y, p.val = i := by rintro ⟨p, _, rfl⟩; exact hi p.isLt
    simp [inp, List.getD_eq_getElem?_getD, hi, h]

theorem lift_val {n : ℕ} (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    {U V : Finset (Fin n)} (hu : U ⊆ V) (t : ℕ) :
    val gs (inp U) t = true → val gs (inp V) t = true := by
  apply val_mono gs hg _ _ (by simp [inp_len])
  intro i
  simp only [inp_read, decide_eq_true_eq]
  exact fun ⟨p, hp, he⟩ => ⟨p, hu hp, he⟩

def small {n : ℕ} (gs : List Gate) (t : ℕ) := (sig gs (fun p : Fin n => inp {p}) t).card ≤ 1

theorem small_iff {n : ℕ} (gs : List Gate) (t : ℕ) :
    small (n := n) gs t ↔ ¬ ∃ a b : Fin n, a ≠ b ∧ val gs (inp {a}) t = true ∧ val gs (inp {b}) t = true := by
  classical
  unfold small
  rw [Finset.card_le_one]
  simp only [sig, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h ⟨a,b,hab,ha,hb⟩ => hab (h a ha b hb)
  · intro h a ha b hb
    by_contra hab
    exact h ⟨a,b,hab,ha,hb⟩

theorem gate_eq {n : ℕ} (gs : List Gate) (j : ℕ) (g : Gate) (hj : gs[j]? = some g)
    (x : List Bool) (hx : x.length = n) :
    val gs x (n+j) = g.op.eval (g.inputs.map fun i => if i < n+j then val gs x i else false) := by
  have hj' := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hj', rfl⟩ := hj'
  let a := gs.take j
  let b := gs.drop (j+1)
  have ha : a.length = j := by simp [a, Nat.min_eq_left hj'.le]
  have he : gs = (a ++ [gs[j]]) ++ b := by simp [a,b]
  have hh : val gs x (n+j) = gs[j].op.eval (gs[j].inputs.map fun i => (W a x).getD i false) := by
    unfold val
    conv_lhs => rw [he, W_getD_prefix _ _ _ _ (by simp; omega)]
    convert W_last a gs[j] x using 2; omega
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with h
  · unfold val
    conv_rhs => rw [he, List.append_assoc, W_getD_prefix _ _ _ _ (by omega)]
  · exact W_beyond _ _ _ (by omega)

theorem or_on {n : ℕ} {gs : List Gate} {j : ℕ} {g : Gate} (hj : gs[j]? = some g)
    (hop : g.op = GateOp.or) (x : List Bool) (hx : x.length = n) :
    val gs x (n+j) = true ↔ ∃ i ∈ g.inputs, i < n+j ∧ val gs x i = true := by
  rw [gate_eq gs j g hj x hx, hop]
  simp [GateOp.eval]

theorem and_on {n : ℕ} {gs : List Gate} {j : ℕ} {g : Gate} (hj : gs[j]? = some g)
    (hop : g.op = GateOp.and) (x : List Bool) (hx : x.length = n) :
    val gs x (n+j) = true ↔ ∀ i ∈ g.inputs, i < n+j ∧ val gs x i = true := by
  rw [gate_eq gs j g hj x hx, hop]
  simp [GateOp.eval]

def indic {n : ℕ} (U : Finset (Fin n)) (i : Fin n) := decide (i ∈ U)

theorem edge_at {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)
    (U : Finset (Fin n)) : val C.gates (inp U) C.output = true ↔ ∃ u ∈ U, ∃ v ∈ U, G.Adj u v := by
  change C.eval (List.ofFn (indic U)) = true ↔ _
  rw [he]
  simp only [indic, decide_eq_true_eq]
  aesop

theorem small_output {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit)
    (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true) :
    small (n := n) C.gates C.output := by
  rw [small_iff]
  rintro ⟨a,b,_,ha,_⟩
  simpa using (edge_at G C he {a}).mp ha

theorem mono2_good (C : Circuit) (hm : MetaComplexity.Monotone2 C) (g : Gate) (hg : g ∈ C.gates) :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  exact hm g hg

theorem narrow_cut {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit) (D : Finset ℕ)
    (hm : MetaComplexity.Monotone2 C)
    (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)
    (hand : ∀ j g, C.gates[j]? = some g → g.op = GateOp.and →
      ∃ i ∈ g.inputs, i < n+j → small (n := n) C.gates i)
    (hor : ∀ j g, C.gates[j]? = some g → g.op = GateOp.or →
      small (n := n) C.gates (n+j) → j ∈ D) :
    ∃ T : Finset (Fin n), (∀ u v, G.Adj u v → u ∈ T ∨ v ∈ T) ∧ T.card ≤ D.card+1 := by
  classical
  let gs := C.gates
  let P := D.image (n + ·)
  let J := Finset.Ico n (n+gs.length)
  let R := fun (z : (Fin n × Fin n) × Prop) (t : ℕ) => small (n := n) gs t →
    val gs (inp {z.1.1,z.1.2}) t = true → z.2
  have step (t : ℕ) (ht : t ∈ J) : ∃ F : Finset ℕ,
      (F.card ≤ 1 + (if t ∈ P then 1 else 0)) ∧ (∀ i ∈ F, i < t) ∧
      ∀ z, (∀ i ∈ F, R z i) → R z t := by
    obtain ⟨htn,htg⟩ := Finset.mem_Ico.mp ht
    obtain ⟨j,rfl⟩ : ∃ j, t = n+j := ⟨t-n, by omega⟩
    have hj : j < gs.length := by omega
    let f := gs[j]
    have hf : gs[j]? = some f := by simp [f, hj]
    have hf' := mono2_good C hm f (List.mem_of_getElem? hf)
    by_cases hsm : small (n := n) gs (n+j)
    swap
    · exact ⟨∅,by simp,by simp,fun _ _ h => False.elim (hsm h)⟩
    rcases hf'.1 with ha | ho
    · obtain ⟨i,hi,hs⟩ := hand j f hf ha
      by_cases hlt : i < n+j
      · refine ⟨{i}, by simp, by simpa only [Finset.mem_singleton, forall_eq] using hlt, ?_⟩
        intro z h _ hv
        exact h i (by simp) (hs hlt) (((and_on hf ha _ (inp_len _)).mp hv i hi).2)
      · refine ⟨∅, by simp, by simp, ?_⟩
        exact fun z _ _ hv => False.elim (hlt (((and_on hf ha _ (inp_len _)).mp hv i hi).1))
    · have hd : n+j ∈ P := Finset.mem_image.mpr ⟨j,hor j f hf ho hsm,rfl⟩
      let F := f.inputs.toFinset.filter (· < n+j)
      refine ⟨F, ?_, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
      · rw [ite_eq_left hd]
        exact (Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans hf'.2)
      · intro z h _ hv
        obtain ⟨i,hi,hlt,hv⟩ := (or_on hf ho _ (inp_len _)).mp hv
        apply h i (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hlt⟩) _ hv
        rw [small_iff] at hsm ⊢
        exact fun ⟨a,b,hab,ha,hb⟩ => hsm ⟨a,b,hab,(or_on hf ho _ (inp_len _)).mpr ⟨i,hi,hlt,ha⟩,
          (or_on hf ho _ (inp_len _)).mpr ⟨i,hi,hlt,hb⟩⟩
  let pred := fun t => if h : t ∈ J then (step t h).choose else ∅
  have hh (t : ℕ) (ht : t ∈ J) := (step t ht).choose_spec
  obtain ⟨F,hF,hc,_,hR⟩ := cut_cost pred P J (fun t ht => by
    simpa [pred, ht] using And.intro (hh t ht).1 (hh t ht).2.1)
    R (fun t ht => by simpa [pred, ht] using (hh t ht).2.2) {C.output}
  let T := Finset.univ.filter fun p : Fin n => p.val ∈ F
  refine ⟨T, ?_, ?_⟩
  · intro u v huv
    let z : (Fin n × Fin n) × Prop := ((u,v), u ∈ T ∨ v ∈ T)
    apply hR z _ C.output (by simp) (small_output G C he)
      ((edge_at G C he {u,v}).mpr ⟨u,by simp,v,by simp,huv⟩)
    intro t ht _ hval
    by_cases htn : t < n
    · change (W gs (inp {u,v})).getD t false = true at hval
      rw [W_input _ _ _ (by rw [inp_len]; exact htn), inp_read, decide_eq_true_eq] at hval
      obtain ⟨p,hp,rfl⟩ := hval
      have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact Or.inl hpT
      · exact Or.inr (Finset.mem_singleton.mp h ▸ hpT)
    · have hJ := Finset.disjoint_left.mp hF ht
      have hl : n+gs.length ≤ t := by
        by_contra! h
        exact hJ (Finset.mem_Ico.mpr ⟨by omega,h⟩)
      change (W gs (inp {u,v})).getD t false = true at hval
      rw [W_beyond _ _ _ (by rw [inp_len]; omega)] at hval
      contradiction
  · have ht : T.card ≤ F.card := Finset.card_le_card_of_injOn Fin.val
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ _ h => Fin.ext h)
    have hp : (J ∩ P).card ≤ D.card := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    simp only [Finset.card_singleton] at hc
    omega

end PEqualNP.Outside.L_meta_998_aux

theorem PEqualNP.Outside.L_meta_998 :
∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) (D : Finset ℕ), (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → (∀ (j1 : ℕ) (g1 : PEqualNP.CircuitLowerBounds.Gate), C.gates[j1]? = some g1 → g1.op = PEqualNP.CircuitLowerBounds.GateOp.and → ∃ w ∈ g1.inputs, ¬ ∃ a2 b2 : Fin n, a2 ≠ b2 ∧ (C.wires (List.ofFn (fun i2 : Fin n => decide (i2 = a2)))).getD w false = true ∧ (C.wires (List.ofFn (fun i3 : Fin n => decide (i3 = b2)))).getD w false = true) → (∀ (j4 : ℕ) (g4 : PEqualNP.CircuitLowerBounds.Gate), C.gates[j4]? = some g4 → g4.op = PEqualNP.CircuitLowerBounds.GateOp.or → ¬ (∃ a5 b5 : Fin n, a5 ≠ b5 ∧ (C.wires (List.ofFn (fun i5 : Fin n => decide (i5 = a5)))).getD (n + j4) false = true ∧ (C.wires (List.ofFn (fun i6 : Fin n => decide (i6 = b5)))).getD (n + j4) false = true) → j4 ∈ D) → k ≤ D.card + 1 := by
  intro n k G C D hk hm he ha ho
  obtain ⟨T,ht,hc⟩ := L_meta_998_aux.narrow_cut G C D hm he (by
    intro j g hj hop
    obtain ⟨i,hi,h⟩ := ha j g hj hop
    refine ⟨i,hi,fun _ => (L_meta_998_aux.small_iff _ _).mpr ?_⟩
    simpa only [L_meta_998_aux.val, L_meta_998_aux.W, L_meta_998_aux.inp, Finset.mem_singleton,
      PEqualNP.CircuitLowerBounds.Circuit.wires] using h) (by
    intro j g hj hop hs
    apply ho j g hj hop
    simpa only [L_meta_998_aux.val, L_meta_998_aux.W, L_meta_998_aux.inp, Finset.mem_singleton,
      PEqualNP.CircuitLowerBounds.Circuit.wires] using (L_meta_998_aux.small_iff _ _).mp hs)
  exact (hk T ht).trans hc
