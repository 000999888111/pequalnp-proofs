import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1000_aux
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
def sing {n : ℕ} (gs : List Gate) (t : ℕ) := sig gs (fun p : Fin n => inp {p}) t

theorem mem_sing {n : ℕ} (gs : List Gate) (p : Fin n) (t : ℕ) :
    p ∈ sing gs t ↔ val gs (inp {p}) t = true := by simp [sing, sig]

theorem sing_input {n : ℕ} (gs : List Gate) (t : ℕ) (ht : t < n) :
    sing gs t = {(⟨t,ht⟩ : Fin n)} := by
  ext p
  rw [mem_sing, val, W_input _ _ _ (by rw [inp_len]; exact ht), inp_read]
  simp only [Finset.mem_singleton, exists_eq_left, decide_eq_true_eq]
  constructor
  · intro h; apply Fin.ext; exact h
  · intro h; exact congrArg Fin.val h

def nb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n) :=
  Finset.univ.filter fun p => G.Adj c p

def noquad {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a → a = c ∨ b = e

theorem common_narrow {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : noquad G)
    (a b : Fin n) (hab : a ≠ b) : (nb G a ∩ nb G b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu1,hu2⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv1,hv2⟩ := Finset.mem_inter.mp hv
  exact (h a u b v (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2.symm
    (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2.symm).resolve_left hab

def sound {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit) :=
  ∀ j g, C.gates[j]? = some g → g.op = GateOp.and → ∀ U : Finset (Fin n),
    val C.gates (inp U) (n+j) = true → ∃ u ∈ U, ∃ v ∈ U, G.Adj u v

theorem and_empty {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit} (hs : sound G C)
    {j g} (hj : C.gates[j]? = some g) (ha : g.op = GateOp.and) :
    sing (n := n) C.gates (n+j) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simpa using hs _ _ hj ha {p} ((mem_sing ..).mp hp)

theorem cross {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit} (hm : MetaComplexity.Monotone2 C)
    (hs : sound G C) {j g a b} (hj : C.gates[j]? = some g) (ha : g.op = GateOp.and)
    (hab : g.inputs = [a,b]) (hlt : a < n+j) (hlt' : b < n+j) :
    ∀ u ∈ sing C.gates a, ∀ v ∈ sing C.gates b, G.Adj u v := by
  intro u hu v hv
  have mono := fun g h => (mono2_good C hm g h).1
  have h1 := lift_val C.gates mono (show {u} ⊆ ({u,v} : Finset (Fin n)) by simp) a ((mem_sing ..).mp hu)
  have h2 := lift_val C.gates mono (show {v} ⊆ ({u,v} : Finset (Fin n)) by simp) b ((mem_sing ..).mp hv)
  have hh := hs j g hj ha {u,v} ((and_on hj ha _ (inp_len _)).mpr (by simp [hab,hlt,hlt',h1,h2]))
  simpa [G.adj_comm] using hh

theorem split_inputs (g : Gate) (h : g.inputs.length ≤ 2) :
    g.inputs = [] ∨ (∃ a, g.inputs = [a]) ∨ ∃ a b, g.inputs = [a,b] := by
  cases he : g.inputs with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l => simp [he] at h

theorem small_operand {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit} (hq : noquad G)
    (hm : MetaComplexity.Monotone2 C) (hs : sound G C) {j g} (hj : C.gates[j]? = some g)
    (ha : g.op = GateOp.and) : ∃ i ∈ g.inputs, i < n+j → small (n := n) C.gates i := by
  classical
  rcases split_inputs g (hm g (List.mem_of_getElem? hj)).2 with h | ⟨a,h⟩ | ⟨a,b,h⟩
  · have hh := hs j g hj ha ∅ ((and_on hj ha _ (inp_len _)).mpr (by simp [h]))
    simp at hh
  · refine ⟨a,by simp [h],fun hlt => ?_⟩
    apply (small_iff ..).mpr
    rintro ⟨u,v,_,hu,_⟩
    have hh := hs _ _ hj ha {u} ((and_on hj ha _ (inp_len _)).mpr (by simp [h,hlt,hu]))
    simp at hh
  · by_cases e : a < n+j
    swap
    · exact ⟨a,by simp [h],fun h => False.elim (e h)⟩
    by_cases e' : b < n+j
    swap
    · exact ⟨b,by simp [h],fun h => False.elim (e' h)⟩
    by_cases hsm : small (n := n) C.gates a
    · exact ⟨a,by simp [h],fun _ => hsm⟩
    rw [small_iff, not_not] at hsm
    obtain ⟨u,v,huv,hu,hv⟩ := hsm
    have hc := cross hm hs hj ha h e e'
    refine ⟨b,by simp [h],fun _ => ?_⟩
    apply (Finset.card_le_card (t := nb G u ∩ nb G v) _).trans (common_narrow hq u v huv)
    intro w hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc u ((mem_sing ..).mpr hu) w hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc v ((mem_sing ..).mpr hv) w hw⟩⟩

def birth {n : ℕ} (C : Circuit) (j : ℕ) (u v : Fin n) :=
  ∃ (g : Gate) (a b : ℕ), C.gates[j]? = some g ∧ g.op = GateOp.and ∧ g.inputs = [a,b] ∧
    a < n+j ∧ b < n+j ∧ u ∈ sing C.gates a ∧ v ∈ sing C.gates b

theorem edge_birth {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit} (hm : MetaComplexity.Monotone2 C)
    (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)
    {u v : Fin n} (huv : G.Adj u v) : ∃ j, birth C j u v ∨ birth C j v u := by
  classical
  let novel := fun t => val C.gates (inp {u,v}) t = true ∧
    val C.gates (inp {u}) t ≠ true ∧ val C.gates (inp {v}) t ≠ true
  have ex : ∃ t, novel t := by
    refine ⟨C.output,(edge_at G C he _).mpr ⟨u,by simp,v,by simp,huv⟩,?_,?_⟩
    · intro h; simpa using (edge_at G C he _).mp h
    · intro h; simpa using (edge_at G C he _).mp h
  let t := Nat.find ex
  obtain ⟨hpair,hu,hv⟩ := Nat.find_spec ex
  have prev (i : ℕ) (hlt : i < t) (h : val C.gates (inp {u,v}) i = true) :
      val C.gates (inp {u}) i = true ∨ val C.gates (inp {v}) i = true := by
    by_contra! hn
    exact Nat.find_min ex hlt ⟨h,hn⟩
  change val C.gates _ t = true at hpair
  change val C.gates _ t ≠ true at hu hv
  have htn : n ≤ t := by
    by_contra! hh
    have H (U : Finset (Fin n)) : val C.gates (inp U) t = decide (⟨t,hh⟩ ∈ U) := by
      rw [val,W_input _ _ _ (by rw [inp_len]; exact hh)]
      simp [inp,List.getD_eq_getElem?_getD,hh]
    rw [H,decide_eq_true_eq] at hpair
    rcases Finset.mem_insert.mp hpair with h | h
    · exact hu (by simp [H,h])
    · exact hv (by simpa only [H,decide_eq_true_eq] using h)
  obtain ⟨j,hj⟩ : ∃ j, t = n+j := ⟨t-n, by omega⟩
  have hj' : j < C.gates.length := by
    by_contra! h
    rw [val,W_beyond _ _ _ (by rw [inp_len]; omega)] at hpair
    contradiction
  let g := C.gates[j]
  have hg : C.gates[j]? = some g := by simp [g,hj']
  have hg' := mono2_good C hm g (List.mem_of_getElem? hg)
  have neither (p : Fin n) (h : p = u ∨ p = v) : val C.gates (inp {p}) (n+j) ≠ true := by
    rcases h with rfl | rfl <;> simpa [← hj] using ‹val C.gates (inp {_}) t ≠ true›
  rw [hj] at hpair
  rcases hg'.1 with ha | ho
  · have allp := (and_on hg ha _ (inp_len _)).mp hpair
    rcases split_inputs g hg'.2 with h | ⟨a,h⟩ | ⟨a,b,h⟩
    · exact False.elim (neither u (Or.inl rfl) ((and_on hg ha _ (inp_len _)).mpr (by simp [h])))
    · have e := allp a (by simp [h])
      rcases prev a (by omega) e.2 with h' | h'
      · exact False.elim (neither u (Or.inl rfl) ((and_on hg ha _ (inp_len _)).mpr (by simp [h,e.1,h'])))
      · exact False.elim (neither v (Or.inr rfl) ((and_on hg ha _ (inp_len _)).mpr (by simp [h,e.1,h'])))
    · have ea := allp a (by simp [h])
      have eb := allp b (by simp [h])
      rcases prev a (by omega) ea.2 with h1 | h1 <;> rcases prev b (by omega) eb.2 with h2 | h2
      · exact False.elim (neither u (Or.inl rfl) ((and_on hg ha _ (inp_len _)).mpr (by simp [h,ea.1,eb.1,h1,h2])))
      · exact ⟨j,Or.inl ⟨g,a,b,hg,ha,h,ea.1,eb.1,(mem_sing ..).mpr h1,(mem_sing ..).mpr h2⟩⟩
      · exact ⟨j,Or.inr ⟨g,a,b,hg,ha,h,ea.1,eb.1,(mem_sing ..).mpr h1,(mem_sing ..).mpr h2⟩⟩
      · exact False.elim (neither v (Or.inr rfl) ((and_on hg ha _ (inp_len _)).mpr (by simp [h,ea.1,eb.1,h1,h2])))
  · obtain ⟨i,hi,hlt,hh⟩ := (or_on hg ho _ (inp_len _)).mp hpair
    rcases prev i (by omega) hh with e | e
    · exact False.elim (neither u (Or.inl rfl) ((or_on hg ho _ (inp_len _)).mpr ⟨i,hi,hlt,e⟩))
    · exact False.elim (neither v (Or.inr rfl) ((or_on hg ho _ (inp_len _)).mpr ⟨i,hi,hlt,e⟩))

theorem star_of {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {C : Circuit}
    (hq : noquad G) (hm : MetaComplexity.Monotone2 C) (hs : sound G C) {j : ℕ}
    (h : ∃ u v : Fin n, birth C j u v) :
    ∃ c : Fin n, ∃ t : ℕ, sing C.gates t ⊆ nb G c ∧
      ∀ u v, birth C j u v → (u = c ∧ v ∈ sing C.gates t) ∨ (v = c ∧ u ∈ sing C.gates t) := by
  classical
  obtain ⟨u,v,g,a,b,hj,ha,hab,ea,eb,hu,hv⟩ := h
  have hc := cross hm hs hj ha hab ea eb
  obtain ⟨i,hi,hsm⟩ := small_operand hq hm hs hj ha
  rw [hab] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · refine ⟨u,b,fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc u hu p hp⟩,?_⟩
    intro x y hx
    obtain ⟨f,i',j',hf,_,he,_,_,hx,hy⟩ := hx
    have ef : f = g := Option.some.inj (hf.symm.trans hj)
    subst f
    simp [hab] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Or.inl ⟨Finset.card_le_one.mp (hsm ea) x hx u hu,hy⟩
  · refine ⟨v,a,fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc p hp v hv).symm⟩,?_⟩
    intro x y hx
    obtain ⟨f,i',j',hf,_,he,_,_,hx,hy⟩ := hx
    have ef : f = g := Option.some.inj (hf.symm.trans hj)
    subst f
    simp [hab] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Or.inr ⟨Finset.card_le_one.mp (hsm eb) y hy v hv,hx⟩

def wideIn {n : ℕ} (gs : List Gate) (S : Finset (Fin n)) : Finset ℕ :=
  (Finset.Ico n (n+gs.length)).filter fun t => 2 ≤ (sing (n := n) gs t).card ∧ sing gs t ⊆ S

theorem leaf_count {n : ℕ} {G : SimpleGraph (Fin n)} {C : Circuit} (hm : MetaComplexity.Monotone2 C)
    (hs : sound G C) (S : Finset (Fin n)) (O : Finset ℕ) (ho : ∀ t ∈ O, sing C.gates t ⊆ S) :
    (O.biUnion (sing (n := n) C.gates)).card ≤ O.card + (wideIn C.gates S).card := by
  classical
  let D := wideIn C.gates S
  let R := fun (z : Fin n × Prop) (t : ℕ) => sing C.gates t ⊆ S → z.1 ∈ sing C.gates t → z.2
  have step (t : ℕ) (ht : t ∈ D) :
      (Pred n C.gates t).card ≤ 2 ∧ (∀ i ∈ Pred n C.gates t, i < t) ∧
        ∀ z, (∀ i ∈ Pred n C.gates t, R z i) → R z t := by
    obtain ⟨hh,hbig,hsub⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hh
    obtain ⟨j,rfl⟩ : ∃ j, t = n+j := ⟨t-n,by omega⟩
    have hj : j < C.gates.length := by omega
    let g := C.gates[j]
    have hg : C.gates[j]? = some g := by simp [g,hj]
    have hg' := mono2_good C hm g (List.mem_of_getElem? hg)
    have ho : g.op = GateOp.or := hg'.1.resolve_left (fun ha => by
      rw [and_empty hs hg ha] at hbig
      simp at hbig)
    have ep : Pred n C.gates (n+j) = g.inputs.toFinset.filter (· < n+j) := by simp [Pred,hg]
    rw [ep]
    refine ⟨(Finset.card_filter_le ..).trans ((List.toFinset_card_le _).trans hg'.2),
      fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
    intro z hz _ hp
    obtain ⟨i,hi,hlt,hv⟩ := (or_on hg ho _ (inp_len _)).mp ((mem_sing ..).mp hp)
    apply hz i (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hlt⟩) _ ((mem_sing ..).mpr hv)
    intro p hp
    exact hsub ((mem_sing ..).mpr ((or_on hg ho _ (inp_len _)).mpr ⟨i,hi,hlt,(mem_sing ..).mp hp⟩))
  obtain ⟨F,hF,hc,_,hr⟩ := cut_cost (Pred n C.gates) D D (fun t ht => by
    simpa [ht] using And.intro (step t ht).1 (step t ht).2.1) R (fun t ht => (step t ht).2.2) O
  let E := F.filter fun t => sing C.gates t ⊆ S
  have hsmall (t : ℕ) (ht : t ∈ E) : (sing (n := n) C.gates t).card ≤ 1 := by
    by_cases h : t < n
    · simp [sing_input _ _ h]
    by_cases h' : t < n+C.gates.length
    · by_contra! big
      exact Finset.disjoint_left.mp hF (Finset.mem_filter.mp ht).1
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,h'⟩,by omega,(Finset.mem_filter.mp ht).2⟩)
    · have e : sing (n := n) C.gates t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := (mem_sing ..).mp hp
        rw [val,W_beyond _ _ _ (by rw [inp_len]; omega)] at hh
        contradiction
      simp [e]
  let L := E.biUnion (sing (n := n) C.gates)
  have hsub : O.biUnion (sing C.gates) ⊆ L := by
    intro p hp
    obtain ⟨t,ht,hm⟩ := Finset.mem_biUnion.mp hp
    exact hr (p,p ∈ L) (fun i hi hs hh => Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩,hh⟩)
      t ht (ho t ht) hm
  calc
    _ ≤ L.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ E, (sing (n := n) C.gates i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ E, 1 := Finset.sum_le_sum hsmall
    _ ≤ F.card := by simpa using Finset.card_filter_le F (fun t => sing C.gates t ⊆ S)
    _ ≤ _ := by simpa [D] using hc

theorem star_count {n : ℕ} (G : SimpleGraph (Fin n)) (C : Circuit) (A B : Finset ℕ)
    (hq : noquad G) (hm : MetaComplexity.Monotone2 C)
    (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true)
    (hs : sound G C) (ha : ∀ j g, C.gates[j]? = some g → g.op = GateOp.and → j ∈ A)
    (hb : ∀ j g, C.gates[j]? = some g → g.op = GateOp.or → ¬ small (n := n) C.gates (n+j) → j ∈ B) :
    G.edgeSet.ncard ≤ A.card + B.card := by
  classical
  let J := A.filter fun j => ∃ u v : Fin n, birth C j u v
  let idx := {j // j ∈ J}
  have own (j : idx) := star_of hq hm hs (Finset.mem_filter.mp j.property).2
  choose center root sub own' using own
  let F := fun c => Finset.univ.filter fun j : idx => center j = c
  let O := fun c => (F c).image root
  let L := fun c => (O c).biUnion (sing (n := n) C.gates)
  let E := fun c : Fin n => (L c).image (fun w => s(c,w))
  have inc : G.edgeFinset ⊆ Finset.univ.biUnion E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro h
      obtain ⟨j,hj⟩ := edge_birth hm he (show G.Adj u v from SimpleGraph.mem_edgeFinset.mp h)
      have hJ : j ∈ J := by
        have ex : ∃ a b : Fin n, birth C j a b := hj.elim (fun e => ⟨u,v,e⟩) (fun e => ⟨v,u,e⟩)
        obtain ⟨_,_,g,_,_,h1,h2,_⟩ := id ex
        exact Finset.mem_filter.mpr ⟨ha j g h1 h2,ex⟩
      let i : idx := ⟨j,hJ⟩
      have make (u v : Fin n) (h : birth C j u v) : s(u,v) ∈ Finset.univ.biUnion E := by
        apply Finset.mem_biUnion.mpr
        refine ⟨center i,Finset.mem_univ _,?_⟩
        have hi : root i ∈ O (center i) := Finset.mem_image.mpr ⟨i,by simp [F],rfl⟩
        rcases own' i u v h with ⟨rfl,hv⟩ | ⟨rfl,hu⟩
        · exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨root i,hi,hv⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨u,Finset.mem_biUnion.mpr ⟨root i,hi,hu⟩,Sym2.eq_swap⟩
      exact hj.elim (make u v) (fun h => Sym2.eq_swap ▸ make v u h)
  have hc (c : Fin n) : (E c).card ≤ (F c).card + (wideIn C.gates (nb G c)).card := by
    apply Finset.card_image_le.trans
    apply (leaf_count hm hs _ _ ?_).trans (Nat.add_le_add_right Finset.card_image_le _)
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have heq := (Finset.mem_filter.mp hi).2
    exact heq ▸ sub i
  have fj : ∑ c, (F c).card ≤ A.card := by
    simp [F, Finset.sum_card_fiberwise_eq_card_filter, idx, J]
    exact Finset.card_filter_le .. 
  let wide := fun c => wideIn C.gates (nb G c)
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint wide := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨big,h1⟩ := (Finset.mem_filter.mp ht).2
    have h2 := (Finset.mem_filter.mp ht').2.2
    have hh := (Finset.card_le_card (Finset.subset_inter h1 h2)).trans (common_narrow hq _ _ hcd)
    omega
  have wb : ∑ c, (wide c).card ≤ B.card := by
    rw [← Finset.card_biUnion hd]
    apply (Finset.card_le_card (t := B.image (n + ·)) _).trans Finset.card_image_le
    intro t ht
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hi,big,_⟩ := Finset.mem_filter.mp hc
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    obtain ⟨j,rfl⟩ : ∃ j, t = n+j := ⟨t-n,by omega⟩
    have hj : j < C.gates.length := by omega
    let g := C.gates[j]
    have hg : C.gates[j]? = some g := by simp [g,hj]
    have hh := (mono2_good C hm g (List.mem_of_getElem? hg)).1
    refine Finset.mem_image.mpr ⟨j,hb j g hg (hh.resolve_left ?_) ?_,rfl⟩
    · intro hop; rw [and_empty hs hg hop] at big; simp at big
    · change ¬ (sing (n := n) C.gates (n+j)).card ≤ 1
      omega
  have hh := (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun c _ => hc c)))
  rw [Finset.sum_add_distrib] at hh
  change ∑ c, (wideIn C.gates (nb G c)).card ≤ B.card at wb
  have eq : G.edgeSet.ncard = G.edgeFinset.card := by rw [← Set.ncard_coe_finset]; simp
  omega

end PEqualNP.Outside.L_meta_1000_aux

theorem PEqualNP.Outside.L_meta_1000 :
∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) (A B D : Finset ℕ), (∀ a b c e : Fin n, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a → a = c ∨ b = e) → (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = true ↔ ∃ u v : Fin n, G.Adj u v ∧ x u = true ∧ x v = true) → (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate) (y : Fin n → Bool), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.and → (C.wires (List.ofFn y)).getD (n + j) false = true → ∃ a1 b1 : Fin n, G.Adj a1 b1 ∧ y a1 = true ∧ y b1 = true) → (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.and → j ∈ A) → (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.or → (∃ u v : Fin n, u ≠ v ∧ (C.wires (List.ofFn (fun i : Fin n => decide (i = u)))).getD (n + j) false = true ∧ (C.wires (List.ofFn (fun i : Fin n => decide (i = v)))).getD (n + j) false = true) → j ∈ B) → (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.or → ¬ (∃ u v : Fin n, u ≠ v ∧ (C.wires (List.ofFn (fun i : Fin n => decide (i = u)))).getD (n + j) false = true ∧ (C.wires (List.ofFn (fun i : Fin n => decide (i = v)))).getD (n + j) false = true) → j ∈ D) → G.edgeSet.ncard + 2 * k ≤ A.card + B.card + 2 * D.card + 2 := by
  intro n k G C A B D hq hk hm he hs ha hb hd
  have hsound : L_meta_1000_aux.sound G C := by
    intro j g hj hop U hu
    have hh := hs j g (L_meta_1000_aux.indic U) hj hop hu
    obtain ⟨a,b,h,ha,hb⟩ := hh
    exact ⟨a,of_decide_eq_true ha,b,of_decide_eq_true hb,h⟩
  have hcost := L_meta_1000_aux.star_count G C A B hq hm he hsound ha (by
    intro j g hj hop hw
    apply hb j g hj hop
    rw [L_meta_1000_aux.small_iff, not_not] at hw
    simpa only [L_meta_1000_aux.val,L_meta_1000_aux.W,L_meta_1000_aux.inp,Finset.mem_singleton,
      PEqualNP.CircuitLowerBounds.Circuit.wires] using hw)
  obtain ⟨T,ht,hc⟩ := L_meta_1000_aux.narrow_cut G C D hm he
    (fun _ _ hj hop => L_meta_1000_aux.small_operand hq hm hsound hj hop) (by
      intro j g hj hop h
      apply hd j g hj hop
      simpa only [L_meta_1000_aux.val,L_meta_1000_aux.W,L_meta_1000_aux.inp,Finset.mem_singleton,
        PEqualNP.CircuitLowerBounds.Circuit.wires] using (L_meta_1000_aux.small_iff ..).mp h)
  have := hk T ht
  omega
