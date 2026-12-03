import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_766_aux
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

theorem cut {β : Type} (pred : ℕ → Finset ℕ) (D : Finset ℕ)
    (hd : ∀ t ∈ D, (pred t).card ≤ 2 ∧ ∀ i ∈ pred t, i < t)
    (R : β → ℕ → Prop) (hr : ∀ t ∈ D, ∀ z, (∀ i ∈ pred t, R z i) → R z t)
    (O : Finset ℕ) :
    ∃ F : Finset ℕ, Disjoint F D ∧ F.card ≤ O.card + D.card ∧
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
    · rw [Finset.card_insert_of_notMem ht]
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

def pool {n : ℕ} (gs : List Gate) (xs : Fin n → List Bool) (S : Finset (Fin n)) : Finset ℕ :=
  (Finset.Ico n (n + gs.length)).filter fun t => 2 ≤ (sig gs xs t).card ∧ sig gs xs t ⊆ S

theorem charge {n : ℕ} (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (xs : Fin n → List Bool) (xl : ∀ p, (xs p).length = n)
    (S : Finset (Fin n)) (K o : ℕ)
    (raw : ∀ t < n, sig gs xs t ⊆ S → (sig gs xs t).card ≤ 1)
    (hos : ∀ p ∈ S, val gs (xs p) o = true)
    (quiet : ∀ U : Finset (Fin n), U.card ≤ K → Disjoint U S →
      ∃ y : List Bool, y.length = n ∧ val gs y o = false ∧
        ∀ u ∈ U, ∀ t, val gs (xs u) t = true → val gs y t = true) :
    min K (S.card - 1) ≤ (pool gs xs S).card := by
  classical
  let D := pool gs xs S
  change min K (S.card - 1) ≤ D.card
  by_contra! bad
  have hk : D.card < K := by omega
  have hd : D.card + 1 < S.card := by omega
  let R := fun (z : Fin n × {l : List Bool // l.length = n}) t =>
    val gs (xs z.1) t = true → val gs z.2.val t = true
  have step (t : ℕ) (ht : t ∈ D) := pred_step n gs hg t (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
  obtain ⟨F, hf, hc, _, hsim⟩ := cut (Pred n gs) D (fun t ht => ⟨(step t ht).1, (step t ht).2.1⟩)
    R (fun t ht z => (step t ht).2.2 _ _ (xl _) z.2.property) {o}
  simp only [Finset.card_singleton] at hc
  have hs (t : ℕ) (ht : t ∈ F) (hsub : sig gs xs t ⊆ S) : (sig gs xs t).card ≤ 1 := by
    by_cases h : t < n
    · exact raw _ h hsub
    by_cases hh : t < n + gs.length
    · by_contra! hbig
      exact Finset.disjoint_left.mp hf ht (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hh⟩, by omega, hsub⟩)
    · have he : sig gs xs t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hval := (Finset.mem_filter.mp hp).2
        change (W gs (xs p)).getD t false = true at hval
        rw [W_beyond _ _ _ (by rw [xl]; omega)] at hval
        contradiction
      simp [he]
  let A := F.filter fun t => sig gs xs t ⊆ S
  let B := F.filter fun t => ¬ sig gs xs t ⊆ S
  let L := A.biUnion (sig gs xs)
  have hl : L.card ≤ F.card := calc
    L.card ≤ ∑ t ∈ A, (sig gs xs t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ A, 1 := Finset.sum_le_sum fun t ht => hs t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
    _ ≤ F.card := by simpa [A] using Finset.card_filter_le F (fun t => sig gs xs t ⊆ S)
  obtain ⟨p, hps, hp⟩ : ∃ p ∈ S, p ∉ L := by
    by_contra! h
    have h' := Finset.card_le_card h
    omega
  have ex (t : {t // t ∈ B}) : ∃ u ∈ sig gs xs t, u ∉ S := by
    have h := (Finset.mem_filter.mp t.property).2
    exact Finset.not_subset.mp h
  choose f hfs hfo using ex
  let U := B.attach.image f
  have hu : U.card ≤ K := calc
    U.card ≤ B.attach.card := Finset.card_image_le
    _ = B.card := Finset.card_attach
    _ ≤ F.card := Finset.card_filter_le .. 
    _ ≤ K := by omega
  have hdis : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact hfo t
  obtain ⟨y, hy, hyf, hym⟩ := quiet U hu hdis
  have hh := hsim (p, ⟨y, hy⟩) (fun t ht hval => by
    by_cases h : sig gs xs t ⊆ S
    · exact False.elim (hp (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩))
    · let j : {t // t ∈ B} := ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
      exact hym (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_attach .., rfl⟩) t (Finset.mem_filter.mp (hfs j)).2)
      o (Finset.mem_singleton_self o) (hos p hps)
  exact Bool.noConfusion (hyf.symm.trans hh)

theorem sum_pool {n m : ℕ} (gs : List Gate) (xs : Fin n → List Bool)
    (S : Fin m → Finset (Fin n)) (Q : Finset (Fin m))
    (h : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (S i ∩ S j).card ≤ 1) :
    ∑ i ∈ Q, (pool gs xs (S i)).card ≤ gs.length := by
  classical
  have hd : (↑Q : Set (Fin m)).PairwiseDisjoint (fun i => pool gs xs (S i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨hbig, h1⟩ := (Finset.mem_filter.mp ht).2
    have h2 := (Finset.mem_filter.mp ht').2.2
    have hc := Finset.card_le_card (Finset.subset_inter h1 h2)
    have := h i hi j hj hij
    omega
  rw [← Finset.card_biUnion hd]
  have hh : Q.biUnion (fun i => pool gs xs (S i)) ⊆ Finset.Ico n (n+gs.length) := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp hi).1
  simpa using Finset.card_le_card hh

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

theorem restricted {n m : ℕ} (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (S : Fin m → Finset (Fin n)) (Q : Finset (Fin m)) (Y : Finset (Fin n)) (K : ℕ)
    (out : Fin m → ℕ) (hpair : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hdis : ∀ i ∈ Q, Disjoint (S i) Y)
    (he : ∀ i ∈ Q, ∀ U : Finset (Fin n), U.card ≤ K →
      val gs (inp (Y ∪ U)) (out i) = decide (∃ p ∈ S i, p ∈ U)) :
    ∑ i ∈ Q, min K ((S i).card - 1) ≤ gs.length := by
  classical
  by_cases hk : K = 0
  · simp [hk]
  let xs := fun p : Fin n => inp (Y ∪ {p})
  apply le_trans _ (sum_pool gs xs S Q hpair)
  apply Finset.sum_le_sum
  intro i hi
  apply charge gs hg xs (fun p => inp_len _) (S i) K (out i)
  · intro t ht hsub
    let v : Fin n := ⟨t, ht⟩
    have hs (p : Fin n) : p ∈ sig gs xs t ↔ v ∈ Y ∨ v = p := by
      unfold sig
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (W gs (inp (Y ∪ {p}))).getD t false = true ↔ _
      rw [W_input _ _ _ (by rw [inp_len]; exact ht), inp_read, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, h⟩
        have : u = v := Fin.ext h
        simpa [this, or_comm] using hu
      · exact fun h => ⟨v, by simpa [or_comm] using h, rfl⟩
    by_cases h : v ∈ Y
    · exact False.elim (Finset.disjoint_left.mp (hdis _ hi) (hsub ((hs v).mpr (Or.inl h))) h)
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      exact ((hs _).mp ha |>.resolve_left h).symm.trans ((hs _).mp hb |>.resolve_left h)
  · intro p hp
    simpa [xs, hp] using he i hi {p} (by simp; omega)
  · intro U hu hU
    refine ⟨inp (Y ∪ U), inp_len _, ?_, ?_⟩
    · rw [he _ hi _ hu, decide_eq_false_iff_not]
      exact fun ⟨p, hp, hp'⟩ => Finset.disjoint_left.mp hU hp' hp
    · intro u hu t
      apply lift_val gs (fun g h => (hg g h).1)
      exact Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr hu)
def ng (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem ng_iff (g : Gate) : ng g = true ↔ g.op = GateOp.not := by cases g with | mk op l => cases op <;> simp [ng]

def good (gs : List Gate) := ∀ g ∈ gs,
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem split_not (gs : List Gate) (h : 0 < gs.countP ng) :
    ∃ a g b, gs = a ++ g :: b ∧ g.op = GateOp.not ∧ a.countP ng = 0 := by
  induction gs with
  | nil => simp at h
  | cons f fs ih =>
    by_cases hf : ng f = true
    · exact ⟨[], f, fs, rfl, (ng_iff f).mp hf, rfl⟩
    · obtain ⟨a,g,b,e,hn,ha⟩ := ih (by simpa [List.countP_cons, hf] using h)
      exact ⟨f :: a, g, b, by simp [e], hn, by simp [hf, ha]⟩

theorem mono_good {gs : List Gate} (h : good gs) (hc : gs.countP ng = 0) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  have hh := (List.countP_eq_zero.mp hc) g hg
  obtain ⟨h1, h2⟩ := h g hg
  exact ⟨h1.imp_right (fun e => e.resolve_right (fun hn => hh ((ng_iff g).mpr hn))), h2⟩

def con (b : Bool) : Gate := ⟨if b then GateOp.and else GateOp.or, []⟩

def atNot (a : List Gate) (g : Gate) (x : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => val a x i)

theorem copy_con (a b : List Gate) (g : Gate) (x : List Bool) (c : Bool)
    (h : atNot a g x = c) : W (a ++ g :: b) x = W (a ++ con c :: b) x := by
  have h' : W (a ++ [g]) x = W (a ++ [con c]) x := by
    rw [W_concat, W_concat]
    change W a x ++ [atNot a g x] = _
    rw [h]
    cases c <;> rfl
  change List.foldl _ x _ = List.foldl _ x _
  rw [show a ++ g :: b = (a ++ [g]) ++ b by simp, show a ++ con c :: b = (a ++ [con c]) ++ b by simp]
  simp only [List.foldl_append]
  apply congrArg (fun w => W b w)
  simpa only [W, List.foldl_append] using h'

theorem not_down {n : ℕ} (a : List Gate) (g : Gate) (hn : g.op = GateOp.not)
    (hm : ∀ g ∈ a, g.op = GateOp.and ∨ g.op = GateOp.or)
    {U V : Finset (Fin n)} (hu : U ⊆ V) (h : atNot a g (inp U) = false) :
    atNot a g (inp V) = false := by
  unfold atNot at *
  rw [hn] at *
  cases he : g.inputs with
  | nil => simp [he, GateOp.eval] at h
  | cons t ts =>
    simp [he, GateOp.eval] at h ⊢
    exact lift_val a hm hu t h

theorem replace_good {a b : List Gate} {g : Gate} (h : good (a ++ g :: b)) (c : Bool) :
    good (a ++ con c :: b) := by
  intro f hf
  simp only [List.mem_append, List.mem_cons] at hf
  rcases hf with hf | rfl | hf
  · exact h _ (by simp [hf])
  · cases c <;> simp [con]
  · exact h _ (by simp [hf])

def bound (m d : ℕ) (kap : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ : ℕ => ℕ → ℕ → ℕ) (fun b K => (m - kap b) * min K (d - 1))
    (fun _ g b K => (List.range (K + 1)).foldr (fun j acc => max acc (min (g (b+j) (K-j)) (g b j))) 0)

theorem fold_le (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ j ∈ l, f j ≤ c) :
    l.foldr (fun j a => max a (f j)) 0 ≤ c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    exact max_le (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h _ List.mem_cons_self)

theorem rec_bound {n m d : ℕ} (S : Fin m → Finset (Fin n)) (kap : ℕ → ℕ)
    (hs : ∀ i, (S i).card = d) (hp : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (hk : ∀ b (Y : Finset (Fin n)), Y.card ≤ b →
      (Finset.univ.filter (fun i => ¬ Disjoint (S i) Y)).card ≤ kap b)
    (s b K : ℕ) (Y : Finset (Fin n)) (gs : List Gate) (out : Fin m → ℕ)
    (hy : Y.card ≤ b) (hg : good gs) (hn : gs.countP ng ≤ s)
    (he : ∀ i, Disjoint (S i) Y → ∀ U : Finset (Fin n), U.card ≤ K →
      val gs (inp (Y ∪ U)) (out i) = decide (∃ p ∈ S i, p ∈ U)) :
    bound m d kap s b K ≤ gs.length := by
  classical
  induction s generalizing b K Y gs with
  | zero =>
    let Q := Finset.univ.filter fun i => Disjoint (S i) Y
    have hb := restricted gs (mono_good hg (by omega)) S Q Y K out
      (fun i _ j _ h => hp i j h) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun i h => he i (Finset.mem_filter.mp h).2)
    simp only [hs, Finset.sum_const, smul_eq_mul] at hb
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => Disjoint (S i) Y)
    have hd : m - kap b ≤ Q.card := by
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      have := hk b Y hy
      dsimp [Q]
      omega
    exact (Nat.mul_le_mul_right _ hd).trans hb
  | succ s ih =>
    apply fold_le
    intro j hj
    have hjk : j ≤ K := by simpa using List.mem_range.mp hj
    by_cases hz : gs.countP ng = 0
    · exact min_le_of_right_le (ih b j Y gs hy hg (by omega) (fun i hi U hu => he i hi U (hu.trans hjk)))
    obtain ⟨a,g,r,rfl,hgnot,ha⟩ := split_not gs (by omega)
    have hm := mono_good (gs := a) (fun f hf => hg f (by simp [hf])) ha
    have hn' (c : Bool) : (a ++ con c :: r).countP ng ≤ s := by
      have hng := (ng_iff g).mpr hgnot
      simp only [List.countP_append, List.countP_cons, hng, ite_true] at hn
      cases c <;> simp [List.countP_append, con, ng] <;> omega
    by_cases hsmall : ∃ V : Finset (Fin n), V.card ≤ j ∧ atNot a g (inp (Y ∪ V)) = false
    · obtain ⟨V,hV,hfalse⟩ := hsmall
      apply min_le_of_left_le
      have H := ih (b+j) (K-j) (Y ∪ V) (a ++ con false :: r)
        ((Finset.card_union_le ..).trans (Nat.add_le_add hy hV)) (replace_good hg _) (hn' _) (by
          intro i hi U hu
          have hu' := (Finset.card_union_le V U)
          have hh := he i (Finset.disjoint_union_right.mp hi).1 (V ∪ U) (by omega)
          have hv := not_down a g hgnot (fun f hf => (hm f hf).1)
            (Finset.subset_union_left (s₁ := Y ∪ V) (s₂ := U)) hfalse
          have e := copy_con a r g _ false hv
          rw [← Finset.union_assoc] at hh
          unfold val at hh ⊢
          rw [← e, hh]
          congr 1
          apply propext
          constructor
          · rintro ⟨p,hp,hp'⟩
            exact ⟨p,hp,(Finset.mem_union.mp hp').resolve_left (Finset.disjoint_left.mp (Finset.disjoint_union_right.mp hi).2 hp)⟩
          · exact fun ⟨p,hp,hp'⟩ => ⟨p,hp,Finset.mem_union_right _ hp'⟩)
      simpa [bound] using H
    · apply min_le_of_right_le
      have H := ih b j Y (a ++ con true :: r) hy (replace_good hg _) (hn' _) (by
        intro i hi U hu
        have hv : atNot a g (inp (Y ∪ U)) = true := by
          cases eq : atNot a g (inp (Y ∪ U)) <;> simp_all
        have e := copy_con a r g _ true hv
        unfold val
        rw [← e]
        exact he i hi U (hu.trans hjk))
      simpa [bound] using H

end PEqualNP.Outside.L_meta_766_aux

theorem PEqualNP.Outside.L_meta_766 :
∀ (n m d : ℕ) (S : Fin m → Finset (Fin n)) (kappa : ℕ → ℕ), ((∀ i : Fin m, (S i).card = d) ∧ (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ 1) ∧ (∀ (b : ℕ) (y : Finset (Fin n)), y.card ≤ b → (Finset.univ.filter (fun w : Fin m => ¬ Disjoint (S w) y)).card ≤ kappa b)) → ∀ (s b K : ℕ) (y : Finset (Fin n)) (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin m → ℕ), y.card ≤ b → (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∃ ι : Fin s → Fin gates.length, ∀ i : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → ∃ j : Fin s, ι j = i) → (∀ (w : Fin m) (x : Fin n → Bool), Disjoint (S w) y → (∀ p ∈ y, x p = true) → (Finset.univ.filter (fun p : Fin n => x p = true ∧ p ∉ y)).card ≤ K → PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out w⟩ (List.ofFn x) = decide (∃ v ∈ S w, x v = true)) → (Nat.rec (motive := fun _ : ℕ => ℕ → ℕ → ℕ) (fun b' K' : ℕ => (m - kappa b') * min K' (d - 1)) (fun (_ : ℕ) (g : ℕ → ℕ → ℕ) (b' K' : ℕ) => (List.range (K' + 1)).foldr (fun (j acc : ℕ) => max acc (min (g (b' + j) (K' - j)) (g b' j))) 0) s b K) ≤ gates.length := by
  classical
  intro n m d S kap hh s b K Y gs out hY hg hn he
  obtain ⟨hs,hpair,hkap⟩ := hh
  obtain ⟨f,hf⟩ := hn
  apply L_meta_766_aux.rec_bound S kap hs hpair hkap s b K Y gs out hY hg
  · have hsub : (Finset.univ.filter fun i : Fin gs.length => L_meta_766_aux.ng (gs.get i) = true) ⊆ Finset.univ.image f := by
      intro i hi
      obtain ⟨j,hj⟩ := hf i ((L_meta_766_aux.ng_iff _).mp (Finset.mem_filter.mp hi).2)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← List.countP_ofFn, List.ofFn_get] at hh
    simpa using hh
  · intro i hi U hu
    let x := fun p : Fin n => decide (p ∈ Y ∪ U)
    have hc : (Finset.univ.filter fun p : Fin n => x p = true ∧ p ∉ Y) ⊆ U := by
      intro p hp
      obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hp).2
      exact (Finset.mem_union.mp (of_decide_eq_true h1)).resolve_left h2
    have h := he i x hi (fun p hp => decide_eq_true (Finset.mem_union_left _ hp))
      ((Finset.card_le_card hc).trans hu)
    change L_meta_766_aux.val gs (L_meta_766_aux.inp (Y ∪ U)) (out i) = _ at h
    rw [h]
    congr 1
    apply propext
    constructor
    · rintro ⟨p,hp,hv⟩
      exact ⟨p,hp,(Finset.mem_union.mp (of_decide_eq_true hv)).resolve_left (Finset.disjoint_left.mp hi hp)⟩
    · exact fun ⟨p,hp,hu⟩ => ⟨p,hp,decide_eq_true (Finset.mem_union_right _ hu)⟩
