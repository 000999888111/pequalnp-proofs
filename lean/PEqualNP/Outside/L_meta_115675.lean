import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115675.P17183

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

def eff (g : Gate) : List ℕ := if isNot g = true then g.inputs.take 1 else g.inputs

def val (n : ℕ) (x : ℕ → Bool) : List Gate → ℕ → Bool
  | [], w => if w < n then x w else false
  | g :: rg, w =>
    if w = n + rg.length then g.op.eval (g.inputs.map (fun i => val n x rg i)) else val n x rg w

def dep (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], T => T.filter (fun i => i < n)
  | g :: rg, T =>
    if n + rg.length ∈ T then
      insert (n + rg.length) (dep n rg (T.erase (n + rg.length) ∪ (eff g).toFinset))
    else dep n rg T

def notW (n : ℕ) : List Gate → Finset ℕ
  | [] => ∅
  | g :: rg => if isNot g = true then insert (n + rg.length) (notW n rg) else notW n rg

theorem notW_range (n : ℕ) (rg : List Gate) : ∀ v ∈ notW n rg, n ≤ v ∧ v < n + rg.length := by
  induction rg with
  | nil => intro v hv; simp [notW] at hv
  | cons g rg ih =>
    intro v hv
    simp only [notW] at hv
    split at hv
    · rcases Finset.mem_insert.mp hv with rfl | h
      · simp
      · have := ih v h
        simp only [List.length_cons]; omega
    · have := ih v hv
      simp only [List.length_cons]; omega

theorem dep_le (n : ℕ) (rg : List Gate) :
    ∀ T : Finset ℕ, ∀ v ∈ dep n rg T, ∃ w ∈ T, v ≤ w ∧ w < n + rg.length := by
  induction rg with
  | nil =>
    intro T v hv
    simp only [dep, Finset.mem_filter] at hv
    exact ⟨v, hv.1, le_refl _, by simpa using hv.2⟩
  | cons g rg ih =>
    intro T v hv
    simp only [dep] at hv
    by_cases h0 : n + rg.length ∈ T
    · rw [ite_eq_left h0] at hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact ⟨_, h0, le_refl _, by simp⟩
      · obtain ⟨w, hw, hvw, hwl⟩ := ih _ v h
        exact ⟨n + rg.length, h0, by omega, by simp⟩
    · rw [ite_eq_right h0] at hv
      obtain ⟨w, hw, hvw, hwl⟩ := ih _ v hv
      exact ⟨w, hw, hvw, by simp only [List.length_cons]; omega⟩

theorem dep_lt (n : ℕ) (rg : List Gate) (T : Finset ℕ) (v : ℕ) (hv : v ∈ dep n rg T) :
    v < n + rg.length := by
  obtain ⟨w, _, h1, h2⟩ := dep_le n rg T v hv
  omega

theorem eval_congr (g : Gate) (f f' : ℕ → Bool) (h : ∀ i ∈ eff g, f i = f' i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map f') := by
  obtain ⟨op, ins⟩ := g
  by_cases hn : isNot ⟨op, ins⟩ = true
  · cases op <;> simp [isNot] at hn
    cases ins with
    | nil => rfl
    | cons a l =>
      have := h a (by simp [eff, isNot])
      simp [GateOp.eval, this]
  · have h' : ins.map f = ins.map f' :=
      List.map_congr_left (fun i hi => h i (by simpa [eff, hn] using hi))
    show op.eval (ins.map f) = op.eval (ins.map f')
    rw [h']

theorem val_congr (n : ℕ) (x y : ℕ → Bool) (rg : List Gate) :
    ∀ T : Finset ℕ, (∀ i ∈ dep n rg T, i < n → x i = y i) →
      ∀ w ∈ T, val n x rg w = val n y rg w := by
  induction rg with
  | nil =>
    intro T h w hw
    simp only [val]
    by_cases hlt : w < n
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact h w (by simp [dep, hw, hlt]) hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  | cons g rg ih =>
    intro T h w hw
    simp only [dep] at h
    by_cases h0 : n + rg.length ∈ T
    · rw [ite_eq_left h0] at h
      have ih' := ih (T.erase (n + rg.length) ∪ (eff g).toFinset)
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simp only [val]
      by_cases hw0 : w = n + rg.length
      · rw [ite_eq_left hw0, ite_eq_left hw0]
        exact eval_congr g _ _ (fun i hi => ih' i (by simp [hi]))
      · rw [ite_eq_right hw0, ite_eq_right hw0]
        exact ih' w (by simp [hw, hw0])
    · rw [ite_eq_right h0] at h
      have hw0 : w ≠ n + rg.length := fun e => h0 (e ▸ hw)
      simp only [val, ite_eq_right hw0]
      exact ih T h w hw

theorem eval_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (f f' : ℕ → Bool)
    (h : ∀ i ∈ g.inputs, f i = true → f' i = true) :
    g.op.eval (g.inputs.map f) = true → g.op.eval (g.inputs.map f') = true := by
  obtain ⟨op, ins⟩ := g
  simp only at hop h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    intro H i hi
    exact h i hi (H i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    rintro ⟨i, hi, H⟩
    exact ⟨i, hi, h i hi H⟩

theorem isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [isNot]

theorem val_mono (n : ℕ) (x y : ℕ → Bool) (hxy : ∀ i, x i = true → y i = true) (rg : List Gate)
    (hops : ∀ g ∈ rg, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∀ T : Finset ℕ, (∀ v ∈ dep n rg T, v ∈ notW n rg → val n x rg v = val n y rg v) →
      ∀ w ∈ T, val n x rg w = true → val n y rg w = true := by
  induction rg with
  | nil =>
    intro T _ w _
    simp only [val]
    by_cases hlt : w < n
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact hxy w
    · rw [ite_eq_right hlt, ite_eq_right hlt]; exact id
  | cons g rg ih =>
    intro T H w hw
    have ih := ih (fun g' hg' => hops g' (List.mem_cons_of_mem _ hg'))
    have hg := hops g (by simp)
    have hsub : ∀ v, v ∈ notW n rg → v ∈ notW n (g :: rg) := by
      intro v hv
      simp only [notW]
      split
      · exact Finset.mem_insert_of_mem hv
      · exact hv
    by_cases h0 : n + rg.length ∈ T
    · have hD : dep n (g :: rg) T
          = insert (n + rg.length) (dep n rg (T.erase (n + rg.length) ∪ (eff g).toFinset)) := by
        simp only [dep, ite_eq_left h0]
      have ih' := ih (T.erase (n + rg.length) ∪ (eff g).toFinset) (fun v hv hv' => by
        have hlt := dep_lt n rg _ v hv
        have e := H v (by rw [hD]; exact Finset.mem_insert_of_mem hv) (hsub v hv')
        simpa only [val, ite_eq_right (Nat.ne_of_lt hlt)] using e)
      by_cases hw0 : w = n + rg.length
      · subst hw0
        rcases hg with hg | hg | hg
        · simp only [val, ite_true]
          refine eval_mono g (Or.inl hg) _ _ (fun i hi => ih' i ?_)
          have : isNot g = false := by
            cases h : isNot g
            · rfl
            · rw [isNot_iff, hg] at h; cases h
          simp [eff, this, hi]
        · simp only [val, ite_true]
          refine eval_mono g (Or.inr hg) _ _ (fun i hi => ih' i ?_)
          have : isNot g = false := by
            cases h : isNot g
            · rfl
            · rw [isNot_iff, hg] at h; cases h
          simp [eff, this, hi]
        · have e := H (n + rg.length) (by rw [hD]; exact Finset.mem_insert_self _ _)
            (by simp [notW, (isNot_iff g).mpr hg])
          rw [e]; exact id
      · simp only [val, ite_eq_right hw0]
        exact ih' w (by simp [hw, hw0])
    · have hD : dep n (g :: rg) T = dep n rg T := by simp only [dep, ite_eq_right h0]
      have hw0 : w ≠ n + rg.length := fun e => h0 (e ▸ hw)
      simp only [val, ite_eq_right hw0]
      refine ih T (fun v hv hv' => ?_) w hw
      have hlt := dep_lt n rg _ v hv
      have e := H v (by rw [hD]; exact hv) (hsub v hv')
      simpa only [val, ite_eq_right (Nat.ne_of_lt hlt)] using e

theorem getD_snoc (L : List Bool) (a : Bool) (w : ℕ) :
    (L ++ [a]).getD w false = if w = L.length then a else L.getD w false := by
  rcases lt_trichotomy w L.length with h | h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h, Nat.ne_of_lt h]
  · subst h; simp [List.getD_eq_getElem?_getD]
  · have h1 : ¬ w = L.length := by omega
    have h2 : L.length ≤ w := by omega
    have h3 : (L ++ [a]).length ≤ w := by simp; omega
    simp [List.getD_eq_getElem?_getD, h1, List.getElem?_eq_none h2, List.getElem?_eq_none h3]

def pt (a b : ℕ) : ℕ → Bool := fun i => decide (i = a) || decide (i = b)

theorem oneEach_getD (N : ℕ) (u v : Fin N) :
    (fun i => (oneEach u v).getD i false) = pt u.val (N + v.val) := by
  funext i
  unfold oneEach pt
  by_cases h : i < N
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    have h1 : i ≠ N + v.val := by omega
    simp [h, h1, Fin.ext_iff]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
    have h1 : i ≠ u.val := by have := u.isLt; omega
    by_cases h2 : i - N < N
    · simp [h2, h1, Fin.ext_iff]; omega
    · have h3 : i ≠ N + v.val := by have := v.isLt; omega
      simp [h2, h1, h3]

theorem cnt (N : ℕ) (D : Finset ℕ) (f : Fin N → ℕ) (hf : Function.Injective f)
    (h : ∀ a a' : Fin N, f a ∉ D → f a' ∉ D → a = a') :
    N ≤ ((Finset.univ.image f) ∩ D).card + 1 := by
  have h1 : (Finset.univ.image f).card = N := by
    rw [Finset.card_image_of_injective _ hf]; simp
  have h2 : ((Finset.univ.image f) \ D).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hi hj
    obtain ⟨⟨a, rfl⟩, ha⟩ := hi
    obtain ⟨⟨b, rfl⟩, hb⟩ := hj
    rw [h a b ha hb]
  have h3 := Finset.card_sdiff_add_card_inter (Finset.univ.image f) D
  omega

theorem cnt0 (N : ℕ) (D : Finset ℕ) (f : Fin N → ℕ) (hf : Function.Injective f)
    (h : ∀ a : Fin N, f a ∈ D) :
    N ≤ ((Finset.univ.image f) ∩ D).card := by
  have h1 : (Finset.univ.image f).card = N := by
    rw [Finset.card_image_of_injective _ hf]; simp
  have h2 : (Finset.univ.image f) ∩ D = Finset.univ.image f := by
    rw [Finset.inter_eq_left]
    intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨a, rfl⟩ := hi
    exact h a
  rw [h2, h1]

theorem supp_ge (N : ℕ) (D : Finset ℕ) :
    ((Finset.univ.image (fun a : Fin N => a.val)) ∩ D).card
      + ((Finset.univ.image (fun a : Fin N => N + a.val)) ∩ D).card
      ≤ (D.filter (fun i => i < N + N)).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter] at hi ⊢
    rcases hi with ⟨⟨a, rfl⟩, h⟩ | ⟨⟨a, rfl⟩, h⟩
    · exact ⟨h, by have := a.isLt; omega⟩
    · exact ⟨h, by have := a.isLt; omega⟩
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hi hj
    obtain ⟨⟨a, rfl⟩, _⟩ := hi
    obtain ⟨⟨b, hb⟩, _⟩ := hj
    have := a.isLt
    omega

theorem dep_count (n : ℕ) (rg : List Gate) (hfan : ∀ g ∈ rg, g.inputs.length ≤ 2) :
    ∀ T : Finset ℕ, ((dep n rg T).filter (fun i => i < n)).card + (dep n rg T ∩ notW n rg).card
      ≤ T.card + ((dep n rg T).filter (fun i => n ≤ i)).card := by
  induction rg with
  | nil =>
    intro T
    simp only [dep, notW, Finset.inter_empty, Finset.card_empty, Nat.add_zero]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Nat.le_add_right _ _))
  | cons g rg ih =>
    intro T
    have ih := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have hg := hfan g (by simp)
    have hnotN : n + rg.length ∉ notW n rg := fun h => by
      have := (notW_range n rg _ h).2
      omega
    by_cases h0 : n + rg.length ∈ T
    · have hD : dep n (g :: rg) T
          = insert (n + rg.length) (dep n rg (T.erase (n + rg.length) ∪ (eff g).toFinset)) := by
        simp only [dep, ite_eq_left h0]
      have ihT := ih (T.erase (n + rg.length) ∪ (eff g).toFinset)
      have hT'card : (T.erase (n + rg.length) ∪ (eff g).toFinset).card + 1
          ≤ T.card + (eff g).length := by
        have h1 := Finset.card_union_le (T.erase (n + rg.length)) (eff g).toFinset
        have h2 := Finset.card_erase_of_mem h0
        have h3 := List.toFinset_card_le (eff g)
        have h4 : 0 < T.card := Finset.card_pos.mpr ⟨_, h0⟩
        omega
      generalize T.erase (n + rg.length) ∪ (eff g).toFinset = T' at hD ihT hT'card
      have hnot0 : n + rg.length ∉ dep n rg T' := fun h => by
        have := dep_lt n rg _ _ h
        omega
      have e1 : (insert (n + rg.length) (dep n rg T')).filter (fun i => i < n)
          = (dep n rg T').filter (fun i => i < n) := by
        rw [Finset.filter_insert, ite_eq_right (by omega)]
      have e2 : ((insert (n + rg.length) (dep n rg T')).filter (fun i => n ≤ i)).card
          = ((dep n rg T').filter (fun i => n ≤ i)).card + 1 := by
        rw [Finset.filter_insert, ite_eq_left (by omega),
          Finset.card_insert_of_notMem (by simp [hnot0])]
      rw [hD, e1, e2]
      by_cases hn : isNot g = true
      · have e3 : notW n (g :: rg) = insert (n + rg.length) (notW n rg) := by
          simp only [notW, ite_eq_left hn]
        have e4 : (insert (n + rg.length) (dep n rg T')
            ∩ insert (n + rg.length) (notW n rg)).card = (dep n rg T' ∩ notW n rg).card + 1 := by
          rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem (by simp [hnot0])]
        have e5 : (eff g).length ≤ 1 := by
          simp only [eff, ite_eq_left hn, List.length_take]
          omega
        rw [e3, e4]
        omega
      · have e3 : notW n (g :: rg) = notW n rg := by
          simp only [notW, ite_eq_right hn]
        have e4 : insert (n + rg.length) (dep n rg T') ∩ notW n rg
            = dep n rg T' ∩ notW n rg := by
          rw [Finset.insert_inter_of_notMem hnotN]
        have e5 : (eff g).length ≤ 2 := by
          simp only [eff, ite_eq_right hn]
          exact hg
        rw [e3, e4]
        omega
    · have hD : dep n (g :: rg) T = dep n rg T := by simp only [dep, ite_eq_right h0]
      have e : dep n rg T ∩ notW n (g :: rg) = dep n rg T ∩ notW n rg := by
        ext v
        simp only [Finset.mem_inter, notW]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          split at h2
          · rcases Finset.mem_insert.mp h2 with rfl | h
            · exact absurd (dep_lt n rg _ _ h1) (by omega)
            · exact h
          · exact h2
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          split
          · exact Finset.mem_insert_of_mem h2
          · exact h2
      rw [hD, e]
      exact ih T

theorem cone_le (n : ℕ) (rg : List Gate) (T : Finset ℕ) :
    ((dep n rg T).filter (fun i => n ≤ i)).card ≤ rg.length := by
  have h : (dep n rg T).filter (fun i => n ≤ i) ⊆ Finset.Ico n (n + rg.length) := by
    intro i hi
    simp only [Finset.mem_filter] at hi
    have := dep_lt n rg T i hi.1
    simp only [Finset.mem_Ico]
    omega
  have h2 := Finset.card_le_card h
  simp only [Nat.card_Ico] at h2
  omega

theorem wires_val (n : ℕ) (X : List Bool) (hX : X.length = n) (rg : List Gate) :
    (rg.reverse.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      X).length = n + rg.length ∧
    ∀ w, (rg.reverse.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      X).getD w false = val n (fun i => X.getD i false) rg w := by
  induction rg with
  | nil =>
    refine ⟨by simpa using hX, fun w => ?_⟩
    simp only [List.reverse_nil, List.foldl_nil, val]
    by_cases h : w < n
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact List.getD_eq_default _ _ (by omega)
  | cons g rg ih =>
    obtain ⟨ihl, ihv⟩ := ih
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil, ihl]; omega,
      fun w => ?_⟩
    rw [getD_snoc, ihl]
    simp only [val, ihv]

theorem eval_val (C : Circuit) (X : List Bool) :
    C.eval X = val X.length (fun i => X.getD i false) C.gates.reverse C.output := by
  have h := (wires_val X.length X rfl C.gates.reverse).2 C.output
  rw [List.reverse_reverse] at h
  exact h

theorem rep_val (N : ℕ) (A : Fin N → Fin N → Bool) (C : Circuit) (hR : Represents A C)
    (u v : Fin N) : val (N + N) (pt u.val (N + v.val)) C.gates.reverse C.output = A u v := by
  have h := hR u v
  rw [eval_val, oneEach_getD] at h
  have hl : (oneEach u v).length = N + N := by simp [oneEach]
  rw [hl] at h
  exact h

theorem key (n : ℕ) (rg : List Gate)
    (hops : ∀ g ∈ rg, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) (o : ℕ)
    (x1 x0 x2 : ℕ → Bool)
    (h1 : ∀ i ∈ dep n rg {o}, i < n → x1 i = x0 i)
    (h2 : ∀ i, x0 i = true → x2 i = true)
    (h3 : ∀ v ∈ dep n rg {o}, v ∈ notW n rg → val n x0 rg v = val n x2 rg v) :
    val n x1 rg o = true → val n x2 rg o = true := by
  intro h
  rw [val_congr n x1 x0 rg {o} h1 o (Finset.mem_singleton_self o)] at h
  exact val_mono n x0 x2 h2 rg hops {o} h3 o (Finset.mem_singleton_self o) h

theorem dep_mono (n : ℕ) (rg : List Gate) :
    ∀ T T' : Finset ℕ, T ⊆ T' → dep n rg T ⊆ dep n rg T' := by
  induction rg with
  | nil =>
    intro T T' h
    simp only [dep]
    exact Finset.filter_subset_filter _ h
  | cons g rg ih =>
    intro T T' h
    simp only [dep]
    by_cases h0 : n + rg.length ∈ T
    · rw [ite_eq_left h0, ite_eq_left (h h0)]
      exact Finset.insert_subset_insert _
        (ih _ _ (Finset.union_subset_union (Finset.erase_subset_erase _ h) (Finset.Subset.refl _)))
    · rw [ite_eq_right h0]
      by_cases h0' : n + rg.length ∈ T'
      · rw [ite_eq_left h0']
        refine (ih _ _ ?_).trans (Finset.subset_insert _ _)
        intro i hi
        have : i ≠ n + rg.length := fun e => h0 (e ▸ hi)
        simp [this, h hi]
      · rw [ite_eq_right h0']
        exact ih _ _ h

theorem dep_self (n : ℕ) (rg : List Gate) :
    ∀ T : Finset ℕ, ∀ w ∈ T, w < n + rg.length → w ∈ dep n rg T := by
  induction rg with
  | nil =>
    intro T w hw hlt
    simp only [dep, Finset.mem_filter]
    exact ⟨hw, by simpa using hlt⟩
  | cons g rg ih =>
    intro T w hw hlt
    simp only [List.length_cons] at hlt
    simp only [dep]
    by_cases h0 : n + rg.length ∈ T
    · rw [ite_eq_left h0]
      by_cases hw0 : w = n + rg.length
      · rw [hw0]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih _ w (by simp [hw, hw0]) (by omega))
    · rw [ite_eq_right h0]
      have hw0 : w ≠ n + rg.length := fun e => h0 (e ▸ hw)
      exact ih T w hw (by omega)

theorem dep_trans (n : ℕ) (rg : List Gate) :
    ∀ T : Finset ℕ, ∀ v ∈ dep n rg T, dep n rg {v} ⊆ dep n rg T := by
  induction rg with
  | nil =>
    intro T v hv
    simp only [dep, Finset.mem_filter] at hv ⊢
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
    obtain ⟨rfl, hi⟩ := hi
    exact ⟨hv.1, hi⟩
  | cons g rg ih =>
    intro T v hv
    simp only [dep] at hv ⊢
    by_cases h0 : n + rg.length ∈ T
    · rw [ite_eq_left h0] at hv ⊢
      rcases Finset.mem_insert.mp hv with rfl | h
      · rw [ite_eq_left (Finset.mem_singleton_self _)]
        refine Finset.insert_subset_insert _ (dep_mono n rg _ _ ?_)
        exact Finset.union_subset_union (by simp) (Finset.Subset.refl _)
      · have hlt := dep_lt n rg _ _ h
        have hne : n + rg.length ∉ ({v} : Finset ℕ) := by
          simp only [Finset.mem_singleton]
          omega
        rw [ite_eq_right hne]
        exact (ih _ v h).trans (Finset.subset_insert _ _)
    · rw [ite_eq_right h0] at hv ⊢
      have hlt := dep_lt n rg _ _ hv
      have hne : n + rg.length ∉ ({v} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      rw [ite_eq_right hne]
      exact ih _ v hv

theorem val_anti (n : ℕ) (x y : ℕ → Bool) (hxy : ∀ i, x i = true → y i = true) (rg : List Gate)
    (hops : ∀ g ∈ rg, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    ∀ j ∈ notW n rg, (∀ v ∈ dep n rg {j}, v ∈ notW n rg → v = j) →
      val n y rg j = true → val n x rg j = true := by
  induction rg with
  | nil =>
    intro j hj
    simp [notW] at hj
  | cons g rg ih =>
    intro j hj H
    have ih := ih (fun g' hg' => hops g' (List.mem_cons_of_mem _ hg'))
    have hsub : ∀ v, v ∈ notW n rg → v ∈ notW n (g :: rg) := by
      intro v hv
      simp only [notW]
      split
      · exact Finset.mem_insert_of_mem hv
      · exact hv
    by_cases hj0 : j = n + rg.length
    · subst hj0
      have hD : dep n (g :: rg) {n + rg.length}
          = insert (n + rg.length) (dep n rg
            (({n + rg.length} : Finset ℕ).erase (n + rg.length) ∪ (eff g).toFinset)) := by
        simp only [dep, ite_eq_left (Finset.mem_singleton_self _)]
      have hgn : isNot g = true := by
        by_contra hgn
        simp only [notW, ite_eq_right hgn] at hj
        have := (notW_range n rg _ hj).2
        omega
      have hm := val_mono n x y hxy rg (fun g' hg' => hops g' (List.mem_cons_of_mem _ hg'))
        (({n + rg.length} : Finset ℕ).erase (n + rg.length) ∪ (eff g).toFinset)
        (fun v hv hv' => by
          have hlt := dep_lt n rg _ v hv
          have := H v (by rw [hD]; exact Finset.mem_insert_of_mem hv) (hsub v hv')
          omega)
      have hop := (isNot_iff g).mp hgn
      obtain ⟨op, ins⟩ := g
      simp only at hop
      subst hop
      simp only [val, ite_true]
      cases ins with
      | nil => simp [GateOp.eval]
      | cons a l =>
        have ha := hm a (by simp [eff, isNot])
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        intro h
        cases hx : val n x rg a
        · rfl
        · rw [ha hx] at h
          exact h
    · have hj' : j ∈ notW n rg := by
        simp only [notW] at hj
        split at hj
        · rcases Finset.mem_insert.mp hj with h | h
          · exact absurd h hj0
          · exact h
        · exact hj
      have hlt := (notW_range n rg j hj').2
      have hne : n + rg.length ∉ ({j} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      have hD : dep n (g :: rg) {j} = dep n rg {j} := by simp only [dep, ite_eq_right hne]
      simp only [val, ite_eq_right hj0]
      exact ih j hj' (fun v hv hv' => H v (by rw [hD]; exact hv) (hsub v hv'))

theorem exists_ne (N : ℕ) (hN : 2 ≤ N) (a : Fin N) : ∃ u : Fin N, u ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp only at e; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp only at e; omega⟩

theorem main_thm : ∀ (N : ℕ), 2 ≤ N → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents (fun u v : Fin N => decide (u = v)) C → 2 * N - 1 ≤ C.size := by
  intro N hN C hC hR
  have hval : ∀ u v : Fin N, val (N + N) (pt u.val (N + v.val)) C.gates.reverse C.output
      = decide (u = v) := rep_val N _ C hR
  have hops : ∀ g ∈ C.gates.reverse, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have := (hC g (List.mem_reverse.mp hg)).1
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hfan : ∀ g ∈ C.gates.reverse, g.inputs.length ≤ 2 :=
    fun g hg => (hC g (List.mem_reverse.mp hg)).2
  have hsize : C.gates.reverse.length = C.size := by simp [Circuit.size]
  generalize C.gates.reverse = rg at hval hops hfan hsize
  generalize C.output = o at hval
  have hF2 := dep_count (N + N) rg hfan {o}
  have hcone := cone_le (N + N) rg {o}
  have hsupp := supp_ge N (dep (N + N) rg {o})
  rw [Finset.card_singleton] at hF2
  have hinj1 : Function.Injective (fun a : Fin N => a.val) := fun a b h => Fin.ext h
  have hinj2 : Function.Injective (fun a : Fin N => N + a.val) :=
    fun a b h => Fin.ext (by simpa using h)
  have hrowD : ∀ a a' : Fin N, a.val ∉ dep (N + N) rg {o} → a'.val ∉ dep (N + N) rg {o}
      → a = a' := by
    intro a a' ha ha'
    by_contra hne
    have e : val (N + N) (pt a.val (N + a.val)) rg o
        = val (N + N) (pt a'.val (N + a.val)) rg o := by
      refine val_congr _ _ _ rg {o} (fun i hi _ => ?_) o (Finset.mem_singleton_self o)
      have h1 : i ≠ a.val := fun e => ha (e ▸ hi)
      have h2 : i ≠ a'.val := fun e => ha' (e ▸ hi)
      simp [pt, h1, h2]
    rw [hval, hval] at e
    simp [Ne.symm hne] at e
  have hcolD : ∀ b b' : Fin N, N + b.val ∉ dep (N + N) rg {o} → N + b'.val ∉ dep (N + N) rg {o}
      → b = b' := by
    intro b b' hb hb'
    by_contra hne
    have e : val (N + N) (pt b.val (N + b.val)) rg o
        = val (N + N) (pt b.val (N + b'.val)) rg o := by
      refine val_congr _ _ _ rg {o} (fun i hi _ => ?_) o (Finset.mem_singleton_self o)
      have h1 : i ≠ N + b.val := fun e => hb (e ▸ hi)
      have h2 : i ≠ N + b'.val := fun e => hb' (e ▸ hi)
      simp [pt, h1, h2]
    rw [hval, hval] at e
    simp [hne] at e
  by_cases hnn : dep (N + N) rg {o} ∩ notW (N + N) rg = ∅
  · have hnot : ∀ w ∈ dep (N + N) rg {o}, w ∈ notW (N + N) rg → ∀ (x0 x2 : ℕ → Bool),
        val (N + N) x0 rg w = val (N + N) x2 rg w := by
      intro w hw hw'
      have : w ∈ dep (N + N) rg {o} ∩ notW (N + N) rg := Finset.mem_inter.mpr ⟨hw, hw'⟩
      rw [hnn] at this
      simp at this
    have hallr : ∀ a : Fin N, a.val ∈ dep (N + N) rg {o} := by
      intro a
      by_contra ha
      obtain ⟨u, hu⟩ := exists_ne N hN a
      have hk := key (N + N) rg hops o (pt a.val (N + a.val)) (pt (N + a.val) (N + a.val))
        (pt u.val (N + a.val))
        (fun i hi _ => by
          have h1 : i ≠ a.val := fun e => ha (e ▸ hi)
          simp [pt, h1])
        (fun i => by
          simp only [pt, Bool.or_self, Bool.or_eq_true]
          exact fun h => Or.inr h)
        (fun w hw hw' => hnot w hw hw' _ _)
      rw [hval, hval] at hk
      simp [hu] at hk
    have hallc : ∀ b : Fin N, N + b.val ∈ dep (N + N) rg {o} := by
      intro b
      by_contra hb
      obtain ⟨v, hv⟩ := exists_ne N hN b
      have hk := key (N + N) rg hops o (pt b.val (N + b.val)) (pt b.val b.val)
        (pt b.val (N + v.val))
        (fun i hi _ => by
          have h1 : i ≠ N + b.val := fun e => hb (e ▸ hi)
          simp [pt, h1])
        (fun i => by
          simp only [pt, Bool.or_self, Bool.or_eq_true]
          exact fun h => Or.inl h)
        (fun w hw hw' => hnot w hw hw' _ _)
      rw [hval, hval] at hk
      simp [Ne.symm hv] at hk
    have hr := cnt0 N _ _ hinj1 hallr
    have hc := cnt0 N _ _ hinj2 hallc
    rw [hnn, Finset.card_empty] at hF2
    omega
  · have hr := cnt N _ _ hinj1 hrowD
    have hc := cnt N _ _ hinj2 hcolD
    by_cases h2 : 2 ≤ (dep (N + N) rg {o} ∩ notW (N + N) rg).card
    · omega
    · have h1 : (dep (N + N) rg {o} ∩ notW (N + N) rg).card = 1 := by
        have hpos : 0 < (dep (N + N) rg {o} ∩ notW (N + N) rg).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hnn)
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hjm : j ∈ dep (N + N) rg {o} ∩ notW (N + N) rg := by
        rw [hj]
        exact Finset.mem_singleton_self j
      have hjD : j ∈ dep (N + N) rg {o} := (Finset.mem_inter.mp hjm).1
      have hjN : j ∈ notW (N + N) rg := (Finset.mem_inter.mp hjm).2
      have honly : ∀ v ∈ dep (N + N) rg {o}, v ∈ notW (N + N) rg → v = j := by
        intro v hv hv'
        have : v ∈ dep (N + N) rg {o} ∩ notW (N + N) rg := Finset.mem_inter.mpr ⟨hv, hv'⟩
        rw [hj] at this
        exact Finset.mem_singleton.mp this
      by_cases hallr : ∀ a : Fin N, a.val ∈ dep (N + N) rg {o}
      · have hr0 := cnt0 N _ _ hinj1 hallr
        omega
      by_cases hallc : ∀ b : Fin N, N + b.val ∈ dep (N + N) rg {o}
      · have hc0 := cnt0 N _ _ hinj2 hallc
        omega
      obtain ⟨a, ha⟩ := not_forall.mp hallr
      obtain ⟨b, hb⟩ := not_forall.mp hallc
      have hrj : ∀ u : Fin N, u ≠ a → u.val ∈ dep (N + N) rg {j} := by
        intro u hu
        by_contra hu'
        have hk := key (N + N) rg hops o (pt a.val (N + a.val)) (pt (N + a.val) (N + a.val))
          (pt u.val (N + a.val))
          (fun i hi _ => by
            have h1 : i ≠ a.val := fun e => ha (e ▸ hi)
            simp [pt, h1])
          (fun i => by
            simp only [pt, Bool.or_self, Bool.or_eq_true]
            exact fun h => Or.inr h)
          (fun w hw hw' => by
            rw [honly w hw hw']
            refine val_congr _ _ _ rg {j} (fun i hi _ => ?_) j (Finset.mem_singleton_self j)
            have h1 : i ≠ u.val := fun e => hu' (e ▸ hi)
            simp [pt, h1])
        rw [hval, hval] at hk
        simp [hu] at hk
      have hcj : ∀ v : Fin N, v ≠ b → N + v.val ∈ dep (N + N) rg {j} := by
        intro v hv
        by_contra hv'
        have hk := key (N + N) rg hops o (pt b.val (N + b.val)) (pt b.val b.val)
          (pt b.val (N + v.val))
          (fun i hi _ => by
            have h1 : i ≠ N + b.val := fun e => hb (e ▸ hi)
            simp [pt, h1])
          (fun i => by
            simp only [pt, Bool.or_self, Bool.or_eq_true]
            exact fun h => Or.inl h)
          (fun w hw hw' => by
            rw [honly w hw hw']
            refine val_congr _ _ _ rg {j} (fun i hi _ => ?_) j (Finset.mem_singleton_self j)
            have h1 : i ≠ N + v.val := fun e => hv' (e ▸ hi)
            simp [pt, h1])
        rw [hval, hval] at hk
        simp [Ne.symm hv] at hk
      have hrj' := cnt N (dep (N + N) rg {j}) _ hinj1 (fun u u' hu hu' => by
        have e1 : u = a := by
          by_contra h
          exact hu (hrj u h)
        have e2 : u' = a := by
          by_contra h
          exact hu' (hrj u' h)
        rw [e1, e2])
      have hcj' := cnt N (dep (N + N) rg {j}) _ hinj2 (fun v v' hv hv' => by
        have e1 : v = b := by
          by_contra h
          exact hv (hcj v h)
        have e2 : v' = b := by
          by_contra h
          exact hv' (hcj v' h)
        rw [e1, e2])
      have hsuppj := supp_ge N (dep (N + N) rg {j})
      have hF2j := dep_count (N + N) rg hfan {j}
      rw [Finset.card_singleton] at hF2j
      have hjr := notW_range (N + N) rg j hjN
      have hjj : j ∈ dep (N + N) rg {j} :=
        dep_self (N + N) rg {j} j (Finset.mem_singleton_self j) hjr.2
      have hnj : 0 < (dep (N + N) rg {j} ∩ notW (N + N) rg).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjj, hjN⟩⟩
      have hsubD : dep (N + N) rg {j} ⊆ dep (N + N) rg {o} := dep_trans (N + N) rg {o} j hjD
      by_cases hoj : o = j
      · subst hoj
        obtain ⟨u, hu⟩ := exists_ne N hN a
        have hanti := val_anti (N + N) (pt (N + u.val) (N + u.val)) (pt u.val (N + u.val))
          (fun i => by
            simp only [pt, Bool.or_self, Bool.or_eq_true]
            exact fun h => Or.inr h) rg hops o hjN honly
        rw [hval] at hanti
        have e : val (N + N) (pt a.val (N + u.val)) rg o
            = val (N + N) (pt (N + u.val) (N + u.val)) rg o := by
          refine val_congr _ _ _ rg {o} (fun i hi _ => ?_) o (Finset.mem_singleton_self o)
          have h1 : i ≠ a.val := fun e => ha (e ▸ hi)
          simp [pt, h1]
        rw [hval, hanti (by simp)] at e
        simp [Ne.symm hu] at e
      · obtain ⟨w, hw, hjw, hwl⟩ := dep_le (N + N) rg {o} j hjD
        have hwo := Finset.mem_singleton.mp hw
        rw [hwo] at hjw hwl
        have hoD : o ∈ dep (N + N) rg {o} :=
          dep_self (N + N) rg {o} o (Finset.mem_singleton_self o) hwl
        have hoj' : o ∉ dep (N + N) rg {j} := by
          intro h
          obtain ⟨w', hw', h1, _⟩ := dep_le (N + N) rg {j} o h
          have hwj := Finset.mem_singleton.mp hw'
          rw [hwj] at h1
          omega
        have hlt : ((dep (N + N) rg {j}).filter (fun i => N + N ≤ i)).card + 1
            ≤ ((dep (N + N) rg {o}).filter (fun i => N + N ≤ i)).card := by
          rw [← Finset.card_insert_of_notMem (a := o) (by simp [hoj'])]
          apply Finset.card_le_card
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | h
          · simp only [Finset.mem_filter]
            exact ⟨hoD, by omega⟩
          · simp only [Finset.mem_filter] at h ⊢
            exact ⟨hsubD h.1, h.2⟩
        omega

end PEqualNP.Outside.L_meta_115675.P17183

namespace PEqualNP.Outside.L_meta_115675

theorem P17183.final : ∀ (N : ℕ), 2 ≤ N → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents (fun u v : Fin N => decide (u = v)) C → 2 * N - 1 ≤ C.size := by
  exact PEqualNP.Outside.L_meta_115675.P17183.main_thm

end PEqualNP.Outside.L_meta_115675

namespace PEqualNP.Outside.L_meta_115675.P23955

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

theorem opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

theorem opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

theorem val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

theorem val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

theorem andOrOnly_of_monotone2 {C : Circuit} (h : Monotone2 C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := by
  intro g hg
  have h1 := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact h1

theorem andOrOnly_of_isAO2 {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := h.1

theorem monotone2_len {C : Circuit} (h : Monotone2 C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length ≤ 2 := (h g hg).2

theorem isAO2_len {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length = 2 := h.2.2 g hg

theorem isAO2_rb {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) {i : ℕ} (hi : i ∈ (gateAt C j).inputs) : i < n + j :=
  h.2.1 j hj i hi

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

theorem circuitFun_mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (h : circuitFun n C x = true) : circuitFun n C y = true :=
  mono n C hAO x y hxy C.output h

theorem and_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) &&
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

theorem or_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) ||
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

def tr {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)

theorem tr_lt {n : ℕ} (z y : Fin n → Bool) (hzy : ∀ i, z i = true → y i = true) (hne : z ≠ y) :
    (tr z).card < (tr y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hzy i hi
  · intro heq
    apply hne
    funext i
    have h : i ∈ tr z ↔ i ∈ tr y := by rw [heq]
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem exists_min {n : ℕ} (F : (Fin n → Bool) → Bool) (x : Fin n → Bool) (hx : F x = true) :
    ∃ y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧ F y = true ∧
      ∀ z : Fin n → Bool, (∀ i, z i = true → y i = true) → z ≠ y → F z = false := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun y => F y = true ∧ ∀ i, y i = true → x i = true)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S (fun y => (tr y).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  refine ⟨y, hyS.2, hyS.1, ?_⟩
  intro z hzy hne
  cases hz : F z
  · rfl
  · exfalso
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, fun i hi => hyS.2 i (hzy i hi)⟩
    have h1 := hmin z hzS
    have h2 := tr_lt z y hzy hne
    omega

def pt (n m a b : ℕ) : Fin (n + m) → Bool := fun k => decide (k.val = a) || decide (k.val = b)

theorem oneEach_pt (n m : ℕ) (u : Fin n) (v : Fin m) :
    PEqualNP.Represents.oneEach u v = List.ofFn (pt n m u.val (n + v.val)) := by
  rw [List.ofFn_add]
  unfold PEqualNP.Represents.oneEach
  have hu := u.isLt
  have hv := v.isLt
  congr 1
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.val_castAdd, Fin.coe_castLE]
    omega
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.coe_natAdd]
    omega

theorem oe_getD (n m : ℕ) (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ (k = u.val ∨ k = n + v.val) := by
  rw [oneEach_pt]
  have hu := u.isLt
  have hv := v.isLt
  by_cases hk : k < n + m
  · rw [ofFn_getD _ k hk]
    simp [pt]
  · rw [ofFn_getD_ge _ k (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    omega

theorem oe_len (n m : ℕ) (u : Fin n) (v : Fin m) :
    (PEqualNP.Represents.oneEach u v).length = n + m := by
  rw [oneEach_pt, List.length_ofFn]

def fr {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) : Option (Fin k) :=
  (List.finRange k).find? (fun a => (f a).val == w)

theorem fr_some {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) (a : Fin k) (h : fr f w = some a) :
    (f a).val = w := by
  have := List.find?_some h
  simpa using this

theorem fr_none {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) (h : fr f w = none) (a : Fin k) :
    (f a).val ≠ w := by
  have := List.find?_eq_none.1 h a (List.mem_finRange a)
  simpa using this

def sgm (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) : ℕ :=
  if w < n then (fr f w).elim D (fun a => a.val)
  else if w < n + m then (fr g (w - n)).elim D (fun b => n' + b.val)
  else w - (n + m) + (n' + m')

def Cs (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun t => ⟨t.op, t.inputs.map (sgm n m n' m' (n' + m' + C.gates.length) f g)⟩),
    sgm n m n' m' (n' + m' + C.gates.length) f g C.output⟩

theorem Cs_len (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) :
    (Cs n m n' m' f g C).gates.length = C.gates.length := by
  simp [Cs]

theorem Cs_gateAt (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) (j : ℕ) :
    gateAt (Cs n m n' m' f g C) j = ⟨(gateAt C j).op,
      (gateAt C j).inputs.map (sgm n m n' m' (n' + m' + C.gates.length) f g)⟩ := by
  unfold gateAt Cs
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C.gates[j]? <;> rfl

theorem sgm_in (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) (hw : w < n + m) :
    sgm n m n' m' D f g w < n' + m' ∨ sgm n m n' m' D f g w = D := by
  unfold sgm
  split_ifs with h1 h2
  · cases fr f w with
    | none => exact Or.inr rfl
    | some a => left; have := a.isLt; simp only [Option.elim]; omega
  · cases fr g (w - n) with
    | none => exact Or.inr rfl
    | some b => left; have := b.isLt; simp only [Option.elim]; omega

theorem sgm_ge (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) (hw : n + m ≤ w) :
    sgm n m n' m' D f g w = w - (n + m) + (n' + m') := by
  unfold sgm
  rw [if_neg (by omega), if_neg (by omega)]

theorem main_aux : ∀ (n m n' m' : ℕ) (A : Fin n → Fin m → Bool) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : PEqualNP.CircuitLowerBounds.Circuit), Function.Injective f → Function.Injective g → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧ C'.size ≤ C.size ∧ PEqualNP.Represents.Represents (fun (u : Fin n') (v : Fin m') => A (f u) (g v)) C' := by
  intro n m n' m' A f g C hf hg hF hrep
  refine ⟨Cs n m n' m' f g C, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Cs, List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    exact ⟨(hF t0 ht0).1, by simp only [List.length_map]; exact (hF t0 ht0).2⟩
  · show (Cs n m n' m' f g C).gates.length ≤ C.gates.length
    rw [Cs_len]
  · intro u v
    have hu := u.isLt
    have hv := v.isLt
    have hfu := (f u).isLt
    have hgv := (g v).isLt
    have hx' := oe_len n' m' u v
    have hx := oe_len n m (f u) (g v)
    have hdead : val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v) (n' + m' + C.gates.length) = false :=
      val_ge hx' (by rw [Cs_len])
    have hin : ∀ w, w < n + m →
        val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
          (sgm n m n' m' (n' + m' + C.gates.length) f g w) =
        (PEqualNP.Represents.oneEach (f u) (g v)).getD w false := by
      intro w hw
      unfold sgm
      by_cases h1 : w < n
      · rw [if_pos h1]
        cases hr : fr f w with
        | none =>
          simp only [Option.elim]
          rw [hdead]
          symm
          rw [← Bool.not_eq_true, oe_getD]
          have := fr_none f w hr u
          omega
        | some a =>
          simp only [Option.elim]
          have ha := fr_some f w a hr
          have hal := a.isLt
          rw [val_input hx' (by omega), Bool.eq_iff_iff, oe_getD, oe_getD]
          constructor
          · rintro (h | h)
            · left
              rw [← ha, show a = u from Fin.ext h]
            · omega
          · rintro (h | h)
            · left
              have e : f a = f u := Fin.ext (by omega)
              rw [hf e]
            · omega
      · rw [if_neg h1, if_pos hw]
        cases hr : fr g (w - n) with
        | none =>
          simp only [Option.elim]
          rw [hdead]
          symm
          rw [← Bool.not_eq_true, oe_getD]
          have := fr_none g (w - n) hr v
          omega
        | some b =>
          simp only [Option.elim]
          have hb := fr_some g (w - n) b hr
          have hbl := b.isLt
          rw [val_input hx' (by omega), Bool.eq_iff_iff, oe_getD, oe_getD]
          constructor
          · rintro (h | h)
            · omega
            · right
              have e : b = v := Fin.ext (by omega)
              rw [e] at hb
              omega
          · rintro (h | h)
            · omega
            · right
              have e : g b = g v := Fin.ext (by omega)
              rw [hg e]
    have key : ∀ w, val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
        (sgm n m n' m' (n' + m' + C.gates.length) f g w) =
        val C (PEqualNP.Represents.oneEach (f u) (g v)) w := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        by_cases hw : w < n + m
        · rw [hin w hw, val_input hx hw]
        · obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
          rw [sgm_ge _ _ _ _ _ f g _ (by omega), show n + m + j - (n + m) + (n' + m') = n' + m' + j by omega]
          by_cases hj : j < C.gates.length
          · rw [val_gate hx' (by rw [Cs_len]; exact hj), val_gate hx hj, Cs_gateAt]
            simp only [List.map_map]
            congr 1
            apply List.map_congr_left
            intro w hw
            simp only [Function.comp_apply]
            by_cases hw2 : w < n + m + j
            · rw [if_pos hw2, ← ih w hw2]
              by_cases hs : sgm n m n' m' (n' + m' + C.gates.length) f g w < n' + m' + j
              · rw [if_pos hs]
              · rw [if_neg hs]
                have hwN : w < n + m := by
                  by_contra hc
                  rw [sgm_ge _ _ _ _ _ f g _ (by omega)] at hs
                  omega
                rcases sgm_in n m n' m' (n' + m' + C.gates.length) f g w hwN with h | h
                · omega
                · rw [h, hdead]
            · rw [if_neg hw2, if_neg (by rw [sgm_ge _ _ _ _ _ f g _ (by omega)]; omega)]
          · rw [val_ge hx' (by rw [Cs_len]; omega), val_ge hx (by omega)]
    show val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
      (sgm n m n' m' (n' + m' + C.gates.length) f g C.output) = _
    rw [key]
    exact hrep (f u) (g v)

end PEqualNP.Outside.L_meta_115675.P23955

namespace PEqualNP.Outside.L_meta_115675

theorem P23955.final : ∀ (n m n' m' : ℕ) (A : Fin n → Fin m → Bool) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : PEqualNP.CircuitLowerBounds.Circuit), Function.Injective f → Function.Injective g → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧ C'.size ≤ C.size ∧ PEqualNP.Represents.Represents (fun (u : Fin n') (v : Fin m') => A (f u) (g v)) C' :=
  PEqualNP.Outside.L_meta_115675.P23955.main_aux

end PEqualNP.Outside.L_meta_115675

namespace PEqualNP.Outside.L_meta_115675

namespace F2Elim
open PEqualNP.CircuitLowerBounds
open Classical

inductive T (ι : Type) : Type
  | leaf : ι → T ι
  | const : Bool → T ι
  | not : T ι → T ι
  | bin : Bool → T ι → T ι → T ι

namespace T
variable {ι : Type}

def eval (e : ι → Bool) : T ι → Bool
  | leaf i => e i
  | const b => b
  | not a => !(eval e a)
  | bin o a b => if o then (eval e a && eval e b) else (eval e a || eval e b)

noncomputable def gates : T ι → Finset (T ι)
  | leaf _ => ∅
  | const _ => ∅
  | not a => insert (not a) (gates a)
  | bin o a b => insert (bin o a b) (gates a ∪ gates b)

noncomputable def size (t : T ι) : ℕ := (gates t).card

def leaves [DecidableEq ι] : T ι → Finset ι
  | leaf i => {i}
  | const _ => ∅
  | not a => leaves a
  | bin _ a b => leaves a ∪ leaves b

def mkNot : T ι → T ι
  | const b => const (!b)
  | a => not a

noncomputable def mkBin (o : Bool) (a b : T ι) : T ι :=
  if a = const (!o) ∨ b = const (!o) then const (!o)
  else if a = const o then b
  else if b = const o then a
  else if a = b then a
  else bin o a b

noncomputable def simp : T ι → T ι
  | leaf i => leaf i
  | const b => const b
  | not a => mkNot (simp a)
  | bin o a b => mkBin o (simp a) (simp b)

def restrict [DecidableEq ι] (i : ι) : T ι → T ι
  | leaf j => if j = i then const false else leaf j
  | const b => const b
  | not a => not (restrict i a)
  | bin o a b => bin o (restrict i a) (restrict i b)

theorem eval_mkNot (e : ι → Bool) (a : T ι) : (mkNot a).eval e = !(a.eval e) := by
  cases a <;> simp [mkNot, eval]

theorem eval_mkBin (e : ι → Bool) (o : Bool) (a b : T ι) :
    (mkBin o a b).eval e = (bin o a b).eval e := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h | h <;> subst h <;> cases o <;> simp [eval]
  · subst h2; cases o <;> simp [eval]
  · subst h3; cases o <;> simp [eval]
  · subst h4; cases o <;> simp [eval]
  · rfl

theorem eval_simp (e : ι → Bool) (t : T ι) : (simp t).eval e = t.eval e := by
  induction t with
  | leaf i => rfl
  | const b => rfl
  | not a ih => simp [simp, eval_mkNot, eval, ih]
  | bin o a b iha ihb => simp [simp, eval_mkBin, eval, iha, ihb]

theorem gates_mkNot (a : T ι) : gates (mkNot a) ⊆ insert (mkNot a) (gates a) := by
  cases a <;> simp [mkNot, gates]

theorem gates_mkBin (o : Bool) (a b : T ι) :
    gates (mkBin o a b) ⊆ insert (mkBin o a b) (gates a ∪ gates b) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · simp [gates]
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · simp [gates]

theorem gates_simp (t : T ι) : ∀ g ∈ gates (simp t), ∃ h ∈ gates t, simp h = g := by
  induction t with
  | leaf i => simp [simp, gates]
  | const b => simp [simp, gates]
  | not a ih =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkNot _ hg) with h | h
    · exact ⟨not a, by simp [gates], by simp [simp, h]⟩
    · obtain ⟨k, hk, hk'⟩ := ih g h
      exact ⟨k, by simp [gates, hk], hk'⟩
  | bin o a b iha ihb =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hg) with h | h
    · exact ⟨bin o a b, by simp [gates], by simp [simp, h]⟩
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨k, hk, hk'⟩ := iha g h
        exact ⟨k, by simp [gates, hk], hk'⟩
      · obtain ⟨k, hk, hk'⟩ := ihb g h
        exact ⟨k, by simp [gates, hk], hk'⟩

theorem size_simp (t : T ι) : (simp t).size ≤ t.size := by
  unfold size
  calc (gates (simp t)).card ≤ ((gates t).image simp).card := by
        apply Finset.card_le_card
        intro g hg
        obtain ⟨h, hh, rfl⟩ := gates_simp t g hg
        exact Finset.mem_image_of_mem _ hh
    _ ≤ (gates t).card := Finset.card_image_le

def children : T ι → List (T ι)
  | not a => [a]
  | bin _ a b => [a, b]
  | _ => []

theorem self_mem_gates_not (a : T ι) : not a ∈ gates (not a) := by simp [gates]

theorem self_mem_gates_bin (o : Bool) (a b : T ι) : bin o a b ∈ gates (bin o a b) := by simp [gates]

theorem gates_eq_empty (t : T ι) (h : gates t = ∅) : (∃ i, t = leaf i) ∨ ∃ b, t = const b := by
  cases t with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | const b => exact Or.inr ⟨b, rfl⟩
  | not a => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_not a))
  | bin o a b => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_bin o a b))

theorem leaf_not_mem_gates (t : T ι) (i : ι) : leaf i ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem const_not_mem_gates (t : T ι) (c : Bool) : const c ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem self_mem_gates (t : T ι) (h : t ∈ gates t ∨ gates t ≠ ∅) : t ∈ gates t := by
  cases t with
  | leaf i => rcases h with h | h <;> simp [gates] at h
  | const b => rcases h with h | h <;> simp [gates] at h
  | not a => exact self_mem_gates_not a
  | bin o a b => exact self_mem_gates_bin o a b

theorem gates_child {c g : T ι} (h : c ∈ children g) : gates c ⊆ gates g := by
  cases g with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    subst h
    exact Finset.subset_insert _ _
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst h
    · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem gates_trans {g : T ι} : ∀ {t : T ι}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · exact (ih h).trans (Finset.subset_insert _ _)
  | bin o a b iha ihb =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · rcases Finset.mem_union.mp h with h | h
      · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

theorem child_ne {c g : T ι} (h : c ∈ children g) : c ≠ g := by
  intro e
  subst e
  cases c with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    have := congrArg sizeOf h
    simp at this
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · have := congrArg sizeOf h
      simp at this
      omega
    · have := congrArg sizeOf h
      simp at this

theorem exists_parent {g : T ι} : ∀ {t : T ι}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ children p := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · by_cases ha : g = a
      · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := ih h ha
        exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · rcases Finset.mem_union.mp h with h | h
      · by_cases ha : g = a
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
        · obtain ⟨p, hp, hc⟩ := iha h ha
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
      · by_cases hb : g = b
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
        · obtain ⟨p, hp, hc⟩ := ihb h hb
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem mkNot_cases (a : T ι) :
    (∃ c, a = const c ∧ mkNot a = const (!c)) ∨ (mkNot a = not a ∧ ∀ c, a ≠ const c) := by
  cases a <;> simp [mkNot]

theorem mkBin_cases (o : Bool) (a b : T ι) :
    mkBin o a b = const (!o) ∨ mkBin o a b = a ∨ mkBin o a b = b ∨
      (mkBin o a b = bin o a b ∧ a ≠ b ∧ (∀ c, a ≠ const c) ∧ ∀ c, b ≠ const c) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, h4, ?_, ?_⟩))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h2 (by rw [hco])
      · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h3 (by rw [hco])
      · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_left (o c : Bool) (b : T ι) :
    mkBin o (const c) b = const (!o) ∨ mkBin o (const c) b = b := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
  · exact Or.inr h4
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_right (o c : Bool) (a : T ι) :
    mkBin o a (const c) = const (!o) ∨ mkBin o a (const c) = a := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · by_cases hco : c = o
    · exact Or.inr (by rw [h2, hco])
    · exact absurd (Or.inr (by cases c <;> cases o <;> simp_all)) h1
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h3 (by rw [hco])
    · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem gates_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (Z : Finset (T ι)) (hZ : ∀ g ∈ Z, ∃ c ∈ children g, ∃ b, F c = const b) :
    ∀ t : T ι, gates (F t) ⊆ (gates t \ Z).image F := by
  intro t
  induction t with
  | leaf i => rw [hl]; exact Finset.empty_subset _
  | const c => rw [hc]; exact Finset.empty_subset _
  | not a ih =>
    have mono : (gates a \ Z).image F ⊆ (gates (not a) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
    intro x hx
    rw [hn] at hx
    rcases Finset.mem_insert.mp (gates_mkNot _ hx) with h | h
    · by_cases hz : not a ∈ Z
      · obtain ⟨c, hcm, b, hcb⟩ := hZ _ hz
        simp only [children, List.mem_singleton] at hcm
        subst hcm
        rw [hcb] at hx
        simp [mkNot, gates] at hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a, hz⟩,
          by rw [hn, h]⟩
    · exact mono (ih h)
  | bin o a b iha ihb =>
    have monoa : (gates a \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
    have monob : (gates b \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
    intro x hx
    rw [hb] at hx
    by_cases hz : bin o a b ∈ Z
    · obtain ⟨c, hcm, c', hcb⟩ := hZ _ hz
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with hcm | hcm <;> subst hcm
      · rw [hcb] at hx
        rcases mkBin_const_left o c' (F b) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monob (ihb hx)
      · rw [hcb] at hx
        rcases mkBin_const_right o c' (F a) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monoa (iha hx)
    · rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hx) with h | h
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b, hz⟩,
          by rw [hb, h]⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact monoa (iha h)
        · exact monob (ihb h)

theorem size_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (t : T ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, F c = const b) :
    (F t).size + Z.card ≤ t.size := by
  have h1 := Finset.card_le_card (gates_hom F hn hb hl hc Z (fun g hg => (hZ g hg).2) t)
  have h2 : ((gates t \ Z).image F).card ≤ (gates t \ Z).card := Finset.card_image_le
  have h3 : (gates t \ Z).card = (gates t).card - Z.card :=
    Finset.card_sdiff_of_subset (fun g hg => (hZ g hg).1)
  have h4 : Z.card ≤ (gates t).card := Finset.card_le_card (fun g hg => (hZ g hg).1)
  unfold size
  omega

def Norm (t : T ι) : Prop :=
  ∀ g ∈ gates t, (∀ c ∈ children g, ∀ b, c ≠ const b) ∧ ∀ o a, g ≠ bin o a a

theorem norm_simp (t : T ι) : Norm (simp t) := by
  induction t with
  | leaf i => intro g hg; simp [simp, gates] at hg
  | const b => intro g hg; simp [simp, gates] at hg
  | not a ih =>
    intro g hg
    simp only [simp] at hg
    rcases mkNot_cases (simp a) with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hg; simp [gates] at hg
    · rw [h1] at hg
      rcases Finset.mem_insert.mp hg with h | h
      · subst h
        refine ⟨?_, by intro o a' h; cases h⟩
        intro c hc b
        simp only [children, List.mem_singleton] at hc
        subst hc
        exact h2 b
      · exact ih g h
  | bin o a b iha ihb =>
    intro g hg
    simp only [simp] at hg
    rcases mkBin_cases o (simp a) (simp b) with h | h | h | ⟨h, hne, hca, hcb⟩
    · rw [h] at hg; simp [gates] at hg
    · rw [h] at hg; exact iha g hg
    · rw [h] at hg; exact ihb g hg
    · rw [h] at hg
      rcases Finset.mem_insert.mp hg with h' | h'
      · subst h'
        refine ⟨?_, ?_⟩
        · intro c hc b'
          simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc | hc <;> subst hc
          · exact hca b'
          · exact hcb b'
        · intro o' a' h''
          injection h'' with _ e1 e2
          exact hne (e1.trans e2.symm)
      · rcases Finset.mem_union.mp h' with h' | h'
        · exact iha g h'
        · exact ihb g h'

theorem exists_low (t : T ι) (h : gates t ≠ ∅) :
    ∃ g ∈ gates t, ∀ c ∈ children g, gates c = ∅ := by
  induction t with
  | leaf i => simp [gates] at h
  | const b => simp [gates] at h
  | not a ih =>
    by_cases ha : gates a = ∅
    · exact ⟨not a, self_mem_gates_not a, by simpa [children] using ha⟩
    · obtain ⟨g, hg, hc⟩ := ih ha
      exact ⟨g, Finset.mem_insert_of_mem hg, hc⟩
  | bin o a b iha ihb =>
    by_cases ha : gates a = ∅
    · by_cases hb : gates b = ∅
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha, hb]⟩
      · obtain ⟨g, hg, hc⟩ := ihb hb
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_right _ hg), hc⟩
    · obtain ⟨g, hg, hc⟩ := iha ha
      exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_left _ hg), hc⟩

theorem exists_bottom (t : T ι) (hn : Norm t) (hs : 0 < t.size) :
    ∃ g ∈ gates t, (∃ i, g = not (leaf i)) ∨ ∃ o i j, i ≠ j ∧ g = bin o (leaf i) (leaf j) := by
  have hne : gates t ≠ ∅ := by
    intro h
    simp [size, h] at hs
  obtain ⟨g, hg, hc⟩ := exists_low t hne
  have hN := hn g hg
  have key : ∀ c ∈ children g, ∃ i, c = leaf i := by
    intro c hcm
    rcases gates_eq_empty c (hc c hcm) with h | ⟨b, h⟩
    · exact h
    · exact absurd h (hN.1 c hcm b)
  refine ⟨g, hg, ?_⟩
  cases g with
  | leaf i => exact absurd hg (leaf_not_mem_gates t i)
  | const b => exact absurd hg (const_not_mem_gates t b)
  | not a =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    exact Or.inl ⟨i, by rw [hi]⟩
  | bin o a b =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    obtain ⟨j, hj⟩ := key b (by simp [children])
    subst hi
    subst hj
    refine Or.inr ⟨o, i, j, ?_, rfl⟩
    intro hij
    subst hij
    exact hN.2 o (leaf i) rfl

section dec
variable [DecidableEq ι]

theorem eval_congr (t : T ι) (e e' : ι → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    t.eval e = t.eval e' := by
  induction t with
  | leaf i => exact h i (by simp [leaves])
  | const b => rfl
  | not a ih => simp only [eval]; rw [ih h]
  | bin o a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

theorem leaves_mkNot (a : T ι) : leaves (mkNot a) = leaves a := by
  cases a <;> simp [mkNot, leaves]

theorem leaves_mkBin (o : Bool) (a b : T ι) : leaves (mkBin o a b) ⊆ leaves a ∪ leaves b := by
  rcases mkBin_cases o a b with h | h | h | ⟨h, -⟩ <;> rw [h]
  · simp [leaves]
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right
  · simp [leaves]

theorem leaves_simp (t : T ι) : leaves (simp t) ⊆ leaves t := by
  induction t with
  | leaf i => simp [simp]
  | const b => simp [simp]
  | not a ih => simpa [simp, leaves_mkNot, leaves] using ih
  | bin o a b iha ihb =>
    simp only [simp, leaves]
    exact (leaves_mkBin o _ _).trans (Finset.union_subset_union iha ihb)

theorem eval_restrict (i : ι) (e : ι → Bool) (hi : e i = false) (t : T ι) :
    (restrict i t).eval e = t.eval e := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · subst h; simp [eval, hi]
    · rfl
  | const b => rfl
  | not a ih => simp [restrict, eval, ih]
  | bin o a b iha ihb => simp [restrict, eval, iha, ihb]

theorem leaves_restrict (i : ι) (t : T ι) : leaves (restrict i t) ⊆ (leaves t).erase i := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · simp [leaves]
    · simp [leaves, h]
  | const b => simp [restrict, leaves]
  | not a ih => simpa [restrict, leaves] using ih
  | bin o a b iha ihb =>
    simp only [restrict, leaves]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := Finset.mem_erase.mp (iha hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
    · have := Finset.mem_erase.mp (ihb hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩

noncomputable def kill (i : ι) (t : T ι) : T ι := simp (restrict i t)

theorem kill_spec (t : T ι) (i : ι) : Norm (kill i t) ∧ leaves (kill i t) ⊆ (leaves t).erase i ∧
    ∀ e : ι → Bool, e i = false → (kill i t).eval e = t.eval e :=
  ⟨norm_simp _, (leaves_simp _).trans (leaves_restrict i t),
    fun e he => (eval_simp e _).trans (eval_restrict i e he t)⟩

theorem kill_count (t : T ι) (i : ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, kill i c = const b) :
    (kill i t).size + Z.card ≤ t.size := by
  apply size_hom (kill i) (fun a => rfl) (fun o a b => rfl) _ (fun c => by simp [kill, restrict, simp, gates]) t Z hZ
  intro j
  simp only [kill, restrict]
  split_ifs <;> simp [simp, gates]

theorem kill_leaf (i : ι) : kill i (leaf i : T ι) = const false := by
  simp [kill, restrict, simp]

noncomputable def readers (t : T ι) (i : ι) : Finset (T ι) :=
  (gates t).filter (fun g => leaf i ∈ children g)

theorem kill_readers (t : T ι) (i : ι) : (kill i t).size + (readers t i).card ≤ t.size := by
  apply kill_count
  intro g hg
  have := Finset.mem_filter.mp hg
  exact ⟨this.1, leaf i, this.2, false, kill_leaf i⟩

theorem kill_and_not (t : T ι) (i : ι) (g : T ι) (hg : g ∈ gates t) (hne : g ≠ t)
    (hgi : g = not (leaf i) ∨ ∃ c, g = bin true (leaf i) c ∨ g = bin true c (leaf i)) :
    (kill i t).size + 2 ≤ t.size := by
  obtain ⟨p, hp, hc⟩ := exists_parent hg hne
  have hgp : g ≠ p := child_ne hc
  have hkg : ∃ b, kill i g = const b := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h
    · exact ⟨true, by simp [kill, restrict, simp, mkNot]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
  have hgc : leaf i ∈ children g := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h <;> simp [children]
  have := kill_count t i {g, p} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst h; exact ⟨hg, leaf i, hgc, false, kill_leaf i⟩
    · rw [Finset.mem_singleton.mp h]
      obtain ⟨b, hb⟩ := hkg
      exact ⟨hp, g, hc, b, hb⟩)
  rw [Finset.card_pair hgp] at this
  exact this

end dec

noncomputable def repl (g z : T ι) : T ι → T ι
  | leaf i => if leaf i = g then z else leaf i
  | const b => if const b = g then z else const b
  | not a => if not a = g then z else not (repl g z a)
  | bin o a b => if bin o a b = g then z else bin o (repl g z a) (repl g z b)

theorem gates_repl (g z : T ι) (hz : gates z = ∅) :
    ∀ t : T ι, gates (repl g z t) ⊆ (gates t \ {g}).image (repl g z) := by
  intro t
  induction t with
  | leaf i => simp only [repl]; split_ifs <;> simp [hz, gates]
  | const b => simp only [repl]; split_ifs <;> simp [hz, gates]
  | not a ih =>
    by_cases h : not a = g
    · simp [repl, h, hz]
    · have mono : (gates a \ {g}).image (repl g z) ⊆ (gates (not a) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
      have e : repl g z (not a) = not (repl g z a) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a,
          by simpa using h⟩, by rw [e, hx]⟩
      · exact mono (ih hx)
  | bin o a b iha ihb =>
    by_cases h : bin o a b = g
    · simp [repl, h, hz]
    · have monoa : (gates a \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
      have monob : (gates b \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
      have e : repl g z (bin o a b) = bin o (repl g z a) (repl g z b) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b,
          by simpa using h⟩, by rw [e, hx]⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact monoa (iha hx)
        · exact monob (ihb hx)

theorem size_repl (t g z : T ι) (hg : g ∈ gates t) (hz : gates z = ∅) :
    (repl g z t).size + 1 ≤ t.size := by
  have h1 := Finset.card_le_card (gates_repl g z hz t)
  have h2 : ((gates t \ {g}).image (repl g z)).card ≤ (gates t \ {g}).card := Finset.card_image_le
  have h3 : (gates t \ {g}).card = (gates t).card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton]
  have h4 : 0 < (gates t).card := Finset.card_pos.mpr ⟨g, hg⟩
  unfold size
  omega

theorem eval_repl (g z : T ι) (e : ι → Bool) (h : z.eval e = g.eval e) (t : T ι) :
    (repl g z t).eval e = t.eval e := by
  induction t with
  | leaf i =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | const b =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | not a ih =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, ih]
  | bin o a b iha ihb =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, iha, ihb]

theorem children_length (g : T ι) : (children g).length ≤ 2 := by
  cases g <;> simp [children]

section dec2
variable [DecidableEq ι]

theorem leaves_repl (g z : T ι) (t : T ι) : ∀ i ∈ leaves (repl g z t),
    i ∈ leaves z ∨ t = leaf i ∨ ∃ p ∈ gates t, p ≠ g ∧ leaf i ∈ children p := by
  induction t with
  | leaf j =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_singleton] at hi
      exact Or.inr (Or.inl (by rw [hi]))
  | const b =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp [leaves] at hi
  | not a ih =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves] at hi
      rcases ih i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨not a, self_mem_gates_not a, h, by simp [children, h1]⟩)
      · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpg, hc⟩)
  | bin o a b iha ihb =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_union] at hi
      rcases hi with hi | hi
      · rcases iha i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hpg, hc⟩)
      · rcases ihb i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hpg, hc⟩)

theorem or_only (t : T ι) (a b : ι) (hg : bin false (leaf a) (leaf b) ∈ gates t)
    (ha : ∀ p ∈ gates t, leaf a ∈ children p → p = bin false (leaf a) (leaf b))
    (hb : ∀ p ∈ gates t, leaf b ∈ children p → p = bin false (leaf a) (leaf b))
    (e e' : ι → Bool) (h : ∀ k, k ≠ a → k ≠ b → e k = e' k) (hab : (e a || e b) = (e' a || e' b)) :
    t.eval e = t.eval e' := by
  have key : ∀ s : T ι, (s ∈ gates t ∨ gates s = ∅) →
      s = leaf a ∨ s = leaf b ∨ s.eval e = s.eval e' := by
    intro s
    induction s with
    | leaf k =>
      intro _
      by_cases h1 : k = a
      · exact Or.inl (by rw [h1])
      · by_cases h2 : k = b
        · exact Or.inr (Or.inl (by rw [h2]))
        · exact Or.inr (Or.inr (h k h1 h2))
    | const c => intro _; exact Or.inr (Or.inr rfl)
    | not c ih =>
      intro hs
      have hs' : not c ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_not c))
      have hc : c ∈ gates t ∨ gates c = ∅ := by
        by_cases hce : gates c = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem (self_mem_gates c (Or.inr hce))))
      refine Or.inr (Or.inr ?_)
      rcases ih hc with h1 | h1 | h1
      · have := ha _ hs' (by simp [children, h1]); cases this
      · have := hb _ hs' (by simp [children, h1]); cases this
      · simp [eval, h1]
    | bin o c1 c2 ih1 ih2 =>
      intro hs
      have hs' : bin o c1 c2 ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_bin o c1 c2))
      have hc1 : c1 ∈ gates t ∨ gates c1 = ∅ := by
        by_cases hce : gates c1 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (self_mem_gates c1 (Or.inr hce)))))
      have hc2 : c2 ∈ gates t ∨ gates c2 = ∅ := by
        by_cases hce : gates c2 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (self_mem_gates c2 (Or.inr hce)))))
      refine Or.inr (Or.inr ?_)
      by_cases hsg : bin o c1 c2 = bin false (leaf a) (leaf b)
      · rw [hsg]; simpa [eval] using hab
      · rcases ih1 hc1 with h1 | h1 | h1
        · exact absurd (ha _ hs' (by simp [children, h1])) hsg
        · exact absurd (hb _ hs' (by simp [children, h1])) hsg
        · rcases ih2 hc2 with h2 | h2 | h2
          · exact absurd (ha _ hs' (by simp [children, h2])) hsg
          · exact absurd (hb _ hs' (by simp [children, h2])) hsg
          · simp [eval, h1, h2]
  have ht : t ∈ gates t := self_mem_gates t (Or.inr (Finset.ne_empty_of_mem hg))
  rcases key t (Or.inl ht) with h1 | h1 | h1
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · exact h1

theorem leaf_parent (i : ι) : ∀ t : T ι, i ∈ leaves t → t ≠ leaf i →
    ∃ p ∈ gates t, leaf i ∈ children p := by
  intro t
  induction t with
  | leaf j =>
    intro hi hne
    simp only [leaves, Finset.mem_singleton] at hi
    exact absurd (by rw [hi]) hne
  | const b => intro hi; simp [leaves] at hi
  | not a ih =>
    intro hi _
    simp only [leaves] at hi
    by_cases ha : a = leaf i
    · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
    · obtain ⟨p, hp, hc⟩ := ih hi ha
      exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro hi _
    simp only [leaves, Finset.mem_union] at hi
    rcases hi with hi | hi
    · by_cases ha : a = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := iha hi ha
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
    · by_cases hb : b = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
      · obtain ⟨p, hp, hc⟩ := ihb hi hb
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem leaves_le (t : T ι) : (leaves t).card ≤ t.size + 1 := by
  let U : Finset (T ι) := gates t ∪ (leaves t).image leaf
  let S : Finset (T ι) := (gates t).biUnion (fun p => (children p).toFinset)
  have hdisj : Disjoint (gates t) ((leaves t).image leaf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem_gates t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
  have hS : S.card ≤ (gates t).card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => ?_)
    exact (List.toFinset_card_le _).trans (children_length p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

end dec2

end T

def gateT (w : List (T ℕ)) (g : Gate) : T ℕ :=
  match g.op, g.inputs with
  | GateOp.not, [] => T.const true
  | GateOp.not, a :: _ => T.not (w.getD a (T.const false))
  | GateOp.and, [] => T.const true
  | GateOp.and, [a] => w.getD a (T.const false)
  | GateOp.and, [a, b] => T.bin true (w.getD a (T.const false)) (w.getD b (T.const false))
  | GateOp.or, [] => T.const false
  | GateOp.or, [a] => w.getD a (T.const false)
  | GateOp.or, [a, b] => T.bin false (w.getD a (T.const false)) (w.getD b (T.const false))
  | _, _ => T.const false

def wiresT (gs : List Gate) (w : List (T ℕ)) : List (T ℕ) :=
  gs.foldl (fun w g => w ++ [gateT w g]) w

def toT (m : ℕ) (C : Circuit) : T ℕ :=
  (wiresT C.gates ((List.range m).map T.leaf)).getD C.output (T.const false)

theorem getD_map_eval (e : ℕ → Bool) (W : List (T ℕ)) (i : ℕ) :
    (W.map (T.eval e)).getD i false = (W.getD i (T.const false)).eval e := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [T.eval]

theorem gateT_eval (e : ℕ → Bool) (W : List (T ℕ)) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    (gateT W g).eval e = g.op.eval (g.inputs.map fun i => (W.map (T.eval e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only [getD_map_eval]
  rcases hop with h | h | h <;> subst h
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | a :: l, _ => simp [gateT, T.eval, GateOp.eval]

theorem wiresT_eval (e : ℕ → Bool) (gs : List Gate)
    (hF : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ W : List (T ℕ), (wiresT gs W).map (T.eval e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map (T.eval e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateT W g])
    simp only [wiresT, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateT_eval e W g h1.1 h1.2]

def Cov (S : Finset (T ℕ)) (W : List (T ℕ)) : Prop := ∀ t ∈ W, T.gates t ⊆ S

theorem cov_getD {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (a : ℕ) :
    T.gates (W.getD a (T.const false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.gates]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_gates {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (g : Gate) :
    T.gates (gateT W g) ⊆ insert (gateT W g) S := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  have ins_sub : ∀ {A B : Finset (T ℕ)} (x : T ℕ), A ⊆ B → A ⊆ insert x B :=
    fun x hAB => hAB.trans (Finset.subset_insert _ _)
  unfold gateT
  split
  all_goals first
    | (simp [T.gates]; done)
    | exact ins_sub _ (h0 _)
    | (simp only [T.gates]
       apply Finset.insert_subset_insert
       first
         | exact h0 _
         | exact Finset.union_subset (h0 _) (h0 _))

theorem wiresT_cov (gs : List Gate) : ∀ (W : List (T ℕ)) (S : Finset (T ℕ)), Cov S W →
    ∃ S' : Finset (T ℕ), S'.card ≤ S.card + gs.length ∧ Cov S' (wiresT gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    have hc : Cov (insert (gateT W g) S) (W ++ [gateT W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans (Finset.subset_insert _ _)
      · rw [List.mem_singleton.mp ht]; exact gateT_gates h g
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateT W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    have := Finset.card_insert_le (gateT W g) S
    simp only [List.length_cons]
    omega

def Low (m : ℕ) (W : List (T ℕ)) : Prop := ∀ t ∈ W, ∀ i ∈ T.leaves t, i < m

theorem low_getD {m : ℕ} {W : List (T ℕ)} (h : Low m W) (a : ℕ) :
    ∀ i ∈ T.leaves (W.getD a (T.const false)), i < m := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.leaves]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_low {m : ℕ} {W : List (T ℕ)} (h : Low m W) (g : Gate) :
    ∀ i ∈ T.leaves (gateT W g), i < m := by
  obtain ⟨op, ins⟩ := g
  have h0 := low_getD h
  unfold gateT
  split
  all_goals first
    | (simp [T.leaves]; done)
    | exact h0 _
    | (simp only [T.leaves]
       first
         | exact h0 _
         | (intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · exact h0 _ i hi
            · exact h0 _ i hi))

theorem wiresT_low {m : ℕ} (gs : List Gate) : ∀ W : List (T ℕ), Low m W → Low m (wiresT gs W) := by
  induction gs with
  | nil => intro W h; exact h
  | cons g gs ih =>
    intro W h
    apply ih
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · rw [List.mem_singleton.mp ht]; exact gateT_low h g

theorem conv (m : ℕ) (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ t : T ℕ, t.size ≤ C.size ∧ (∀ i ∈ t.leaves, i < m) ∧
      ∀ x : List Bool, x.length = m → t.eval (fun i => x.getD i false) = C.eval x := by
  refine ⟨toT m C, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresT_cov C.gates ((List.range m).map T.leaf) ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [T.gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · have hl : Low m (wiresT C.gates ((List.range m).map T.leaf)) := by
      apply wiresT_low
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simpa [T.leaves] using hi
    exact low_getD hl C.output
  · intro x hx
    have h0 : ((List.range m).map T.leaf).map (T.eval fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i h1 h2
        simp [T.eval, h2]
    have := wiresT_eval (fun i => x.getD i false) C.gates hF ((List.range m).map T.leaf)
    rw [h0] at this
    unfold toT Circuit.eval Circuit.wires
    rw [← this, getD_map_eval]

def toFin (m : ℕ) : T ℕ → T (Fin m)
  | T.leaf i => if h : i < m then T.leaf ⟨i, h⟩ else T.const false
  | T.const b => T.const b
  | T.not a => T.not (toFin m a)
  | T.bin o a b => T.bin o (toFin m a) (toFin m b)

theorem toFin_gates (m : ℕ) (t : T ℕ) : T.gates (toFin m t) ⊆ (T.gates t).image (toFin m) := by
  induction t with
  | leaf i => simp only [toFin]; split_ifs <;> simp [T.gates]
  | const b => simp [toFin, T.gates]
  | not a ih =>
    simp only [toFin, T.gates, Finset.image_insert]
    exact Finset.insert_subset_insert _ ih
  | bin o a b iha ihb =>
    simp only [toFin, T.gates, Finset.image_insert, Finset.image_union]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union iha ihb)

theorem toFin_size (m : ℕ) (t : T ℕ) : (toFin m t).size ≤ t.size :=
  (Finset.card_le_card (toFin_gates m t)).trans Finset.card_image_le

theorem toFin_eval (m : ℕ) (x : Fin m → Bool) (t : T ℕ) :
    (toFin m t).eval x = t.eval (fun i => (List.ofFn x).getD i false) := by
  induction t with
  | leaf i =>
    simp only [toFin]
    split_ifs with h
    · simp [T.eval, h]
    · simp [T.eval, h]
  | const b => rfl
  | not a ih => simp [toFin, T.eval, ih]
  | bin o a b iha ihb => simp [toFin, T.eval, iha, ihb]

def Sz {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ t : T (Fin m), t.size ≤ s ∧ ∀ x, t.eval x = f x

theorem K1 : ∀ (m : ℕ) (C : Circuit), PEqualNP.MetaComplexity.FanInTwo C →
    Sz (fun x : Fin m → Bool => C.eval (List.ofFn x)) C.size := by
  intro m C hF
  obtain ⟨t, hs, -, he⟩ := conv m C hF
  refine ⟨toFin m t, (toFin_size m t).trans hs, ?_⟩
  intro x
  rw [toFin_eval]
  exact he (List.ofFn x) (by simp)

theorem K2 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    ∃ D : Finset (Fin m), D.card ≤ s + 1 ∧
      ∀ x y : Fin m → Bool, (∀ i ∈ D, x i = y i) → f x = f y := by
  rintro m f s ⟨t, hs, he⟩
  refine ⟨T.leaves t, ?_, ?_⟩
  · have := T.leaves_le t
    omega
  · intro x y h
    rw [← he x, ← he y]
    exact T.eval_congr t x y h

theorem K3 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    (∃ c : Bool, ∀ x, f x = c) ∨
    (∃ a : Fin m, ∀ x, f x = x a) ∨
    (1 ≤ s ∧ ∃ (a : Fin m) (c : Bool), ∀ x, x a = false → f x = c) ∨
    (2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
      ∀ x, x a = false → f' x = f x) ∨
    (1 ≤ s ∧ ∃ (a b : Fin m) (f' : (Fin m → Bool) → Bool), a ≠ b ∧ Sz f' (s - 1) ∧
      ∀ x, f x = f' (Function.update (Function.update x a (x a || x b)) b false)) := by
  rintro m f s ⟨t0, hs0, he0⟩

  obtain ⟨t, hn, hs, he⟩ : ∃ t : T (Fin m), T.Norm t ∧ t.size ≤ s ∧ ∀ x, t.eval x = f x :=
    ⟨T.simp t0, T.norm_simp t0, (T.size_simp t0).trans hs0, fun x => (T.eval_simp x t0).trans (he0 x)⟩

  have stepC : ∀ a : Fin m, (T.kill a t).size + 2 ≤ t.size →
      2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
        ∀ x, x a = false → f' x = f x := by
    intro a h
    refine ⟨by omega, a, fun x => (T.kill a t).eval x, ⟨T.kill a t, by omega, fun x => rfl⟩, ?_⟩
    intro x hx
    rw [← he x]
    exact (T.kill_spec t a).2.2 x hx
  by_cases h0 : T.gates t = ∅
  · rcases T.gates_eq_empty t h0 with ⟨a, ha⟩ | ⟨c, hc⟩
    · exact Or.inr (Or.inl ⟨a, fun x => by rw [← he x, ha]; rfl⟩)
    · exact Or.inl ⟨c, fun x => by rw [← he x, hc]; rfl⟩
  have hpos : 0 < t.size := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨g, hg, hshape⟩ := T.exists_bottom t hn hpos
  by_cases hroot : g = t
  ·
    rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, a, true, ?_⟩))
      intro x hx
      rw [← he x, ← hroot, hga]
      simp [T.eval, hx]
    · cases o with
      | true =>
        refine Or.inr (Or.inr (Or.inl ⟨by omega, i, false, ?_⟩))
        intro x hx
        rw [← he x, ← hroot, hgb]
        simp [T.eval, hx]
      | false =>
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j, fun x => x i, hij,
          ⟨T.leaf i, by simp [T.size, T.gates], fun x => rfl⟩, ?_⟩)))
        intro x
        rw [← he x, ← hroot, hgb]
        simp [T.eval, Function.update_of_ne hij]
  · rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (stepC a (T.kill_and_not t a g hg hroot (Or.inl hga))))))
    · cases o with
      | true =>
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (stepC i (T.kill_and_not t i g hg hroot (Or.inr ⟨T.leaf j, Or.inl hgb⟩))))))
      | false =>

        have two : ∀ (a : Fin m) (p : T (Fin m)), p ∈ T.gates t → p ≠ g → T.leaf a ∈ T.children p →
            T.leaf a ∈ T.children g → (T.kill a t).size + 2 ≤ t.size := by
          intro a p hp hpg hcp hcg
          have h1 := T.kill_readers t a
          have h2 : ({g, p} : Finset (T (Fin m))) ⊆ T.readers t a := by
            intro x hx
            rcases Finset.mem_insert.mp hx with h | h
            · rw [h]; exact Finset.mem_filter.mpr ⟨hg, hcg⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hp, hcp⟩
          have h3 := Finset.card_le_card h2
          rw [Finset.card_pair (fun h => hpg h.symm)] at h3
          omega
        by_cases hi : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf i ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hi
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC i (two i p hp hpg hcp (by rw [hgb]; simp [T.children]))))))
        by_cases hj : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf j ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hj
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC j (two j p hp hpg hcp (by rw [hgb]; simp [T.children]))))))

        have hsz := T.size_repl t g (T.leaf i) hg (by simp [T.gates])
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j,
          fun x => (T.repl g (T.leaf i) t).eval x, hij,
          ⟨T.repl g (T.leaf i) t, by omega, fun x => rfl⟩, ?_⟩)))
        intro x
        have hyi : Function.update (Function.update x i (x i || x j)) j false i = (x i || x j) := by
          rw [Function.update_of_ne hij, Function.update_self]
        have hyj : Function.update (Function.update x i (x i || x j)) j false j = false :=
          Function.update_self _ _ _
        have hrep : (T.repl g (T.leaf i) t).eval
            (Function.update (Function.update x i (x i || x j)) j false) =
            t.eval (Function.update (Function.update x i (x i || x j)) j false) :=
          T.eval_repl g (T.leaf i) _ (by rw [hgb]; simp [T.eval, hyi]) t
        show f x = (T.repl g (T.leaf i) t).eval
          (Function.update (Function.update x i (x i || x j)) j false)
        rw [hrep, ← he x]
        subst hgb
        apply T.or_only t i j hg
        · intro p hp hc
          by_contra hne
          exact hi ⟨p, hp, hne, hc⟩
        · intro p hp hc
          by_contra hne
          exact hj ⟨p, hp, hne, hc⟩
        · intro k hki hkj
          rw [Function.update_of_ne hkj, Function.update_of_ne hki]
        · rw [hyi, hyj]; simp
end F2Elim

namespace Bk
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical
open F2Elim

def tsz {ι : Type} : T ι → ℕ
  | T.leaf _ => 0
  | T.const _ => 0
  | T.not a => tsz a + 1
  | T.bin _ a b => tsz a + tsz b + 1

noncomputable def ref {m : ℕ} (l : List (T (Fin m))) : T (Fin m) → ℕ
  | T.leaf i => i.val
  | t => m + l.idxOf t

noncomputable def gateOf {m : ℕ} (l : List (T (Fin m))) : T (Fin m) → Gate
  | T.not a => ⟨GateOp.not, [ref l a]⟩
  | T.bin o a b => ⟨if o then GateOp.and else GateOp.or, [ref l a, ref l b]⟩
  | _ => ⟨GateOp.or, []⟩

def IsGate {ι : Type} : T ι → Prop
  | T.not _ => True
  | T.bin _ _ _ => True
  | _ => False

def Good {m : ℕ} (l : List (T (Fin m))) : Prop :=
  l.Nodup ∧ (∀ g ∈ l, IsGate g) ∧
    ∀ l1 l2 g, l = l1 ++ g :: l2 → ∀ c ∈ T.children g, (∃ i, c = T.leaf i) ∨ c ∈ l1

theorem ref_gate {m : ℕ} (l : List (T (Fin m))) (c : T (Fin m)) (h : IsGate c) :
    ref l c = m + l.idxOf c := by
  cases c <;> simp [IsGate] at h <;> rfl

theorem getD_ref {m : ℕ} (x : Fin m → Bool) (l l1 l2 : List (T (Fin m))) (hl : l = l1 ++ l2)
    (hg : ∀ g ∈ l, IsGate g) (c : T (Fin m)) (hc : (∃ i, c = T.leaf i) ∨ c ∈ l1) :
    (List.ofFn x ++ l1.map (T.eval x)).getD (ref l c) false = c.eval x := by
  rcases hc with ⟨i, rfl⟩ | hc
  · have h1 : (ref l (T.leaf i)) < (List.ofFn x).length := by simp [ref]
    rw [List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1]
    simp [ref, T.eval]
  · have hcl : c ∈ l := by rw [hl]; exact List.mem_append_left _ hc
    rw [ref_gate l c (hg c hcl), List.getD_append_right _ _ _ _ (by simp)]
    have h2 : l.idxOf c = l1.idxOf c := by rw [hl]; exact List.idxOf_append_of_mem hc
    have h3 : l1.idxOf c < l1.length := List.idxOf_lt_length_of_mem hc
    have h4 : l1.idxOf c < (l1.map (T.eval x)).length := by simpa using h3
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, h2]
    rw [List.getD_eq_getElem _ _ h4, List.getElem_map, List.getElem_idxOf h3]

theorem wires_good {m : ℕ} (x : Fin m → Bool) (l : List (T (Fin m))) (hG : Good l) :
    ∀ l1 l2, l = l1 ++ l2 →
      (l1.map (gateOf l)).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn x) = List.ofFn x ++ l1.map (T.eval x) := by
  intro l1
  induction l1 using List.reverseRecOn with
  | nil => intro l2 _; simp
  | append_singleton l1 g ih =>
    intro l2 hl
    have hl' : l = l1 ++ g :: l2 := by rw [hl]; simp
    rw [List.map_append, List.foldl_append, ih (g :: l2) hl']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_assoc]
    congr 2
    have hch := hG.2.2 l1 l2 g hl'
    have hgd := fun c hc => getD_ref x l l1 (g :: l2) hl' hG.2.1 c (hch c hc)
    have hg : IsGate g := hG.2.1 g (by rw [hl']; simp)
    cases g with
    | leaf i => simp [IsGate] at hg
    | const b => simp [IsGate] at hg
    | not a =>
      have := hgd a (by simp [T.children])
      rw [List.getD_eq_getElem?_getD] at this
      simp [gateOf, GateOp.eval, T.eval, this]
    | bin o a b =>
      have ha := hgd a (by simp [T.children])
      have hb := hgd b (by simp [T.children])
      rw [List.getD_eq_getElem?_getD] at ha hb
      cases o <;> simp [gateOf, GateOp.eval, T.eval, ha, hb]

theorem isGate_of_mem {ι : Type} {t g : T ι} (h : g ∈ T.gates t) : IsGate g := by
  cases g with
  | leaf i => exact absurd h (T.leaf_not_mem_gates t i)
  | const b => exact absurd h (T.const_not_mem_gates t b)
  | not a => trivial
  | bin o a b => trivial

theorem tsz_child {ι : Type} {c g : T ι} (h : c ∈ T.children g) : tsz c < tsz g := by
  cases g with
  | leaf i => simp [T.children] at h
  | const b => simp [T.children] at h
  | not a => simp [T.children] at h; subst h; simp [tsz]
  | bin o a b =>
    simp [T.children] at h
    rcases h with rfl | rfl <;> simp [tsz] <;> omega

theorem exists_good {m : ℕ} (t : T (Fin m)) (hN : T.Norm t) :
    ∃ l : List (T (Fin m)), Good l ∧ l.length = t.size ∧ ∀ g, g ∈ l ↔ g ∈ T.gates t := by
  let r : T (Fin m) → T (Fin m) → Prop := fun a b => tsz a ≤ tsz b
  let l := (T.gates t).toList.insertionSort r
  have hperm : l.Perm (T.gates t).toList := List.perm_insertionSort r _
  have hmem : ∀ g, g ∈ l ↔ g ∈ T.gates t := fun g => by rw [hperm.mem_iff, Finset.mem_toList]
  have hpw : l.Pairwise r :=
    @List.pairwise_insertionSort _ r _ ⟨fun a b => Nat.le_total _ _⟩ ⟨fun a b c => Nat.le_trans⟩ _
  refine ⟨l, ⟨hperm.nodup_iff.mpr (Finset.nodup_toList _), fun g hg => isGate_of_mem ((hmem g).mp hg), ?_⟩,
    by rw [hperm.length_eq, Finset.length_toList]; rfl, hmem⟩
  intro l1 l2 g hl c hc
  have hg : g ∈ T.gates t := (hmem g).mp (by rw [hl]; simp)
  cases c with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | const b => exact absurd rfl ((hN g hg).1 _ hc b)
  | not a =>
    right
    have hcg : T.not a ∈ T.gates t :=
      T.gates_trans hg (T.gates_child hc (T.self_mem_gates_not a))
    have hcl : T.not a ∈ l := (hmem _).mpr hcg
    rw [hl] at hcl hpw
    rcases List.mem_append.mp hcl with h | h
    · exact h
    · exfalso
      have hlt := tsz_child hc
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hlt; omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ h
        have h' : tsz g ≤ tsz (T.not a) := this
        omega
  | bin o a b =>
    right
    have hcg : T.bin o a b ∈ T.gates t :=
      T.gates_trans hg (T.gates_child hc (T.self_mem_gates_bin o a b))
    have hcl : T.bin o a b ∈ l := (hmem _).mpr hcg
    rw [hl] at hcl hpw
    rcases List.mem_append.mp hcl with h | h
    · exact h
    · exfalso
      have hlt := tsz_child hc
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hlt; omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ h
        have h' : tsz g ≤ tsz (T.bin o a b) := this
        omega

theorem back {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) (h : Sz f s) :
    (∃ c : Bool, ∀ x, f x = c) ∨
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x := by
  obtain ⟨t0, hs, hev⟩ := h
  have hN := T.norm_simp t0
  have hsz := T.size_simp t0
  have hev' : ∀ x, (T.simp t0).eval x = f x := fun x => by rw [T.eval_simp, hev]
  generalize T.simp t0 = t at hN hsz hev'
  by_cases hc : ∃ b, t = T.const b
  · obtain ⟨b, rfl⟩ := hc
    exact Or.inl ⟨b, fun x => (hev' x).symm⟩
  right
  obtain ⟨l, hG, hlen, hmem⟩ := exists_good t hN
  refine ⟨⟨l.map (gateOf l), ref l t⟩, ?_, by simp [Circuit.size, hlen]; omega, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    cases u with
    | leaf i => simp [gateOf]
    | const b => simp [gateOf]
    | not a => simp [gateOf]
    | bin o a b => cases o <;> simp [gateOf]
  · intro x
    rw [← hev' x]
    unfold Circuit.eval Circuit.wires
    simp only
    rw [wires_good x l hG l [] (by simp)]
    refine getD_ref x l l [] (by simp) hG.2.1 t ?_
    cases t with
    | leaf i => exact Or.inl ⟨i, rfl⟩
    | const b => exact absurd ⟨b, rfl⟩ hc
    | not a => exact Or.inr ((hmem _).mpr (T.self_mem_gates_not a))
    | bin o a b => exact Or.inr ((hmem _).mpr (T.self_mem_gates_bin o a b))
end Bk

namespace Bd
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open F2Elim F2Elim.T
open Classical

variable {ι : Type}

def orR (f : ℕ → T ι) : ℕ → T ι
  | 0 => f 0
  | n + 1 => bin false (orR f n) (f (n + 1))

theorem eval_orR (e : ι → Bool) (f : ℕ → T ι) (n : ℕ) :
    (orR f n).eval e = true ↔ ∃ i, i ≤ n ∧ (f i).eval e = true := by
  induction n with
  | zero => simp [orR]
  | succ n ih =>
    simp only [orR, T.eval, Bool.false_eq_true, ite_false, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n + 1, le_refl _, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hin, h⟩
      · have : i = n + 1 := by omega
        subst this; exact Or.inr h

theorem g_bin (o : Bool) (a b : T ι) (X : Finset (T ι)) (ha : gates a ⊆ X) (hb : gates b ⊆ X) :
    gates (bin o a b) ⊆ insert (bin o a b) X := by
  simp only [gates]
  exact Finset.insert_subset_insert _ (Finset.union_subset ha hb)

theorem g_not (a : T ι) (X : Finset (T ι)) (ha : gates a ⊆ X) :
    gates (T.not a) ⊆ insert (T.not a) X := by
  simp only [gates]
  exact Finset.insert_subset_insert _ ha

theorem orR_fits (f : ℕ → T ι) (X : Finset (T ι)) :
    ∀ n : ℕ, (∀ i, i ≤ n → gates (f i) ⊆ X) →
      ∃ S : Finset (T ι), S.card ≤ n ∧ gates (orR f n) ⊆ X ∪ S := by
  intro n
  induction n with
  | zero => intro h; exact ⟨∅, by simp, by simpa [orR] using h 0 (le_refl _)⟩
  | succ n ih =>
    intro h
    obtain ⟨S, hS, hg⟩ := ih (fun i hi => h i (by omega))
    refine ⟨insert (orR f (n + 1)) S, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have := g_bin false (orR f n) (f (n + 1)) (X ∪ S) hg
      ((h (n + 1) (le_refl _)).trans Finset.subset_union_left)
    intro g hgm
    have h' := this (by simpa [orR] using hgm)
    simp only [Finset.mem_insert, Finset.mem_union] at h' ⊢
    rcases h' with h' | h' | h'
    · exact Or.inr (Or.inl (by simpa [orR] using h'))
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

def lf (n m w : ℕ) : T (Fin (n + m)) := if h : w < n + m then leaf ⟨w, h⟩ else const false

def env (n m u v : ℕ) : Fin (n + m) → Bool := fun i => decide (i.val = u) || decide (i.val = n + v)

theorem gates_lf (n m w : ℕ) : gates (lf n m w) = ∅ := by
  unfold lf; split <;> simp [gates]

theorem eval_lf_x (n m w u v : ℕ) (hw : w < n) : (lf n m w).eval (env n m u v) = decide (w = u) := by
  have h1 : w < n + m := by omega
  have h2 : w ≠ n + v := by omega
  simp [lf, h1, T.eval, env, h2]

theorem eval_lf_y (n m w u v : ℕ) (hw : w < m) (hu : u < n) :
    (lf n m (n + w)).eval (env n m u v) = decide (w = v) := by
  have h1 : n + w < n + m := by omega
  have h2 : n + w ≠ u := by omega
  simp [lf, h1, T.eval, env, h2]

theorem env_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) : List.ofFn (env n m u.val v.val) = oneEach u v := by
  unfold oneEach
  rw [← List.ofFn_fin_append]
  congr 1
  funext w
  refine Fin.addCases (fun i => ?_) (fun i => ?_) w
  · have h : ¬ (i.val = n + v.val) := by omega
    simp [env, Fin.append_left, Fin.ext_iff, h]
  · rw [Fin.append_right]
    show env n m u.val v.val (Fin.natAdd n i) = decide (i = v)
    rw [Bool.eq_iff_iff]
    simp only [env, Fin.val_natAdd, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    omega

def pr (n m i : ℕ) : T (Fin (n + m)) := bin true (lf n m i) (lf n m (n + i))

def diag (n m j : ℕ) : T (Fin (n + m)) := orR (pr n m) j

theorem gates_pr (n m i : ℕ) : gates (pr n m i) = {pr n m i} := by
  simp [pr, gates, gates_lf]

theorem eval_diag (n m j u v : ℕ) (hjn : j < n) (hjm : j < m) (hu : u < n) :
    (diag n m j).eval (env n m u v) = decide (u = v ∧ u ≤ j) := by
  rw [Bool.eq_iff_iff, diag, eval_orR]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [pr, T.eval, ite_true, eval_lf_x n m i u v (by omega), eval_lf_y n m i u v (by omega) hu,
      Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨u, h2, ?_⟩
    simp only [pr, T.eval, ite_true, eval_lf_x n m u u v (by omega), eval_lf_y n m u u v (by omega) hu,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨trivial, h1⟩

theorem diag_fits (n m j : ℕ) :
    ∃ S : Finset (T (Fin (n + m))), S.card ≤ 2 * j + 1 ∧ gates (diag n m j) ⊆ S := by
  obtain ⟨S, hS, hg⟩ := orR_fits (pr n m) ((Finset.range (j + 1)).image (pr n m)) j (by
    intro i hi
    rw [gates_pr, Finset.singleton_subset_iff]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  refine ⟨(Finset.range (j + 1)).image (pr n m) ∪ S, ?_, hg⟩
  have h1 := Finset.card_union_le ((Finset.range (j + 1)).image (pr n m)) S
  have h2 : ((Finset.range (j + 1)).image (pr n m)).card ≤ j + 1 := by
    refine Finset.card_image_le.trans ?_
    simp
  omega

theorem diag_size (n m j : ℕ) : (diag n m j).size ≤ 2 * j + 1 := by
  obtain ⟨S, hS, hg⟩ := diag_fits n m j
  exact (Finset.card_le_card hg).trans hS

theorem not_diag_size (n m j : ℕ) : (T.not (diag n m j)).size ≤ 2 * j + 2 := by
  obtain ⟨S, hS, hg⟩ := diag_fits n m j
  have h := g_not (diag n m j) S hg
  have h2 := Finset.card_insert_le (T.not (diag n m j)) S
  have h3 := Finset.card_le_card h
  unfold T.size
  omega

theorem wrap (n m s : ℕ) (A : Fin n → Fin m → Bool) (t : T (Fin (n + m))) (hs : t.size ≤ s)
    (hev : ∀ (u : Fin n) (v : Fin m), t.eval (env n m u.val v.val) = A u v)
    (hnc : ∃ u v u' v', A u v ≠ A u' v') :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents A C := by
  rcases Bk.back (fun x => t.eval x) s ⟨t, hs, fun _ => rfl⟩ with ⟨c, hc⟩ | ⟨C, hF, hsz, hC⟩
  · exfalso
    obtain ⟨u, v, u', v', hne⟩ := hnc
    have a0 : t.eval (env n m u.val v.val) = c := hc _
    have a1 : t.eval (env n m u'.val v'.val) = c := hc _
    rw [hev] at a0 a1
    exact hne (a0.trans a1.symm)
  · refine ⟨C, hF, hsz, fun u v => ?_⟩
    rw [← env_oneEach, hC, hev u v]

def NoNot {ι : Type} : T ι → Prop
  | leaf _ => True
  | const _ => True
  | T.not _ => False
  | bin _ a b => NoNot a ∧ NoNot b

theorem noNot_mkBin {ι : Type} (o : Bool) (a b : T ι) (ha : NoNot a) (hb : NoNot b) : NoNot (mkBin o a b) := by
  unfold mkBin
  split_ifs
  · trivial
  · exact hb
  · exact ha
  · exact ha
  · exact ⟨ha, hb⟩

theorem noNot_simp {ι : Type} (t : T ι) (h : NoNot t) : NoNot (T.simp t) := by
  induction t with
  | leaf i => trivial
  | const b => trivial
  | not a _ => exact absurd h (by simp [NoNot])
  | bin o a b iha ihb => exact noNot_mkBin o _ _ (iha h.1) (ihb h.2)

theorem noNot_gates {ι : Type} (t : T ι) (h : NoNot t) : ∀ g ∈ gates t, ∃ o a b, g = bin o a b := by
  induction t with
  | leaf i => intro g hg; simp [gates] at hg
  | const b => intro g hg; simp [gates] at hg
  | not a _ => exact absurd h (by simp [NoNot])
  | bin o a b iha ihb =>
    intro g hg
    simp only [gates, Finset.mem_insert, Finset.mem_union] at hg
    rcases hg with rfl | hg | hg
    · exact ⟨o, a, b, rfl⟩
    · exact iha h.1 g hg
    · exact ihb h.2 g hg

theorem backMono {m : ℕ} (t0 : T (Fin m)) (h0 : NoNot t0) :
    (∃ c : Bool, ∀ x, t0.eval x = c) ∨
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ t0.size ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = t0.eval x := by
  have hN := T.norm_simp t0
  have hsz := T.size_simp t0
  have hnn := noNot_simp t0 h0
  have hev' : ∀ x, (T.simp t0).eval x = t0.eval x := fun x => by rw [T.eval_simp]
  generalize T.simp t0 = t at hN hsz hev' hnn
  by_cases hc : ∃ b, t = T.const b
  · obtain ⟨b, rfl⟩ := hc
    exact Or.inl ⟨b, fun x => (hev' x).symm⟩
  right
  obtain ⟨l, hG, hlen, hmem⟩ := Bk.exists_good t hN
  refine ⟨⟨l.map (Bk.gateOf l), Bk.ref l t⟩, ?_, by simp [Circuit.size, hlen]; omega, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    obtain ⟨o, a, b, rfl⟩ := noNot_gates t hnn u ((hmem u).mp hu)
    cases o <;> simp [Bk.gateOf]
  · intro x
    rw [← hev' x]
    unfold Circuit.eval Circuit.wires
    simp only
    rw [Bk.wires_good x l hG l [] (by simp)]
    refine Bk.getD_ref x l l [] (by simp) hG.2.1 t ?_
    cases t with
    | leaf i => exact Or.inl ⟨i, rfl⟩
    | const b => exact absurd ⟨b, rfl⟩ hc
    | not a => exact Or.inr ((hmem _).mpr (T.self_mem_gates_not a))
    | bin o a b => exact Or.inr ((hmem _).mpr (T.self_mem_gates_bin o a b))

theorem noNot_lf (n m w : ℕ) : NoNot (lf n m w) := by
  unfold lf; split <;> trivial

theorem noNot_diag (n m : ℕ) : ∀ j, NoNot (diag n m j) := by
  intro j
  induction j with
  | zero => exact ⟨noNot_lf n m _, noNot_lf n m _⟩
  | succ j ih => exact ⟨ih, noNot_lf n m _, noNot_lf n m _⟩

theorem mono_fanInTwo (C : Circuit) (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
end Bd

namespace Bd
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open F2Elim F2Elim.T
open Classical

theorem diag_upper_mono (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    RepSizeAtMost (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j))))
      (2 * j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hev : ∀ (u : Fin n) (v : Fin m), (diag n m i).eval (env n m u.val v.val) =
      !(!(decide (u.val = v.val) && decide (u.val < i + 1))) := by
    intro u v
    rw [eval_diag n m i u.val v.val (by omega) (by omega) u.isLt, Bool.eq_iff_iff]
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  rcases backMono (diag n m i) (noNot_diag n m i) with ⟨c, hc⟩ | ⟨C, hM, hsz, hC⟩
  · exfalso
    have a0 := hc (env n m (⟨0, by omega⟩ : Fin n).val (⟨0, by omega⟩ : Fin m).val)
    have a1 := hc (env n m (⟨0, by omega⟩ : Fin n).val (⟨1, by omega⟩ : Fin m).val)
    rw [hev] at a0 a1
    rw [← a1] at a0
    simp at a0
  · refine ⟨C, hM, hsz.trans ((diag_size n m i).trans (by omega)), fun u v => ?_⟩
    rw [← env_oneEach, hC, hev u v]

theorem holes_upper (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 2 * j ∧
      Represents (fun (u : Fin n) (v : Fin m) => !(decide (u.val = v.val) && decide (u.val < j))) C := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine wrap n m (2 * (i + 1)) _ (T.not (diag n m i)) ((not_diag_size n m i).trans (by omega)) ?_ ?_
  · intro u v
    simp only [T.eval, eval_diag n m i u.val v.val (by omega) (by omega) u.isLt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff, not_and]
    constructor
    · intro h
      by_cases h1 : u.val = v.val
      · right; have := h h1; omega
      · left; exact h1
    · rintro (h | h) h1
      · exact absurd h1 h
      · omega
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

theorem diag_upper (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 2 * j - 1 ∧
      Represents (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j)))) C := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine wrap n m (2 * (i + 1) - 1) _ (diag n m i) ((diag_size n m i).trans (by omega)) ?_ ?_
  · intro u v
    rw [eval_diag n m i u.val v.val (by omega) (by omega) u.isLt, Bool.eq_iff_iff]
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩


theorem diag_lower (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) (C : Circuit) (hF : FanInTwo C)
    (hR : Represents (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j)))) C) :
    2 * j - 1 ≤ C.size := by
  obtain ⟨C', hF', hsz, hR'⟩ := PEqualNP.Outside.L_meta_115675.P23955.final n m j j _ (Fin.castLE hn) (Fin.castLE hm) C
    (Fin.castLE_injective hn) (Fin.castLE_injective hm) hF hR
  have hEq : (fun (u v : Fin j) => !(!(decide ((Fin.castLE hn u).val = (Fin.castLE hm v).val) &&
      decide ((Fin.castLE hn u).val < j)))) = (fun u v : Fin j => decide (u = v)) := by
    funext u v
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff]
  rw [hEq] at hR'
  exact (PEqualNP.Outside.L_meta_115675.P17183.final j hj C' hF' hR').trans hsz


end Bd

end PEqualNP.Outside.L_meta_115675


theorem PEqualNP.Outside.L_meta_115675 : ∀ n m j : ℕ, 3 ≤ j → j ≤ n → j ≤ m →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 * j - 1 ∧
    PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => decide (u.val = v.val) && decide (u.val < j)) C) ∧
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 * j - 2 ∧
    PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => decide (u.val = v.val) && decide (u.val < j)) C) := by
  intro n m j hj hn hm
  have e : (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j)))) =
      (fun (u : Fin n) (v : Fin m) => decide (u.val = v.val) && decide (u.val < j)) := by
    funext u v
    exact Bool.not_not _
  refine ⟨?_, ?_⟩
  · have h := PEqualNP.Outside.L_meta_115675.Bd.diag_upper j n m (by omega) hn hm
    rwa [e] at h
  · rintro ⟨C, hF, hs, hR⟩
    rw [← e] at hR
    have h := PEqualNP.Outside.L_meta_115675.Bd.diag_lower j n m (by omega) hn hm C hF hR
    omega
