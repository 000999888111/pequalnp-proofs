import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60922

open PEqualNP.CircuitLowerBounds

def phi (A B : Finset ℕ) : ℕ := (A ∪ B).card + (if (A ∩ B).Nonempty then 1 else 0)

def stp (e : ℕ) (I F : Finset ℕ) : Finset ℕ := if e ∈ F then F.erase e ∪ I else F

theorem card_h1 (U I : Finset ℕ) (e : ℕ) (he : e ∈ U) :
    (U.erase e ∪ I).card + 1 ≤ U.card + I.card := by
  have h1 := Finset.card_union_le (U.erase e) I
  have h2 := Finset.card_erase_of_mem he
  have h3 : 0 < U.card := Finset.card_pos.mpr ⟨e, he⟩
  omega

theorem card_h2 (U I : Finset ℕ) (e i : ℕ) (he : e ∈ U) (hi : i ∈ I) (hiU : i ∈ U) (hne : i ≠ e) :
    (U.erase e ∪ I).card + 2 ≤ U.card + I.card := by
  have hset : U.erase e ∪ I = U.erase e ∪ I.erase i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hx : x = i
        · subst hx; exact Or.inl ⟨hne, hiU⟩
        · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2
  rw [hset]
  have h1 := Finset.card_union_le (U.erase e) (I.erase i)
  have h2 := Finset.card_erase_of_mem he
  have h2' := Finset.card_erase_of_mem hi
  have h3 : 0 < U.card := Finset.card_pos.mpr ⟨e, he⟩
  have h3' : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem phi_step (e : ℕ) (I A B : Finset ℕ) (heI : e ∉ I) (hI : I.card ≤ 2) :
    phi (stp e I A) (stp e I B) ≤ phi A B + 1 := by
  unfold phi stp
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
  · simp only [hA, hB, ite_true]
    have hset : (A.erase e ∪ I) ∪ (B.erase e ∪ I) = (A ∪ B).erase e ∪ I := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase]; tauto
    rw [hset]
    have h1 := card_h1 (A ∪ B) I e (Finset.mem_union_left _ hA)
    have hne : (A ∩ B).Nonempty := ⟨e, Finset.mem_inter.mpr ⟨hA, hB⟩⟩
    simp only [hne, ite_true]
    split_ifs <;> omega
  · simp only [hA, hB, ite_true, ite_false]
    have hset : (A.erase e ∪ I) ∪ B = (A ∪ B).erase e ∪ I := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl ⟨h.1, Or.inl h.2⟩
        · exact Or.inr h
        · exact Or.inl ⟨fun hx => hB (hx ▸ h), Or.inr h⟩
      · rintro (⟨h1, h2 | h2⟩ | h)
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inr h2
        · exact Or.inl (Or.inr h)
    rw [hset]
    by_cases hIB : (I ∩ B).Nonempty
    · obtain ⟨i, hi⟩ := hIB
      have hi' := Finset.mem_inter.mp hi
      have h2 := card_h2 (A ∪ B) I e i (Finset.mem_union_left _ hA) hi'.1
        (Finset.mem_union_right _ hi'.2) (fun h => heI (h ▸ hi'.1))
      split_ifs <;> omega
    · have hinter : (A.erase e ∪ I) ∩ B = A ∩ B := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨h | h, hb⟩
          · exact ⟨h.2, hb⟩
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨h, hb⟩⟩ hIB
        · rintro ⟨ha, hb⟩
          exact ⟨Or.inl ⟨fun hx => hB (hx ▸ hb), ha⟩, hb⟩
      rw [hinter]
      have h1 := card_h1 (A ∪ B) I e (Finset.mem_union_left _ hA)
      split_ifs <;> omega
  · simp only [hA, hB, ite_true, ite_false]
    have hset : A ∪ (B.erase e ∪ I) = (A ∪ B).erase e ∪ I := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (h | h | h)
        · exact Or.inl ⟨fun hx => hA (hx ▸ h), Or.inl h⟩
        · exact Or.inl ⟨h.1, Or.inr h.2⟩
        · exact Or.inr h
      · rintro (⟨h1, h2 | h2⟩ | h)
        · exact Or.inl h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h)
    rw [hset]
    by_cases hIA : (A ∩ I).Nonempty
    · obtain ⟨i, hi⟩ := hIA
      have hi' := Finset.mem_inter.mp hi
      have h2 := card_h2 (A ∪ B) I e i (Finset.mem_union_right _ hB) hi'.2
        (Finset.mem_union_left _ hi'.1) (fun h => heI (h ▸ hi'.2))
      split_ifs <;> omega
    · have hinter : A ∩ (B.erase e ∪ I) = A ∩ B := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨ha, h | h⟩
          · exact ⟨ha, h.2⟩
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨ha, h⟩⟩ hIA
        · rintro ⟨ha, hb⟩
          exact ⟨ha, Or.inl ⟨fun hx => hA (hx ▸ ha), hb⟩⟩
      rw [hinter]
      have h1 := card_h1 (A ∪ B) I e (Finset.mem_union_right _ hB)
      split_ifs <;> omega
  · simp only [hA, hB, ite_false]
    omega

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_eval (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem dep_step (N : ℕ) (gs : List Gate) (g : Gate) (F : Finset ℕ) (x y : List Bool)
    (hx : x.length = N) (hy : y.length = N)
    (H : ∀ j ∈ stp (N + gs.length) ((g.inputs.filter (fun a => decide (a < N + gs.length))).toFinset) F,
      (W gs x).getD j false = (W gs y).getD j false) :
    ∀ j ∈ F, (W (gs ++ [g]) x).getD j false = (W (gs ++ [g]) y).getD j false := by
  intro j hj
  have hlx : (W gs x).length = N + gs.length := by rw [W_length, hx]
  have hly : (W gs y).length = N + gs.length := by rw [W_length, hy]
  rw [W_snoc, W_snoc]
  rcases Nat.lt_trichotomy j (N + gs.length) with hlt | heq | hgt
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    apply H
    unfold stp
    split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, hj⟩)
    · exact hj
  · subst heq
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp only [hlx, hly, Nat.sub_self, List.getD_cons_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    by_cases hlt : i < N + gs.length
    · apply H
      unfold stp
      simp only [hj, ite_true]
      apply Finset.mem_union_right
      simp [hi, hlt]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem trace (N : ℕ) : ∀ (gs : List Gate), (∀ g ∈ gs, g.inputs.length ≤ 2) →
    ∀ (Fo Ft : Finset ℕ), ∃ So St : Finset ℕ, phi So St ≤ phi Fo Ft + gs.length ∧
      (∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ So, x.getD i false = y.getD i false) →
        ∀ j ∈ Fo, (W gs x).getD j false = (W gs y).getD j false) ∧
      (∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ St, x.getD i false = y.getD i false) →
        ∀ j ∈ Ft, (W gs x).getD j false = (W gs y).getD j false) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ Fo Ft
    exact ⟨Fo, Ft, by simp, fun x y _ _ h j hj => by simpa [W_nil] using h j hj,
      fun x y _ _ h j hj => by simpa [W_nil] using h j hj⟩
  | append_singleton gs g ih =>
    intro hg Fo Ft
    have hg' : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (by simp [h])
    have hgl : g.inputs.length ≤ 2 := hg g (by simp)
    obtain ⟨So, St, hphi, ho, ht⟩ := ih hg'
      (stp (N + gs.length) ((g.inputs.filter (fun a => decide (a < N + gs.length))).toFinset) Fo)
      (stp (N + gs.length) ((g.inputs.filter (fun a => decide (a < N + gs.length))).toFinset) Ft)
    refine ⟨So, St, ?_, ?_, ?_⟩
    · have h1 := phi_step (N + gs.length)
        ((g.inputs.filter (fun a => decide (a < N + gs.length))).toFinset) Fo Ft (by simp)
        (by
          have := List.toFinset_card_le (g.inputs.filter (fun a => decide (a < N + gs.length)))
          have := List.length_filter_le (fun a => decide (a < N + gs.length)) g.inputs
          omega)
      simp only [List.length_append, List.length_singleton]
      omega
    · intro x y hx hy h
      exact dep_step N gs g Fo x y hx hy (ho x y hx hy h)
    · intro x y hx hy h
      exact dep_step N gs g Ft x y hx hy (ht x y hx hy h)

theorem mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (x y : List Bool)
    (hl : x.length = y.length) (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ j, (W gs x).getD j false = true → (W gs y).getD j false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro j; simpa [W_nil] using h j
  | append_singleton gs g ih =>
    have ih' := ih (fun g' h' => hm g' (by simp [h']))
    have hlx : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hl]
    intro j
    rw [W_snoc, W_snoc]
    rcases Nat.lt_trichotomy j (W gs x).length with hlt | heq | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact ih' j
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have e1 : j - (W gs x).length = 0 := by omega
      have e2 : j - (W gs y).length = 0 := by omega
      rw [e1, e2]
      simp only [List.getD_cons_zero]
      rcases hm g (by simp) with ho | ho
      · rw [ho]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
        rintro hx b ⟨a, ha, rfl⟩
        exact ih' a (hx _ ⟨a, ha, rfl⟩)
      · rw [ho]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
        rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
        exact ⟨_, ⟨a, ha, rfl⟩, ih' a hb⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      intro hf; exact absurd hf (by simp)

theorem mono_on (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (N : ℕ)
    (S : Finset ℕ) (w : ℕ)
    (hdep : ∀ x y : List Bool, x.length = N → y.length = N →
      (∀ i ∈ S, x.getD i false = y.getD i false) → (W gs x).getD w false = (W gs y).getD w false)
    (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i ∈ S, x.getD i false = true → y.getD i false = true) :
    (W gs x).getD w false = true → (W gs y).getD w false = true := by
  intro hw
  have hz : ∀ k, (List.ofFn (fun k : Fin N => if k.val ∈ S then x.getD k.val false else y.getD k.val false)).getD k false
      = if k < N then (if k ∈ S then x.getD k false else y.getD k false) else false := by
    intro k
    by_cases hk : k < N
    · simp [List.getD_eq_getElem?_getD, hk]
    · simp [List.getD_eq_getElem?_getD, hk]
  have hzl : (List.ofFn (fun k : Fin N => if k.val ∈ S then x.getD k.val false else y.getD k.val false)).length = N := by simp
  rw [hdep x _ hx hzl (by
    intro i hi
    rw [hz]
    by_cases hk : i < N
    · simp [hk, hi]
    · simp only [hk, ite_false]
      exact List.getD_eq_default _ _ (by omega))] at hw
  refine mono gs hm _ y (by rw [hzl, hy]) ?_ w hw
  intro i
  rw [hz]
  by_cases hk : i < N
  · by_cases hi : i ∈ S
    · simpa [hk, hi] using h i hi
    · simp [hk, hi]
  · simp [hk]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ k = u.val ∨ k = n + v.val := by
  unfold PEqualNP.Represents.oneEach
  by_cases hk : k < n
  · rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
    constructor
    · intro h; left; rw [← h]
    · rintro (h | h)
      · subst h; rfl
      · omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
    simp only [List.length_ofFn]
    have hu := u.isLt
    have hv := v.isLt
    by_cases h2 : k - n < m
    · simp [List.getD_eq_getElem?_getD, h2, Fin.ext_iff]
      omega
    · simp [List.getD_eq_getElem?_getD, h2]
      omega

theorem phi_single (o t : ℕ) : phi {o} {t} ≤ 2 := by
  unfold phi
  have h := Finset.card_union_le ({o} : Finset ℕ) {t}
  simp only [Finset.card_singleton] at h
  by_cases hot : o = t
  · subst hot; simp
  · have : ¬ (({o} : Finset ℕ) ∩ {t}).Nonempty := by
      rintro ⟨x, hx⟩
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hot (hx.1.symm.trans hx.2)
    simp only [this, ite_false]
    omega

theorem core {n m : ℕ} (A : Fin n → Fin m → Bool) (C : Circuit) (tap : ℕ)
    (hM : PEqualNP.MetaComplexity.Monotone2 C)
    (hA : PEqualNP.Represents.Represents A C)
    (hT : PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩) :
    ∃ So St : Finset ℕ, phi So St ≤ C.size + 2 ∧
      (∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ So → u = u') →
        (n + v.val ∈ So → v = v') → A u v = true → A u' v' = true) ∧
      (∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ St → u = u') →
        (n + v.val ∈ St → v = v') → A u v = false → A u' v' = false) := by
  have hm : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hM g hg).1
    simpa using this
  obtain ⟨So, St, hphi, ho, ht⟩ := trace (n + m) C.gates (fun g hg => (hM g hg).2) {C.output} {tap}
  have hlen : ∀ (u : Fin n) (v : Fin m), (PEqualNP.Represents.oneEach u v).length = n + m := by
    intro u v; simp [PEqualNP.Represents.oneEach]
  have key : ∀ (S : Finset ℕ) (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ S → u = u') →
      (n + v.val ∈ S → v = v') → ∀ i ∈ S, (PEqualNP.Represents.oneEach u v).getD i false = true →
        (PEqualNP.Represents.oneEach u' v').getD i false = true := by
    intro S u v u' v' h1 h2 i hi
    rw [oneEach_getD, oneEach_getD]
    rintro (h | h)
    · left; rw [h, ← h1 (h ▸ hi)]
    · right; rw [h, ← h2 (h ▸ hi)]
  refine ⟨So, St, by have := phi_single C.output tap; unfold Circuit.size; omega, ?_, ?_⟩
  · intro u v u' v' h1 h2 hAuv
    have := mono_on C.gates hm (n + m) So C.output
      (fun x y hx hy h => ho x y hx hy h C.output (by simp))
      (PEqualNP.Represents.oneEach u v) (PEqualNP.Represents.oneEach u' v') (hlen u v) (hlen u' v')
      (key So u v u' v' h1 h2)
    have e1 : (W C.gates (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hA u v
    have e2 : (W C.gates (PEqualNP.Represents.oneEach u' v')).getD C.output false = A u' v' := hA u' v'
    rw [e1, e2] at this
    exact this hAuv
  · intro u v u' v' h1 h2 hAuv
    have := mono_on C.gates hm (n + m) St tap
      (fun x y hx hy h => ht x y hx hy h tap (by simp))
      (PEqualNP.Represents.oneEach u v) (PEqualNP.Represents.oneEach u' v') (hlen u v) (hlen u' v')
      (key St u v u' v' h1 h2)
    have e1 : (W C.gates (PEqualNP.Represents.oneEach u v)).getD tap false = !(A u v) := hT u v
    have e2 : (W C.gates (PEqualNP.Represents.oneEach u' v')).getD tap false = !(A u' v') := hT u' v'
    rw [e1, e2, hAuv] at this
    simpa using this rfl

theorem beq_t (a b : Bool) (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem beq_f (a b : Bool) (h1 : a = false → b = false) (h2 : b = false → a = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem cover {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hrow : ∃ u v j, A u j ≠ A v j) (hcol : ∃ i u v, A i u ≠ A i v) (So St : Finset ℕ)
    (MO : ∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ So → u = u') →
        (n + v.val ∈ So → v = v') → A u v = true → A u' v' = true)
    (MT : ∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ St → u = u') →
        (n + v.val ∈ St → v = v') → A u v = false → A u' v' = false) :
    (∀ u : Fin n, u.val ∈ So ∨ u.val ∈ St) ∧ (∀ v : Fin m, n + v.val ∈ So ∨ n + v.val ∈ St) := by
  constructor
  · intro u
    by_contra hu
    rw [not_or] at hu
    obtain ⟨u0, v0, j0, hne⟩ := hrow
    have key : ∀ u' v, A u v = A u' v := fun u' v =>
      beq_t _ _ (MO u v u' v (fun h => absurd h hu.1) (fun _ => rfl))
        (fun hh => by
          cases hc : A u v
          · have := MT u v u' v (fun h => absurd h hu.2) (fun _ => rfl) hc
            rw [this] at hh; cases hh
          · rfl)
    exact hne ((key u0 j0).symm.trans (key v0 j0))
  · intro v
    by_contra hv
    rw [not_or] at hv
    obtain ⟨i0, x0, y0, hne⟩ := hcol
    have key : ∀ u v', A u v = A u v' := fun u v' =>
      beq_t _ _ (MO u v u v' (fun _ => rfl) (fun h => absurd h hv.1))
        (fun hh => by
          cases hc : A u v
          · have := MT u v u v' (fun _ => rfl) (fun h => absurd h hv.2) hc
            rw [this] at hh; cases hh
          · rfl)
    exact hne ((key i0 x0).symm.trans (key i0 y0))

theorem card_cover {n m : ℕ} (So St : Finset ℕ)
    (h1 : ∀ u : Fin n, u.val ∈ So ∨ u.val ∈ St) (h2 : ∀ v : Fin m, n + v.val ∈ So ∨ n + v.val ∈ St) :
    n + m ≤ (So ∪ St).card := by
  have hsub : Finset.range (n + m) ⊆ So ∪ St := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_union]
    by_cases hkn : k < n
    · exact h1 ⟨k, hkn⟩
    · have h := h2 ⟨k - n, by omega⟩
      have e : n + (k - n) = k := by omega
      simp only [e] at h
      exact h
  have := Finset.card_le_card hsub
  rwa [Finset.card_range] at this

theorem rect_of {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hrow : ∃ u v j, A u j ≠ A v j) (hcol : ∃ i u v, A i u ≠ A i v) (So St : Finset ℕ)
    (MO : ∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ So → u = u') →
        (n + v.val ∈ So → v = v') → A u v = true → A u' v' = true)
    (MT : ∀ (u : Fin n) (v : Fin m) (u' : Fin n) (v' : Fin m), (u.val ∈ St → u = u') →
        (n + v.val ∈ St → v = v') → A u v = false → A u' v' = false)
    (hd : ∀ k, k ∈ So → k ∉ St) :
    ∃ (P : Fin n → Bool) (Q : Fin m → Bool) (b : Bool), ∀ i j, A i j = xor (P i && Q j) b := by
  have ra : ∀ (u u' : Fin n) (v : Fin m), u.val ∉ So → u'.val ∉ So → A u v = A u' v :=
    fun u u' v hu hu' => beq_t _ _ (MO u v u' v (fun h => absurd h hu) (fun _ => rfl))
      (MO u' v u v (fun h => absurd h hu') (fun _ => rfl))
  have rb : ∀ (u u' : Fin n) (v : Fin m), u.val ∈ So → u'.val ∈ So → A u v = A u' v :=
    fun u u' v hu hu' => beq_f _ _ (MT u v u' v (fun h => absurd h (hd _ hu)) (fun _ => rfl))
      (MT u' v u v (fun h => absurd h (hd _ hu')) (fun _ => rfl))
  have ca : ∀ (u : Fin n) (v v' : Fin m), n + v.val ∉ So → n + v'.val ∉ So → A u v = A u v' :=
    fun u v v' hv hv' => beq_t _ _ (MO u v u v' (fun _ => rfl) (fun h => absurd h hv))
      (MO u v' u v (fun _ => rfl) (fun h => absurd h hv'))
  have cb : ∀ (u : Fin n) (v v' : Fin m), n + v.val ∈ So → n + v'.val ∈ So → A u v = A u v' :=
    fun u v v' hv hv' => beq_f _ _ (MT u v u v' (fun _ => rfl) (fun h => absurd h (hd _ hv)))
      (MT u v' u v (fun _ => rfl) (fun h => absurd h (hd _ hv')))
  have he : ∀ (u : Fin n) (v : Fin m), u.val ∉ So → n + v.val ∉ So → A u v = true →
      ∀ u' v', A u' v' = true :=
    fun u v hu hv h u' v' => MO u v u' v' (fun x => absurd x hu) (fun x => absurd x hv) h
  have hf : ∀ (u : Fin n) (v : Fin m), u.val ∈ So → n + v.val ∈ So → A u v = false →
      ∀ u' v', A u' v' = false :=
    fun u v hu hv h u' v' => MT u v u' v' (fun x => absurd x (hd _ hu)) (fun x => absurd x (hd _ hv)) h
  have hr : ∃ r1 r2 : Fin n, r1.val ∈ So ∧ r2.val ∉ So := by
    obtain ⟨u0, v0, j0, hne⟩ := hrow
    by_cases h1 : u0.val ∈ So
    · by_cases h2 : v0.val ∈ So
      · exact absurd (rb u0 v0 j0 h1 h2) hne
      · exact ⟨u0, v0, h1, h2⟩
    · by_cases h2 : v0.val ∈ So
      · exact ⟨v0, u0, h2, h1⟩
      · exact absurd (ra u0 v0 j0 h1 h2) hne
  have hc : ∃ c1 c2 : Fin m, n + c1.val ∈ So ∧ n + c2.val ∉ So := by
    obtain ⟨i0, x0, y0, hne⟩ := hcol
    by_cases h1 : n + x0.val ∈ So
    · by_cases h2 : n + y0.val ∈ So
      · exact absurd (cb i0 x0 y0 h1 h2) hne
      · exact ⟨x0, y0, h1, h2⟩
    · by_cases h2 : n + y0.val ∈ So
      · exact ⟨y0, x0, h2, h1⟩
      · exact absurd (ca i0 x0 y0 h1 h2) hne
  obtain ⟨r1, r2, hr1, hr2⟩ := hr
  obtain ⟨c1, c2, hc1, hc2⟩ := hc
  have hAA : ∀ i j, A i j = A (if i.val ∈ So then r1 else r2) (if n + j.val ∈ So then c1 else c2) := by
    intro i j
    by_cases hi : i.val ∈ So <;> by_cases hj : n + j.val ∈ So
    · simp only [hi, hj, ite_true]; exact (rb i r1 j hi hr1).trans (cb r1 j c1 hj hc1)
    · simp only [hi, hj, ite_true, ite_false]; exact (rb i r1 j hi hr1).trans (ca r1 j c2 hj hc2)
    · simp only [hi, hj, ite_true, ite_false]; exact (ra i r2 j hi hr2).trans (cb r2 j c1 hj hc1)
    · simp only [hi, hj, ite_false]; exact (ra i r2 j hi hr2).trans (ca r2 j c2 hj hc2)
  have h22 : A r2 c2 = false := by
    cases h : A r2 c2
    · rfl
    · obtain ⟨u0, v0, j0, hne⟩ := hrow
      exact absurd ((he r2 c2 hr2 hc2 h u0 j0).trans (he r2 c2 hr2 hc2 h v0 j0).symm) hne
  have h11 : A r1 c1 = true := by
    cases h : A r1 c1
    · obtain ⟨u0, v0, j0, hne⟩ := hrow
      exact absurd ((hf r1 c1 hr1 hc1 h u0 j0).trans (hf r1 c1 hr1 hc1 h v0 j0).symm) hne
    · rfl
  have h12 : A r1 c2 = A r2 c1 := by
    cases ha : A r1 c2 <;> cases hb : A r2 c1
    · rfl
    · exfalso
      obtain ⟨u0, v0, j0, hne⟩ := hrow
      apply hne
      rw [hAA u0 j0, hAA v0 j0]
      by_cases h1 : u0.val ∈ So <;> by_cases h2 : v0.val ∈ So <;> by_cases h3 : n + j0.val ∈ So <;>
        simp [h1, h2, h3, h11, h22, ha, hb]
    · exfalso
      obtain ⟨i0, x0, y0, hne⟩ := hcol
      apply hne
      rw [hAA i0 x0, hAA i0 y0]
      by_cases h1 : i0.val ∈ So <;> by_cases h2 : n + x0.val ∈ So <;> by_cases h3 : n + y0.val ∈ So <;>
        simp [h1, h2, h3, h11, h22, ha, hb]
    · rfl
  refine ⟨fun i => xor (decide (i.val ∈ So)) (A r1 c2), fun j => xor (decide (n + j.val ∈ So)) (A r1 c2),
    A r1 c2, ?_⟩
  intro i j
  rw [hAA i j]
  by_cases hi : i.val ∈ So <;> by_cases hj : n + j.val ∈ So <;>
    cases ha : A r1 c2 <;> simp [hi, hj, h11, h22, ha, ← h12]

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem or_chain (N : ℕ) : ∀ (rest : List ℕ) (gs : List Gate) (a : ℕ), a < N + gs.length →
    (∀ b ∈ rest, b < N + gs.length) →
    ∃ (ex : List Gate) (w : ℕ), ex.length = rest.length ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      w < N + gs.length + ex.length ∧
      ∀ x : List Bool, x.length = N → (W (gs ++ ex) x).getD w false =
        ((W gs x).getD a false || rest.any (fun b => (W gs x).getD b false)) := by
  intro rest
  induction rest with
  | nil =>
    intro gs a ha _
    exact ⟨[], a, rfl, by simp, by simpa using ha, by intro x _; simp⟩
  | cons b rest ih =>
    intro gs a ha hb
    obtain ⟨ex, w, hlen, hmono, hw, hval⟩ := ih (gs ++ [⟨GateOp.or, [a, b]⟩]) (N + gs.length)
      (by simp) (by
        intro b' hb'
        have := hb b' (by simp [hb'])
        simp only [List.length_append, List.length_singleton]; omega)
    refine ⟨⟨GateOp.or, [a, b]⟩ :: ex, w, by simp [hlen], ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with h | h
      · subst h; simp
      · exact hmono g h
    · simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢; omega
    · intro x hx
      have e : gs ++ (⟨GateOp.or, [a, b]⟩ : Gate) :: ex = (gs ++ [⟨GateOp.or, [a, b]⟩]) ++ ex := by simp
      rw [e, hval x hx]
      have hl : (W gs x).length = N + gs.length := by rw [W_length, hx]
      have h1 : (W (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD (N + gs.length) false
          = ((W gs x).getD a false || (W gs x).getD b false) := by
        rw [W_snoc, List.getD_append_right _ _ _ _ (by omega)]
        simp [hl, GateOp.eval]
      have h2 : ∀ b' ∈ rest, (W (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD b' false = (W gs x).getD b' false := by
        intro b' hb'
        exact W_stable gs _ x b' (by rw [hx]; exact hb b' (by simp [hb']))
      have h3 : rest.any (fun b' => (W (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD b' false)
          = rest.any (fun b' => (W gs x).getD b' false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨b', hb', h⟩
          exact ⟨b', hb', by rw [← h2 b' hb']; exact h⟩
        · rintro ⟨b', hb', h⟩
          exact ⟨b', hb', by rw [h2 b' hb']; exact h⟩
      rw [h1, h3, List.any_cons, Bool.or_assoc]

theorem any_congr_mem (L : List ℕ) (f g : ℕ → Bool) (h : ∀ b ∈ L, f b = g b) : L.any f = L.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hf⟩
    exact ⟨b, hb, by rw [← h b hb]; exact hf⟩
  · rintro ⟨b, hb, hf⟩
    exact ⟨b, hb, by rw [h b hb]; exact hf⟩

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem any_chain (N : ℕ) (L : List ℕ) (gs : List Gate) (hL : L ≠ [])
    (hb : ∀ b ∈ L, b < N + gs.length) :
    ∃ (ex : List Gate) (w : ℕ), ex.length + 1 = L.length ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      w < N + gs.length + ex.length ∧
      ∀ x : List Bool, x.length = N → (W (gs ++ ex) x).getD w false =
        L.any (fun b => (W gs x).getD b false) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a rest =>
    obtain ⟨ex, w, hlen, hm, hw, hval⟩ := or_chain N rest gs a (hb a (by simp))
      (fun b h => hb b (by simp [h]))
    exact ⟨ex, w, by simp [hlen], hm, hw, fun x hx => by rw [hval x hx, List.any_cons]⟩

theorem build (N : ℕ) (L1 L2 L0 : List ℕ) (h1 : L1 ≠ []) (h2 : L2 ≠ []) (h0 : L0 ≠ [])
    (hb1 : ∀ b ∈ L1, b < N) (hb2 : ∀ b ∈ L2, b < N) (hb0 : ∀ b ∈ L0, b < N) :
    ∃ (G : List Gate) (w3 w4 : ℕ), G.length + 2 = L1.length + L2.length + L0.length ∧
      (∀ g ∈ G, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      w3 < N + G.length ∧ w4 < N + G.length ∧
      ∀ x : List Bool, x.length = N →
        (W G x).getD w3 false = (L1.any (fun b => x.getD b false) && L2.any (fun b => x.getD b false)) ∧
        (W G x).getD w4 false = L0.any (fun b => x.getD b false) := by
  obtain ⟨e1, w1, l1, m1, hw1, v1⟩ := any_chain N L1 [] h1 (fun b h => by have := hb1 b h; omega)
  obtain ⟨e2, w2, l2, m2, hw2, v2⟩ := any_chain N L2 e1 h2 (fun b h => by have := hb2 b h; omega)
  obtain ⟨e4, w4, l4, m4, hw4, v4⟩ := any_chain N L0 (e1 ++ e2 ++ [⟨GateOp.and, [w1, w2]⟩]) h0
    (fun b h => by have := hb0 b h; omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at v1 hw1
  simp only [List.length_append, List.length_cons, List.length_nil] at hw4
  refine ⟨e1 ++ e2 ++ [⟨GateOp.and, [w1, w2]⟩] ++ e4, N + (e1 ++ e2).length, w4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact m1 g hg
    · exact m2 g hg
    · subst hg; simp
    · exact m4 g hg
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · intro x hx
    have a1 : (W e1 x).getD w1 false = L1.any (fun b => x.getD b false) := by
      rw [v1 x hx]; rfl
    have a2 : (W (e1 ++ e2) x).getD w2 false = L2.any (fun b => x.getD b false) := by
      rw [v2 x hx]
      exact any_congr_mem _ _ _ (fun b hb => W_input e1 x b (by rw [hx]; exact hb2 b hb))
    have a1' : (W (e1 ++ e2) x).getD w1 false = L1.any (fun b => x.getD b false) := by
      rw [W_stable e1 e2 x w1 (by rw [hx]; exact hw1), a1]
    have hl : (W (e1 ++ e2) x).length = N + (e1 ++ e2).length := by rw [W_length, hx]
    have a3 : (W (e1 ++ e2 ++ [⟨GateOp.and, [w1, w2]⟩]) x).getD (N + (e1 ++ e2).length) false
        = (L1.any (fun b => x.getD b false) && L2.any (fun b => x.getD b false)) := by
      rw [W_snoc, List.getD_append_right _ _ _ _ (by omega)]
      have e0 : N + (e1 ++ e2).length - (W (e1 ++ e2) x).length = 0 := by omega
      rw [e0, List.getD_cons_zero]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [a1', a2]
    constructor
    · rw [W_stable _ e4 x _ (by rw [hx]; simp only [List.length_append, List.length_cons, List.length_nil]; omega), a3]
    · rw [v4 x hx]
      exact any_congr_mem _ _ _ (fun b hb => W_input _ x b (by rw [hx]; exact hb0 b hb))

theorem any_rows {n m : ℕ} (p : Fin n → Bool) (u : Fin n) (v : Fin m) :
    (((List.finRange n).filter p).map (fun i => i.val)).any
      (fun b => (PEqualNP.Represents.oneEach u v).getD b false) = p u := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and, oneEach_getD]
  constructor
  · rintro ⟨b, ⟨i, hi, rfl⟩, h | h⟩
    · have : i = u := Fin.ext h
      subst this; exact hi
    · have := i.isLt; omega
  · intro h; exact ⟨u.val, ⟨u, h, rfl⟩, Or.inl rfl⟩

theorem any_cols {n m : ℕ} (q : Fin m → Bool) (u : Fin n) (v : Fin m) :
    (((List.finRange m).filter q).map (fun j => n + j.val)).any
      (fun b => (PEqualNP.Represents.oneEach u v).getD b false) = q v := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and, oneEach_getD]
  constructor
  · rintro ⟨b, ⟨j, hj, rfl⟩, h | h⟩
    · have := u.isLt; omega
    · have : j = v := Fin.ext (by omega)
      subst this; exact hj
  · intro h; exact ⟨n + v.val, ⟨v, h, rfl⟩, Or.inr rfl⟩

theorem filter_len {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [h]; omega
    · simp [h]; omega

theorem main_thm (n m : ℕ) (A : Fin n → Fin m → Bool)
    (hrow : ∃ u v j, A u j ≠ A v j) (hcol : ∃ i u v, A i u ≠ A i v) :
    (∀ s : ℕ, (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : ℕ),
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
        C.output < n + m + C.size ∧ tap < n + m + C.size ∧
        PEqualNP.Represents.Represents A C ∧
        PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩) → n + m - 2 ≤ s) ∧
    ((∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : ℕ),
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ n + m - 2 ∧
        C.output < n + m + C.size ∧ tap < n + m + C.size ∧
        PEqualNP.Represents.Represents A C ∧
        PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩) ↔
      ∃ (P : Fin n → Bool) (Q : Fin m → Bool) (b : Bool), ∀ i j, A i j = xor (P i && Q j) b) := by
  have hphi_card : ∀ So St : Finset ℕ, (So ∪ St).card ≤ phi So St := by
    intro So St; unfold phi; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro s ⟨C, tap, hM, hsz, _, _, hA, hT⟩
    obtain ⟨So, St, hphi, MO, MT⟩ := core A C tap hM hA hT
    obtain ⟨c1, c2⟩ := cover A hrow hcol So St MO MT
    have := card_cover So St c1 c2
    have := hphi_card So St
    omega
  · rintro ⟨C, tap, hM, hsz, _, _, hA, hT⟩
    obtain ⟨So, St, hphi, MO, MT⟩ := core A C tap hM hA hT
    obtain ⟨c1, c2⟩ := cover A hrow hcol So St MO MT
    have hc := card_cover So St c1 c2
    have hn : 0 < n := by obtain ⟨u, _, _, _⟩ := hrow; exact u.pos
    have hm : 0 < m := by obtain ⟨_, u, _, _⟩ := hcol; exact u.pos
    have hd : ∀ k, k ∈ So → k ∉ St := by
      intro k h1 h2
      have hne : (So ∩ St).Nonempty := ⟨k, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      unfold phi at hphi
      simp only [hne, ite_true] at hphi
      omega
    exact rect_of A hrow hcol So St MO MT hd
  · rintro ⟨P, Q, b, hPQ⟩
    obtain ⟨u0, v0, j0, hne⟩ := hrow
    obtain ⟨i0, x0, y0, hne'⟩ := hcol
    have hP1 : ∃ i, P i = true := by
      by_contra h
      have h' : ∀ i, P i = false := fun i => by
        cases hp : P i
        · rfl
        · exact absurd ⟨i, hp⟩ h
      apply hne; rw [hPQ, hPQ, h' u0, h' v0]
    have hP0 : ∃ i, P i = false := by
      by_contra h
      have h' : ∀ i, P i = true := fun i => by
        cases hp : P i
        · exact absurd ⟨i, hp⟩ h
        · rfl
      apply hne; rw [hPQ, hPQ, h' u0, h' v0]
    have hQ1 : ∃ j, Q j = true := by
      by_contra h
      have h' : ∀ j, Q j = false := fun j => by
        cases hq : Q j
        · rfl
        · exact absurd ⟨j, hq⟩ h
      apply hne'; rw [hPQ, hPQ, h' x0, h' y0]
    obtain ⟨p1, hp1⟩ := hP1
    obtain ⟨p0, hp0⟩ := hP0
    obtain ⟨q1, hq1⟩ := hQ1
    obtain ⟨G, w3, w4, hlen, hmono, hw3, hw4, hval⟩ := build (n + m)
      (((List.finRange n).filter P).map (fun i => i.val))
      (((List.finRange m).filter Q).map (fun j => n + j.val))
      (((List.finRange n).filter (fun i => !P i)).map (fun i => i.val) ++
        ((List.finRange m).filter (fun j => !Q j)).map (fun j => n + j.val))
      (by
        intro h
        have : p1.val ∈ ((List.finRange n).filter P).map (fun i => i.val) :=
          List.mem_map.mpr ⟨p1, by simp [hp1], rfl⟩
        rw [h] at this; cases this)
      (by
        intro h
        have : n + q1.val ∈ ((List.finRange m).filter Q).map (fun j => n + j.val) :=
          List.mem_map.mpr ⟨q1, by simp [hq1], rfl⟩
        rw [h] at this; cases this)
      (by
        intro h
        have : p0.val ∈ ((List.finRange n).filter (fun i => !P i)).map (fun i => i.val) ++
            ((List.finRange m).filter (fun j => !Q j)).map (fun j => n + j.val) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨p0, by simp [hp0], rfl⟩)
        rw [h] at this; cases this)
      (by
        intro b hb
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
        have := i.isLt; omega)
      (by
        intro b hb
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
        have := j.isLt; omega)
      (by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
          have := i.isLt; omega
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          have := j.isLt; omega)
    have hsize : G.length + 2 = n + m := by
      have f1 := filter_len P (List.finRange n)
      have f2 := filter_len Q (List.finRange m)
      simp only [List.length_map, List.length_append, List.length_finRange] at hlen f1 f2
      omega
    have hM : ∀ o : ℕ, PEqualNP.MetaComplexity.Monotone2 ⟨G, o⟩ := by
      intro o g hg
      have := hmono g hg
      exact ⟨by simpa using this.1, this.2⟩
    have hlen1 : ∀ (u : Fin n) (v : Fin m), (PEqualNP.Represents.oneEach u v).length = n + m := by
      intro u v; simp [PEqualNP.Represents.oneEach]
    have hv3 : ∀ (u : Fin n) (v : Fin m),
        (W G (PEqualNP.Represents.oneEach u v)).getD w3 false = (P u && Q v) := by
      intro u v
      rw [(hval _ (hlen1 u v)).1, any_rows, any_cols]
    have hv4 : ∀ (u : Fin n) (v : Fin m),
        (W G (PEqualNP.Represents.oneEach u v)).getD w4 false = (!P u || !Q v) := by
      intro u v
      rw [(hval _ (hlen1 u v)).2, List.any_append, any_rows (fun i => !P i), any_cols (fun j => !Q j)]
    cases b
    · refine ⟨⟨G, w3⟩, w4, hM _, ?_, hw3, hw4, ?_, ?_⟩
      · show G.length ≤ n + m - 2
        omega
      · intro u v
        show (W G (PEqualNP.Represents.oneEach u v)).getD w3 false = A u v
        rw [hv3, hPQ]; simp
      · intro u v
        show (W G (PEqualNP.Represents.oneEach u v)).getD w4 false = !(A u v)
        rw [hv4, hPQ]; cases P u <;> cases Q v <;> rfl
    · refine ⟨⟨G, w4⟩, w3, hM _, ?_, hw4, hw3, ?_, ?_⟩
      · show G.length ≤ n + m - 2
        omega
      · intro u v
        show (W G (PEqualNP.Represents.oneEach u v)).getD w4 false = A u v
        rw [hv4, hPQ]; cases P u <;> cases Q v <;> rfl
      · intro u v
        show (W G (PEqualNP.Represents.oneEach u v)).getD w3 false = !(A u v)
        rw [hv3, hPQ]; cases P u <;> cases Q v <;> rfl

end PEqualNP.Outside.L_meta_60922

theorem PEqualNP.Outside.L_meta_60922 :
let joint := fun {r c : ℕ} (A : Fin r → Fin c → Bool) (s : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    C.output < r + c + C.size ∧ tap < r + c + C.size ∧
    PEqualNP.Represents.Represents A C ∧
    PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩
let varying := fun {r c : ℕ} (A : Fin r → Fin c → Bool) =>
  (∃ u v j, A u j ≠ A v j) ∧ (∃ i u v, A i u ≠ A i v)
∀ (n m : ℕ) (A : Fin n → Fin m → Bool), varying A →
  (∀ s : ℕ, joint A s → n + m - 2 ≤ s) ∧
  (joint A (n + m - 2) ↔
    ∃ (P : Fin n → Bool) (Q : Fin m → Bool) (b : Bool),
      ∀ i j, A i j = xor (P i && Q j) b) := by
  intro joint varying n m A hvar
  exact PEqualNP.Outside.L_meta_60922.main_thm n m A hvar.1 hvar.2
