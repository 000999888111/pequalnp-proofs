import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60941

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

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

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

theorem andrep (N : ℕ) : ∀ pre : List Gate, (∀ g ∈ pre, g.op = GateOp.and ∧ g.inputs.length ≤ 2) →
    ∀ w, w < N + pre.length →
      (∀ x : List Bool, x.length = N → (W pre x).getD w false = false) ∨
      ∃ Q : Finset ℕ, (∀ t ∈ Q, t < N) ∧ ∀ x : List Bool, x.length = N →
        ((W pre x).getD w false = true ↔ ∀ t ∈ Q, x.getD t false = true) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro _ w hw
    right
    refine ⟨{w}, by simpa using hw, ?_⟩
    intro x _
    simp [W_nil]
  | append_singleton gs g ih =>
    intro hm w hw
    have ih' := ih (fun g' h' => hm g' (by simp [h']))
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    rw [hlen1] at hw
    have hst : ∀ x : List Bool, x.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) x).getD i false = (W gs x).getD i false :=
      fun x hx i hi => W_stable gs [g] x i (by rw [hx]; exact hi)
    by_cases hlt : w < N + gs.length
    · rcases ih' w hlt with h | ⟨Q, hQ, h⟩
      · left
        intro x hx
        rw [hst x hx w hlt]
        exact h x hx
      · right
        refine ⟨Q, hQ, ?_⟩
        intro x hx
        rw [hst x hx w hlt]
        exact h x hx
    · have hw' : w = N + gs.length := by omega
      have htop : ∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD w false =
          (g.inputs.map fun i => (W gs x).getD i false).all id := by
        intro x hx
        have := top_val gs g x
        rw [hx] at this
        rw [hw', this, hop]
        rfl
      have hbeyond : ∀ a, ¬ a < N + gs.length → ∀ x : List Bool, x.length = N → (W gs x).getD a false = false := by
        intro a ha x hx
        exact List.getD_eq_default _ _ (by rw [W_length, hx]; omega)
      have one : ∀ a, (∀ x : List Bool, x.length = N → (W gs x).getD a false = false) ∨
          ∃ Q : Finset ℕ, (∀ t ∈ Q, t < N) ∧ ∀ x : List Bool, x.length = N →
            ((W gs x).getD a false = true ↔ ∀ t ∈ Q, x.getD t false = true) := by
        intro a
        by_cases ha : a < N + gs.length
        · exact ih' a ha
        · exact Or.inl (hbeyond a ha)
      match hg : g.inputs, hlen with
      | [], _ =>
        right
        refine ⟨∅, by simp, ?_⟩
        intro x hx
        rw [htop x hx, hg]
        simp
      | [a], _ =>
        rcases one a with h | ⟨Q, hQ, h⟩
        · left
          intro x hx
          rw [htop x hx, hg]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h x hx]
        · right
          refine ⟨Q, hQ, ?_⟩
          intro x hx
          rw [htop x hx, hg, ← h x hx]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      | [a, b], _ =>
        rcases one a with h | ⟨Q, hQ, h⟩
        · left
          intro x hx
          rw [htop x hx, hg]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h x hx, Bool.false_and]
        · rcases one b with h' | ⟨Q', hQ', h'⟩
          · left
            intro x hx
            rw [htop x hx, hg]
            simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h' x hx, Bool.and_false]
          · right
            classical
            refine ⟨Q ∪ Q', ?_, ?_⟩
            · intro t ht
              rcases Finset.mem_union.mp ht with ht | ht
              · exact hQ t ht
              · exact hQ' t ht
            · intro x hx
              rw [htop x hx, hg]
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true,
                Bool.and_eq_true, h x hx, h' x hx, Finset.mem_union]
              constructor
              · rintro ⟨p1, p2⟩ t (ht | ht)
                · exact p1 t ht
                · exact p2 t ht
              · intro p
                exact ⟨fun t ht => p t (Or.inl ht), fun t ht => p t (Or.inr ht)⟩
      | _ :: _ :: _ :: _, hl => simp at hl

theorem ortrace (N : ℕ) : ∀ suf : List Gate, (∀ g ∈ suf, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
    ∀ F0 : Finset ℕ, (∀ f ∈ F0, f < N + suf.length) →
    ∃ L : Finset ℕ, (∀ l ∈ L, l < N) ∧ L.card ≤ F0.card + suf.length ∧
      ∀ y : List Bool, y.length = N →
        ((∃ f ∈ F0, (W suf y).getD f false = true) ↔ ∃ l ∈ L, y.getD l false = true) := by
  intro suf
  induction suf using List.reverseRecOn with
  | nil =>
    intro _ F0 hF
    refine ⟨F0, fun l hl => by simpa using hF l hl, by simp, ?_⟩
    intro y _
    simp [W_nil]
  | append_singleton gs g ih =>
    intro hm F0 hF
    classical
    have hm' : ∀ g' ∈ gs, g'.op = GateOp.or ∧ g'.inputs.length ≤ 2 := fun g' h' => hm g' (by simp [h'])
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    have hF1 : ∀ f ∈ F0, f < N + gs.length + 1 := by
      intro f hf
      have := hF f hf
      rw [hlen1] at this
      omega
    have hst : ∀ y : List Bool, y.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) y).getD i false = (W gs y).getD i false :=
      fun y hy i hi => W_stable gs [g] y i (by rw [hy]; exact hi)
    have htop : ∀ y : List Bool, y.length = N → ((W (gs ++ [g]) y).getD (N + gs.length) false = true ↔
        ∃ a ∈ g.inputs, (W gs y).getD a false = true) := by
      intro y hy
      have := top_val gs g y
      rw [hy] at this
      rw [this, hop]
      simp [GateOp.eval]
    have hbeyond : ∀ y : List Bool, y.length = N → ∀ a, (W gs y).getD a false = true → a < N + gs.length := by
      intro y hy a ha
      by_contra hge
      rw [List.getD_eq_default _ _ (by rw [W_length, hy]; omega)] at ha
      exact absurd ha (by simp)
    by_cases htF : N + gs.length ∈ F0
    · obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = g.inputs.toFinset.filter (fun i => i < N + gs.length) := ⟨_, rfl⟩
      have hIc : I.card ≤ 2 := by
        rw [hI]
        exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen)
      obtain ⟨L, hL, hcard, hval⟩ := ih hm' (F0.erase (N + gs.length) ∪ I) (by
        intro f hf
        rcases Finset.mem_union.mp hf with hf | hf
        · have h1 := hF1 f (Finset.mem_of_mem_erase hf)
          have h2 := Finset.ne_of_mem_erase hf
          omega
        · rw [hI] at hf
          exact (Finset.mem_filter.mp hf).2)
      refine ⟨L, hL, ?_, ?_⟩
      · have h1 := Finset.card_union_le (F0.erase (N + gs.length)) I
        have h2 := Finset.card_erase_of_mem htF
        have h3 := Finset.card_pos.mpr ⟨_, htF⟩
        rw [hlen1]
        omega
      · intro y hy
        rw [← hval y hy]
        constructor
        · rintro ⟨f, hf, hv⟩
          by_cases e : f = N + gs.length
          · rw [e, htop y hy] at hv
            obtain ⟨a, ha, hva⟩ := hv
            refine ⟨a, Finset.mem_union_right _ ?_, hva⟩
            rw [hI, Finset.mem_filter, List.mem_toFinset]
            exact ⟨ha, hbeyond y hy a hva⟩
          · have hfl : f < N + gs.length := by have := hF1 f hf; omega
            rw [hst y hy f hfl] at hv
            exact ⟨f, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hf⟩), hv⟩
        · rintro ⟨f, hf, hv⟩
          rcases Finset.mem_union.mp hf with hf | hf
          · have h1 := hF1 f (Finset.mem_of_mem_erase hf)
            have h2 := Finset.ne_of_mem_erase hf
            refine ⟨f, Finset.mem_of_mem_erase hf, ?_⟩
            rw [hst y hy f (by omega)]
            exact hv
          · rw [hI, Finset.mem_filter, List.mem_toFinset] at hf
            exact ⟨N + gs.length, htF, (htop y hy).mpr ⟨f, hf.1, hv⟩⟩
    · obtain ⟨L, hL, hcard, hval⟩ := ih hm' F0 (by
        intro f hf
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        omega)
      refine ⟨L, hL, by rw [hlen1]; omega, ?_⟩
      intro y hy
      rw [← hval y hy]
      constructor
      · rintro ⟨f, hf, hv⟩
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        rw [hst y hy f (by omega)] at hv
        exact ⟨f, hf, hv⟩
      · rintro ⟨f, hf, hv⟩
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        refine ⟨f, hf, ?_⟩
        rw [hst y hy f (by omega)]
        exact hv

theorem orchain (N : ℕ) : ∀ (l : List ℕ), l ≠ [] → (∀ t ∈ l, t < N) →
    ∃ ex : List Gate, ex.length + 1 = l.length ∧ (∀ g ∈ ex, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ∃ w, w < N + ex.length ∧ ∀ x : List Bool, x.length = N →
        ((W ex x).getD w false = true ↔ ∃ t ∈ l, x.getD t false = true) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons t l ih =>
    intro _ hl
    by_cases hnil : l = []
    · subst hnil
      refine ⟨[], rfl, by simp, t, by simpa using hl t (by simp), ?_⟩
      intro x _
      simp [W_nil]
    · obtain ⟨ex, hlen, hm, w, hw, hv⟩ := ih hnil (fun t' ht' => hl t' (by simp [ht']))
      refine ⟨ex ++ [⟨GateOp.or, [w, t]⟩], by simp; omega, ?_, N + ex.length, by simp, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hm g h
        · rw [List.mem_singleton] at h
          subst h
          simp
      · intro x hx
        have htop := top_val ex ⟨GateOp.or, [w, t]⟩ x
        rw [hx] at htop
        rw [htop]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false,
          Bool.or_eq_true]
        rw [hv x hx, W_input ex x t (by rw [hx]; exact hl t (by simp))]
        constructor
        · rintro (⟨t', ht', h⟩ | h)
          · exact ⟨t', List.mem_cons_of_mem _ ht', h⟩
          · exact ⟨t, List.mem_cons_self, h⟩
        · rintro ⟨t', ht', h⟩
          rcases List.mem_cons.mp ht' with e | e
          · exact Or.inr (e ▸ h)
          · exact Or.inl ⟨t', e, h⟩

theorem orlab (N : ℕ) : ∀ pre : List Gate, (∀ g ∈ pre, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
    ∃ lab : ℕ → ℕ, (∀ k, k < N → lab k < N) ∧ N ≤ ((Finset.range N).image lab).card + pre.length ∧
      ∀ w, w < N + pre.length → ∃ P : Finset ℕ, (∀ t ∈ P, t < N) ∧ (∀ t ∈ P, ∀ t' ∈ P, lab t = lab t') ∧
        ∀ x : List Bool, x.length = N →
          ((W pre x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨id, fun k hk => hk, ?_, ?_⟩
    · simp
    · intro w hw
      refine ⟨{w}, by simpa using hw, ?_, ?_⟩
      · intro t ht t' ht'
        rw [Finset.mem_singleton] at ht ht'
        rw [ht, ht']
      · intro x _
        simp [W_nil]
  | append_singleton gs g ih =>
    intro hm
    classical
    obtain ⟨lab, hlab, hcard, hP⟩ := ih (fun g' h' => hm g' (by simp [h']))
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    rw [hlen1]
    have hst : ∀ x : List Bool, x.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) x).getD i false = (W gs x).getD i false :=
      fun x hx i hi => W_stable gs [g] x i (by rw [hx]; exact hi)
    have htop : ∀ x : List Bool, x.length = N → ((W (gs ++ [g]) x).getD (N + gs.length) false = true ↔
        ∃ a ∈ g.inputs, (W gs x).getD a false = true) := by
      intro x hx
      have := top_val gs g x
      rw [hx] at this
      rw [this, hop]
      simp [GateOp.eval]
    have one : ∀ a, ∃ P : Finset ℕ, (∀ t ∈ P, t < N) ∧ (∀ t ∈ P, ∀ t' ∈ P, lab t = lab t') ∧
        ∀ x : List Bool, x.length = N →
          ((W gs x).getD a false = true ↔ ∃ t ∈ P, x.getD t false = true) := by
      intro a
      by_cases ha : a < N + gs.length
      · exact hP a ha
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro x hx
        rw [List.getD_eq_default _ _ (by rw [W_length, hx]; omega)]
        simp
    have keep : ∀ (lab' : ℕ → ℕ) (f : ℕ → ℕ), (∀ k, lab' k = f (lab k)) → ∀ w, w < N + gs.length →
        ∃ P : Finset ℕ, (∀ t ∈ P, t < N) ∧ (∀ t ∈ P, ∀ t' ∈ P, lab' t = lab' t') ∧
        ∀ x : List Bool, x.length = N →
          ((W (gs ++ [g]) x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true) := by
      intro lab' f hf w hw
      obtain ⟨P, h1, h2, h3⟩ := hP w hw
      refine ⟨P, h1, ?_, ?_⟩
      · intro t ht t' ht'
        rw [hf, hf, h2 t ht t' ht']
      · intro x hx
        rw [hst x hx w hw]
        exact h3 x hx
    have same : ∀ PN : Finset ℕ, (∀ t ∈ PN, t < N) → (∀ t ∈ PN, ∀ t' ∈ PN, lab t = lab t') →
        (∀ x : List Bool, x.length = N →
          ((W (gs ++ [g]) x).getD (N + gs.length) false = true ↔ ∃ t ∈ PN, x.getD t false = true)) →
        ∃ lab : ℕ → ℕ, (∀ k, k < N → lab k < N) ∧ N ≤ ((Finset.range N).image lab).card + (gs.length + 1) ∧
          ∀ w, w < N + (gs.length + 1) → ∃ P : Finset ℕ, (∀ t ∈ P, t < N) ∧
            (∀ t ∈ P, ∀ t' ∈ P, lab t = lab t') ∧
            ∀ x : List Bool, x.length = N →
              ((W (gs ++ [g]) x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true) := by
      intro PN h1 h2 h3
      refine ⟨lab, hlab, by omega, ?_⟩
      intro w hw
      by_cases hlt : w < N + gs.length
      · exact keep lab id (fun _ => rfl) w hlt
      · have hw' : w = N + gs.length := by omega
        rw [hw']
        exact ⟨PN, h1, h2, h3⟩
    match hg : g.inputs, hlen with
    | [], _ =>
      refine same ∅ (by simp) (by simp) ?_
      intro x hx
      rw [htop x hx, hg]
      simp
    | [a], _ =>
      obtain ⟨P, h1, h2, h3⟩ := one a
      refine same P h1 h2 ?_
      intro x hx
      rw [htop x hx, hg, ← h3 x hx]
      simp
    | [a, b], _ =>
      obtain ⟨Pa, ha1, ha2, ha3⟩ := one a
      obtain ⟨Pb, hb1, hb2, hb3⟩ := one b
      have hval : ∀ x : List Bool, x.length = N →
          ((W (gs ++ [g]) x).getD (N + gs.length) false = true ↔ ∃ t ∈ Pa ∪ Pb, x.getD t false = true) := by
        intro x hx
        rw [htop x hx, hg]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          ha3 x hx, hb3 x hx, Finset.mem_union]
        constructor
        · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
          · exact ⟨t, Or.inl ht, h⟩
          · exact ⟨t, Or.inr ht, h⟩
        · rintro ⟨t, ht | ht, h⟩
          · exact Or.inl ⟨t, ht, h⟩
          · exact Or.inr ⟨t, ht, h⟩
      have hlt : ∀ t ∈ Pa ∪ Pb, t < N := by
        intro t ht
        rcases Finset.mem_union.mp ht with ht | ht
        · exact ha1 t ht
        · exact hb1 t ht
      by_cases hne : Pa.Nonempty ∧ Pb.Nonempty
      · obtain ⟨⟨ta, hta⟩, ⟨tb, htb⟩⟩ := hne
        obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun v => if v = lab tb then lab ta else v := ⟨_, rfl⟩
        refine ⟨fun k => f (lab k), ?_, ?_, ?_⟩
        · intro k hk
          rw [hf]
          dsimp only
          split
          · exact hlab ta (ha1 ta hta)
          · exact hlab k hk
        · have hsub : (Finset.range N).image lab ⊆
              insert (lab tb) ((Finset.range N).image (fun k => f (lab k))) := by
            intro v hv
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
            by_cases e : lab k = lab tb
            · rw [e]
              exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, ?_⟩)
              rw [hf]
              simp [e]
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_insert_le (lab tb) ((Finset.range N).image (fun k => f (lab k)))
          omega
        · intro w hw
          by_cases hlt' : w < N + gs.length
          · exact keep (fun k => f (lab k)) f (fun _ => rfl) w hlt'
          · have hw' : w = N + gs.length := by omega
            rw [hw']
            refine ⟨Pa ∪ Pb, hlt, ?_, hval⟩
            have hall : ∀ t ∈ Pa ∪ Pb, f (lab t) = lab ta := by
              intro t ht
              rcases Finset.mem_union.mp ht with ht | ht
              · rw [ha2 t ht ta hta, hf]
                dsimp only
                split
                · rfl
                · rfl
              · rw [hb2 t ht tb htb, hf]
                simp
            intro t ht t' ht'
            show f (lab t) = f (lab t')
            rw [hall t ht, hall t' ht']
      · refine same (Pa ∪ Pb) hlt ?_ hval
        intro t ht t' ht'
        rcases Finset.mem_union.mp ht with ht | ht
        · rcases Finset.mem_union.mp ht' with ht' | ht'
          · exact ha2 t ht t' ht'
          · exact absurd ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ hne
        · rcases Finset.mem_union.mp ht' with ht' | ht'
          · exact absurd ⟨⟨t', ht'⟩, ⟨t, ht⟩⟩ hne
          · exact hb2 t ht t' ht'
    | _ :: _ :: _ :: _, hl => simp at hl

theorem key_eq {K : ℕ} (a b a' b' : Fin K) (h1 : a = a' ∨ a = b') (h2 : b = a' ∨ b = b')
    (h3 : a' = a ∨ a' = b) (h4 : b' = a ∨ b' = b) : (min a b, max a b) = (min a' b', max a' b') := by
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_min, Fin.val_max] at *
  omega

theorem key_ne {K : ℕ} (a b u v : Fin K) (hab : a < b) :
    ((min u v, max u v) = (a, b) ↔ (u = a ∨ v = a) ∧ (u = b ∨ v = b)) := by
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_min, Fin.val_max, Fin.lt_def] at *
  omega

theorem key_same {K : ℕ} (a u v : Fin K) :
    ((min u v, max u v) = (a, a) ↔ u = a ∧ v = a) := by
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_min, Fin.val_max] at *
  omega

theorem mem_take_drop (gs : List Gate) (a b : ℕ) (g : Gate) (hg : g ∈ (gs.drop a).take (b - a)) :
    ∃ r, ∃ hr : r < gs.length, a ≤ r ∧ r < b ∧ gs[r] = g := by
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp hg
  rw [List.length_take, List.length_drop] at hr
  refine ⟨a + r, by omega, by omega, by omega, ?_⟩
  rw [← e]
  simp only [List.getElem_take, List.getElem_drop]

theorem floor41 {n m : ℕ} (G : Finset (Fin n × Fin m))
    (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (gs : List Gate) (p h : ℕ) (hph : p ≤ h) (hh : h ≤ gs.length)
    (hm : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hop : ∀ t : Fin gs.length, (gs.get t).op =
      if t.val < p then GateOp.or else if t.val < h then GateOp.and else GateOp.or)
    (o : ℕ) (ho : o < n + m + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide ((i, j) ∈ G)) :
    ∃ (r : Fin n → Fin (n + m)) (c : Fin m → Fin (n + m)),
      n + m ≤ (Finset.univ.image r ∪ Finset.univ.image c).card + p ∧
      p + 2 * (G.image (fun v : Fin n × Fin m => (min (r v.1) (c v.2), max (r v.1) (c v.2)))).card ≤
        gs.length + 1 := by
  classical
  obtain ⟨g1, hg1d⟩ : ∃ g1, g1 = (gs.drop 0).take (p - 0) := ⟨_, rfl⟩
  obtain ⟨g2, hg2d⟩ : ∃ g2, g2 = (gs.drop p).take (h - p) := ⟨_, rfl⟩
  obtain ⟨g3, hg3d⟩ : ∃ g3, g3 = (gs.drop h).take (gs.length - h) := ⟨_, rfl⟩
  have hl1 : g1.length = p := by rw [hg1d, List.length_take, List.length_drop]; omega
  have hl2 : g2.length = h - p := by rw [hg2d, List.length_take, List.length_drop]; omega
  have hl3 : g3.length = gs.length - h := by rw [hg3d, List.length_take, List.length_drop]; omega
  have hsplit : gs = g1 ++ g2 ++ g3 := by
    have e3 : g3 = (gs.drop p).drop (h - p) := by
      rw [hg3d, List.take_of_length_le (by rw [List.length_drop]), List.drop_drop]
      congr 1
      omega
    have e1 : g1 = gs.take p := by rw [hg1d]; simp
    rw [List.append_assoc, e3, hg2d, List.take_append_drop, e1, List.take_append_drop]
  have hg1 : ∀ g ∈ g1, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rw [hg1d] at hg
    obtain ⟨r, hr, h1, h2, e⟩ := mem_take_drop gs 0 p g hg
    have h3 := hop ⟨r, hr⟩
    simp only [h2, ↓reduceIte, List.get_eq_getElem] at h3
    rw [← e]
    exact ⟨h3, hm _ (List.getElem_mem hr)⟩
  have hg2 : ∀ g ∈ g2, g.op = GateOp.and ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rw [hg2d] at hg
    obtain ⟨r, hr, h1, h2, e⟩ := mem_take_drop gs p h g hg
    have h3 := hop ⟨r, hr⟩
    simp only [show ¬ r < p from by omega, h2, ↓reduceIte, List.get_eq_getElem] at h3
    rw [← e]
    exact ⟨h3, hm _ (List.getElem_mem hr)⟩
  have hg3 : ∀ g ∈ g3, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rw [hg3d] at hg
    obtain ⟨r, hr, h1, h2, e⟩ := mem_take_drop gs h gs.length g hg
    have h3 := hop ⟨r, hr⟩
    simp only [show ¬ r < p from by omega, show ¬ r < h from by omega, ↓reduceIte, List.get_eq_getElem] at h3
    rw [← e]
    exact ⟨h3, hm _ (List.getElem_mem hr)⟩
  obtain ⟨lab, hlab, hcard, hP0⟩ := orlab (n + m) g1 hg1
  rw [hl1] at hcard hP0
  have hPe : ∀ w, ∃ P : Finset ℕ, w < n + m + p → (∀ t ∈ P, t < n + m) ∧
      (∀ t ∈ P, ∀ t' ∈ P, lab t = lab t') ∧ ∀ x : List Bool, x.length = n + m →
        ((W g1 x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true) := by
    intro w
    by_cases hw : w < n + m + p
    · obtain ⟨P, hP⟩ := hP0 w hw
      exact ⟨P, fun _ => hP⟩
    · exact ⟨∅, fun h' => absurd h' hw⟩
  choose P hP using hPe
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Fin (n + m), ∀ i, (r i).val = lab i.val :=
    ⟨fun i => ⟨lab i.val, hlab _ (by have := i.isLt; omega)⟩, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin (n + m), ∀ j, (c j).val = lab (n + j.val) :=
    ⟨fun j => ⟨lab (n + j.val), hlab _ (by have := j.isLt; omega)⟩, fun _ => rfl⟩
  refine ⟨r, c, ?_, ?_⟩
  · have hsub : (Finset.range (n + m)).image lab ⊆
        (Finset.univ.image r ∪ Finset.univ.image c).image Fin.val := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at hk
      rw [Finset.mem_image]
      by_cases hkn : k < n
      · exact ⟨r ⟨k, hkn⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hr _⟩
      · refine ⟨c ⟨k - n, by omega⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        rw [hc]
        congr 1
        show n + (k - n) = k
        omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.univ.image r ∪ Finset.univ.image c) (f := Fin.val)
    omega
  obtain ⟨L, hL, hLc, hval⟩ := ortrace (n + m + h) g3 hg3 {o} (by
    intro f hf
    rw [Finset.mem_singleton] at hf
    rw [hf, hl3]
    omega)
  rw [Finset.card_singleton, hl3] at hLc
  obtain ⟨cells, hcells⟩ : ∃ cells : ℕ → Finset (Fin n × Fin m), cells = fun l =>
      Finset.univ.filter (fun v : Fin n × Fin m =>
        (W (g1 ++ g2) (PEqualNP.Represents.oneEach v.1 v.2)).getD l false = true) := ⟨_, rfl⟩
  have hmc : ∀ l (v : Fin n × Fin m), v ∈ cells l ↔
      (W (g1 ++ g2) (PEqualNP.Represents.oneEach v.1 v.2)).getD l false = true := by
    intro l v
    rw [hcells]
    simp
  have hstar : ∀ v : Fin n × Fin m, v ∈ G ↔ ∃ l ∈ L, v ∈ cells l := by
    intro v
    have h1 := hval (W (g1 ++ g2) (PEqualNP.Represents.oneEach v.1 v.2))
      (by rw [W_length, oneEach_len, List.length_append, hl1, hl2]; omega)
    have h2 := vo v.1 v.2
    rw [hsplit, W_append] at h2
    constructor
    · intro hv
      obtain ⟨l, hl, hw⟩ := h1.mp ⟨o, Finset.mem_singleton_self o, by rw [h2]; simpa using hv⟩
      exact ⟨l, hl, (hmc l v).mpr hw⟩
    · rintro ⟨l, hl, hv⟩
      obtain ⟨f, hf, hw⟩ := h1.mpr ⟨l, hl, (hmc l v).mp hv⟩
      rw [Finset.mem_singleton] at hf
      rw [hf, h2] at hw
      simpa using hw
  have hsubL : ∀ l ∈ L, cells l ⊆ G := fun l hl v hv => (hstar v).mpr ⟨l, hl, hv⟩
  have hatom : ∀ t, t < n + m + p → ∀ v : Fin n × Fin m,
      ((W g1 (PEqualNP.Represents.oneEach v.1 v.2)).getD t false = true ↔
        ∃ k ∈ P t, k = v.1.val ∨ k = n + v.2.val) := by
    intro t ht v
    rw [(hP t ht).2.2 _ (oneEach_len v.1 v.2)]
    simp only [oneEach_getD]
  have rep : ∀ l ∈ L, cells l = ∅ ∨ ∃ Q : Finset ℕ, (∀ t ∈ Q, t < n + m + p) ∧
      ∀ v : Fin n × Fin m, v ∈ cells l ↔ ∀ t ∈ Q, ∃ k ∈ P t, k = v.1.val ∨ k = n + v.2.val := by
    intro l hl
    rcases andrep (n + m + p) g2 hg2 l (by rw [hl2]; have := hL l hl; omega) with hd | ⟨Q, hQ, hq⟩
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have := (hmc l v).mp hv
      rw [W_append, hd _ (by rw [W_length, oneEach_len, hl1])] at this
      exact absurd this (by simp)
    · right
      refine ⟨Q, hQ, ?_⟩
      intro v
      rw [hmc, W_append, hq _ (by rw [W_length, oneEach_len, hl1])]
      constructor
      · intro hh t ht
        exact (hatom t (hQ t ht) v).mp (hh t ht)
      · intro hh t ht
        exact (hatom t (hQ t ht) v).mpr (hh t ht)
  have hkey : ∀ l ∈ L, ∀ v1 ∈ cells l, ∀ v2 ∈ cells l,
      (min (r v1.1) (c v1.2), max (r v1.1) (c v1.2)) = (min (r v2.1) (c v2.2), max (r v2.1) (c v2.2)) := by
    intro l hl v1 hv1 v2 hv2
    rcases rep l hl with he | ⟨Q, hQ, hq⟩
    · rw [he] at hv1
      exact absurd hv1 (Finset.notMem_empty _)
    · have link : ∀ t ∈ Q, ∀ k ∈ P t, ∀ v' ∈ cells l, lab k = lab v'.1.val ∨ lab k = lab (n + v'.2.val) := by
        intro t ht k hk v' hv'
        obtain ⟨k', hk', e⟩ := (hq v').mp hv' t ht
        have hs := (hP t (hQ t ht)).2.1 k hk k' hk'
        rcases e with e | e
        · left; rw [hs, e]
        · right; rw [hs, e]
      have hA : ∀ v ∈ cells l, ∃ t ∈ Q, n + v.2.val ∈ P t := by
        intro v hv
        by_contra hno
        obtain ⟨j', hj'⟩ := hrow v.1
        refine hj' (hsubL l hl ((hq (v.1, j')).mpr ?_))
        intro t ht
        obtain ⟨k, hk, e⟩ := (hq v).mp hv t ht
        rcases e with e | e
        · exact ⟨k, hk, Or.inl e⟩
        · exact absurd ⟨t, ht, e ▸ hk⟩ hno
      have hB : ∀ v ∈ cells l, ∃ t ∈ Q, v.1.val ∈ P t := by
        intro v hv
        by_contra hno
        obtain ⟨i', hi'⟩ := hcol v.2
        refine hi' (hsubL l hl ((hq (i', v.2)).mpr ?_))
        intro t ht
        obtain ⟨k, hk, e⟩ := (hq v).mp hv t ht
        rcases e with e | e
        · exact absurd ⟨t, ht, e ▸ hk⟩ hno
        · exact ⟨k, hk, Or.inr e⟩
      obtain ⟨t1, ht1, hk1⟩ := hB v1 hv1
      obtain ⟨t2, ht2, hk2⟩ := hA v1 hv1
      obtain ⟨t3, ht3, hk3⟩ := hB v2 hv2
      obtain ⟨t4, ht4, hk4⟩ := hA v2 hv2
      refine key_eq (r v1.1) (c v1.2) (r v2.1) (c v2.2) ?_ ?_ ?_ ?_
      · exact (link t1 ht1 _ hk1 v2 hv2).imp (fun e => Fin.ext (by rw [hr, hr, e])) (fun e => Fin.ext (by rw [hr, hc, e]))
      · exact (link t2 ht2 _ hk2 v2 hv2).imp (fun e => Fin.ext (by rw [hc, hr, e])) (fun e => Fin.ext (by rw [hc, hc, e]))
      · exact (link t3 ht3 _ hk3 v1 hv1).imp (fun e => Fin.ext (by rw [hr, hr, e])) (fun e => Fin.ext (by rw [hr, hc, e]))
      · exact (link t4 ht4 _ hk4 v1 hv1).imp (fun e => Fin.ext (by rw [hc, hr, e])) (fun e => Fin.ext (by rw [hc, hc, e]))
  have hlow : ∀ l ∈ L, (cells l).Nonempty → n + m + p ≤ l := by
    intro l hl hne
    by_contra hlt
    have hlt' : l < n + m + p := by omega
    have hp : ∀ v : Fin n × Fin m, v ∈ cells l ↔ ∃ k ∈ P l, k = v.1.val ∨ k = n + v.2.val := by
      intro v
      rw [hmc, W_stable g1 g2 _ l (by rw [oneEach_len, hl1]; exact hlt'), hatom l hlt' v]
    obtain ⟨v, hv⟩ := hne
    obtain ⟨k, hk, _⟩ := (hp v).mp hv
    have hkN := (hP l hlt').1 k hk
    by_cases hkn : k < n
    · obtain ⟨j', hj'⟩ := hrow ⟨k, hkn⟩
      exact hj' (hsubL l hl ((hp (⟨k, hkn⟩, j')).mpr ⟨k, hk, Or.inl rfl⟩))
    · obtain ⟨i', hi'⟩ := hcol ⟨k - n, by omega⟩
      exact hi' (hsubL l hl ((hp (i', ⟨k - n, by omega⟩)).mpr ⟨k, hk, Or.inr (by show k = n + (k - n); omega)⟩))
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = L.filter (fun l => (cells l).Nonempty) := ⟨_, rfl⟩
  have hLg1 : Lg.card ≤ h - p := by
    have hs : Lg ⊆ Finset.Ico (n + m + p) (n + m + h) := by
      intro l hl
      rw [hLg, Finset.mem_filter] at hl
      rw [Finset.mem_Ico]
      exact ⟨hlow l hl.1 hl.2, hL l hl.1⟩
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  have hLg2 : Lg.card ≤ L.card := by
    rw [hLg]
    exact Finset.card_filter_le _ _
  have himg : G.image (fun v : Fin n × Fin m => (min (r v.1) (c v.2), max (r v.1) (c v.2))) ⊆
      Lg.biUnion (fun l => (cells l).image
        (fun v : Fin n × Fin m => (min (r v.1) (c v.2), max (r v.1) (c v.2)))) := by
    intro κ hκ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨l, hl, hvl⟩ := (hstar v).mp hv
    rw [Finset.mem_biUnion]
    refine ⟨l, ?_, Finset.mem_image_of_mem _ hvl⟩
    rw [hLg, Finset.mem_filter]
    exact ⟨hl, ⟨v, hvl⟩⟩
  have hb1 := Finset.card_le_card himg
  have hb2 : (Lg.biUnion (fun l => (cells l).image
        (fun v : Fin n × Fin m => (min (r v.1) (c v.2), max (r v.1) (c v.2))))).card ≤ Lg.card * 1 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro l hl
    rw [hLg, Finset.mem_filter] at hl
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hb
    exact hkey l hl.1 v1 hv1 v2 hv2
  omega

theorem orbuild (N : ℕ) {ι β : Type} [DecidableEq ι] [DecidableEq β] (wr : ι → ℕ) (lab : ι → β)
    (pre : List Gate) : ∀ T : Finset ι, (∀ k ∈ T, wr k < N + pre.length) →
    ∃ ext : List Gate, (∀ g ∈ ext, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ext.length + (T.image lab).card = T.card ∧
      ∀ a ∈ T.image lab, ∃ w, w < N + pre.length + ext.length ∧ ∀ x : List Bool, x.length = N →
        ((W (pre ++ ext) x).getD w false = true ↔
          ∃ k ∈ T, lab k = a ∧ (W pre x).getD (wr k) false = true) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[], by simp, by simp, by simp⟩
  | insert k T hk ih =>
    intro hT
    obtain ⟨ext, hm, hlen, hv⟩ := ih (fun k' hk' => hT k' (Finset.mem_insert_of_mem hk'))
    have hwk := hT k (Finset.mem_insert_self k T)
    have up : ∀ a (x : List Bool), (∃ k' ∈ T, lab k' = a ∧ (W pre x).getD (wr k') false = true) →
        ∃ k' ∈ insert k T, lab k' = a ∧ (W pre x).getD (wr k') false = true := by
      rintro a x ⟨k', hk', h1, h2⟩
      exact ⟨k', Finset.mem_insert_of_mem hk', h1, h2⟩
    by_cases hin : lab k ∈ T.image lab
    · obtain ⟨w, hw, hwv⟩ := hv (lab k) hin
      refine ⟨ext ++ [⟨GateOp.or, [w, wr k]⟩], ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hm g h
        · rw [List.mem_singleton] at h
          subst h
          simp
      · rw [Finset.image_insert, Finset.insert_eq_of_mem hin, Finset.card_insert_of_notMem hk,
          List.length_append, List.length_singleton]
        omega
      · intro a ha
        rw [Finset.image_insert, Finset.insert_eq_of_mem hin] at ha
        by_cases e : a = lab k
        · refine ⟨N + pre.length + ext.length, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          intro x hx
          have htop := top_val (pre ++ ext) ⟨GateOp.or, [w, wr k]⟩ x
          rw [hx, List.length_append, ← Nat.add_assoc] at htop
          rw [← List.append_assoc, htop]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false,
            Bool.or_eq_true]
          rw [hwv x hx, W_stable pre ext x (wr k) (by rw [hx]; exact hwk), e]
          constructor
          · rintro (h | h)
            · exact up _ x h
            · exact ⟨k, Finset.mem_insert_self _ _, rfl, h⟩
          · rintro ⟨k', hk', h1, h2⟩
            rcases Finset.mem_insert.mp hk' with e' | hk'
            · rw [e'] at h2
              exact Or.inr h2
            · exact Or.inl ⟨k', hk', h1, h2⟩
        · obtain ⟨w', hw', hwv'⟩ := hv a ha
          refine ⟨w', by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          intro x hx
          rw [← List.append_assoc, W_stable (pre ++ ext) _ x w' (by rw [hx, List.length_append]; omega),
            hwv' x hx]
          constructor
          · exact up a x
          · rintro ⟨k', hk', h1, h2⟩
            rcases Finset.mem_insert.mp hk' with e' | hk'
            · rw [e'] at h1
              exact absurd h1.symm e
            · exact ⟨k', hk', h1, h2⟩
    · refine ⟨ext, hm, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.card_insert_of_notMem hin, Finset.card_insert_of_notMem hk]
        omega
      · intro a ha
        rw [Finset.image_insert, Finset.mem_insert] at ha
        by_cases e : a = lab k
        · refine ⟨wr k, by omega, ?_⟩
          intro x hx
          rw [W_stable pre ext x (wr k) (by rw [hx]; exact hwk), e]
          constructor
          · intro h
            exact ⟨k, Finset.mem_insert_self _ _, rfl, h⟩
          · rintro ⟨k', hk', h1, h2⟩
            rcases Finset.mem_insert.mp hk' with e' | hk'
            · rw [e'] at h2
              exact h2
            · exact absurd (Finset.mem_image.mpr ⟨k', hk', h1⟩) hin
        · have ha' : a ∈ T.image lab := by
            rcases ha with ha | ha
            · exact absurd ha e
            · exact ha
          obtain ⟨w', hw', hwv'⟩ := hv a ha'
          refine ⟨w', hw', ?_⟩
          intro x hx
          rw [hwv' x hx]
          constructor
          · exact up a x
          · rintro ⟨k', hk', h1, h2⟩
            rcases Finset.mem_insert.mp hk' with e' | hk'
            · rw [e'] at h1
              exact absurd h1.symm e
            · exact ⟨k', hk', h1, h2⟩

theorem andbuild (N : ℕ) {ι : Type} [DecidableEq ι] (a1 a2 : ι → ℕ) (pre : List Gate) :
    ∀ T : Finset ι, (∀ k ∈ T, a1 k < N + pre.length ∧ a2 k < N + pre.length) →
    ∃ ext : List Gate, (∀ g ∈ ext, g.op = GateOp.and ∧ g.inputs.length ≤ 2) ∧ ext.length = T.card ∧
      ∀ k ∈ T, ∃ w, w < N + pre.length + ext.length ∧ ∀ x : List Bool, x.length = N →
        ((W (pre ++ ext) x).getD w false = true ↔
          ((W pre x).getD (a1 k) false = true ∧ (W pre x).getD (a2 k) false = true)) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[], by simp, by simp, by simp⟩
  | insert k T hk ih =>
    intro hT
    obtain ⟨ext, hm, hlen, hv⟩ := ih (fun k' hk' => hT k' (Finset.mem_insert_of_mem hk'))
    obtain ⟨hk1, hk2⟩ := hT k (Finset.mem_insert_self k T)
    refine ⟨ext ++ [⟨GateOp.and, [a1 k, a2 k]⟩], ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hm g h
      · rw [List.mem_singleton] at h
        subst h
        simp
    · rw [Finset.card_insert_of_notMem hk, List.length_append, List.length_singleton, hlen]
    · intro k' hk'
      rcases Finset.mem_insert.mp hk' with e' | hk'
      · refine ⟨N + pre.length + ext.length, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
        intro x hx
        have htop := top_val (pre ++ ext) ⟨GateOp.and, [a1 k, a2 k]⟩ x
        rw [hx, List.length_append, ← Nat.add_assoc] at htop
        rw [← List.append_assoc, htop, e']
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true,
          Bool.and_eq_true]
        rw [W_stable pre ext x (a1 k) (by rw [hx]; exact hk1), W_stable pre ext x (a2 k) (by rw [hx]; exact hk2)]
      · obtain ⟨w', hw', hwv'⟩ := hv k' hk'
        refine ⟨w', by rw [List.length_append, List.length_singleton]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (pre ++ ext) _ x w' (by rw [hx, List.length_append]; omega),
          hwv' x hx]

theorem ops3 (g1 g2 g3 : List Gate) (h1 : ∀ g ∈ g1, g.op = GateOp.or) (h2 : ∀ g ∈ g2, g.op = GateOp.and)
    (h3 : ∀ g ∈ g3, g.op = GateOp.or) : ∀ t : Fin (g1 ++ g2 ++ g3).length,
    ((g1 ++ g2 ++ g3).get t).op = if t.val < g1.length then GateOp.or
      else if t.val < g1.length + g2.length then GateOp.and else GateOp.or := by
  rintro ⟨t, ht⟩
  simp only [List.get_eq_getElem]
  split_ifs with c1 c2
  · rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left c1]
    exact h1 _ (List.getElem_mem _)
  · rw [List.getElem_append_left (by rw [List.length_append]; exact c2),
      List.getElem_append_right (by omega)]
    exact h2 _ (List.getElem_mem _)
  · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    exact h3 _ (List.getElem_mem _)

theorem prefix41 {n m : ℕ} {β : Type} [DecidableEq β] (r : Fin n → β) (c : Fin m → β) :
    ∃ g1 : List Gate, (∀ g ∈ g1, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      g1.length + (Finset.univ.image r ∪ Finset.univ.image c).card = n + m ∧
      (∀ a ∈ Finset.univ.image r, ∃ w, w < n + m + g1.length ∧ ∀ (i : Fin n) (j : Fin m),
        ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ r i = a)) ∧
      (∀ a ∈ Finset.univ.image c, ∃ w, w < n + m + g1.length ∧ ∀ (i : Fin n) (j : Fin m),
        ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ c j = a)) ∧
      (∀ a ∈ Finset.univ.image r ∪ Finset.univ.image c, ∃ w, w < n + m + g1.length ∧
        ∀ (i : Fin n) (j : Fin m),
        ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ (r i = a ∨ c j = a))) := by
  classical
  obtain ⟨e1, hm1, hlen1, hv1⟩ := orbuild (n + m) (fun i : Fin n => i.val) r [] Finset.univ
    (by intro k _; have := k.isLt; simp only [List.length_nil]; omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero, W_nil, Finset.card_univ, Fintype.card_fin] at hlen1 hv1
  have hR1 : ∀ a, ∃ w, a ∈ Finset.univ.image r → w < n + m + e1.length ∧ ∀ (i : Fin n) (j : Fin m),
      ((W e1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ r i = a) := by
    intro a
    by_cases ha : a ∈ Finset.univ.image r
    · obtain ⟨w, hw, h⟩ := hv1 a ha
      refine ⟨w, fun _ => ⟨hw, ?_⟩⟩
      intro i j
      rw [h _ (oneEach_len i j)]
      simp only [oneEach_getD]
      constructor
      · rintro ⟨k, _, h1, h2 | h2⟩
        · rw [← Fin.ext h2]
          exact h1
        · have := k.isLt
          omega
      · intro h'
        exact ⟨i, Finset.mem_univ _, h', Or.inl rfl⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose wR hwR using hR1
  obtain ⟨e2, hm2, hlen2, hv2⟩ := orbuild (n + m) (fun j : Fin m => n + j.val) c e1 Finset.univ
    (by intro k _; have := k.isLt; omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hlen2
  have hC1 : ∀ a, ∃ w, a ∈ Finset.univ.image c → w < n + m + e1.length + e2.length ∧
      ∀ (i : Fin n) (j : Fin m),
      ((W (e1 ++ e2) (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ c j = a) := by
    intro a
    by_cases ha : a ∈ Finset.univ.image c
    · obtain ⟨w, hw, h⟩ := hv2 a ha
      refine ⟨w, fun _ => ⟨hw, ?_⟩⟩
      intro i j
      rw [h _ (oneEach_len i j)]
      constructor
      · rintro ⟨k, _, h1, h2⟩
        rw [W_input e1 _ _ (by rw [oneEach_len]; have := k.isLt; omega), oneEach_getD] at h2
        rcases h2 with h2 | h2
        · have := i.isLt
          omega
        · rw [← Fin.ext (show k.val = j.val by omega)]
          exact h1
      · intro h'
        refine ⟨j, Finset.mem_univ _, h', ?_⟩
        rw [W_input e1 _ _ (by rw [oneEach_len]; have := j.isLt; omega), oneEach_getD]
        exact Or.inr rfl
    · exact ⟨0, fun h => absurd h ha⟩
  choose wC hwC using hC1
  obtain ⟨T, hT⟩ : ∃ T : Finset (β ⊕ β), T = (Finset.univ.image r).disjSum (Finset.univ.image c) := ⟨_, rfl⟩
  have himg : T.image (Sum.elim id id) = Finset.univ.image r ∪ Finset.univ.image c := by
    ext a
    constructor
    · intro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      rw [hT] at hk
      rcases k with a | a
      · exact Finset.mem_union_left _ (Finset.inl_mem_disjSum.mp hk)
      · exact Finset.mem_union_right _ (Finset.inr_mem_disjSum.mp hk)
    · intro h
      rw [hT]
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_image.mpr ⟨Sum.inl a, Finset.inl_mem_disjSum.mpr h, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr a, Finset.inr_mem_disjSum.mpr h, rfl⟩
  have hTc : T.card = (Finset.univ.image r).card + (Finset.univ.image c).card := by
    rw [hT, Finset.card_disjSum]
  obtain ⟨e3, hm3, hlen3, hv3⟩ := orbuild (n + m) (Sum.elim wR wC) (Sum.elim id id) (e1 ++ e2) T (by
    intro k hk
    rw [hT] at hk
    rw [List.length_append]
    rcases k with a | a
    · have := (hwR a (Finset.inl_mem_disjSum.mp hk)).1
      simp only [Sum.elim_inl]
      omega
    · have := (hwC a (Finset.inr_mem_disjSum.mp hk)).1
      simp only [Sum.elim_inr]
      omega)
  rw [himg] at hlen3 hv3
  have hstR : ∀ a ∈ Finset.univ.image r, ∀ (i : Fin n) (j : Fin m),
      ((W (e1 ++ e2) (PEqualNP.Represents.oneEach i j)).getD (wR a) false = true ↔ r i = a) := by
    intro a ha i j
    rw [W_stable e1 e2 _ _ (by rw [oneEach_len]; exact (hwR a ha).1)]
    exact (hwR a ha).2 i j
  refine ⟨e1 ++ e2 ++ e3, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hm1 g h
      · exact hm2 g h
    · exact hm3 g h
  · simp only [List.length_append]
    omega
  · intro a ha
    refine ⟨wR a, by have := (hwR a ha).1; simp only [List.length_append]; omega, ?_⟩
    intro i j
    rw [W_stable (e1 ++ e2) e3 _ _ (by rw [oneEach_len, List.length_append]; have := (hwR a ha).1; omega)]
    exact hstR a ha i j
  · intro a ha
    refine ⟨wC a, by have := (hwC a ha).1; simp only [List.length_append]; omega, ?_⟩
    intro i j
    rw [W_stable (e1 ++ e2) e3 _ _ (by rw [oneEach_len, List.length_append]; have := (hwC a ha).1; omega)]
    exact (hwC a ha).2 i j
  · intro a ha
    obtain ⟨w, hw, h⟩ := hv3 a ha
    refine ⟨w, by simp only [List.length_append] at hw ⊢; omega, ?_⟩
    intro i j
    rw [h _ (oneEach_len i j)]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      rw [hT] at hk
      rcases k with a' | a'
      · simp only [Sum.elim_inl, id] at h1 h2
        rw [← h1]
        exact Or.inl ((hstR a' (Finset.inl_mem_disjSum.mp hk) i j).mp h2)
      · simp only [Sum.elim_inr, id] at h1 h2
        rw [← h1]
        exact Or.inr (((hwC a' (Finset.inr_mem_disjSum.mp hk)).2 i j).mp h2)
    · rintro (h' | h')
      · have hmem : a ∈ Finset.univ.image r := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h'⟩
        refine ⟨Sum.inl a, by rw [hT]; exact Finset.inl_mem_disjSum.mpr hmem, rfl, ?_⟩
        exact (hstR a hmem i j).mpr h'
      · have hmem : a ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h'⟩
        refine ⟨Sum.inr a, by rw [hT]; exact Finset.inr_mem_disjSum.mpr hmem, rfl, ?_⟩
        exact ((hwC a hmem).2 i j).mpr h'

theorem build41 {n m : ℕ} (G : Finset (Fin n × Fin m)) (hG : G.Nonempty)
    (r : Fin n → Fin (n + m)) (c : Fin m → Fin (n + m))
    (hdet : ∀ v w : Fin n × Fin m, (min (r v.1) (c v.2), max (r v.1) (c v.2)) =
      (min (r w.1) (c w.2), max (r w.1) (c w.2)) → (v ∈ G ↔ w ∈ G)) :
    ∃ (gs : List Gate) (p h : ℕ), p ≤ h ∧ h ≤ gs.length ∧
      p + (Finset.univ.image r ∪ Finset.univ.image c).card = n + m ∧
      gs.length + 1 = p + 2 * (G.image (fun v : Fin n × Fin m =>
        (min (r v.1) (c v.2), max (r v.1) (c v.2)))).card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ t : Fin gs.length, (gs.get t).op =
        if t.val < p then GateOp.or else if t.val < h then GateOp.and else GateOp.or) ∧
      ∃ o, o < n + m + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide ((i, j) ∈ G) := by
  classical
  obtain ⟨g1, hm1, hlen1, hR, hC, hU⟩ := prefix41 r c
  have hRe : ∀ a, ∃ w, a ∈ Finset.univ.image r → w < n + m + g1.length ∧ ∀ (i : Fin n) (j : Fin m),
      ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ r i = a) := by
    intro a
    by_cases ha : a ∈ Finset.univ.image r
    · obtain ⟨w, hw⟩ := hR a ha
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h ha⟩
  have hCe : ∀ a, ∃ w, a ∈ Finset.univ.image c → w < n + m + g1.length ∧ ∀ (i : Fin n) (j : Fin m),
      ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ c j = a) := by
    intro a
    by_cases ha : a ∈ Finset.univ.image c
    · obtain ⟨w, hw⟩ := hC a ha
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h ha⟩
  have hUe : ∀ a, ∃ w, a ∈ Finset.univ.image r ∪ Finset.univ.image c → w < n + m + g1.length ∧
      ∀ (i : Fin n) (j : Fin m),
      ((W g1 (PEqualNP.Represents.oneEach i j)).getD w false = true ↔ (r i = a ∨ c j = a)) := by
    intro a
    by_cases ha : a ∈ Finset.univ.image r ∪ Finset.univ.image c
    · obtain ⟨w, hw⟩ := hU a ha
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose wR hwR using hRe
  choose wC hwC using hCe
  choose wU hwU using hUe
  obtain ⟨K, hK⟩ : ∃ K, K = G.image (fun v : Fin n × Fin m =>
      (min (r v.1) (c v.2), max (r v.1) (c v.2))) := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨a1, ha1⟩ : ∃ a1 : Fin (n + m) × Fin (n + m) → ℕ, a1 = fun κ =>
      if κ.1 = κ.2 then wR κ.1 else wU κ.1 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : Fin (n + m) × Fin (n + m) → ℕ, a2 = fun κ =>
      if κ.1 = κ.2 then wC κ.1 else wU κ.2 := ⟨_, rfl⟩
  have hmr : ∀ i, r i ∈ Finset.univ.image r := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmc : ∀ j, c j ∈ Finset.univ.image c := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hκ : ∀ κ ∈ K, a1 κ < n + m + g1.length ∧ a2 κ < n + m + g1.length ∧ ∀ (i : Fin n) (j : Fin m),
      (((W g1 (PEqualNP.Represents.oneEach i j)).getD (a1 κ) false = true ∧
        (W g1 (PEqualNP.Represents.oneEach i j)).getD (a2 κ) false = true) ↔
        (min (r i) (c j), max (r i) (c j)) = κ) := by
    rintro ⟨a, b⟩ hab
    rw [hK] at hab
    obtain ⟨v, hv, e⟩ := Finset.mem_image.mp hab
    rw [Prod.mk.injEq] at e
    obtain ⟨ea, eb⟩ := e
    by_cases hab' : a = b
    · subst hab'
      have hu : r v.1 = a ∧ c v.2 = a := (key_same a (r v.1) (c v.2)).mp (by rw [ea, eb])
      have hra : a ∈ Finset.univ.image r := hu.1 ▸ hmr v.1
      have hca : a ∈ Finset.univ.image c := hu.2 ▸ hmc v.2
      rw [ha1, ha2]
      simp only [↓reduceIte]
      refine ⟨(hwR a hra).1, (hwC a hca).1, ?_⟩
      intro i j
      rw [(hwR a hra).2 i j, (hwC a hca).2 i j, key_same]
    · have hlt : a < b := by
        refine lt_of_le_of_ne ?_ hab'
        rw [← ea, ← eb]
        exact min_le_max
      have hmem : ∀ z, z = r v.1 ∨ z = c v.2 → z ∈ Finset.univ.image r ∪ Finset.univ.image c := by
        rintro z (hz | hz)
        · exact hz ▸ Finset.mem_union_left _ (hmr v.1)
        · exact hz ▸ Finset.mem_union_right _ (hmc v.2)
      have hua : a ∈ Finset.univ.image r ∪ Finset.univ.image c :=
        hmem a (by rw [← ea]; exact min_choice _ _)
      have hub : b ∈ Finset.univ.image r ∪ Finset.univ.image c :=
        hmem b (by rw [← eb]; exact max_choice _ _)
      rw [ha1, ha2]
      simp only [hab', ↓reduceIte]
      refine ⟨(hwU a hua).1, (hwU b hub).1, ?_⟩
      intro i j
      rw [(hwU a hua).2 i j, (hwU b hub).2 i j, key_ne a b (r i) (c j) hlt]
  obtain ⟨g2, hm2, hlen2, hv2⟩ := andbuild (n + m) a1 a2 g1 K (fun κ hk => ⟨(hκ κ hk).1, (hκ κ hk).2.1⟩)
  have hAe : ∀ κ, ∃ w, κ ∈ K → w < n + m + g1.length + g2.length ∧ ∀ (i : Fin n) (j : Fin m),
      ((W (g1 ++ g2) (PEqualNP.Represents.oneEach i j)).getD w false = true ↔
        (min (r i) (c j), max (r i) (c j)) = κ) := by
    intro κ
    by_cases hk : κ ∈ K
    · obtain ⟨w, hw, h⟩ := hv2 κ hk
      refine ⟨w, fun _ => ⟨hw, ?_⟩⟩
      intro i j
      rw [h _ (oneEach_len i j)]
      exact (hκ κ hk).2.2 i j
    · exact ⟨0, fun h => absurd h hk⟩
  choose wA hwA using hAe
  obtain ⟨l, hl⟩ : ∃ l : List ℕ, l = K.toList.map wA := ⟨_, rfl⟩
  have hll : l.length = K.card := by rw [hl, List.length_map, Finset.length_toList]
  have hKne : K.Nonempty := by rw [hK]; exact hG.image _
  have hlne : l ≠ [] := by
    intro h0
    have h1 : l.length = 0 := by rw [h0]; rfl
    have := Finset.card_pos.mpr hKne
    omega
  have hlmem : ∀ t, t ∈ l ↔ ∃ κ ∈ K, wA κ = t := by
    intro t
    rw [hl, List.mem_map]
    simp only [Finset.mem_toList]
  obtain ⟨g3, hlen3, hm3, o, ho, hvo⟩ := orchain (n + m + g1.length + g2.length) l hlne (by
    intro t ht
    obtain ⟨κ, hk, rfl⟩ := (hlmem t).mp ht
    exact (hwA κ hk).1)
  refine ⟨g1 ++ g2 ++ g3, g1.length, g1.length + g2.length, by omega, by simp only [List.length_append]; omega,
    hlen1, by simp only [List.length_append]; omega, ?_, ?_, o, by simp only [List.length_append]; omega, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨Or.inr (hm1 g h).1, (hm1 g h).2⟩
      · exact ⟨Or.inl (hm2 g h).1, (hm2 g h).2⟩
    · exact ⟨Or.inr (hm3 g h).1, (hm3 g h).2⟩
  · exact ops3 g1 g2 g3 (fun g hg => (hm1 g hg).1) (fun g hg => (hm2 g hg).1) (fun g hg => (hm3 g hg).1)
  · intro i j
    rw [Bool.eq_iff_iff, W_append, hvo _ (by rw [W_length, oneEach_len, List.length_append]; omega),
      decide_eq_true_iff]
    constructor
    · rintro ⟨t, ht, hval⟩
      obtain ⟨κ, hk, rfl⟩ := (hlmem t).mp ht
      have e := ((hwA κ hk).2 i j).mp hval
      have hk' := hk
      rw [hK] at hk'
      obtain ⟨v, hv, ev⟩ := Finset.mem_image.mp hk'
      exact (hdet (i, j) v (by rw [e, ← ev])).mpr hv
    · intro hij
      have hk : (min (r i) (c j), max (r i) (c j)) ∈ K := by
        rw [hK]
        exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      exact ⟨wA _, (hlmem _).mpr ⟨_, hk, rfl⟩, ((hwA _ hk).2 i j).mpr rfl⟩

end PEqualNP.Outside.L_meta_60941

theorem PEqualNP.Outside.L_meta_60941 :
∀ (n m q s : ℕ) (G : Finset (Fin n × Fin m)),
  G.Nonempty → (∀ i, ∃ j, (i,j) ∉ G) → (∀ j, ∃ i, (i,j) ∉ G) →
  let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p h : ℕ),
    p ≤ q ∧ p ≤ h ∧ h ≤ C.size ∧ C.size ≤ s ∧
    PEqualNP.MetaComplexity.Monotone2 C ∧
    (∀ t : Fin C.gates.length, (C.gates.get t).op =
      (if t.val < p then .or else if t.val < h then .and else .or)) ∧
    C.output < n + m + C.size ∧
    PEqualNP.Represents.Represents (fun i j => decide ((i,j) ∈ G)) C
  let key := fun (r : Fin n → Fin (n+m)) (c : Fin m → Fin (n+m)) (v : Fin n × Fin m) =>
    (min (r v.1) (c v.2), max (r v.1) (c v.2))
  let affordable := fun (r : Fin n → Fin (n+m)) (c : Fin m → Fin (n+m)) =>
    let d := n + m - ((Finset.univ.image r) ∪ (Finset.univ.image c)).card
    d ≤ q ∧ d + 2 * (G.image (key r c)).card - 1 ≤ s
  (fits → ∃ r c, affordable r c) ∧
    ((∃ r c, affordable r c ∧ ∀ v w, key r c v = key r c w → (v ∈ G ↔ w ∈ G)) → fits) := by
  intro n m q s G hG hrow hcol
  dsimp only
  constructor
  · rintro ⟨C, p, h, hpq, hph, hh, hsz, hM, hop, ho, hv⟩
    obtain ⟨r, c, h1, h2⟩ := PEqualNP.Outside.L_meta_60941.floor41 G hrow hcol C.gates p h hph hh
      (fun g hg => (hM g hg).2) hop C.output ho (fun i j => hv i j)
    have hsz' : C.gates.length ≤ s := hsz
    exact ⟨r, c, by omega, by omega⟩
  · rintro ⟨r, c, ⟨hd, hs⟩, hdet⟩
    obtain ⟨gs, p, h, hph, hh, hp, hlen, hmo, hop, o, ho, hvo⟩ :=
      PEqualNP.Outside.L_meta_60941.build41 G hG r c hdet
    refine ⟨⟨gs, o⟩, p, h, by omega, hph, hh, ?_, ?_, hop, ho, hvo⟩
    · show gs.length ≤ s
      omega
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
