import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60942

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
        (∀ x : List Bool, x.length = N →
          ((W pre x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true)) ∧
        (N = ((Finset.range N).image lab).card + pre.length → N ≤ w → 2 ≤ P.card) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨id, fun k hk => hk, ?_, ?_⟩
    · simp
    · intro w hw
      refine ⟨{w}, by simpa using hw, ?_, ?_, ?_⟩
      · intro t ht t' ht'
        rw [Finset.mem_singleton] at ht ht'
        rw [ht, ht']
      · intro x _
        simp [W_nil]
      · intro _ h2
        simp only [List.length_nil] at hw
        omega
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
      · obtain ⟨P, h1, h2, h3, _⟩ := hP a ha
        exact ⟨P, h1, h2, h3⟩
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro x hx
        rw [List.getD_eq_default _ _ (by rw [W_length, hx]; omega)]
        simp
    have keep : ∀ (lab' : ℕ → ℕ) (f : ℕ → ℕ), (∀ k, lab' k = f (lab k)) →
        (N = ((Finset.range N).image lab').card + (gs.length + 1) →
          N = ((Finset.range N).image lab).card + gs.length) → ∀ w, w < N + gs.length →
        ∃ P : Finset ℕ, (∀ t ∈ P, t < N) ∧ (∀ t ∈ P, ∀ t' ∈ P, lab' t = lab' t') ∧
        (∀ x : List Bool, x.length = N →
          ((W (gs ++ [g]) x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true)) ∧
        (N = ((Finset.range N).image lab').card + (gs.length + 1) → N ≤ w → 2 ≤ P.card) := by
      intro lab' f hf htr w hw
      obtain ⟨P, h1, h2, h3, h4⟩ := hP w hw
      refine ⟨P, h1, ?_, ?_, fun ht hw' => h4 (htr ht) hw'⟩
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
            (∀ x : List Bool, x.length = N →
              ((W (gs ++ [g]) x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true)) ∧
            (N = ((Finset.range N).image lab).card + (gs.length + 1) → N ≤ w → 2 ≤ P.card) := by
      intro PN h1 h2 h3
      refine ⟨lab, hlab, by omega, ?_⟩
      intro w hw
      by_cases hlt : w < N + gs.length
      · exact keep lab id (fun _ => rfl) (fun ht => by omega) w hlt
      · have hw' : w = N + gs.length := by omega
        rw [hw']
        exact ⟨PN, h1, h2, h3, fun ht _ => by omega⟩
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
        have hcl : ((Finset.range N).image lab).card ≤
            ((Finset.range N).image (fun k => f (lab k))).card + 1 := by
          have hsub : (Finset.range N).image lab ⊆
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
        refine ⟨fun k => f (lab k), ?_, by omega, ?_⟩
        · intro k hk
          rw [hf]
          dsimp only
          split
          · exact hlab ta (ha1 ta hta)
          · exact hlab k hk
        · intro w hw
          by_cases hlt' : w < N + gs.length
          · exact keep (fun k => f (lab k)) f (fun _ => rfl) (fun ht => by omega) w hlt'
          · have hw' : w = N + gs.length := by omega
            rw [hw']
            refine ⟨Pa ∪ Pb, hlt, ?_, hval, ?_⟩
            swap
            · intro ht _
              have hne : lab ta ≠ lab tb := by
                intro hlab'
                have himg : (Finset.range N).image (fun k => f (lab k)) = (Finset.range N).image lab := by
                  refine Finset.image_congr ?_
                  intro k _
                  rw [hf]
                  dsimp only
                  split
                  · rename_i hk
                    rw [hk, hlab']
                  · rfl
                rw [himg] at ht
                omega
              have hne' : ta ≠ tb := fun e => hne (by rw [e])
              have := Finset.one_lt_card.mpr ⟨ta, Finset.mem_union_left _ hta, tb, Finset.mem_union_right _ htb, hne'⟩
              omega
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

theorem keyn_eq (a b a' b' : ℕ) (h1 : a = a' ∨ a = b') (h2 : b = a' ∨ b = b')
    (h3 : a' = a ∨ a' = b) (h4 : b' = a ∨ b' = b) : (min a b, max a b) = (min a' b', max a' b') := by
  simp only [Prod.mk.injEq]
  omega

theorem mem_take_drop (gs : List Gate) (a b : ℕ) (g : Gate) (hg : g ∈ (gs.drop a).take (b - a)) :
    ∃ r, ∃ hr : r < gs.length, a ≤ r ∧ r < b ∧ gs[r] = g := by
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp hg
  rw [List.length_take, List.length_drop] at hr
  refine ⟨a + r, by omega, by omega, by omega, ?_⟩
  rw [← e]
  simp only [List.getElem_take, List.getElem_drop]

theorem floor42 {n m : ℕ} (G : Finset (Fin n × Fin m))
    (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (gs : List Gate) (p h : ℕ) (hph : p ≤ h) (hh : h ≤ gs.length)
    (hm : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hop : ∀ t : Fin gs.length, (gs.get t).op =
      if t.val < p then GateOp.or else if t.val < h then GateOp.and else GateOp.or)
    (o : ℕ) (ho : o < n + m + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide ((i, j) ∈ G)) :
    ∃ (lab : ℕ → ℕ) (P : ℕ → Finset ℕ),
      n + m ≤ ((Finset.range (n + m)).image lab).card + p ∧
      p + 2 * (G.image (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val))))).card ≤
        gs.length + 1 ∧
      ∀ t, t < p → (∀ k ∈ P t, k < n + m) ∧ (∀ k ∈ P t, ∀ k' ∈ P t, lab k = lab k') ∧
        (∀ (i : Fin n) (j : Fin m), ((W gs (PEqualNP.Represents.oneEach i j)).getD (n + m + t) false = true ↔
          ∃ k ∈ P t, k = i.val ∨ k = n + j.val)) ∧
        (n + m = ((Finset.range (n + m)).image lab).card + p → 2 ≤ (P t).card) := by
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
      (∀ t ∈ P, ∀ t' ∈ P, lab t = lab t') ∧ (∀ x : List Bool, x.length = n + m →
        ((W g1 x).getD w false = true ↔ ∃ t ∈ P, x.getD t false = true)) ∧
      (n + m = ((Finset.range (n + m)).image lab).card + p → n + m ≤ w → 2 ≤ P.card) := by
    intro w
    by_cases hw : w < n + m + p
    · obtain ⟨P, hP⟩ := hP0 w hw
      exact ⟨P, fun _ => hP⟩
    · exact ⟨∅, fun h' => absurd h' hw⟩
  choose P hP using hPe
  refine ⟨lab, fun t => P (n + m + t), hcard, ?_, ?_⟩
  swap
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hP (n + m + t) (by omega)
    refine ⟨h1, h2, ?_, fun he => h4 he (by omega)⟩
    intro i j
    rw [hsplit, List.append_assoc, W_stable g1 _ _ _ (by rw [oneEach_len, hl1]; omega), h3 _ (oneEach_len i j)]
    simp only [oneEach_getD]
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
    rw [(hP t ht).2.2.1 _ (oneEach_len v.1 v.2)]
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
      (min (lab v1.1.val) (lab (n + v1.2.val)), max (lab v1.1.val) (lab (n + v1.2.val))) =
        (min (lab v2.1.val) (lab (n + v2.2.val)), max (lab v2.1.val) (lab (n + v2.2.val))) := by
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
      exact keyn_eq _ _ _ _ (link t1 ht1 _ hk1 v2 hv2) (link t2 ht2 _ hk2 v2 hv2)
        (link t3 ht3 _ hk3 v1 hv1) (link t4 ht4 _ hk4 v1 hv1)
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
  have himg : G.image (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val)))) ⊆
      Lg.biUnion (fun l => (cells l).image
        (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val))))) := by
    intro κ hκ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨l, hl, hvl⟩ := (hstar v).mp hv
    rw [Finset.mem_biUnion]
    refine ⟨l, ?_, Finset.mem_image_of_mem _ hvl⟩
    rw [hLg, Finset.mem_filter]
    exact ⟨hl, ⟨v, hvl⟩⟩
  have hb1 := Finset.card_le_card himg
  have hb2 : (Lg.biUnion (fun l => (cells l).image
        (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val)))))).card ≤ Lg.card * 1 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro l hl
    rw [hLg, Finset.mem_filter] at hl
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hb
    exact hkey l hl.1 v1 hv1 v2 hv2
  omega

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

theorem pureprice (lo hi q A B : ℕ) (hlh : lo ≤ hi) (hA1 : 1 ≤ A) (hA : A ≤ lo) (hB1 : 1 ≤ B) (hB : B ≤ hi)
    (he : lo + hi ≤ A + B + q) :
    min q (lo + hi - 2) + 2 * (lo - min (min q (lo + hi - 2)) (lo - 1)) *
      (hi - (min q (lo + hi - 2) - min (min q (lo + hi - 2)) (lo - 1))) + A + B ≤ lo + hi + 2 * A * B := by
  have hAB : 2 * A + 2 * B ≤ 2 * A * B + 2 := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hA1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hB1
    nlinarith [Nat.zero_le (a' * b')]
  by_cases h1 : lo + hi - 2 ≤ q
  · have hu : min q (lo + hi - 2) = lo + hi - 2 := by omega
    have hx : min (lo + hi - 2) (lo - 1) = lo - 1 := by omega
    rw [hu, hx]
    have e1 : lo - (lo - 1) = 1 := by omega
    have e2 : hi - (lo + hi - 2 - (lo - 1)) = 1 := by omega
    rw [e1, e2]
    omega
  · by_cases h2 : q ≤ lo - 1
    · have hu : min q (lo + hi - 2) = q := by omega
      have hx : min q (lo - 1) = q := by omega
      rw [hu, hx]
      have e2 : hi - (q - q) = hi := by omega
      rw [e2]
      obtain ⟨w, rfl⟩ : ∃ w, lo = q + w := ⟨lo - q, by omega⟩
      rw [Nat.add_sub_cancel_left]
      obtain ⟨eb, rfl⟩ : ∃ eb, hi = B + eb := ⟨hi - B, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, A = w + eb + z := ⟨A - (w + eb), by omega⟩
      have hwB : w ≤ B := by omega
      nlinarith [Nat.mul_le_mul_left eb hwB, Nat.mul_le_mul_left z hB1]
    · have hu : min q (lo + hi - 2) = q := by omega
      have hx : min q (lo - 1) = lo - 1 := by omega
      rw [hu, hx]
      have e1 : lo - (lo - 1) = 1 := by omega
      have e2 : hi - (q - (lo - 1)) = lo + hi - 1 - q := by omega
      rw [e1, e2]
      omega

theorem purify (lo hi A B mu d K2 : ℕ) (hA1 : 1 ≤ A) (hA : A ≤ lo) (hB1 : 1 ≤ B) (hB : B ≤ hi)
    (hmA : mu ≤ A) (hmB : mu ≤ B) (hd : lo + hi + mu ≤ A + B + d)
    (hK : 2 * A * B + 2 * mu ≤ K2 + 2 * mu * mu) :
    ∃ A0 B0, 1 ≤ A0 ∧ A0 ≤ lo ∧ 1 ≤ B0 ∧ B0 ≤ hi ∧ lo + hi ≤ A0 + B0 + d ∧
      lo + hi + 2 * A0 * B0 ≤ A0 + B0 + d + K2 ∧
      ((1 ≤ mu ∨ lo + hi < A + B + d) → lo + hi + 2 * A0 * B0 < A0 + B0 + d + K2) := by
  by_cases h0 : mu = 0
  · subst h0
    exact ⟨A, B, hA1, hA, hB1, hB, by omega, by omega, by rintro (h | h) <;> omega⟩
  · by_cases hb : mu < B
    · obtain ⟨B0, rfl⟩ : ∃ B0, B = B0 + mu := ⟨B - mu, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, A = mu + z := ⟨A - mu, by omega⟩
      have hK' : 2 * (mu + z) * B0 + 2 * mu ≤ K2 := by nlinarith [Nat.zero_le (mu * z)]
      exact ⟨mu + z, B0, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩
    · have hBm : B = mu := by omega
      subst hBm
      by_cases ha : B < A
      · obtain ⟨A0, rfl⟩ : ∃ A0, A = A0 + B := ⟨A - B, by omega⟩
        have hK' : 2 * A0 * B + 2 * B ≤ K2 := by nlinarith
        exact ⟨A0, B, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩
      · have hAm : A = B := by omega
        subst hAm
        have hK' : 2 * A ≤ K2 := by omega
        by_cases h2 : 2 ≤ A
        · refine ⟨1, A - 1, by omega, by omega, by omega, by omega, by omega, ?_, fun _ => ?_⟩
          · omega
          · omega
        · refine ⟨1, 1, by omega, by omega, by omega, by omega, by omega, ?_, fun _ => ?_⟩
          · omega
          · omega

theorem arithLH (lo hi q A B mu d K2 : ℕ) (hlh : lo ≤ hi) (hA1 : 1 ≤ A) (hA : A ≤ lo) (hB1 : 1 ≤ B)
    (hB : B ≤ hi) (hmA : mu ≤ A) (hmB : mu ≤ B) (hd : lo + hi + mu ≤ A + B + d) (hdq : d ≤ q)
    (hK : 2 * A * B + 2 * mu ≤ K2 + 2 * mu * mu) :
    min q (lo + hi - 2) + 2 * (lo - min (min q (lo + hi - 2)) (lo - 1)) *
      (hi - (min q (lo + hi - 2) - min (min q (lo + hi - 2)) (lo - 1))) ≤ d + K2 ∧
    (min q (lo + hi - 2) + 2 * (lo - min (min q (lo + hi - 2)) (lo - 1)) *
      (hi - (min q (lo + hi - 2) - min (min q (lo + hi - 2)) (lo - 1))) = d + K2 →
      mu = 0 ∧ lo + hi = A + B + d) := by
  obtain ⟨A0, B0, h1, h2, h3, h4, h5, h6, h7⟩ := purify lo hi A B mu d K2 hA1 hA hB1 hB hmA hmB hd hK
  have hp := pureprice lo hi q A0 B0 hlh h1 h2 h3 h4 (by omega)
  constructor
  · omega
  · intro heq
    by_contra hne
    have hs := h7 (by omega)
    omega

theorem arith42 (a b q A B mu d K2 : ℕ) (hA1 : 1 ≤ A) (hA : A ≤ a) (hB1 : 1 ≤ B)
    (hB : B ≤ b) (hmA : mu ≤ A) (hmB : mu ≤ B) (hd : a + b + mu ≤ A + B + d) (hdq : d ≤ q)
    (hK : 2 * A * B + 2 * mu ≤ K2 + 2 * mu * mu) :
    min q (min a b + max a b - 2) + 2 * (min a b - min (min q (min a b + max a b - 2)) (min a b - 1)) *
      (max a b - (min q (min a b + max a b - 2) - min (min q (min a b + max a b - 2)) (min a b - 1))) ≤ d + K2 ∧
    (min q (min a b + max a b - 2) + 2 * (min a b - min (min q (min a b + max a b - 2)) (min a b - 1)) *
      (max a b - (min q (min a b + max a b - 2) - min (min q (min a b + max a b - 2)) (min a b - 1))) = d + K2 →
      mu = 0 ∧ a + b = A + B + d) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact arithLH a b q A B mu d K2 h hA1 hA hB1 hB hmA hmB hd hdq hK
  · rw [min_eq_right h, max_eq_left h]
    have e : 2 * B * A = 2 * A * B := by ring
    obtain ⟨h1, h2⟩ := arithLH b a q B A mu d K2 h hB1 hB hA1 hA hmB hmA (by omega) hdq (by omega)
    refine ⟨h1, fun he => ?_⟩
    have := h2 he
    omega

theorem pos42 (a b q : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ min q (min a b + max a b - 2) + 2 * (min a b - min (min q (min a b + max a b - 2)) (min a b - 1)) *
      (max a b - (min q (min a b + max a b - 2) - min (min q (min a b + max a b - 2)) (min a b - 1))) := by
  have h1 : 1 ≤ min a b - min (min q (min a b + max a b - 2)) (min a b - 1) := by omega
  have h2 : 1 ≤ max a b - (min q (min a b + max a b - 2) - min (min q (min a b + max a b - 2)) (min a b - 1)) := by
    omega
  have := Nat.mul_le_mul h1 h2
  rw [Nat.mul_assoc]
  omega

theorem choose42 (a b q : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : ∃ xa xb, xa + 1 ≤ a ∧ xb + 1 ≤ b ∧ xa + xb ≤ q ∧
    xa + xb + 2 * (a - xa) * (b - xb) =
    min q (min a b + max a b - 2) + 2 * (min a b - min (min q (min a b + max a b - 2)) (min a b - 1)) *
      (max a b - (min q (min a b + max a b - 2) - min (min q (min a b + max a b - 2)) (min a b - 1))) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    obtain ⟨u, hu⟩ : ∃ u, u = min q (a + b - 2) := ⟨_, rfl⟩
    rw [← hu]
    obtain ⟨x, hx⟩ : ∃ x, x = min u (a - 1) := ⟨_, rfl⟩
    rw [← hx]
    exact ⟨x, u - x, by omega, by omega, by omega, by omega⟩
  · rw [min_eq_right h, max_eq_left h]
    obtain ⟨u, hu⟩ : ∃ u, u = min q (b + a - 2) := ⟨_, rfl⟩
    rw [← hu]
    obtain ⟨x, hx⟩ : ∃ x, x = min u (b - 1) := ⟨_, rfl⟩
    rw [← hx]
    have e : 2 * (a - (u - x)) * (b - x) = 2 * (b - x) * (a - (u - x)) := by ring
    exact ⟨u - x, x, by omega, by omega, by omega, by omega⟩

theorem Kbound {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (lab : ℕ → ℕ) :
    2 * (S.image (fun i : Fin n => lab i.val)).card * (T.image (fun j : Fin m => lab (n + j.val))).card +
      2 * (S.image (fun i : Fin n => lab i.val) ∩ T.image (fun j : Fin m => lab (n + j.val))).card ≤
    2 * ((S ×ˢ T).image (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val))))).card +
      2 * (S.image (fun i : Fin n => lab i.val) ∩ T.image (fun j : Fin m => lab (n + j.val))).card *
        (S.image (fun i : Fin n => lab i.val) ∩ T.image (fun j : Fin m => lab (n + j.val))).card := by
  classical
  obtain ⟨RS, hRS⟩ : ∃ RS, RS = S.image (fun i : Fin n => lab i.val) := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ CT, CT = T.image (fun j : Fin m => lab (n + j.val)) := ⟨_, rfl⟩
  rw [← hRS, ← hCT]
  obtain ⟨M, hM⟩ : ∃ M, M = RS ∩ CT := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨Dr, hDr⟩ : ∃ Dr, Dr = (RS ×ˢ CT).filter (fun z => z.1 ∈ CT ∧ z.2 ∈ RS ∧ z.1 ≠ z.2) := ⟨_, rfl⟩
  obtain ⟨Dk, hDk⟩ : ∃ Dk, Dk = (RS ×ˢ CT).filter (fun z => ¬ (z.1 ∈ CT ∧ z.2 ∈ RS ∧ z.1 ≠ z.2)) := ⟨_, rfl⟩
  have h1 : Dr.card + Dk.card = RS.card * CT.card := by
    rw [hDr, hDk, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have h2 : Dk.card ≤ ((S ×ˢ T).image (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val))))).card := by
    have hinj : Set.InjOn (fun z : ℕ × ℕ => (min z.1 z.2, max z.1 z.2)) (Dk : Set (ℕ × ℕ)) := by
      intro z hz z' hz' he
      rw [Finset.mem_coe, hDk, Finset.mem_filter, Finset.mem_product] at hz hz'
      simp only [Prod.mk.injEq] at he
      have hc : (z.1 = z'.1 ∧ z.2 = z'.2) ∨ (z.1 = z'.2 ∧ z.2 = z'.1 ∧ z.1 ≠ z.2) := by omega
      rcases hc with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · exact Prod.ext e1 e2
      · exact absurd ⟨e1 ▸ hz'.1.2, e2 ▸ hz'.1.1, e3⟩ hz.2
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card ?_
    intro κ hκ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hκ
    rw [hDk, Finset.mem_filter, Finset.mem_product, hRS, hCT] at hz
    obtain ⟨i, hi, e1⟩ := Finset.mem_image.mp hz.1.1
    obtain ⟨j, hj, e2⟩ := Finset.mem_image.mp hz.1.2
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
    simp only [e1, e2]
  have h3 : Dr.card + M.card ≤ M.card * M.card := by
    have ha : ((M ×ˢ M).filter (fun z => z.1 ≠ z.2)).card + ((M ×ˢ M).filter (fun z => ¬ z.1 ≠ z.2)).card =
        M.card * M.card := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
    have hb : Dr.card ≤ ((M ×ˢ M).filter (fun z => z.1 ≠ z.2)).card := by
      refine Finset.card_le_card ?_
      intro z hz
      rw [hDr, Finset.mem_filter, Finset.mem_product] at hz
      rw [Finset.mem_filter, Finset.mem_product, hM, Finset.mem_inter, Finset.mem_inter]
      exact ⟨⟨⟨hz.1.1, hz.2.1⟩, ⟨hz.2.2.1, hz.1.2⟩⟩, hz.2.2.2⟩
    have hc : M.card ≤ ((M ×ˢ M).filter (fun z => ¬ z.1 ≠ z.2)).card := by
      have hi : Function.Injective (fun x : ℕ => (x, x)) := fun x y e => (Prod.mk.inj e).1
      rw [← Finset.card_image_of_injective M hi]
      refine Finset.card_le_card ?_
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hx⟩, fun hne => hne rfl⟩
    omega
  nlinarith [h1, h2, h3]

theorem Lbound {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (lab : ℕ → ℕ) (X Y : Finset ℕ)
    (hX : X ⊆ S.image (fun i : Fin n => i.val) ∪ T.image (fun j : Fin m => n + j.val) ∪ Y) :
    (X.image lab).card ≤ (S.image (fun i : Fin n => lab i.val) ∪
      T.image (fun j : Fin m => lab (n + j.val))).card + Y.card := by
  classical
  have hsub : X.image lab ⊆ (S.image (fun i : Fin n => lab i.val) ∪
      T.image (fun j : Fin m => lab (n + j.val))) ∪ Y.image lab := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp (hX hk) with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.image (fun i : Fin n => lab i.val) ∪
      T.image (fun j : Fin m => lab (n + j.val))) (Y.image lab)
  have h3 := Finset.card_image_le (s := Y) (f := lab)
  omega

theorem pins_card {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (S.image (fun i : Fin n => i.val) ∪ T.image (fun j : Fin m => n + j.val)).card = S.card + T.card ∧
    S.image (fun i : Fin n => i.val) ∪ T.image (fun j : Fin m => n + j.val) ⊆ Finset.range (n + m) := by
  classical
  have h1 : (S.image (fun i : Fin n => i.val)).card = S.card :=
    Finset.card_image_of_injective S (fun x y e => Fin.ext e)
  have h2 : (T.image (fun j : Fin m => n + j.val)).card = T.card :=
    Finset.card_image_of_injective T (fun x y e => Fin.ext (by have : n + x.val = n + y.val := e; omega))
  have h3 : S.image (fun i : Fin n => i.val) ∩ T.image (fun j : Fin m => n + j.val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_inter] at hk
    obtain ⟨i, _, e1⟩ := Finset.mem_image.mp hk.1
    obtain ⟨j, _, e2⟩ := Finset.mem_image.mp hk.2
    have := i.isLt
    have e1' : i.val = k := e1
    have e2' : n + j.val = k := e2
    omega
  have h4 := Finset.card_union_add_card_inter (S.image (fun i : Fin n => i.val)) (T.image (fun j : Fin m => n + j.val))
  rw [h3, Finset.card_empty] at h4
  refine ⟨by omega, ?_⟩
  intro k hk
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp hk with h | h
  · obtain ⟨i, _, e1⟩ := Finset.mem_image.mp h
    have := i.isLt
    have e1' : i.val = k := e1
    omega
  · obtain ⟨j, _, e2⟩ := Finset.mem_image.mp h
    have := j.isLt
    have e2' : n + j.val = k := e2
    omega

theorem lower42 {n m : ℕ} (q : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
    (gs : List Gate) (p h : ℕ) (hpq : p ≤ q) (hph : p ≤ h) (hh : h ≤ gs.length)
    (hm : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (hop : ∀ t : Fin gs.length, (gs.get t).op =
      if t.val < p then GateOp.or else if t.val < h then GateOp.and else GateOp.or)
    (o : ℕ) (ho : o < n + m + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide (i ∈ S ∧ j ∈ T)) :
    min q (min S.card T.card + max S.card T.card - 2) +
      2 * (min S.card T.card - min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1)) *
      (max S.card T.card - (min q (min S.card T.card + max S.card T.card - 2) -
        min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1))) ≤ gs.length + 1 ∧
    (min q (min S.card T.card + max S.card T.card - 2) +
      2 * (min S.card T.card - min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1)) *
      (max S.card T.card - (min q (min S.card T.card + max S.card T.card - 2) -
        min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1))) = gs.length + 1 →
      ∀ t, t < p →
        (∃ U : Finset (Fin n), U.Nonempty ∧ U ⊆ S ∧ ∀ (i : Fin n) (j : Fin m),
          (W gs (PEqualNP.Represents.oneEach i j)).getD (n + m + t) false = decide (i ∈ U)) ∨
        (∃ V : Finset (Fin m), V.Nonempty ∧ V ⊆ T ∧ ∀ (i : Fin n) (j : Fin m),
          (W gs (PEqualNP.Represents.oneEach i j)).getD (n + m + t) false = decide (j ∈ V))) := by
  classical
  have hrow : ∀ i : Fin n, ∃ j : Fin m, (i, j) ∉ S ×ˢ T := by
    intro i
    obtain ⟨j, hj⟩ := hTc
    exact ⟨j, fun hmem => (Finset.mem_compl.mp hj) (Finset.mem_product.mp hmem).2⟩
  have hcol : ∀ j : Fin m, ∃ i : Fin n, (i, j) ∉ S ×ˢ T := by
    intro j
    obtain ⟨i, hi⟩ := hSc
    exact ⟨i, fun hmem => (Finset.mem_compl.mp hi) (Finset.mem_product.mp hmem).1⟩
  obtain ⟨lab, P, hcard, hsz, hpre⟩ := floor42 (S ×ˢ T) hrow hcol gs p h hph hh hm hop o ho (by
    intro i j
    rw [vo i j]
    simp only [Finset.mem_product])
  obtain ⟨RS, hRS⟩ : ∃ RS, RS = S.image (fun i : Fin n => lab i.val) := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ CT, CT = T.image (fun j : Fin m => lab (n + j.val)) := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ PS, PS = S.image (fun i : Fin n => i.val) := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ PT, PT = T.image (fun j : Fin m => n + j.val) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = Finset.range (n + m) \ (PS ∪ PT) := ⟨_, rfl⟩
  have hKb := Kbound S T lab
  rw [← hRS, ← hCT] at hKb
  obtain ⟨hpc, hpsub⟩ := pins_card S T
  rw [← hPS, ← hPT] at hpc hpsub
  have hOc : O.card + (S.card + T.card) = n + m := by
    have := Finset.card_sdiff_add_card_inter (Finset.range (n + m)) (PS ∪ PT)
    rw [Finset.inter_eq_right.mpr hpsub, Finset.card_range, hpc, ← hO] at this
    exact this
  have hLb : ∀ X Y : Finset ℕ, X ⊆ PS ∪ PT ∪ Y → (X.image lab).card ≤ (RS ∪ CT).card + Y.card := by
    intro X Y hX
    rw [hRS, hCT]
    exact Lbound S T lab X Y (by rw [← hPS, ← hPT]; exact hX)
  have hL1 := hLb (Finset.range (n + m)) O (by
    intro k hk
    by_cases hk' : k ∈ PS ∪ PT
    · exact Finset.mem_union_left _ hk'
    · exact Finset.mem_union_right _ (by rw [hO]; exact Finset.mem_sdiff.mpr ⟨hk, hk'⟩))
  have hui := Finset.card_union_add_card_inter RS CT
  have hA1 : 1 ≤ RS.card := by rw [hRS]; exact Finset.card_pos.mpr (hS.image _)
  have hB1 : 1 ≤ CT.card := by rw [hCT]; exact Finset.card_pos.mpr (hT.image _)
  have hA : RS.card ≤ S.card := by rw [hRS]; exact Finset.card_image_le
  have hB : CT.card ≤ T.card := by rw [hCT]; exact Finset.card_image_le
  have hmA : (RS ∩ CT).card ≤ RS.card := Finset.card_le_card Finset.inter_subset_left
  have hmB : (RS ∩ CT).card ≤ CT.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨hle, heq⟩ := arith42 S.card T.card q RS.card CT.card (RS ∩ CT).card p
    (2 * ((S ×ˢ T).image (fun v : Fin n × Fin m =>
        (min (lab v.1.val) (lab (n + v.2.val)), max (lab v.1.val) (lab (n + v.2.val))))).card)
    hA1 hA hB1 hB hmA hmB (by omega) hpq hKb
  refine ⟨by omega, ?_⟩
  intro htight t ht
  obtain ⟨hmu, hab⟩ := heq (by omega)
  have hM0 : RS ∩ CT = ∅ := Finset.card_eq_zero.mp hmu
  have hLp : n + m = ((Finset.range (n + m)).image lab).card + p := by omega
  obtain ⟨hlt, hsame, hval, h2⟩ := hpre t ht
  have h2' := h2 hLp
  have hin : ∀ k ∈ P t, k ∈ PS ∪ PT := by
    intro k hk
    by_contra hkn
    have hkO : k ∈ O := by rw [hO]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hlt k hk), hkn⟩
    obtain ⟨k', hk', hne⟩ := Finset.exists_mem_ne (show 1 < (P t).card by omega) k
    have hsub : (Finset.range (n + m)).image lab ⊆ ((Finset.range (n + m)).erase k).image lab := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      by_cases e : z = k
      · rw [e, hsame k hk k' hk']
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (hlt k' hk')⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨e, hz⟩)
    have h3 := Finset.card_le_card hsub
    have h4 := hLb ((Finset.range (n + m)).erase k) (O.erase k) (by
      intro z hz
      obtain ⟨hzk, hzr⟩ := Finset.mem_erase.mp hz
      by_cases hz' : z ∈ PS ∪ PT
      · exact Finset.mem_union_left _ hz'
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzk, by rw [hO]; exact Finset.mem_sdiff.mpr ⟨hzr, hz'⟩⟩))
    have h5 := Finset.card_erase_of_mem hkO
    have h6 := Finset.card_pos.mpr ⟨k, hkO⟩
    omega
  have hRSm : ∀ k ∈ PS, lab k ∈ RS := by
    intro k hk
    rw [hPS] at hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [hRS]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hCTm : ∀ k ∈ PT, lab k ∈ CT := by
    intro k hk
    rw [hPT] at hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [hCT]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hnotboth : ∀ k ∈ P t, ∀ k' ∈ P t, k ∈ PS → k' ∈ PT → False := by
    intro k hk k' hk' h1 h2
    have h3 := hRSm k h1
    have h4 := hCTm k' h2
    rw [hsame k hk k' hk'] at h3
    have : lab k' ∈ RS ∩ CT := Finset.mem_inter.mpr ⟨h3, h4⟩
    rw [hM0] at this
    exact absurd this (Finset.notMem_empty _)
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (show 0 < (P t).card by omega)
  rcases Finset.mem_union.mp (hin k0 hk0) with h0 | h0
  · left
    have hall : ∀ k ∈ P t, k ∈ PS := by
      intro k hk
      rcases Finset.mem_union.mp (hin k hk) with h' | h'
      · exact h'
      · exact absurd h' (fun h'' => hnotboth k0 hk0 k hk h0 h'')
    refine ⟨S.filter (fun i => i.val ∈ P t), ?_, Finset.filter_subset _ _, ?_⟩
    · rw [hPS] at h0
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h0
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by rw [e]; exact hk0⟩⟩
    · intro i j
      rw [Bool.eq_iff_iff, hval i j, decide_eq_true_iff, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, e⟩
        have hkP := hall k hk
        rw [hPS] at hkP
        obtain ⟨i', hi', e'⟩ := Finset.mem_image.mp hkP
        have e'' : i'.val = k := e'
        rcases e with e | e
        · have hii : i' = i := Fin.ext (by omega)
          rw [← hii]
          exact ⟨hi', by rw [e'']; exact hk⟩
        · have := i'.isLt
          omega
      · rintro ⟨_, hi⟩
        exact ⟨i.val, hi, Or.inl rfl⟩
  · right
    have hall : ∀ k ∈ P t, k ∈ PT := by
      intro k hk
      rcases Finset.mem_union.mp (hin k hk) with h' | h'
      · exact absurd h' (fun h'' => hnotboth k hk k0 hk0 h'' h0)
      · exact h'
    refine ⟨T.filter (fun j => n + j.val ∈ P t), ?_, Finset.filter_subset _ _, ?_⟩
    · rw [hPT] at h0
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h0
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hk0⟩⟩
    · intro i j
      rw [Bool.eq_iff_iff, hval i j, decide_eq_true_iff, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, e⟩
        have hkP := hall k hk
        rw [hPT] at hkP
        obtain ⟨j', hj', e'⟩ := Finset.mem_image.mp hkP
        have e'' : n + j'.val = k := e'
        rcases e with e | e
        · have := i.isLt
          omega
        · have hjj : j' = j := Fin.ext (by omega)
          rw [← hjj]
          exact ⟨hj', by rw [e'']; exact hk⟩
      · rintro ⟨_, hj⟩
        exact ⟨n + j.val, hj, Or.inr rfl⟩

theorem merge1 {k N : ℕ} (S S0 : Finset (Fin k)) (i0 : Fin k) (hi0 : i0 ∈ S0) (hS0 : S0 ⊆ S)
    (emb : Fin k → Fin N) (hinj : Function.Injective emb) :
    ∃ f : Fin k → Fin N, (∀ i, ∃ i', f i = emb i' ∧ (i ∈ S ↔ i' ∈ S)) ∧
      k + 1 ≤ (Finset.univ.image f).card + S0.card ∧ (S.image f).card + S0.card ≤ S.card + 1 := by
  classical
  refine ⟨fun i => if i ∈ S0 then emb i0 else emb i, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S0
    · refine ⟨i0, by simp only [hi, ↓reduceIte], ?_⟩
      exact ⟨fun _ => hS0 hi0, fun _ => hS0 hi⟩
    · exact ⟨i, by simp only [hi, ↓reduceIte], Iff.rfl⟩
  · have hsub : insert (emb i0) ((Finset.univ \ S0).image emb) ⊆
        Finset.univ.image (fun i => if i ∈ S0 then emb i0 else emb i) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with hv | hv
      · exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, by simp only [hi0, ↓reduceIte, hv]⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' : i ∉ S0 := (Finset.mem_sdiff.mp hi).2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp only [hi', ↓reduceIte]⟩
    have hnot : emb i0 ∉ (Finset.univ \ S0).image emb := by
      intro hmem
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hmem
      rw [hinj e] at hi
      exact (Finset.mem_sdiff.mp hi).2 hi0
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj] at h1
    have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) S0
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h2
    omega
  · have hsub : S.image (fun i => if i ∈ S0 then emb i0 else emb i) ⊆
        insert (emb i0) ((S \ S0).image emb) := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      by_cases hi' : i ∈ S0
      · simp only [hi', ↓reduceIte]
        exact Finset.mem_insert_self _ _
      · simp only [hi', ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hi, hi'⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (emb i0) ((S \ S0).image emb)
    have h3 := Finset.card_image_le (s := S \ S0) (f := emb)
    have h4 := Finset.card_sdiff_add_card_inter S S0
    rw [Finset.inter_eq_right.mpr hS0] at h4
    omega

theorem upper42 {n m : ℕ} (q : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ (gs : List Gate) (p h : ℕ), p ≤ q ∧ p ≤ h ∧ h ≤ gs.length ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ t : Fin gs.length, (gs.get t).op =
        if t.val < p then GateOp.or else if t.val < h then GateOp.and else GateOp.or) ∧
      (∃ o, o < n + m + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide (i ∈ S ∧ j ∈ T)) ∧
      gs.length + 1 ≤ min q (min S.card T.card + max S.card T.card - 2) +
      2 * (min S.card T.card - min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1)) *
      (max S.card T.card - (min q (min S.card T.card + max S.card T.card - 2) -
        min (min q (min S.card T.card + max S.card T.card - 2)) (min S.card T.card - 1))) := by
  classical
  obtain ⟨xa, xb, hxa, hxb, hxq, hprice⟩ := choose42 S.card T.card q (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT)
  rw [← hprice]
  obtain ⟨S0, hS0, hS0c⟩ := Finset.exists_subset_card_eq hxa
  obtain ⟨T0, hT0, hT0c⟩ := Finset.exists_subset_card_eq hxb
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < S0.card by omega)
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (show 0 < T0.card by omega)
  obtain ⟨eR, heR⟩ : ∃ eR : Fin n → Fin (n + m), ∀ i, (eR i).val = i.val :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun _ => rfl⟩
  obtain ⟨eC, heC⟩ : ∃ eC : Fin m → Fin (n + m), ∀ j, (eC j).val = n + j.val :=
    ⟨fun j => ⟨n + j.val, by have := j.isLt; omega⟩, fun _ => rfl⟩
  have hiR : Function.Injective eR := by
    intro x y e
    have := congrArg Fin.val e
    rw [heR, heR] at this
    exact Fin.ext this
  have hiC : Function.Injective eC := by
    intro x y e
    have := congrArg Fin.val e
    rw [heC, heC] at this
    exact Fin.ext (by omega)
  obtain ⟨r, hr1, hr2, hr3⟩ := merge1 S S0 i0 hi0 hS0 eR hiR
  obtain ⟨c, hc1, hc2, hc3⟩ := merge1 T T0 j0 hj0 hT0 eC hiC
  have hrv : ∀ i, (r i).val < n := by
    intro i
    obtain ⟨i', e, _⟩ := hr1 i
    rw [e, heR]
    exact i'.isLt
  have hcv : ∀ j, n ≤ (c j).val := by
    intro j
    obtain ⟨j', e, _⟩ := hc1 j
    rw [e, heC]
    omega
  have hkey : ∀ (i : Fin n) (j : Fin m), (min (r i) (c j), max (r i) (c j)) = (r i, c j) := by
    intro i j
    have hle : r i ≤ c j := by
      rw [Fin.le_def]
      have := hrv i
      have := hcv j
      omega
    rw [min_eq_left hle, max_eq_right hle]
  have hdet : ∀ v w : Fin n × Fin m, (min (r v.1) (c v.2), max (r v.1) (c v.2)) =
      (min (r w.1) (c w.2), max (r w.1) (c w.2)) → (v ∈ S ×ˢ T ↔ w ∈ S ×ˢ T) := by
    intro v w he
    rw [hkey, hkey, Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    obtain ⟨i1, f1, g1⟩ := hr1 v.1
    obtain ⟨i2, f2, g2⟩ := hr1 w.1
    obtain ⟨j1, f3, g3⟩ := hc1 v.2
    obtain ⟨j2, f4, g4⟩ := hc1 w.2
    have ei : i1 = i2 := hiR (by rw [← f1, ← f2, e1])
    have ej : j1 = j2 := hiC (by rw [← f3, ← f4, e2])
    rw [Finset.mem_product, Finset.mem_product, g1, g2, g3, g4, ei, ej]
  obtain ⟨gs, p, h, hph, hh, hp, hlen, hmo, hop, o, ho, hvo⟩ := build41 (S ×ˢ T) (hS.product hT) r c hdet
  have hdisj : Finset.univ.image r ∩ Finset.univ.image c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter] at hv
    obtain ⟨i, _, e1⟩ := Finset.mem_image.mp hv.1
    obtain ⟨j, _, e2⟩ := Finset.mem_image.mp hv.2
    have h1 := hrv i
    have h2 := hcv j
    rw [e1] at h1
    rw [e2] at h2
    omega
  have hL := Finset.card_union_add_card_inter (Finset.univ.image r) (Finset.univ.image c)
  rw [hdisj, Finset.card_empty] at hL
  have hK : ((S ×ˢ T).image (fun v : Fin n × Fin m =>
      (min (r v.1) (c v.2), max (r v.1) (c v.2)))).card ≤ (S.image r).card * (T.image c).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card ?_
    intro κ hκ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hκ
    rw [hkey, Finset.mem_product]
    rw [Finset.mem_product] at hv
    exact ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩
  have hK2 : (S.image r).card * (T.image c).card ≤ (S.card - xa) * (T.card - xb) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨gs, p, h, by omega, hph, hh, hmo, hop, ⟨o, ho, ?_⟩, ?_⟩
  · intro i j
    rw [hvo i j]
    simp only [Finset.mem_product]
  · rw [Nat.mul_assoc]
    omega

end PEqualNP.Outside.L_meta_60942

theorem PEqualNP.Outside.L_meta_60942 :
∀ (n m q s : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)),
  S.Nonempty → Sᶜ.Nonempty → T.Nonempty → Tᶜ.Nonempty →
  let lo := min S.card T.card
  let hi := max S.card T.card
  let u := min q (lo + hi - 2)
  let x := min u (lo - 1)
  let price := u + 2 * (lo - x) * (hi - (u - x)) - 1
  let valid := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (p h : ℕ) =>
    p ≤ q ∧ p ≤ h ∧ h ≤ C.size ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
    (∀ t : Fin C.gates.length, (C.gates.get t).op =
      (if t.val < p then .or else if t.val < h then .and else .or)) ∧
    C.output < n + m + C.size ∧
    PEqualNP.Represents.Represents (fun i j => decide (i ∈ S ∧ j ∈ T)) C
  ((∃ C p h, valid C p h ∧ C.size ≤ s) ↔ price ≤ s) ∧
    ∀ C p h, valid C p h → C.size = price → ∀ t : Fin p,
      let tap : PEqualNP.CircuitLowerBounds.Circuit := ⟨C.gates, n + m + t.val⟩
      (∃ U : Finset (Fin n), U.Nonempty ∧ U ⊆ S ∧
        PEqualNP.Represents.Represents (fun (i : Fin n) (_ : Fin m) => decide (i ∈ U)) tap) ∨
      (∃ V : Finset (Fin m), V.Nonempty ∧ V ⊆ T ∧
        PEqualNP.Represents.Represents (fun (_ : Fin n) j => decide (j ∈ V)) tap) := by
  intro n m q s S T hS hSc hT hTc
  dsimp only
  have hpos := PEqualNP.Outside.L_meta_60942.pos42 S.card T.card q (Finset.card_pos.mpr hS)
    (Finset.card_pos.mpr hT)
  constructor
  · constructor
    · rintro ⟨C, p, h, ⟨hpq, hph, hh, hM, hop, ho, hv⟩, hsz⟩
      obtain ⟨h1, _⟩ := PEqualNP.Outside.L_meta_60942.lower42 q S T hS hSc hT hTc C.gates p h hpq hph hh
        (fun g hg => (hM g hg).2) hop C.output ho (fun i j => hv i j)
      have hsz' : C.gates.length ≤ s := hsz
      omega
    · intro hprice
      obtain ⟨gs, p, h, hpq, hph, hh, hmo, hop, ⟨o, ho, hvo⟩, hlen⟩ :=
        PEqualNP.Outside.L_meta_60942.upper42 q S T hS hT
      refine ⟨⟨gs, o⟩, p, h, ⟨hpq, hph, hh, ?_, hop, ho, hvo⟩, ?_⟩
      · intro g hg
        have := hmo g hg
        exact ⟨by simpa using this.1, this.2⟩
      · show gs.length ≤ s
        omega
  · rintro C p h ⟨hpq, hph, hh, hM, hop, ho, hv⟩ hsz t
    obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_meta_60942.lower42 q S T hS hSc hT hTc C.gates p h hpq hph hh
      (fun g hg => (hM g hg).2) hop C.output ho (fun i j => hv i j)
    have hsz' : C.gates.length = _ := hsz
    rcases h2 (by omega) t.val t.isLt with ⟨U, hU1, hU2, hU3⟩ | ⟨V, hV1, hV2, hV3⟩
    · exact Or.inl ⟨U, hU1, hU2, fun i j => hU3 i j⟩
    · exact Or.inr ⟨V, hV1, hV2, fun i j => hV3 i j⟩
