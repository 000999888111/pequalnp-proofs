import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60321_aux

noncomputable section

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W (n : Nat) := Finset (Fin n)

private def bitF {n : Nat} (i : Fin n) (x : W n) : Bool := decide (i ∈ x)

private def negF {n : Nat} (i : Fin n) (x : W n) : Bool := !(bitF i x)

private def rawF (n : Nat) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bitF

private def needF (n : Nat) : Finset (W n → Bool) :=
  Finset.univ.image negF

private def keepsF {n : Nat} (A : Finset (W n)) : Prop :=
  ∀ (S : W n) (p : Nat),
    let L := (rawF n ∪ S.image negF).toList
    (∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needF n, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map fun g => g x)).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p

private def validF {n : Nat} (D : Nat) (w : W n → Nat) : Prop :=
  ∀ lost : W n → Nat, (∑ x, lost x) < D →
    keepsF (Finset.univ.filter fun x => lost x < w x)

private def lowSet {n : Nat} (i : Fin n) : Finset (W n) :=
  Finset.univ.filter fun u : W n => i ∉ u

private def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires x

private lemma wiresOf_nil (x : List Bool) : wiresOf [] x = x := rfl

private lemma wiresOf_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf (gs₁ ++ gs₂) x = wiresOf gs₂ (wiresOf gs₁ x) := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have h1 : wiresOf (g :: tl) x = wiresOf tl (wiresOf [g] x) := by
      simpa using wiresOf_append [g] tl x
    rw [h1, ih]
    have h2 : (wiresOf [g] x).length = x.length + 1 := by
      simp [wiresOf, Circuit.wires]
    simp [List.length_cons]
    omega

private lemma wiresOf_prefix_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf gs₁ x <+: wiresOf (gs₁ ++ gs₂) x := by
  rw [wiresOf_append]
  induction gs₂ generalizing gs₁ x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have hstep : wiresOf gs₁ x <+: wiresOf [g] (wiresOf gs₁ x) := by
      simp [wiresOf, Circuit.wires]
    have h1 : wiresOf (g :: tl) (wiresOf gs₁ x) = wiresOf tl (wiresOf [g] (wiresOf gs₁ x)) := by
      simpa using wiresOf_append [g] tl (wiresOf gs₁ x)
    rw [h1]
    have h2 := ih (gs₁ ++ [g]) x
    rw [wiresOf_append] at h2
    exact hstep.trans h2

private lemma getD_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    {i : Nat} (hi : i < l₁.length) (d : α) :
    l₂.getD i d = l₁.getD i d := by
  rcases hp with ⟨t, rfl⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wiresOf_getD_prefix {gs₁ gs₂ : List Gate} (hp : gs₁ <+: gs₂)
    (x : List Bool) {w : Nat} (hw : w < x.length + gs₁.length) :
    (wiresOf gs₂ x).getD w false = (wiresOf gs₁ x).getD w false := by
  rcases hp with ⟨t, rfl⟩
  have hpre := wiresOf_prefix_append gs₁ t x
  have hlen : w < (wiresOf gs₁ x).length := by rw [wiresOf_length]; exact hw
  exact getD_of_prefix hpre hlen false

private lemma mono_eval {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {w₁ w₂ : List Bool} (hmono : ∀ k, w₁.getD k false = true → w₂.getD k false = true)
    (ins : List Nat) :
    op.eval (ins.map fun i => w₁.getD i false) = true →
    op.eval (ins.map fun i => w₂.getD i false) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    intro h i hi
    exact hmono i (h i hi)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩
    exact ⟨w₂.getD i false, ⟨i, hi, rfl⟩, hmono i ht⟩

private lemma monotone2_wires_mono {C : Circuit} (hM : Monotone2 C)
    {x₁ x₂ : List Bool} (hlen : x₁.length = x₂.length)
    (hx : ∀ k, x₁.getD k false = true → x₂.getD k false = true) :
    ∀ k, (C.wires x₁).getD k false = true → (C.wires x₂).getD k false = true := by
  rcases C with ⟨gs, out⟩
  have haux : ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ k, w₁.getD k false = true → w₂.getD k false = true) →
      ∀ k, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w₁).getD k false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w₂).getD k false = true := by
    intro gs
    induction gs with
    | nil =>
      intro _ w₁ w₂ _ hw k hk
      exact hw k hk
    | cons g tl ih =>
      intro hmg w₁ w₂ hwl hw
      have hg := hmg g (List.mem_cons_self ..)
      have htl : ∀ g' ∈ tl, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
        fun g' hg' => hmg g' (List.mem_cons_of_mem g hg')
      simp only [List.foldl_cons]
      apply ih htl
      · simp [hwl]
      · intro k hk
        by_cases hlt : k < w₁.length
        · have hlt2 : k < w₂.length := by omega
          have h1 : (w₁ ++ [g.op.eval (g.inputs.map fun i => w₁.getD i false)]).getD k false =
              w₁.getD k false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h2 : (w₂ ++ [g.op.eval (g.inputs.map fun i => w₂.getD i false)]).getD k false =
              w₂.getD k false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
          rw [h1] at hk
          rw [h2]
          exact hw k hk
        · by_cases heq : k = w₁.length
          · subst heq
            have h1 : (w₁ ++ [g.op.eval (g.inputs.map fun i => w₁.getD i false)]).getD w₁.length false =
                g.op.eval (g.inputs.map fun i => w₁.getD i false) := by
              simp [List.getD_eq_getElem?_getD]
            have h2 : (w₂ ++ [g.op.eval (g.inputs.map fun i => w₂.getD i false)]).getD w₁.length false =
                g.op.eval (g.inputs.map fun i => w₂.getD i false) := by
              rw [hwl]; simp [List.getD_eq_getElem?_getD]
            rw [h1] at hk
            rw [h2]
            exact mono_eval hg.1 hw g.inputs hk
          · have hgt : w₁.length + 1 ≤ k := by omega
            have h1 : (w₁ ++ [g.op.eval (g.inputs.map fun i => w₁.getD i false)]).getD k false = false := by
              have hl : (w₁ ++ [g.op.eval (g.inputs.map fun i => w₁.getD i false)]).length ≤ k := by
                simp; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
              rfl
            rw [h1] at hk
            exact False.elim (Bool.false_ne_true hk)
  exact haux gs hM x₁ x₂ hlen hx

private def GoodMono (m : Nat) (gs : List Gate) : Prop :=
  Monotone2 ⟨gs, 0⟩ ∧ NestedCover.ReadsBack m ⟨gs, 0⟩

private lemma goodMono_snoc {m : Nat} {gs : List Gate} (hg : GoodMono m gs)
    {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {a b : Nat} (ha : a < m + gs.length) (hb : b < m + gs.length) :
    GoodMono m (gs ++ [⟨op, [a, b]⟩]) := by
  refine ⟨?_, ?_⟩
  · intro g hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact hg.1 g h1
    · exact ⟨hop, by simp⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hgat : NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ j = NestedCover.gateAt ⟨gs, 0⟩ j := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hgat] at hi
      exact hg.2 j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hgat : NestedCover.gateAt ⟨gs ++ [⟨op, [a, b]⟩], 0⟩ gs.length = ⟨op, [a, b]⟩ := by
        simp [NestedCover.gateAt, List.getD_eq_getElem?_getD]
      rw [hgat] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption

private lemma build_and_chain {m : Nat} (gs : List Gate) (hg : GoodMono m gs)
    (acc : Nat) (hacc : acc < m + gs.length) (ws : List Nat) (hws : ∀ w ∈ ws, w < m + gs.length) :
    ∃ gs' : List Gate, gs <+: gs' ∧ GoodMono m gs' ∧
      ∃ w < m + gs'.length, ∀ x : List Bool, x.length = m →
        (wiresOf gs' x).getD w false =
          ((wiresOf gs x).getD acc false && ws.all fun a => (wiresOf gs x).getD a false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨gs, List.prefix_refl gs, hg, acc, hacc, fun x _ => by simp⟩
  | cons a tl ih =>
    have ha : a < m + gs.length := hws a (List.mem_cons_self ..)
    let gs₁ := gs ++ [⟨GateOp.and, [acc, a]⟩]
    have hp₁ : gs <+: gs₁ := List.prefix_append gs _
    have hg₁ : GoodMono m gs₁ := goodMono_snoc hg (Or.inl rfl) hacc ha
    have hacc₁ : m + gs.length < m + gs₁.length := by simp [gs₁]
    have htl : ∀ w ∈ tl, w < m + gs₁.length := by
      intro w hw
      have := hws w (List.mem_cons_of_mem a hw)
      simp only [gs₁, List.length_append, List.length_singleton]
      omega
    obtain ⟨gs₂, hp₂, hg₂, w, hw, hev⟩ := ih gs₁ hg₁ (m + gs.length) hacc₁ htl
    refine ⟨gs₂, hp₁.trans hp₂, hg₂, w, hw, fun x hx => ?_⟩
    rw [hev x hx]
    have hstep : (wiresOf gs₁ x).getD (m + gs.length) false =
        ((wiresOf gs x).getD acc false && (wiresOf gs x).getD a false) := by
      have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
      simp only [gs₁, wiresOf_snoc]
      rw [← hlen]
      simp [List.getD_eq_getElem?_getD, GateOp.eval]
    rw [hstep]
    have hall : (tl.all fun b => (wiresOf gs₁ x).getD b false) =
        (tl.all fun b => (wiresOf gs x).getD b false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor <;> intro h b hb
      · have hb' : b < x.length + gs.length := by
          rw [hx]; exact hws b (List.mem_cons_of_mem a hb)
        rw [← wiresOf_getD_prefix hp₁ x hb']; exact h b hb
      · have hb' : b < x.length + gs.length := by
          rw [hx]; exact hws b (List.mem_cons_of_mem a hb)
        rw [wiresOf_getD_prefix hp₁ x hb']; exact h b hb
    rw [hall]
    simp [Bool.and_assoc]

private lemma build_or_chain {m : Nat} (gs : List Gate) (hg : GoodMono m gs)
    (acc : Nat) (hacc : acc < m + gs.length) (ws : List Nat) (hws : ∀ w ∈ ws, w < m + gs.length) :
    ∃ gs' : List Gate, gs <+: gs' ∧ GoodMono m gs' ∧
      ∃ w < m + gs'.length, ∀ x : List Bool, x.length = m →
        (wiresOf gs' x).getD w false =
          ((wiresOf gs x).getD acc false || ws.any fun a => (wiresOf gs x).getD a false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨gs, List.prefix_refl gs, hg, acc, hacc, fun x _ => by simp⟩
  | cons a tl ih =>
    have ha : a < m + gs.length := hws a (List.mem_cons_self ..)
    let gs₁ := gs ++ [⟨GateOp.or, [acc, a]⟩]
    have hp₁ : gs <+: gs₁ := List.prefix_append gs _
    have hg₁ : GoodMono m gs₁ := goodMono_snoc hg (Or.inr rfl) hacc ha
    have hacc₁ : m + gs.length < m + gs₁.length := by simp [gs₁]
    have htl : ∀ w ∈ tl, w < m + gs₁.length := by
      intro w hw
      have := hws w (List.mem_cons_of_mem a hw)
      simp only [gs₁, List.length_append, List.length_singleton]
      omega
    obtain ⟨gs₂, hp₂, hg₂, w, hw, hev⟩ := ih gs₁ hg₁ (m + gs.length) hacc₁ htl
    refine ⟨gs₂, hp₁.trans hp₂, hg₂, w, hw, fun x hx => ?_⟩
    rw [hev x hx]
    have hstep : (wiresOf gs₁ x).getD (m + gs.length) false =
        ((wiresOf gs x).getD acc false || (wiresOf gs x).getD a false) := by
      have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
      simp only [gs₁, wiresOf_snoc]
      rw [← hlen]
      simp [List.getD_eq_getElem?_getD, GateOp.eval]
    rw [hstep]
    have hany : (tl.any fun b => (wiresOf gs₁ x).getD b false) =
        (tl.any fun b => (wiresOf gs x).getD b false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨b, hb, h⟩
      · have hb' : b < x.length + gs.length := by
          rw [hx]; exact hws b (List.mem_cons_of_mem a hb)
        exact ⟨b, hb, by rw [← wiresOf_getD_prefix hp₁ x hb']; exact h⟩
      · have hb' : b < x.length + gs.length := by
          rw [hx]; exact hws b (List.mem_cons_of_mem a hb)
        exact ⟨b, hb, by rw [wiresOf_getD_prefix hp₁ x hb']; exact h⟩
    rw [hany]
    simp [Bool.or_assoc]

private lemma keepsF_iff_flip {n : Nat} (A : Finset (W n)) :
    keepsF A ↔ ∀ i : Fin n, ∃ u : W n, i ∉ u ∧ u ∈ A ∧ insert i u ∈ A := by
  constructor
  · intro hkeeps i
    by_contra hno
    push Not at hno
    let S : W n := (Finset.univ : Finset (Fin n)).erase i
    let L : List (W n → Bool) := (rawF n ∪ S.image negF).toList
    have hmemL : ∀ f : W n → Bool, f ∈ rawF n ∪ S.image negF → ∃ w < L.length, L[w]? = some f := by
      intro f hf
      have hm : f ∈ L := Finset.mem_toList.mpr hf
      obtain ⟨w, hw, hweq⟩ := List.getElem_of_mem hm
      exact ⟨w, hw, by simp [List.getElem?_eq_getElem hw, hweq]⟩
    have hfalse_mem : (fun _ : W n => false) ∈ rawF n ∪ S.image negF := by
      simp [rawF]
    have htrue_mem : (fun _ : W n => true) ∈ rawF n ∪ S.image negF := by
      simp [rawF]
    obtain ⟨wF, hwF, hwFeq⟩ := hmemL _ hfalse_mem
    obtain ⟨wT, hwT, hwTeq⟩ := hmemL _ htrue_mem
    have hwire_in : ∀ (w : Nat) (f : W n → Bool), w < L.length → L[w]? = some f →
        ∀ x : W n, (L.map fun g => g x).getD w false = f x := by
      intro w f hw hweq x
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, hweq]
    have hcoord_wire : ∀ (k : Fin n), k ≠ i →
        (∃ w < L.length, L[w]? = some (bitF k)) ∧ (∃ w < L.length, L[w]? = some (negF k)) := by
      intro k hk
      refine ⟨hmemL _ ?_, hmemL _ ?_⟩
      · simp [rawF]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, ?_, rfl⟩)
        simp [S, hk]
    let posList : List (W n) := (A.filter fun u => i ∉ u).toList
    have hbuild_ind : ∀ (us : List (W n)) (gs : List Gate), GoodMono L.length gs →
        ∃ gs' : List Gate, gs <+: gs' ∧ GoodMono L.length gs' ∧
          ∃ ws : List Nat, (∀ w ∈ ws, w < L.length + gs'.length) ∧
            ∀ x : W n,
              (ws.any fun w => (wiresOf gs' (L.map fun g => g x)).getD w false) =
              us.any fun u => decide (∀ k : Fin n, k ≠ i → (k ∈ x ↔ k ∈ u)) := by
      intro us
      induction us with
      | nil =>
        intro gs hg
        exact ⟨gs, List.prefix_refl gs, hg, [], by simp, fun _ => rfl⟩
      | cons u tl ih =>
        intro gs hg
        let ks : List (Fin n) := ((Finset.univ : Finset (Fin n)).erase i).toList
        let litWire : Fin n → Nat := fun k =>
          if hk : k ≠ i then
            if k ∈ u then (hcoord_wire k hk).1.choose else (hcoord_wire k hk).2.choose
          else wT
        let lws : List Nat := ks.map litWire
        have hlws_lt : ∀ w ∈ lws, w < L.length + gs.length := by
          intro w hw
          simp only [lws, List.mem_map] at hw
          obtain ⟨k, hk, rfl⟩ := hw
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1
          dsimp only [litWire]
          rw [dif_pos hki]
          split_ifs
          · have := (hcoord_wire k hki).1.choose_spec.1; omega
          · have := (hcoord_wire k hki).2.choose_spec.1; omega
        obtain ⟨gs₁, hp₁, hg₁, wu, hwu, hevu⟩ :=
          build_and_chain gs hg wT (by omega) lws hlws_lt
        obtain ⟨gs₂, hp₂, hg₂, ws, hws, hevtl⟩ := ih gs₁ hg₁
        have hlen₁₂ := hp₂.length_le
        refine ⟨gs₂, hp₁.trans hp₂, hg₂, wu :: ws, ?_, fun x => ?_⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hwtl
          · omega
          · exact hws w hwtl
        · simp only [List.any_cons]
          congr 1
          · have hxlen : (L.map fun g => g x).length = L.length := by simp
            rw [wiresOf_getD_prefix hp₂ _ (by omega), hevu _ hxlen]
            have hwT_ev : (wiresOf gs (L.map fun g => g x)).getD wT false = true := by
              have hp0 : ([] : List Gate) <+: gs := List.nil_prefix
              rw [wiresOf_getD_prefix hp0 _ (by omega), wiresOf_nil]
              exact hwire_in wT (fun _ => true) hwT hwTeq x
            rw [hwT_ev, Bool.true_and]
            have hall_eq : (lws.all fun a => (wiresOf gs (L.map fun g => g x)).getD a false) =
                decide (∀ k : Fin n, k ≠ i → (k ∈ x ↔ k ∈ u)) := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, lws, List.mem_map, forall_exists_index, and_imp,
                forall_apply_eq_imp_iff₂, decide_eq_true_eq]
              constructor
              · intro h k hki
                have hkm : k ∈ ks := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
                have hval := h k hkm
                have hp0 : ([] : List Gate) <+: gs := List.nil_prefix
                dsimp only [litWire] at hval
                rw [dif_pos hki] at hval
                by_cases hku : k ∈ u
                · rw [if_pos hku] at hval
                  have hspec := (hcoord_wire k hki).1.choose_spec
                  rw [wiresOf_getD_prefix hp0 _ (by rw [hxlen]; omega), wiresOf_nil] at hval
                  rw [hwire_in _ (bitF k) hspec.1 hspec.2 x] at hval
                  simp [bitF] at hval
                  simp [hku, hval]
                · rw [if_neg hku] at hval
                  have hspec := (hcoord_wire k hki).2.choose_spec
                  rw [wiresOf_getD_prefix hp0 _ (by rw [hxlen]; omega), wiresOf_nil] at hval
                  rw [hwire_in _ (negF k) hspec.1 hspec.2 x] at hval
                  simp [negF, bitF] at hval
                  simp [hku, hval]
              · intro h k hkm
                have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hkm)).1
                have hp0 : ([] : List Gate) <+: gs := List.nil_prefix
                dsimp only [litWire]
                rw [dif_pos hki]
                by_cases hku : k ∈ u
                · rw [if_pos hku]
                  have hspec := (hcoord_wire k hki).1.choose_spec
                  rw [wiresOf_getD_prefix hp0 _ (by rw [hxlen]; omega), wiresOf_nil]
                  rw [hwire_in _ (bitF k) hspec.1 hspec.2 x]
                  simp [bitF, (h k hki).mpr hku]
                · rw [if_neg hku]
                  have hspec := (hcoord_wire k hki).2.choose_spec
                  rw [wiresOf_getD_prefix hp0 _ (by rw [hxlen]; omega), wiresOf_nil]
                  rw [hwire_in _ (negF k) hspec.1 hspec.2 x]
                  have hkx : k ∉ x := fun hx' => hku ((h k hki).mp hx')
                  simp [negF, bitF, hkx]
            exact hall_eq
          · exact hevtl x
    have hgood0 : GoodMono L.length [] := ⟨by intro g hg; simp at hg, by intro j hj; simp at hj⟩
    obtain ⟨gs₁, _, hg₁, ws, hws, hev_ws⟩ := hbuild_ind posList [] hgood0
    obtain ⟨gs₂, hp₂, hg₂, wOut, hwOut, hev_out⟩ :=
      build_or_chain gs₁ hg₁ wF (by omega) ws hws
    let C : Circuit := ⟨gs₂, wF⟩
    have hCsize : C.size = gs₂.length := rfl
    have hC_ok : Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ C.size ∧
        ∀ f ∈ needF n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map fun g => g x)).getD j false = f x := by
      refine ⟨hg₂.1, hg₂.2, ?_, le_rfl, ?_⟩
      · dsimp only [C, Circuit.size]; omega
      intro f hf
      simp only [needF, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨k, rfl⟩ := hf
      by_cases hki : k = i
      · subst hki
        refine ⟨wOut, by omega, fun x hxA => ?_⟩
        have hxlen : (L.map fun g => g x).length = L.length := by simp
        change (wiresOf gs₂ (L.map fun g => g x)).getD wOut false = negF k x
        rw [hev_out _ hxlen]
        have hwF_ev : (wiresOf gs₁ (L.map fun g => g x)).getD wF false = false := by
          have hp0 : ([] : List Gate) <+: gs₁ := List.nil_prefix
          rw [wiresOf_getD_prefix hp0 _ (by omega), wiresOf_nil]
          exact hwire_in wF (fun _ => false) hwF hwFeq x
        rw [hwF_ev, Bool.false_or, hev_ws x]
        by_cases hkx : k ∈ x
        · have hneg : negF k x = false := by simp [negF, bitF, hkx]
          rw [hneg]
          apply Bool.eq_false_iff.mpr
          intro hany
          rw [List.any_eq_true] at hany
          obtain ⟨u, hu_mem, hu_eq⟩ := hany
          rw [decide_eq_true_eq] at hu_eq
          have hu' := Finset.mem_filter.mp (Finset.mem_toList.mp hu_mem)
          have hxeq : insert k u = x := by
            ext m
            by_cases hmk : m = k
            · subst hmk; simp [hkx]
            · simp [hmk, hu_eq m hmk]
          exact hno u hu'.2 hu'.1 (hxeq ▸ hxA)
        · have hneg : negF k x = true := by simp [negF, bitF, hkx]
          rw [hneg]
          rw [List.any_eq_true]
          refine ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hxA, hkx⟩), ?_⟩
          simp
      · obtain ⟨wk, hwk, hwkeq⟩ := (hcoord_wire k hki).2
        refine ⟨wk, by omega, fun x _ => ?_⟩
        have hxlen : (L.map fun g => g x).length = L.length := by simp
        change (wiresOf gs₂ (L.map fun g => g x)).getD wk false = negF k x
        have hp0 : ([] : List Gate) <+: gs₂ := List.nil_prefix
        rw [wiresOf_getD_prefix hp0 _ (by omega), wiresOf_nil]
        exact hwire_in wk (negF k) hwk hwkeq x
    have hres := (hkeeps S C.size).mp ⟨C, hC_ok⟩
    have hiS : i ∈ S := hres.1 i
    simp [S] at hiS
  · intro hflip S p
    let L : List (W n → Bool) := (rawF n ∪ S.image negF).toList
    constructor
    · rintro ⟨C, hM, _hR, _hO, _hSz, hcov⟩
      have hallS : ∀ i : Fin n, i ∈ S := by
        intro i
        by_contra hiS
        obtain ⟨u, hiu, huA, hiuA⟩ := hflip i
        let x₁ := L.map fun g => g u
        let x₂ := L.map fun g => g (insert i u)
        have hlen : x₁.length = x₂.length := by simp [x₁, x₂]
        have hxmono : ∀ k, x₁.getD k false = true → x₂.getD k false = true := by
          intro k hk
          by_cases hlt : k < L.length
          · have h1 : x₁.getD k false = L[k] u := by
              simp [x₁, List.getD_eq_getElem?_getD, hlt]
            have h2 : x₂.getD k false = L[k] (insert i u) := by
              simp [x₂, List.getD_eq_getElem?_getD, hlt]
            rw [h1] at hk
            rw [h2]
            have hmem : L[k] ∈ rawF n ∪ S.image negF := Finset.mem_toList.mp (List.getElem_mem hlt)
            simp only [rawF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ((h | h) | ⟨m, h⟩) | ⟨m, hmS, h⟩
            · rw [h] at hk; simp at hk
            · rw [h]
            · rw [← h] at hk ⊢
              simp only [bitF, decide_eq_true_eq] at hk ⊢
              exact Finset.mem_insert_of_mem hk
            · rw [← h] at hk ⊢
              have hmi : m ≠ i := fun heq => hiS (heq ▸ hmS)
              simp only [negF, bitF, Finset.mem_insert, hmi, false_or] at hk ⊢
              exact hk
          · have h1 : x₁.getD k false = false := by
              have hl : x₁.length ≤ k := by simp [x₁]; omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
            rw [h1] at hk
            exact False.elim (Bool.false_ne_true hk)
        have hmono := monotone2_wires_mono hM hlen hxmono
        obtain ⟨j, _, hj⟩ := hcov (negF i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have h1 : (C.wires x₁).getD j false = true := by
          rw [hj u huA]; simp [negF, bitF, hiu]
        have h2 : (C.wires x₂).getD j false = false := by
          rw [hj (insert i u) hiuA]; simp [negF, bitF]
        have h3 := hmono j h1
        rw [h2] at h3
        exact Bool.false_ne_true h3
      have hScard : S.card = n := by
        have hSeq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hallS
        rw [hSeq]; simp
      exact ⟨hallS, by omega⟩
    · rintro ⟨hallS, _⟩
      have hLpos : 0 < L.length := by
        have hmem : (fun _ : W n => false) ∈ L := Finset.mem_toList.mpr (by simp [rawF])
        exact List.length_pos_of_mem hmem
      refine ⟨⟨[], 0⟩, ?_, ?_, ?_, by simp [Circuit.size], ?_⟩
      · intro g hg; simp at hg
      · intro j hj; simp at hj
      · change 0 < L.length + 0; omega
      · intro f hf
        simp only [needF, Finset.mem_image, Finset.mem_univ, true_and] at hf
        obtain ⟨i, rfl⟩ := hf
        have hmem : negF i ∈ L :=
          Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hallS i)))
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
        refine ⟨j, ?_, fun x _ => ?_⟩
        · change j < L.length + 0; omega
        · change ((L.map fun g => g x).getD j false) = negF i x
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
            Option.map_some, Option.getD_some, hjeq]

private lemma sum_univ_eq_sum_low {n : Nat} (i : Fin n) (f : W n → Nat) :
    (∑ x : W n, f x) = ∑ u ∈ lowSet i, (f u + f (insert i u)) := by
  let hiSet : Finset (W n) := Finset.univ.filter fun x : W n => i ∈ x
  have hdisj : Disjoint (lowSet i) hiSet := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [lowSet, hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx1 hx2
  have hunion : lowSet i ∪ hiSet = Finset.univ := by
    ext x
    simp only [Finset.mem_union, lowSet, hiSet, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact em' (i ∈ x)
  have hsplit : (∑ x : W n, f x) = (∑ u ∈ lowSet i, f u) + (∑ x ∈ hiSet, f x) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hbij : (∑ x ∈ hiSet, f x) = ∑ u ∈ lowSet i, f (insert i u) := by
    symm
    refine Finset.sum_bij (fun u _ => insert i u) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _; simp [hiSet]
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : i ∉ u₁ := (Finset.mem_filter.mp hu₁).2
      have h2 : i ∉ u₂ := (Finset.mem_filter.mp hu₂).2
      have := congrArg (fun s => s.erase i) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro x hx
      have hix : i ∈ x := (Finset.mem_filter.mp hx).2
      exact ⟨x.erase i, by simp [lowSet], Finset.insert_erase hix⟩
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma lowSet_card {n : Nat} (hn : 1 ≤ n) (i : Fin n) :
    (lowSet i).card = 2 ^ (n - 1) := by
  have h1 := sum_univ_eq_sum_low i (fun _ => (1 : Nat))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    smul_eq_mul, mul_one] at h1
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsub]
    rw [pow_succ, mul_comm]
  omega

private lemma validF_iff_cap {n : Nat} (D : Nat) (w : W n → Nat) :
    validF D w ↔ ∀ i : Fin n, D ≤ ∑ u ∈ lowSet i, min (w u) (w (insert i u)) := by
  constructor
  · intro hval i
    by_contra hlt
    push Not at hlt
    let lost : W n → Nat := fun x =>
      if i ∉ x then
        if w x ≤ w (insert i x) then w x else 0
      else
        if w (x.erase i) ≤ w x then 0 else w x
    have hpair : ∀ u ∈ lowSet i, lost u + lost (insert i u) = min (w u) (w (insert i u)) := by
      intro u hu
      have hiu : i ∉ u := (Finset.mem_filter.mp hu).2
      have h1 : lost u = if w u ≤ w (insert i u) then w u else 0 := by simp [lost, hiu]
      have h2 : lost (insert i u) = if w u ≤ w (insert i u) then 0 else w (insert i u) := by
        simp [lost, Finset.erase_insert hiu]
      rw [h1, h2]
      by_cases hle : w u ≤ w (insert i u)
      · simp [hle, Nat.min_eq_left hle]
      · simp [hle, Nat.min_eq_right (le_of_not_ge hle)]
    have hsum : (∑ x : W n, lost x) = ∑ u ∈ lowSet i, min (w u) (w (insert i u)) := by
      rw [sum_univ_eq_sum_low i lost]
      exact Finset.sum_congr rfl hpair
    have hk := (keepsF_iff_flip _).mp (hval lost (by omega)) i
    obtain ⟨u, hiu, hu1, hu2⟩ := hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    have h1 : lost u = if w u ≤ w (insert i u) then w u else 0 := by simp [lost, hiu]
    have h2 : lost (insert i u) = if w u ≤ w (insert i u) then 0 else w (insert i u) := by
      simp [lost, Finset.erase_insert hiu]
    by_cases hle : w u ≤ w (insert i u)
    · rw [h1, if_pos hle] at hu1; omega
    · rw [h2, if_neg hle] at hu2; omega
  · intro hcap lost hlt
    rw [keepsF_iff_flip]
    intro i
    have h1 := hcap i
    rw [sum_univ_eq_sum_low i lost] at hlt
    have hlt' : (∑ u ∈ lowSet i, (lost u + lost (insert i u))) <
        ∑ u ∈ lowSet i, min (w u) (w (insert i u)) := by omega
    by_contra hno
    push Not at hno
    have hge : ∑ u ∈ lowSet i, min (w u) (w (insert i u)) ≤
        ∑ u ∈ lowSet i, (lost u + lost (insert i u)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hiu : i ∉ u := (Finset.mem_filter.mp hu).2
      have hbad := hno u hiu
      by_cases h1u : lost u < w u
      · have h2u : w (insert i u) ≤ lost (insert i u) := by
          have : ¬ (insert i u ∈ Finset.univ.filter fun x => lost x < w x) :=
            hbad (by simp [h1u])
          simp at this
          exact this
        have : min (w u) (w (insert i u)) ≤ w (insert i u) := Nat.min_le_right _ _
        omega
      · have : min (w u) (w (insert i u)) ≤ w u := Nat.min_le_left _ _
        omega
    omega

private lemma validF_half_iff_const {n K : Nat} (hn : 2 ≤ n) (w : W n → Nat)
    (htot : (∑ x : W n, w x) = K * 2 ^ (n - 1)) :
    validF (K * 2 ^ (n - 2)) w ↔ ∀ x y : W n, w x = w y := by
  have hpow : 2 * (K * 2 ^ (n - 2)) = K * 2 ^ (n - 1) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [validF_iff_cap]
  constructor
  · intro hcap
    have hstep : ∀ (i : Fin n) (u : W n), i ∉ u → w u = w (insert i u) := by
      intro i u hiu
      have h1 := hcap i
      have hsum : (∑ v ∈ lowSet i, (w v + w (insert i v))) = 2 * (K * 2 ^ (n - 2)) := by
        rw [← sum_univ_eq_sum_low i w, htot, hpow]
      have hmul : (∑ v ∈ lowSet i, 2 * min (w v) (w (insert i v))) =
          2 * ∑ v ∈ lowSet i, min (w v) (w (insert i v)) := (Finset.mul_sum _ _ _).symm
      have hle_each : ∀ v ∈ lowSet i, 2 * min (w v) (w (insert i v)) ≤ w v + w (insert i v) := by
        intro v _
        have := Nat.min_le_left (w v) (w (insert i v))
        have := Nat.min_le_right (w v) (w (insert i v))
        omega
      by_contra hne
      have hstrict_u : 2 * min (w u) (w (insert i u)) < w u + w (insert i u) := by
        have := Nat.min_le_left (w u) (w (insert i u))
        have := Nat.min_le_right (w u) (w (insert i u))
        omega
      have hstrict : (∑ v ∈ lowSet i, 2 * min (w v) (w (insert i v))) <
          ∑ v ∈ lowSet i, (w v + w (insert i v)) :=
        Finset.sum_lt_sum hle_each ⟨u, by simp [lowSet, hiu], hstrict_u⟩
      omega
    have hconst0 : ∀ x : W n, w x = w ∅ := by
      intro x
      induction x using Finset.induction_on with
      | empty => rfl
      | @insert a s has ih =>
        rw [← hstep a s has, ih]
    intro x y
    rw [hconst0 x, hconst0 y]
  · intro hconst i
    have hsum : (∑ u ∈ lowSet i, (w u + w (insert i u))) = 2 * (K * 2 ^ (n - 2)) := by
      rw [← sum_univ_eq_sum_low i w, htot, hpow]
    have heq : (∑ u ∈ lowSet i, (w u + w (insert i u))) =
        2 * ∑ u ∈ lowSet i, min (w u) (w (insert i u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hconst (insert i u) u]
      simp [Nat.min_self, two_mul]
    omega

private def incBit {m r P : Nat} (A : Fin r → Fin m → Int) (hmr : 1 + m + r ≤ P)
    (p : Fin m × Bool) (t : Fin P) : Bool :=
  if t.val = 0 then !p.2
  else if h1 : t.val < 1 + m then
    if p.1.val = t.val - 1 then p.2 else !p.2
  else if h2 : t.val < 1 + m + r then
    let j : Fin r := ⟨t.val - 1 - m, by omega⟩
    if p.2 then decide (A j p.1 = 1) else decide (0 ≤ A j p.1)
  else !p.2

private lemma main_encode (n : Nat) (hn : 2 ≤ n) (m r : Nat) (A : Fin r → Fin m → Int)
    (hA : ∀ j i, -1 ≤ A j i ∧ A j i ≤ 1) (hsize : 2 * (1 + m + r) ≤ 2 ^ n) :
    ∃ B : (Fin m × Bool) → Finset (W n),
      Function.Injective B ∧ (∀ i, (B i).card = 2 ^ (n - 1)) ∧
      ∀ a b : Fin m → Nat,
        let K := (∑ i, a i) + ∑ i, b i
        let w := fun x : W n => ∑ i : Fin m,
          ((if x ∈ B (i, true) then a i else 0) + (if x ∈ B (i, false) then b i else 0))
        validF (K * 2 ^ (n - 2)) w ↔ (∀ i, a i = b i) ∧
          ∀ j, (∑ i, A j i * (a i : Int)) = 0 := by
  let P := 2 ^ (n - 1)
  have hP2 : 2 * P = 2 ^ n := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hsub]
    rw [pow_succ, mul_comm]
  have hmr : 1 + m + r ≤ P := by omega
  have hPpos : 0 < P := by omega
  let coord0 : Fin n := ⟨0, by omega⟩
  have hlow_card : (lowSet coord0).card = P := lowSet_card (by omega) coord0
  let e : Fin P ≃ lowSet coord0 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hlow_card])).symm
  let lo : Fin P → W n := fun t => (e t).val
  let hi : Fin P → W n := fun t => insert coord0 (lo t)
  have hlo_not : ∀ t : Fin P, coord0 ∉ lo t := fun t => (Finset.mem_filter.mp (e t).property).2
  have hhi_mem : ∀ t : Fin P, coord0 ∈ hi t := fun t => Finset.mem_insert_self ..
  have hlo_inj : Function.Injective lo := fun t₁ t₂ h => e.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := by
    intro t₁ t₂ h
    have he := congrArg (fun s => s.erase coord0) h
    simp only [hi, Finset.erase_insert (hlo_not t₁), Finset.erase_insert (hlo_not t₂)] at he
    exact hlo_inj he
  have hlo_ne_hi : ∀ t₁ t₂ : Fin P, lo t₁ ≠ hi t₂ := by
    intro t₁ t₂ h
    exact hlo_not t₁ (h ▸ hhi_mem t₂)
  let pick : (Fin m × Bool) → Fin P → W n := fun p t =>
    if incBit A hmr p t then lo t else hi t
  have hpick_inj : ∀ p, Function.Injective (pick p) := by
    intro p t₁ t₂ h
    dsimp only [pick] at h
    split_ifs at h with h1 h2 h2
    · exact hlo_inj h
    · exact False.elim (hlo_ne_hi t₁ t₂ h)
    · exact False.elim (hlo_ne_hi t₂ t₁ h.symm)
    · exact hhi_inj h
  let B : (Fin m × Bool) → Finset (W n) := fun p => Finset.univ.image (pick p)
  have hB_card : ∀ p, (B p).card = P := by
    intro p
    rw [Finset.card_image_of_injective _ (hpick_inj p), Finset.card_univ, Fintype.card_fin]
  have hlo_mem_B : ∀ p t, lo t ∈ B p ↔ incBit A hmr p t = true := by
    intro p t
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t', ht'⟩
      dsimp only [pick] at ht'
      split_ifs at ht' with h1
      · have heq := hlo_inj ht'
        subst heq; exact h1
      · exact False.elim (hlo_ne_hi t t' ht'.symm)
    · intro h1
      exact ⟨t, by simp [pick, h1]⟩
  have hhi_mem_B : ∀ p t, hi t ∈ B p ↔ incBit A hmr p t = false := by
    intro p t
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t', ht'⟩
      dsimp only [pick] at ht'
      split_ifs at ht' with h1
      · exact False.elim (hlo_ne_hi t' t ht')
      · have heq := hhi_inj ht'
        subst heq
        exact Bool.eq_false_iff.mpr h1
    · intro h1
      exact ⟨t, by simp [pick, h1]⟩
  have hB_inj : Function.Injective B := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    let t0 : Fin P := ⟨0, hPpos⟩
    have h0 : incBit A hmr (i₁, s₁) t0 = incBit A hmr (i₂, s₂) t0 := by
      apply Bool.eq_iff_iff.mpr
      rw [← hlo_mem_B, ← hlo_mem_B, heq]
    simp only [incBit, t0, ↓reduceIte] at h0
    have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp at h0 ⊢
    subst hs
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      let tk : Fin P := ⟨1 + i₁.val, by have := i₁.isLt; omega⟩
      have hk : incBit A hmr (i₁, s₁) tk = incBit A hmr (i₂, s₁) tk := by
        apply Bool.eq_iff_iff.mpr
        rw [← hlo_mem_B, ← hlo_mem_B, heq]
      have h1 : tk.val ≠ 0 := by simp [tk]
      have h2 : tk.val < 1 + m := by simp [tk, i₁.isLt]
      have h3 : i₁.val = tk.val - 1 := by simp [tk]
      have h4 : i₂.val ≠ tk.val - 1 := by
        intro hval
        apply hne
        exact Fin.ext (by simp [tk] at hval; omega)
      simp only [incBit, h1, h2, h3, h4, ↓reduceIte] at hk
      cases s₁ <;> simp at hk
    subst hi_eq
    rfl
  refine ⟨B, hB_inj, hB_card, ?_⟩
  intro a b
  dsimp only
  let K := (∑ i, a i) + ∑ i, b i
  let w : W n → Nat := fun x => ∑ i : Fin m,
    ((if x ∈ B (i, true) then a i else 0) + (if x ∈ B (i, false) then b i else 0))
  have htot : (∑ x : W n, w x) = K * P := by
    calc (∑ x : W n, w x)
        = ∑ i : Fin m, ∑ x : W n,
            ((if x ∈ B (i, true) then a i else 0) + (if x ∈ B (i, false) then b i else 0)) := by
          exact Finset.sum_comm
      _ = ∑ i : Fin m, (P * a i + P * b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_mem, hB_card]
      _ = P * ∑ i : Fin m, a i + P * ∑ i : Fin m, b i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = K * P := by dsimp only [K]; ring
  have hpair_sum : ∀ t : Fin P, w (lo t) + w (hi t) = K := by
    intro t
    dsimp only [w, K]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht1 : (lo t ∈ B (i, true) ↔ incBit A hmr (i, true) t = true) := hlo_mem_B _ _
    have ht2 : (hi t ∈ B (i, true) ↔ incBit A hmr (i, true) t = false) := hhi_mem_B _ _
    have hf1 : (lo t ∈ B (i, false) ↔ incBit A hmr (i, false) t = true) := hlo_mem_B _ _
    have hf2 : (hi t ∈ B (i, false) ↔ incBit A hmr (i, false) t = false) := hhi_mem_B _ _
    cases hc1 : incBit A hmr (i, true) t <;> cases hc2 : incBit A hmr (i, false) t <;>
      simp [ht1, ht2, hf1, hf2, hc1, hc2] <;> omega
  let t0 : Fin P := ⟨0, hPpos⟩
  have hw_lo0 : w (lo t0) = ∑ i : Fin m, b i := by
    dsimp only [w]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : lo t0 ∉ B (i, true) := by simp [hlo_mem_B, incBit, t0]
    have h2 : lo t0 ∈ B (i, false) := by simp [hlo_mem_B, incBit, t0]
    simp [h1, h2]
  have hw_hi0 : w (hi t0) = ∑ i : Fin m, a i := by
    have := hpair_sum t0
    dsimp only [K] at this
    omega
  have hw_var : ∀ k : Fin m,
      let tk : Fin P := ⟨1 + k.val, by have := k.isLt; omega⟩
      w (lo tk) + b k = a k + ∑ i : Fin m, b i := by
    intro k
    dsimp only
    let tk : Fin P := ⟨1 + k.val, by have := k.isLt; omega⟩
    have hterm : ∀ i : Fin m,
        ((if lo tk ∈ B (i, true) then a i else 0) + (if lo tk ∈ B (i, false) then b i else 0)) =
        if i = k then a k else b i := by
      intro i
      have h1 : tk.val ≠ 0 := by simp [tk]
      have h2 : tk.val < 1 + m := by simp [tk, k.isLt]
      by_cases hik : i = k
      · subst hik
        have h3 : i.val = tk.val - 1 := by simp [tk]
        have hm1 : lo tk ∈ B (i, true) := by simp [hlo_mem_B, incBit, h1, h2, h3]
        have hm2 : lo tk ∉ B (i, false) := by simp [hlo_mem_B, incBit, h1, h2, h3]
        simp [hm1, hm2]
      · have h3 : i.val ≠ tk.val - 1 := by
          intro hv; exact hik (Fin.ext (by simp [tk] at hv; omega))
        have hm1 : lo tk ∉ B (i, true) := by simp [hlo_mem_B, incBit, h1, h2, h3]
        have hm2 : lo tk ∈ B (i, false) := by simp [hlo_mem_B, incBit, h1, h2, h3]
        simp [hm1, hm2, hik]
    have hw_eq : w (lo tk) = ∑ i : Fin m, if i = k then a k else b i :=
      Finset.sum_congr rfl fun i _ => hterm i
    have hsplit1 : (∑ i : Fin m, if i = k then a k else b i) =
        a k + ∑ i ∈ (Finset.univ : Finset (Fin m)).erase k, b i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1]
    have hsplit2 : (∑ i : Fin m, b i) =
        b k + ∑ i ∈ (Finset.univ : Finset (Fin m)).erase k, b i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    change w (lo tk) + b k = a k + ∑ i : Fin m, b i
    omega
  have hw_eq_row : (∀ i, a i = b i) → ∀ j : Fin r,
      let tj : Fin P := ⟨1 + m + j.val, by have := j.isLt; omega⟩
      (w (lo tj) : Int) = (∑ i : Fin m, (a i : Int)) + ∑ i : Fin m, A j i * (a i : Int) := by
    intro hab j
    dsimp only
    let tj : Fin P := ⟨1 + m + j.val, by have := j.isLt; omega⟩
    have h1 : tj.val ≠ 0 := by simp [tj]
    have h2 : ¬ (tj.val < 1 + m) := by simp [tj]
    have h3 : tj.val < 1 + m + r := by simp [tj, j.isLt]
    have hj_eq : (⟨tj.val - 1 - m, by omega⟩ : Fin r) = j := by
      apply Fin.ext; dsimp only [tj]; omega
    change (w (lo tj) : Int) = (∑ i : Fin m, (a i : Int)) + ∑ i : Fin m, A j i * (a i : Int)
    dsimp only [w]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbt : lo tj ∈ B (i, true) ↔ A j i = 1 := by
      simp [hlo_mem_B, incBit, h1, h2, h3, hj_eq]
    have hbf : lo tj ∈ B (i, false) ↔ 0 ≤ A j i := by
      simp [hlo_mem_B, incBit, h1, h2, h3, hj_eq]
    have hbd := hA j i
    have hcases : A j i = -1 ∨ A j i = 0 ∨ A j i = 1 := by omega
    rcases hcases with h | h | h
    · have ht : lo tj ∉ B (i, true) := by rw [hbt]; omega
      have hf : lo tj ∉ B (i, false) := by rw [hbf]; omega
      simp [ht, hf, h]
    · have ht : lo tj ∉ B (i, true) := by rw [hbt]; omega
      have hf : lo tj ∈ B (i, false) := by rw [hbf]; omega
      simp [ht, hf, h, hab i]
    · have ht : lo tj ∈ B (i, true) := by rw [hbt]; exact h
      have hf : lo tj ∈ B (i, false) := by rw [hbf]; omega
      simp [ht, hf, h, hab i]
  rw [validF_half_iff_const hn w htot]
  constructor
  · intro hconst
    have hab : ∀ i : Fin m, a i = b i := by
      intro k
      let tk : Fin P := ⟨1 + k.val, by have := k.isLt; omega⟩
      have h1 : w (lo tk) + b k = a k + ∑ i : Fin m, b i := hw_var k
      have h2 : w (lo tk) = w (lo t0) := hconst (lo tk) (lo t0)
      rw [hw_lo0] at h2
      omega
    refine ⟨hab, fun j => ?_⟩
    let tj : Fin P := ⟨1 + m + j.val, by have := j.isLt; omega⟩
    have h1 : (w (lo tj) : Int) = (∑ i : Fin m, (a i : Int)) + ∑ i : Fin m, A j i * (a i : Int) :=
      hw_eq_row hab j
    have h2 : w (lo tj) = w (lo t0) := hconst (lo tj) (lo t0)
    rw [hw_lo0] at h2
    have h3 : (∑ i : Fin m, (b i : Int)) = ∑ i : Fin m, (a i : Int) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hab i]
    have h2z : (w (lo tj) : Int) = ∑ i : Fin m, (a i : Int) := by
      rw [h2]; push_cast; exact h3
    omega
  · rintro ⟨hab, hlin⟩
    let S0 : Nat := ∑ i : Fin m, a i
    have hSb : (∑ i : Fin m, b i) = S0 := Finset.sum_congr rfl fun i _ => (hab i).symm
    have hK : K = 2 * S0 := by dsimp only [K]; omega
    have hlo_all : ∀ t : Fin P, w (lo t) = S0 := by
      intro t
      by_cases h0 : t.val = 0
      · have hteq : t = t0 := Fin.ext h0
        rw [hteq, hw_lo0, hSb]
      · by_cases h1 : t.val < 1 + m
        · let k : Fin m := ⟨t.val - 1, by omega⟩
          have hteq : t = ⟨1 + k.val, by have := k.isLt; omega⟩ := by
            apply Fin.ext; simp [k]; omega
          have hv := hw_var k
          dsimp only at hv
          rw [hteq]
          have := hab k
          omega
        · by_cases h2 : t.val < 1 + m + r
          · let j : Fin r := ⟨t.val - 1 - m, by omega⟩
            have hteq : t = ⟨1 + m + j.val, by have := j.isLt; omega⟩ := by
              apply Fin.ext; simp [j]; omega
            have he := hw_eq_row hab j
            dsimp only at he
            rw [hlin j, add_zero] at he
            have hz : (w (lo t) : Int) = (S0 : Int) := by
              rw [hteq, he]; dsimp only [S0]; push_cast; rfl
            omega
          · dsimp only [w]
            rw [← hSb]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hm1 : lo t ∉ B (i, true) := by simp [hlo_mem_B, incBit, h0, h1, h2]
            have hm2 : lo t ∈ B (i, false) := by simp [hlo_mem_B, incBit, h0, h1, h2]
            simp [hm1, hm2]
    have hhi_all : ∀ t : Fin P, w (hi t) = S0 := by
      intro t
      have := hpair_sum t
      have := hlo_all t
      omega
    have hall : ∀ x : W n, w x = S0 := by
      intro x
      by_cases hx : coord0 ∈ x
      · let u : lowSet coord0 := ⟨x.erase coord0, by simp [lowSet]⟩
        have hx_eq : x = hi (e.symm u) := by
          dsimp only [hi, lo]
          rw [Equiv.apply_symm_apply]
          exact (Finset.insert_erase hx).symm
        rw [hx_eq, hhi_all]
      · let u : lowSet coord0 := ⟨x, by simp [lowSet, hx]⟩
        have hx_eq : x = lo (e.symm u) := by
          dsimp only [lo]
          rw [Equiv.apply_symm_apply]
        rw [hx_eq, hlo_all]
    intro x y
    rw [hall x, hall y]

end
end PEqualNP.Outside.L_meta_60321_aux

theorem PEqualNP.Outside.L_meta_60321 : ∀ n : Nat, 2 ≤ n →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  ∀ (m r : Nat) (A : Fin r → Fin m → Int),
    (∀ j i, -1 ≤ A j i ∧ A j i ≤ 1) → 2*(1+m+r) ≤ 2^n →
    ∃ B : (Fin m × Bool) → Finset W,
      Function.Injective B ∧ (∀ i, (B i).card = 2^(n-1)) ∧
      ∀ a b : Fin m → Nat,
        let K := (∑ i, a i) + ∑ i, b i
        let w := fun x : W => ∑ i : Fin m,
          ((if x ∈ B (i,true) then a i else 0) + (if x ∈ B (i,false) then b i else 0))
        valid (K * 2^(n-2)) w ↔ (∀ i, a i = b i) ∧
          ∀ j, (∑ i, A j i * (a i : Int)) = 0 := by
  intro n hn W bit neg raw need keeps valid m r A hA hsize
  obtain ⟨B, h1, h2, h3⟩ := PEqualNP.Outside.L_meta_60321_aux.main_encode n hn m r A hA hsize
  refine ⟨B, h1, h2, fun a b => ?_⟩
  dsimp only
  have hbit : bit = PEqualNP.Outside.L_meta_60321_aux.bitF := by
    funext i x; dsimp only [bit, PEqualNP.Outside.L_meta_60321_aux.bitF]; exact decide_eq_decide.mpr Iff.rfl
  have hneg : neg = PEqualNP.Outside.L_meta_60321_aux.negF := by
    funext i x; dsimp only [neg, PEqualNP.Outside.L_meta_60321_aux.negF]; rw [hbit]
  have hraw : raw = PEqualNP.Outside.L_meta_60321_aux.rawF n := by
    ext f; dsimp only [raw, PEqualNP.Outside.L_meta_60321_aux.rawF]; simp [hbit]; tauto
  have hneed : need = PEqualNP.Outside.L_meta_60321_aux.needF n := by
    ext f; dsimp only [need, PEqualNP.Outside.L_meta_60321_aux.needF]; simp [hneg]
  have hkeeps : ∀ X : Finset W, keeps X ↔ PEqualNP.Outside.L_meta_60321_aux.keepsF X := by
    intro X
    dsimp only [keeps, PEqualNP.Outside.L_meta_60321_aux.keepsF]
    refine forall₂_congr fun S p => ?_
    have hset : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; raw ∪ S.image neg) =
        PEqualNP.Outside.L_meta_60321_aux.rawF n ∪ S.image PEqualNP.Outside.L_meta_60321_aux.negF := by
      ext f
      simp only [Finset.mem_union, Finset.mem_image, hraw, hneg]
    simp only [hset, hneed]
    exact Iff.rfl
  have hvalid : ∀ (D : Nat) (w : W → Nat),
      valid D w ↔ PEqualNP.Outside.L_meta_60321_aux.validF D w := by
    intro D w
    dsimp only [valid, PEqualNP.Outside.L_meta_60321_aux.validF]
    refine forall₂_congr fun lost _hlt => ?_
    have hset : @Finset.filter W (fun x => lost x < w x) (fun x => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter fun x => lost x < w x := by
      ext x; simp
    rw [hset, hkeeps]
  have hw_eq : (fun x : W => ∑ i : Fin m,
      ((@ite Nat (x ∈ B (i, true)) (Classical.propDecidable _) (a i) 0) +
       (@ite Nat (x ∈ B (i, false)) (Classical.propDecidable _) (b i) 0))) =
      (fun x : W => ∑ i : Fin m,
        ((if x ∈ B (i, true) then a i else 0) + (if x ∈ B (i, false) then b i else 0))) := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1 <;> split_ifs <;> rfl
  rw [hvalid, hw_eq]
  exact h3 a b
