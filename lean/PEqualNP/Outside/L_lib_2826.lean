import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace PEqualNP.Outside.L_lib_2826_aux

noncomputable section

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires x

private lemma wiresOf_nil (x : List Bool) : wiresOf [] x = x := rfl

private lemma wiresOf_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf (gs₁ ++ gs₂) x = wiresOf gs₂ (wiresOf gs₁ x) := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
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

private def GoodMono (m : Nat) (gs : List Gate) : Prop :=
  Monotone2 ⟨gs, 0⟩ ∧ NestedCover.ReadsBack m ⟨gs, 0⟩

private lemma goodMono_nil (m : Nat) : GoodMono m [] :=
  ⟨by intro g hg; simp at hg, by intro j hj; simp at hj⟩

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

private lemma wiresOf_snoc_and {m : Nat} (gs : List Gate) (a b : Nat) (x : List Bool)
    (hx : x.length = m) :
    (wiresOf (gs ++ [⟨GateOp.and, [a, b]⟩]) x).getD (m + gs.length) false =
      ((wiresOf gs x).getD a false && (wiresOf gs x).getD b false) := by
  have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
  rw [wiresOf_snoc, ← hlen]
  simp [List.getD_eq_getElem?_getD, GateOp.eval]

private lemma wiresOf_snoc_or {m : Nat} (gs : List Gate) (a b : Nat) (x : List Bool)
    (hx : x.length = m) :
    (wiresOf (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD (m + gs.length) false =
      ((wiresOf gs x).getD a false || (wiresOf gs x).getD b false) := by
  have hlen : (wiresOf gs x).length = m + gs.length := by rw [wiresOf_length, hx]
  rw [wiresOf_snoc, ← hlen]
  simp [List.getD_eq_getElem?_getD, GateOp.eval]

private lemma build_and_fold {m : Nat} (gs : List Gate) (hg : GoodMono m gs)
    (acc : Nat) (hacc : acc < m + gs.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < m + gs.length) :
    ∃ (gs' : List Gate) (w : Nat),
      gs <+: gs' ∧ GoodMono m gs' ∧ gs'.length = gs.length + ws.length ∧
      w < m + gs'.length ∧
      ∀ x : List Bool, x.length = m →
        ((wiresOf gs' x).getD w false = true ↔
          (wiresOf gs x).getD acc false = true ∧
          ∀ a ∈ ws, (wiresOf gs x).getD a false = true) := by
  induction ws generalizing gs acc with
  | nil =>
    exact ⟨gs, acc, List.prefix_refl gs, hg, by simp, hacc, fun _ _ => by simp⟩
  | cons a tl ih =>
    have ha : a < m + gs.length := hws a (List.mem_cons_self ..)
    let gs₁ := gs ++ [⟨GateOp.and, [acc, a]⟩]
    have hp₁ : gs <+: gs₁ := List.prefix_append gs _
    have hg₁ : GoodMono m gs₁ := goodMono_snoc hg (Or.inl rfl) hacc ha
    have hacc₁ : m + gs.length < m + gs₁.length := by simp [gs₁]
    have htl : ∀ w ∈ tl, w < m + gs₁.length := by
      intro w hw; have := hws w (List.mem_cons_of_mem a hw)
      simp only [gs₁, List.length_append, List.length_singleton]; omega
    obtain ⟨gs₂, w, hp₂, hg₂, hlen₂, hw₂, hev₂⟩ := ih gs₁ hg₁ (m + gs.length) hacc₁ htl
    refine ⟨gs₂, w, hp₁.trans hp₂, hg₂, ?_, hw₂, fun x hx => ?_⟩
    · simp only [gs₁, List.length_append, List.length_cons, List.length_nil] at hlen₂ ⊢; omega
    · rw [hev₂ x hx, wiresOf_snoc_and gs acc a x hx]
      simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      have htl_eq : (∀ b ∈ tl, (wiresOf gs₁ x).getD b false = true) ↔
          (∀ b ∈ tl, (wiresOf gs x).getD b false = true) := by
        constructor <;> intro h b hb
        · rw [← wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))]
          exact h b hb
        · rw [wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))]
          exact h b hb
      rw [htl_eq]
      tauto

private lemma build_or_fold {m : Nat} (gs : List Gate) (hg : GoodMono m gs)
    (acc : Nat) (hacc : acc < m + gs.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < m + gs.length) :
    ∃ (gs' : List Gate) (w : Nat),
      gs <+: gs' ∧ GoodMono m gs' ∧ gs'.length = gs.length + ws.length ∧
      w < m + gs'.length ∧
      ∀ x : List Bool, x.length = m →
        ((wiresOf gs' x).getD w false = true ↔
          (wiresOf gs x).getD acc false = true ∨
          ∃ a ∈ ws, (wiresOf gs x).getD a false = true) := by
  induction ws generalizing gs acc with
  | nil =>
    exact ⟨gs, acc, List.prefix_refl gs, hg, by simp, hacc, fun _ _ => by simp⟩
  | cons a tl ih =>
    have ha : a < m + gs.length := hws a (List.mem_cons_self ..)
    let gs₁ := gs ++ [⟨GateOp.or, [acc, a]⟩]
    have hp₁ : gs <+: gs₁ := List.prefix_append gs _
    have hg₁ : GoodMono m gs₁ := goodMono_snoc hg (Or.inr rfl) hacc ha
    have hacc₁ : m + gs.length < m + gs₁.length := by simp [gs₁]
    have htl : ∀ w ∈ tl, w < m + gs₁.length := by
      intro w hw; have := hws w (List.mem_cons_of_mem a hw)
      simp only [gs₁, List.length_append, List.length_singleton]; omega
    obtain ⟨gs₂, w, hp₂, hg₂, hlen₂, hw₂, hev₂⟩ := ih gs₁ hg₁ (m + gs.length) hacc₁ htl
    refine ⟨gs₂, w, hp₁.trans hp₂, hg₂, ?_, hw₂, fun x hx => ?_⟩
    · simp only [gs₁, List.length_append, List.length_cons, List.length_nil] at hlen₂ ⊢; omega
    · rw [hev₂ x hx, wiresOf_snoc_or gs acc a x hx]
      simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
      have htl_eq : (∃ b ∈ tl, (wiresOf gs₁ x).getD b false = true) ↔
          (∃ b ∈ tl, (wiresOf gs x).getD b false = true) := by
        constructor <;> rintro ⟨b, hb, h⟩ <;> refine ⟨b, hb, ?_⟩
        · rwa [wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))] at h
        · rwa [wiresOf_getD_prefix hp₁ x (by rw [hx]; exact hws b (List.mem_cons_of_mem a hb))]
      rw [htl_eq]
      tauto

private lemma build_table_dom {m : Nat} {ι α : Type*}
    (enc : ι → List Bool) (henc : ∀ i, (enc i).length = m)
    (keys : List α) (dflt : Nat) (gs₀ : List Gate) (hg₀ : GoodMono m gs₀)
    (hdflt : dflt < m + gs₀.length)
    (P : ι → α → Prop) (bound : Nat)
    (hstep : ∀ (gs : List Gate), gs₀ <+: gs → GoodMono m gs → ∀ a ∈ keys,
      ∃ (gs' : List Gate) (w : Nat),
        gs <+: gs' ∧ GoodMono m gs' ∧ gs'.length ≤ gs.length + bound ∧
        w < m + gs'.length ∧
        ∀ i : ι, ((wiresOf gs' (enc i)).getD w false = true ↔ P i a)) :
    ∃ (gs₁ : List Gate) (tbl : α → Nat),
      gs₀ <+: gs₁ ∧ GoodMono m gs₁ ∧ gs₁.length ≤ gs₀.length + keys.length * bound ∧
      (∀ a, tbl a < m + gs₁.length) ∧
      ∀ i : ι, ∀ a ∈ keys,
        ((wiresOf gs₁ (enc i)).getD (tbl a) false = true ↔ P i a) := by
  induction keys with
  | nil =>
    exact ⟨gs₀, fun _ => dflt, List.prefix_refl gs₀, hg₀, by simp, fun _ => hdflt, fun _ _ h => by simp at h⟩
  | cons a₀ tl ih =>
    obtain ⟨gs, tbl, hp, hg, hlen, hlt, hev⟩ :=
      ih (fun gs' hp' hg' a ha => hstep gs' hp' hg' a (List.mem_cons_of_mem a₀ ha))
    obtain ⟨gs', w₀, hp', hg', hlen', hw₀, hev₀⟩ :=
      hstep gs hp hg a₀ (List.mem_cons_self ..)
    let tbl' : α → Nat := fun a => if a = a₀ then w₀ else tbl a
    refine ⟨gs', tbl', hp.trans hp', hg', ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have hmul : (tl.length + 1) * bound = tl.length * bound + bound := by ring
      omega
    · intro a
      dsimp only [tbl']
      split_ifs
      · exact hw₀
      · have := hlt a; have := hp'.length_le; omega
    · intro i a ha
      dsimp only [tbl']
      by_cases haeq : a = a₀
      · subst haeq
        simp only [↓reduceIte]
        exact hev₀ i
      · simp only [haeq, ↓reduceIte]
        have ha' : a ∈ tl := by
          rcases List.mem_cons.mp ha with rfl | ht
          · exact False.elim (haeq rfl)
          · exact ht
        rw [wiresOf_getD_prefix hp' (enc i) (by rw [henc i]; exact hlt a)]
        exact hev i a ha'

private lemma build_list_dom {m : Nat} {ι α : Type*}
    (enc : ι → List Bool) (henc : ∀ i, (enc i).length = m)
    (keys : List α) (gs₀ : List Gate) (hg₀ : GoodMono m gs₀)
    (P : ι → α → Prop) (bound : Nat)
    (hstep : ∀ (gs : List Gate), gs₀ <+: gs → GoodMono m gs → ∀ a ∈ keys,
      ∃ (gs' : List Gate) (w : Nat),
        gs <+: gs' ∧ GoodMono m gs' ∧ gs'.length ≤ gs.length + bound ∧
        w < m + gs'.length ∧
        ∀ i : ι, ((wiresOf gs' (enc i)).getD w false = true ↔ P i a)) :
    ∃ (gs₁ : List Gate) (ws : List Nat),
      gs₀ <+: gs₁ ∧ GoodMono m gs₁ ∧ gs₁.length ≤ gs₀.length + keys.length * bound ∧
      ws.length = keys.length ∧ (∀ w ∈ ws, w < m + gs₁.length) ∧
      (∀ i : ι, ((∀ w ∈ ws, (wiresOf gs₁ (enc i)).getD w false = true) ↔ ∀ a ∈ keys, P i a)) ∧
      (∀ i : ι, ((∃ w ∈ ws, (wiresOf gs₁ (enc i)).getD w false = true) ↔ ∃ a ∈ keys, P i a)) := by
  induction keys with
  | nil =>
    exact ⟨gs₀, [], List.prefix_refl gs₀, hg₀, by simp, rfl, by simp,
      fun _ => by simp, fun _ => by simp⟩
  | cons a₀ tl ih =>
    obtain ⟨gs, ws, hp, hg, hlen, hwlen, hlt, hall, hex⟩ :=
      ih (fun gs' hp' hg' a ha => hstep gs' hp' hg' a (List.mem_cons_of_mem a₀ ha))
    obtain ⟨gs', w₀, hp', hg', hlen', hw₀, hev₀⟩ :=
      hstep gs hp hg a₀ (List.mem_cons_self ..)
    refine ⟨gs', w₀ :: ws, hp.trans hp', hg', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have hmul : (tl.length + 1) * bound = tl.length * bound + bound := by ring
      omega
    · simp [hwlen]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hw₀
      · have := hlt w hw'; have := hp'.length_le; omega
    · intro i
      simp only [List.mem_cons, forall_eq_or_imp]
      have htl_eq : (∀ w ∈ ws, (wiresOf gs' (enc i)).getD w false = true) ↔ ∀ a ∈ tl, P i a := by
        rw [← hall i]
        constructor <;> intro h w hw
        · rw [← wiresOf_getD_prefix hp' (enc i) (by rw [henc i]; exact hlt w hw)]; exact h w hw
        · rw [wiresOf_getD_prefix hp' (enc i) (by rw [henc i]; exact hlt w hw)]; exact h w hw
      rw [hev₀ i, htl_eq]
    · intro i
      simp only [List.mem_cons, exists_eq_or_imp]
      have htl_eq : (∃ w ∈ ws, (wiresOf gs' (enc i)).getD w false = true) ↔ ∃ a ∈ tl, P i a := by
        rw [← hex i]
        constructor <;> rintro ⟨w, hw, h⟩ <;> refine ⟨w, hw, ?_⟩
        · rwa [wiresOf_getD_prefix hp' (enc i) (by rw [henc i]; exact hlt w hw)] at h
        · rwa [wiresOf_getD_prefix hp' (enc i) (by rw [henc i]; exact hlt w hw)]
      rw [hev₀ i, htl_eq]

private lemma flatten_ofFn_length {a b : Nat} (f : Fin a → Fin b → Bool) :
    (List.ofFn (fun i : Fin a => List.ofFn (f i))).flatten.length = a * b := by
  have hmap : List.ofFn (fun i : Fin a => List.ofFn (f i)) =
      (List.finRange a).map (fun i : Fin a => List.ofFn (f i)) := by
    rw [List.ofFn_eq_map]
  rw [hmap, List.length_flatten, List.map_map]
  simp only [Function.comp_def, List.length_ofFn, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]

private lemma flatMap_ofFn_getElem? {α : Type*} {b : Nat} (l : List α) (f : α → Fin b → Bool)
    {i : Nat} (hi : i < l.length) (j : Fin b) :
    (l.flatMap fun x => List.ofFn (f x))[i * b + j.val]? = some (f l[i] j) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have hj : j.val < (List.ofFn (f a)).length := by simp [j.isLt]
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      simp
    | succ i' =>
      simp only [List.flatMap_cons, List.length_cons, List.getElem_cons_succ] at hi ⊢
      have hge : (List.ofFn (f a)).length ≤ (i' + 1) * b + j.val := by
        simp only [List.length_ofFn]
        have : (i' + 1) * b = i' * b + b := by ring
        omega
      rw [List.getElem?_append_right hge]
      have hsub : (i' + 1) * b + j.val - (List.ofFn (f a)).length = i' * b + j.val := by
        simp only [List.length_ofFn]
        have : (i' + 1) * b = i' * b + b := by ring
        omega
      rw [hsub]
      exact ih (by omega)

private lemma flatten_ofFn_getElem? {a b : Nat} (f : Fin a → Fin b → Bool) (i : Fin a) (j : Fin b) :
    (List.ofFn (fun u : Fin a => List.ofFn (f u))).flatten[i.val * b + j.val]? = some (f i j) := by
  have h1 : (List.ofFn (fun u : Fin a => List.ofFn (f u))).flatten =
      (List.finRange a).flatMap (fun u : Fin a => List.ofFn (f u)) := by
    rw [List.ofFn_eq_map, ← List.flatMap_def]
  rw [h1]
  have hi : i.val < (List.finRange a).length := by simp [i.isLt]
  rw [flatMap_ofFn_getElem? (List.finRange a) f hi j]
  simp

private def bitsOf {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) : List Bool :=
  (List.ofFn (fun i : Fin t => List.ofFn (A (.inl i)))).flatten ++
  (List.ofFn (fun i : Fin b => List.ofFn (A (.inr i)))).flatten ++
  (List.ofFn (fun e : Fin q => List.ofFn (M e))).flatten ++ [false, true]

private lemma bitsOf_length {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf A M).length = (t + b) * (D + 1) + q * (2 * K + 1) + 2 := by
  unfold bitsOf
  simp only [List.length_append, flatten_ofFn_length, List.length_cons, List.length_nil]
  ring

private lemma bitsOf_getD_AT {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (i : Fin t) (j : Fin (D + 1)) :
    (bitsOf A M).getD (i.val * (D + 1) + j.val) false = A (.inl i) j := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD]
  have h1 : i.val * (D + 1) + j.val <
      (List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten.length := by
    rw [flatten_ofFn_length]
    have hi := i.isLt; have hj := j.isLt
    have : (i.val + 1) * (D + 1) ≤ t * (D + 1) := Nat.mul_le_mul_right _ hi
    have : (i.val + 1) * (D + 1) = i.val * (D + 1) + (D + 1) := by ring
    omega
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
  rw [List.getElem?_append_left h1]
  rw [flatten_ofFn_getElem?]
  rfl

private lemma bitsOf_getD_AB {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (i : Fin b) (j : Fin (D + 1)) :
    (bitsOf A M).getD ((t + i.val) * (D + 1) + j.val) false = A (.inr i) j := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD]
  have hltB : i.val * (D + 1) + j.val < b * (D + 1) := by
    have hi := i.isLt; have hj := j.isLt
    have : (i.val + 1) * (D + 1) ≤ b * (D + 1) := Nat.mul_le_mul_right _ hi
    have : (i.val + 1) * (D + 1) = i.val * (D + 1) + (D + 1) := by ring
    omega
  have hmul : (t + i.val) * (D + 1) = t * (D + 1) + i.val * (D + 1) := by ring
  have h12 : (t + i.val) * (D + 1) + j.val <
      ((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
       (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten).length := by
    simp only [List.length_append, flatten_ofFn_length]; omega
  rw [List.getElem?_append_left (by simp only [List.length_append, flatten_ofFn_length]; omega)]
  rw [List.getElem?_append_left (by simp only [List.length_append, flatten_ofFn_length]; omega)]
  rw [List.getElem?_append_right (by rw [flatten_ofFn_length]; omega)]
  have hsub : (t + i.val) * (D + 1) + j.val -
      (List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten.length =
      i.val * (D + 1) + j.val := by
    rw [flatten_ofFn_length]; omega
  rw [hsub, flatten_ofFn_getElem?]
  rfl

private lemma bitsOf_getD_M {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (e : Fin q) (k : Fin (2 * K + 1)) :
    (bitsOf A M).getD ((t + b) * (D + 1) + e.val * (2 * K + 1) + k.val) false = M e k := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD]
  have hltM : e.val * (2 * K + 1) + k.val < q * (2 * K + 1) := by
    have he := e.isLt; have hk := k.isLt
    have : (e.val + 1) * (2 * K + 1) ≤ q * (2 * K + 1) := Nat.mul_le_mul_right _ he
    have : (e.val + 1) * (2 * K + 1) = e.val * (2 * K + 1) + (2 * K + 1) := by ring
    omega
  have hpre : ((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
      (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten).length = (t + b) * (D + 1) := by
    simp only [List.length_append, flatten_ofFn_length]; ring
  rw [List.getElem?_append_left (by simp only [List.length_append, hpre, flatten_ofFn_length]; omega)]
  rw [List.getElem?_append_right (by rw [hpre]; omega)]
  have hsub : (t + b) * (D + 1) + e.val * (2 * K + 1) + k.val -
      ((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
       (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten).length =
      e.val * (2 * K + 1) + k.val := by
    rw [hpre]; omega
  rw [hsub, flatten_ofFn_getElem?]
  rfl

private lemma bitsOf_getD_false {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf A M).getD ((t + b) * (D + 1) + q * (2 * K + 1)) false = false := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD]
  have hlen : (((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
      (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten) ++
      (List.ofFn (fun e : Fin q => List.ofFn (M e))).flatten).length =
      (t + b) * (D + 1) + q * (2 * K + 1) := by
    simp only [List.length_append, flatten_ofFn_length]; ring
  rw [List.getElem?_append_right (by omega)]
  have hsub : (t + b) * (D + 1) + q * (2 * K + 1) -
      (((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
        (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten) ++
        (List.ofFn (fun e : Fin q => List.ofFn (M e))).flatten).length = 0 := by omega
  rw [hsub]; rfl

private lemma bitsOf_getD_true {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf A M).getD ((t + b) * (D + 1) + q * (2 * K + 1) + 1) false = true := by
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD]
  have hlen : (((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
      (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten) ++
      (List.ofFn (fun e : Fin q => List.ofFn (M e))).flatten).length =
      (t + b) * (D + 1) + q * (2 * K + 1) := by
    simp only [List.length_append, flatten_ofFn_length]; ring
  rw [List.getElem?_append_right (by omega)]
  have hsub : (t + b) * (D + 1) + q * (2 * K + 1) + 1 -
      (((List.ofFn (fun u : Fin t => List.ofFn (A (.inl u)))).flatten ++
        (List.ofFn (fun u : Fin b => List.ofFn (A (.inr u)))).flatten) ++
        (List.ofFn (fun e : Fin q => List.ofFn (M e))).flatten).length = 1 := by omega
  rw [hsub]; rfl

private def distG {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (x y : Fin n) : Nat :=
  Nat.find (show ∃ d, ∃ w : G.Walk x y, w.length = d from
    let ⟨w⟩ := hconn x y
    ⟨w.length, w, rfl⟩)

private lemma distG_spec {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (x y : Fin n) :
    ∃ w : G.Walk x y, w.length = distG G hconn x y :=
  Nat.find_spec (show ∃ d, ∃ w : G.Walk x y, w.length = d from
    let ⟨w⟩ := hconn x y
    ⟨w.length, w, rfl⟩)

private lemma distG_le {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) {x y : Fin n}
    (w : G.Walk x y) : distG G hconn x y ≤ w.length :=
  Nat.find_min' _ ⟨w, rfl⟩

private lemma distG_self {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (x : Fin n) :
    distG G hconn x x = 0 :=
  Nat.eq_zero_of_le_zero (distG_le G hconn SimpleGraph.Walk.nil)

private lemma distG_comm {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (x y : Fin n) :
    distG G hconn x y = distG G hconn y x := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := distG_spec G hconn y x
    have := distG_le G hconn w.reverse
    simpa [hw] using this
  · obtain ⟨w, hw⟩ := distG_spec G hconn x y
    have := distG_le G hconn w.reverse
    simpa [hw] using this

private lemma distG_triangle {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (x y z : Fin n) :
    distG G hconn x z ≤ distG G hconn x y + distG G hconn y z := by
  obtain ⟨w₁, hw₁⟩ := distG_spec G hconn x y
  obtain ⟨w₂, hw₂⟩ := distG_spec G hconn y z
  have := distG_le G hconn (w₁.append w₂)
  simpa [hw₁, hw₂] using this

private lemma distG_adj_le {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    {x y : Fin n} (hadj : G.Adj x y) : distG G hconn x y ≤ 1 := by
  have := distG_le G hconn (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  simpa using this

private lemma walk_parity {n : Nat} {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    (hbip : ∀ x y, G.Adj x y → side x ≠ side y) {x y : Fin n} (w : G.Walk x y) :
    w.length % 2 = 0 ↔ side x = side y := by
  induction w with
  | nil => simp
  | cons hadj tl ih =>
    rename_i u v z
    have hne := hbip u v hadj
    simp only [SimpleGraph.Walk.length_cons]
    cases hu : side u <;> cases hv : side v <;> cases hz : side z <;> simp_all <;> omega

private lemma distG_parity {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    {side : Fin n → Bool} (hbip : ∀ x y, G.Adj x y → side x ≠ side y) (x y : Fin n) :
    distG G hconn x y % 2 = 0 ↔ side x = side y := by
  obtain ⟨w, hw⟩ := distG_spec G hconn x y
  rw [← hw]
  exact walk_parity hbip w

private lemma walk_height_le {n : Nat} {G : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, G.Adj x y → |H x - H y| = 1) {x y : Fin n} (w : G.Walk x y) :
    |H x - H y| ≤ (w.length : Int) := by
  induction w with
  | nil => simp
  | cons hadj tl ih =>
    rename_i u v z
    have h1 := abs_le.mp (le_of_eq (hH u v hadj))
    have h2 := abs_le.mp ih
    rw [abs_le]
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma height_dist_le {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    {H : Fin n → Int} (hH : ∀ x y, G.Adj x y → |H x - H y| = 1) (x y : Fin n) :
    |H x - H y| ≤ (distG G hconn x y : Int) := by
  obtain ⟨w, hw⟩ := distG_spec G hconn x y
  rw [← hw]
  exact walk_height_le hH w

private lemma exists_height_iff {n : Nat} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (side : Fin n → Bool) (root : Fin n)
    (hroot : side root = false) (hbip : ∀ x y, G.Adj x y → side x ≠ side y)
    {α : Type*} (Q : Finset α) (tip : α → Fin n) (htip : ∀ i, side (tip i) = false)
    (L : α → Int) :
    (∃ H : Fin n → Int, H root = 0 ∧ (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
      ∀ i ∈ Q, H (tip i) = 6 * L i) ↔
    (∀ i ∈ Q, |6 * L i| ≤ (distG G hconn root (tip i) : Int)) ∧
    (∀ i ∈ Q, ∀ j ∈ Q, |6 * L i - 6 * L j| ≤ (distG G hconn (tip i) (tip j) : Int)) := by
  constructor
  · rintro ⟨H, hHr, hHadj, hHQ⟩
    constructor
    · intro i hi
      have h := height_dist_le G hconn hHadj root (tip i)
      rw [hHr, hHQ i hi, zero_sub, abs_neg] at h
      exact h
    · intro i hi j hj
      have h := height_dist_le G hconn hHadj (tip i) (tip j)
      rw [hHQ i hi, hHQ j hj] at h
      exact h
  · rintro ⟨hR, hP⟩
    let Q' : Finset (Option α) := insert none (Q.image some)
    have hQ'_ne : Q'.Nonempty := ⟨none, Finset.mem_insert_self ..⟩
    let pt : Option α → Fin n := fun o => Option.elim o root tip
    let val : Option α → Int := fun o => Option.elim o 0 (fun i => 6 * L i)
    let H : Fin n → Int := fun x =>
      Q'.inf' hQ'_ne (fun o => val o + (distG G hconn (pt o) x : Int))
    have hpair : ∀ o₁ ∈ Q', ∀ o₂ ∈ Q',
        |val o₁ - val o₂| ≤ (distG G hconn (pt o₁) (pt o₂) : Int) := by
      intro o₁ ho₁ o₂ ho₂
      simp only [Q', Finset.mem_insert, Finset.mem_image] at ho₁ ho₂
      rcases ho₁ with rfl | ⟨i, hi, rfl⟩ <;> rcases ho₂ with rfl | ⟨j, hj, rfl⟩
      · simp [pt, val]
      · simpa [pt, val] using hR j hj
      · rw [distG_comm]; simpa [pt, val] using hR i hi
      · exact hP i hi j hj
    have hH_at : ∀ o ∈ Q', H (pt o) = val o := by
      intro o ho
      apply le_antisymm
      · calc H (pt o) ≤ val o + (distG G hconn (pt o) (pt o) : Int) := Finset.inf'_le _ ho
          _ = val o := by rw [distG_self]; simp
      · refine Finset.le_inf' _ _ fun o' ho' => ?_
        have h := abs_le.mp (hpair o' ho' o ho)
        omega
    have hH_lip : ∀ x y, G.Adj x y → -1 ≤ H x - H y ∧ H x - H y ≤ 1 := by
      intro x y hadj
      have hxy := distG_adj_le G hconn hadj
      have hyx := distG_adj_le G hconn hadj.symm
      have h1 : H x - 1 ≤ H y := by
        refine Finset.le_inf' _ _ fun o ho => ?_
        have hle : H x ≤ val o + (distG G hconn (pt o) x : Int) := Finset.inf'_le _ ho
        have htri := distG_triangle G hconn (pt o) y x
        omega
      have h2 : H y - 1 ≤ H x := by
        refine Finset.le_inf' _ _ fun o ho => ?_
        have hle : H y ≤ val o + (distG G hconn (pt o) y : Int) := Finset.inf'_le _ ho
        have htri := distG_triangle G hconn (pt o) x y
        omega
      omega
    have hH_par : ∀ x : Fin n, H x % 2 = if side x = false then 0 else 1 := by
      intro x
      obtain ⟨o, ho, hEq⟩ := Finset.exists_mem_eq_inf' hQ'_ne
        (fun o => val o + (distG G hconn (pt o) x : Int))
      rw [show H x = val o + (distG G hconn (pt o) x : Int) from hEq]
      have hside_o : side (pt o) = false := by
        cases o with
        | none => exact hroot
        | some i => exact htip i
      have hval_even : val o % 2 = 0 := by
        cases o with
        | none => simp [val]
        | some i => simp [val]; omega
      have hdp := distG_parity G hconn hbip (pt o) x
      rw [hside_o] at hdp
      by_cases hs : side x = false
      · have hev : distG G hconn (pt o) x % 2 = 0 := hdp.mpr hs.symm
        simp only [hs, ↓reduceIte]; omega
      · have hodd : distG G hconn (pt o) x % 2 = 1 := by
          have : distG G hconn (pt o) x % 2 ≠ 0 := fun hc => hs (hdp.mp hc).symm
          omega
        simp [hs]; omega
    refine ⟨H, hH_at none (Finset.mem_insert_self ..), ?_, ?_⟩
    · intro x y hadj
      have hlip := hH_lip x y hadj
      have hpx := hH_par x
      have hpy := hH_par y
      have hne := hbip x y hadj
      have hdiff : H x - H y = 1 ∨ H x - H y = -1 := by
        cases hx : side x <;> cases hy : side y
        · exact False.elim (hne (by rw [hx, hy]))
        · rw [hx] at hpx; rw [hy] at hpy; simp at hpx hpy; omega
        · rw [hx] at hpx; rw [hy] at hpy; simp at hpx hpy; omega
        · exact False.elim (hne (by rw [hx, hy]))
      rcases hdiff with hd | hd <;> rw [hd] <;> decide
    · intro i hi
      exact hH_at (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi))

private def flipLit {b : Nat} (ℓ : Fin b × Bool) : Fin b × Bool := (ℓ.1, !ℓ.2)

private lemma flipLit_invol {b : Nat} (ℓ : Fin b × Bool) : flipLit (flipLit ℓ) = ℓ := by
  rcases ℓ with ⟨i, c⟩; cases c <;> rfl

private def GoodSet {b : Nat} (E : (Fin b × Bool) → (Fin b × Bool) → Prop)
    (R : Finset (Fin b × Bool)) : Prop :=
  (∀ ℓ, ¬ (Relation.ReflTransGen E ℓ (flipLit ℓ) ∧ Relation.ReflTransGen E (flipLit ℓ) ℓ)) ∧
  (∀ s₁ ∈ R, ∀ s₂ ∈ R, ¬ Relation.ReflTransGen E s₁ (flipLit s₂))

private lemma rtg_contra {b : Nat} {E : (Fin b × Bool) → (Fin b × Bool) → Prop}
    (hskew : ∀ u v, E u v → E (flipLit v) (flipLit u))
    {u v : Fin b × Bool} (h : Relation.ReflTransGen E u v) :
    Relation.ReflTransGen E (flipLit v) (flipLit u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hskew _ _ hstep) ih

private lemma goodSet_insert_choice {b : Nat} {E : (Fin b × Bool) → (Fin b × Bool) → Prop}
    (hskew : ∀ u v, E u v → E (flipLit v) (flipLit u))
    {R : Finset (Fin b × Bool)} (hG : GoodSet E R) (ℓ : Fin b × Bool) :
    GoodSet E (insert ℓ R) ∨ GoodSet E (insert (flipLit ℓ) R) := by
  by_cases h1 : GoodSet E (insert ℓ R)
  · exact Or.inl h1
  · right
    refine ⟨hG.1, ?_⟩
    have hfail : ∃ s₁ ∈ insert ℓ R, ∃ s₂ ∈ insert ℓ R, Relation.ReflTransGen E s₁ (flipLit s₂) := by
      by_contra hall
      push Not at hall
      exact h1 ⟨hG.1, hall⟩
    have hbadL : Relation.ReflTransGen E ℓ (flipLit ℓ) ∨
        ∃ r ∈ R, Relation.ReflTransGen E r (flipLit ℓ) := by
      rcases hfail with ⟨s₁, hs₁, s₂, hs₂, hr⟩
      rcases Finset.mem_insert.mp hs₁ with rfl | h1R <;>
        rcases Finset.mem_insert.mp hs₂ with rfl | h2R
      · exact Or.inl hr
      · right; refine ⟨s₂, h2R, ?_⟩
        have hc := rtg_contra hskew hr
        rwa [flipLit_invol] at hc
      · exact Or.inr ⟨s₁, h1R, hr⟩
      · exact False.elim (hG.2 s₁ h1R s₂ h2R hr)
    intro s₁ hs₁ s₂ hs₂ hr
    rcases Finset.mem_insert.mp hs₁ with rfl | h1R <;>
      rcases Finset.mem_insert.mp hs₂ with rfl | h2R
    · rw [flipLit_invol] at hr
      rcases hbadL with hll | ⟨r, hrR, hrl⟩
      · exact hG.1 ℓ ⟨hll, hr⟩
      · have hrr : Relation.ReflTransGen E r (flipLit r) := by
          have hc := rtg_contra hskew hrl
          rw [flipLit_invol] at hc
          exact (hrl.trans hr).trans hc
        exact hG.2 r hrR r hrR hrr
    · rcases hbadL with hll | ⟨r, hrR, hrl⟩
      · have hc := rtg_contra hskew hr
        simp only [flipLit_invol] at hc
        exact hG.2 s₂ h2R s₂ h2R ((hc.trans hll).trans hr)
      · exact hG.2 r hrR s₂ h2R (hrl.trans hr)
    · rw [flipLit_invol] at hr
      have hc := rtg_contra hskew hr
      rcases hbadL with hll | ⟨r, hrR, hrl⟩
      · exact hG.2 s₁ h1R s₁ h1R ((hr.trans hll).trans hc)
      · have hc2 := rtg_contra hskew hrl
        rw [flipLit_invol] at hc2
        exact hG.2 s₁ h1R r hrR (hr.trans hc2)
    · exact hG.2 s₁ h1R s₂ h2R hr

private lemma goodSet_extend {b : Nat} {E : (Fin b × Bool) → (Fin b × Bool) → Prop}
    (hskew : ∀ u v, E u v → E (flipLit v) (flipLit u))
    (ls : List (Fin b × Bool)) :
    ∀ {R : Finset (Fin b × Bool)}, GoodSet E R →
      ∃ R', R ⊆ R' ∧ GoodSet E R' ∧ ∀ ℓ ∈ ls, ℓ ∈ R' ∨ flipLit ℓ ∈ R' := by
  induction ls with
  | nil => intro R hG; exact ⟨R, Finset.Subset.refl _, hG, by simp⟩
  | cons a tl ih =>
    intro R hG
    rcases goodSet_insert_choice hskew hG a with h1 | h2
    · obtain ⟨R', hsub, hG', hall⟩ := ih h1
      refine ⟨R', (Finset.subset_insert a R).trans hsub, hG', fun ℓ hℓ => ?_⟩
      rcases List.mem_cons.mp hℓ with rfl | htl
      · exact Or.inl (hsub (Finset.mem_insert_self ..))
      · exact hall ℓ htl
    · obtain ⟨R', hsub, hG', hall⟩ := ih h2
      refine ⟨R', (Finset.subset_insert (flipLit a) R).trans hsub, hG', fun ℓ hℓ => ?_⟩
      rcases List.mem_cons.mp hℓ with rfl | htl
      · exact Or.inr (hsub (Finset.mem_insert_self ..))
      · exact hall ℓ htl

private lemma twoSat_of_goodSet {b : Nat} {E : (Fin b × Bool) → (Fin b × Bool) → Prop}
    (hskew : ∀ u v, E u v → E (flipLit v) (flipLit u))
    {R : Finset (Fin b × Bool)} (hG : GoodSet E R) :
    ∃ σ : (Fin b × Bool) → Bool,
      (∀ ℓ, σ (flipLit ℓ) = !(σ ℓ)) ∧
      (∀ u v, E u v → σ u = true → σ v = true) ∧
      (∀ r ∈ R, σ r = true) := by
  let allL : List (Fin b × Bool) := (List.finRange b).flatMap fun i => [(i, false), (i, true)]
  have hall_mem : ∀ ℓ : Fin b × Bool, ℓ ∈ allL := by
    rintro ⟨i, c⟩
    simp only [allL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
    cases c <;> exact ⟨i, by simp⟩
  obtain ⟨S', hsub, hG', hall⟩ := goodSet_extend hskew allL hG
  let σ : (Fin b × Bool) → Bool := fun ℓ => decide (ℓ ∈ S')
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro ℓ
    have hcov : ℓ ∈ S' ∨ flipLit ℓ ∈ S' := hall ℓ (hall_mem ℓ)
    have hnotboth : ¬ (ℓ ∈ S' ∧ flipLit ℓ ∈ S') := by
      rintro ⟨h1, h2⟩
      have := hG'.2 ℓ h1 (flipLit ℓ) h2
      rw [flipLit_invol] at this
      exact this Relation.ReflTransGen.refl
    by_cases h : ℓ ∈ S'
    · have h2 : flipLit ℓ ∉ S' := fun hf => hnotboth ⟨h, hf⟩
      simp [σ, h, h2]
    · have h2 : flipLit ℓ ∈ S' := hcov.resolve_left h
      simp [σ, h, h2]
  · intro u v he hu
    simp only [σ, decide_eq_true_eq] at hu ⊢
    by_contra hv
    have hfv : flipLit v ∈ S' := (hall v (hall_mem v)).resolve_left hv
    have := hG'.2 u hu (flipLit v) hfv
    rw [flipLit_invol] at this
    exact this (Relation.ReflTransGen.single he)
  · intro r hr
    simp [σ, hsub hr]

private def ReachLen {α : Type*} (E : α → α → Prop) : Nat → α → α → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachLen E k u v ∨ ∃ w, ReachLen E k u w ∧ E w v

private lemma reachLen_mono {α : Type*} {E : α → α → Prop} {k m : Nat} (hkm : k ≤ m) {u v : α}
    (h : ReachLen E k u v) : ReachLen E m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private lemma reachLen_add_split {α : Type*} {E : α → α → Prop} (k m : Nat) {u v : α}
    (h : ReachLen E (k + m) u v) :
    ∃ w, ReachLen E k u w ∧ ReachLen E m w v := by
  induction m generalizing v with
  | zero => exact ⟨v, h, rfl⟩
  | succ m ih =>
    have h' : ReachLen E ((k + m) + 1) u v := by simpa [Nat.add_assoc] using h
    rcases h' with hprev | ⟨z, hkz, hezv⟩
    · obtain ⟨w, h1, h2⟩ := ih hprev
      exact ⟨w, h1, Or.inl h2⟩
    · obtain ⟨w, h1, h2⟩ := ih hkz
      exact ⟨w, h1, Or.inr ⟨z, h2, hezv⟩⟩

private lemma reachLen_of_rtg {α : Type*} [Fintype α] {E : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen E u v) :
    ReachLen E (Fintype.card α) u v := by
  have hex : ∃ k, ReachLen E k u v := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, Or.inr ⟨_, hk, hstep⟩⟩
  let k := Nat.find hex
  have hk : ReachLen E k u v := Nat.find_spec hex
  have hmin : ∀ m < k, ¬ ReachLen E m u v := fun m hm => Nat.find_min hex hm
  have hle : k ≤ Fintype.card α := by
    by_contra hgt
    have hlt : Fintype.card α < k := by omega
    have hchain : ∀ (d : Nat) {x y : α}, ReachLen E d x y →
        ∃ f : Fin (d + 1) → α, f ⟨0, by omega⟩ = x ∧ f ⟨d, by omega⟩ = y ∧
          ∀ j : Fin d, f ⟨j.val, by omega⟩ = f ⟨j.val + 1, by omega⟩ ∨
            E (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro x y hxy; subst hxy
        exact ⟨fun _ => x, rfl, rfl, fun j => Fin.elim0 j⟩
      | succ d ihd =>
        intro x y hxy
        rcases hxy with hprev | ⟨z, hdz, hezy⟩
        · obtain ⟨f, hf0, hfd, hst⟩ := ihd hprev
          refine ⟨fun i => if hi : i.val ≤ d then f ⟨i.val, by omega⟩ else y, ?_, ?_, ?_⟩
          · simp only [Nat.zero_le, ↓reduceDIte]; exact hf0
          · simp
          · intro j
            by_cases hjd : j.val < d
            · simp only [show j.val ≤ d by omega, show j.val + 1 ≤ d by omega, ↓reduceDIte]
              exact hst ⟨j.val, hjd⟩
            · have hjeq : j.val = d := by omega
              simp only [show j.val ≤ d by omega, show ¬ (j.val + 1 ≤ d) by omega, ↓reduceDIte]
              have : f ⟨j.val, by omega⟩ = y := by
                have hfin : (⟨j.val, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext hjeq
                rw [hfin, hfd]
              exact Or.inl this
        · obtain ⟨f, hf0, hfd, hst⟩ := ihd hdz
          refine ⟨fun i => if hi : i.val ≤ d then f ⟨i.val, by omega⟩ else y, ?_, ?_, ?_⟩
          · simp only [Nat.zero_le, ↓reduceDIte]; exact hf0
          · simp
          · intro j
            by_cases hjd : j.val < d
            · simp only [show j.val ≤ d by omega, show j.val + 1 ≤ d by omega, ↓reduceDIte]
              exact hst ⟨j.val, hjd⟩
            · have hjeq : j.val = d := by omega
              simp only [show j.val ≤ d by omega, show ¬ (j.val + 1 ≤ d) by omega, ↓reduceDIte]
              have : f ⟨j.val, by omega⟩ = z := by
                have hfin : (⟨j.val, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext hjeq
                rw [hfin, hfd]
              exact Or.inr (this ▸ hezy)
    obtain ⟨f, hf0, hfk, hst⟩ := hchain k hk
    have hcard : Fintype.card α < Fintype.card (Fin (k + 1)) := by simp; omega
    obtain ⟨a, b, hne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hlt_ab : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    have hwalk : ∀ (p q : Nat) (hp : p ≤ q) (hq : q ≤ k),
        ReachLen E (q - p) (f ⟨p, by omega⟩) (f ⟨q, by omega⟩) := by
      intro p q hp hq
      induction q with
      | zero =>
        have hp0 : p = 0 := by omega
        subst hp0; exact rfl
      | succ q ihq =>
        by_cases hpeq : p = q + 1
        · subst hpeq; simp [ReachLen]
        · have hprev := ihq (by omega) (by omega)
          have hsub : q + 1 - p = (q - p) + 1 := by omega
          rw [hsub]
          rcases hst ⟨q, by omega⟩ with heq | hedge
          · exact Or.inl (heq ▸ hprev)
          · exact Or.inr ⟨f ⟨q, by omega⟩, hprev, hedge⟩
    have hshort : ∀ {p q : Nat} (hpq : p < q) (hq : q ≤ k),
        f ⟨p, by omega⟩ = f ⟨q, by omega⟩ → ReachLen E (p + (k - q)) u v := by
      intro p q hpq hq hfeq
      have h1 : ReachLen E p u (f ⟨p, by omega⟩) := by
        have := hwalk 0 p (Nat.zero_le p) (by omega)
        rwa [hf0, Nat.sub_zero] at this
      have h2 : ReachLen E (k - q) (f ⟨q, by omega⟩) v := by
        simpa [hfk] using hwalk q k hq (le_refl k)
      rw [← hfeq] at h2
      have hcat : ∀ {d₁ d₂ : Nat} {x y z : α}, ReachLen E d₁ x y → ReachLen E d₂ y z →
          ReachLen E (d₁ + d₂) x z := by
        intro d₁ d₂
        induction d₂ with
        | zero => intro x y z h1' h2'; subst h2'; exact h1'
        | succ d₂ ih2 =>
          intro x y z h1' h2'
          have : d₁ + (d₂ + 1) = (d₁ + d₂) + 1 := by omega
          rw [this]
          rcases h2' with h2p | ⟨w, h2w, hewz⟩
          · exact Or.inl (ih2 h1' h2p)
          · exact Or.inr ⟨w, ih2 h1' h2w, hewz⟩
      exact hcat h1 h2
    rcases hlt_ab with hab | hba
    · exact hmin (a.val + (k - b.val)) (by omega) (hshort hab (by omega) hfab)
    · exact hmin (b.val + (k - a.val)) (by omega) (hshort hba (by omega) hfab.symm)
  exact reachLen_mono hle hk

private def PVal {b : Nat} (uV : Fin b → Int → Prop) (E : Fin b → Int → Fin b → Int → Prop) :
    Nat → Fin b → Int → Fin b → Int → Prop
  | 0, i₁, v₁, i₂, v₂ => uV i₁ v₁ ∧ uV i₂ v₂ ∧ E i₁ v₁ i₂ v₂
  | r + 1, i₁, v₁, i₂, v₂ =>
      PVal uV E r i₁ v₁ i₂ v₂ ∧ ∀ i₃ : Fin b, ∃ v₃ : Int,
        PVal uV E r i₁ v₁ i₃ v₃ ∧ PVal uV E r i₃ v₃ i₂ v₂

private lemma pVal_uV {b : Nat} {uV : Fin b → Int → Prop} {E : Fin b → Int → Fin b → Int → Prop}
    {r : Nat} {i₁ i₂ : Fin b} {v₁ v₂ : Int} (h : PVal uV E r i₁ v₁ i₂ v₂) :
    uV i₁ v₁ ∧ uV i₂ v₂ := by
  induction r with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ r ih => exact ih h.1

private def PIdx {b D : Nat} (lev : Fin b → Fin (D + 1) → Int)
    (uB : Fin b → Fin (D + 1) → Prop) (E : Fin b → Int → Fin b → Int → Prop) :
    Nat → Fin b → Fin (D + 1) → Fin b → Fin (D + 1) → Prop
  | 0, i₁, j₁, i₂, j₂ => uB i₁ j₁ ∧ uB i₂ j₂ ∧ E i₁ (lev i₁ j₁) i₂ (lev i₂ j₂)
  | r + 1, i₁, j₁, i₂, j₂ =>
      PIdx lev uB E r i₁ j₁ i₂ j₂ ∧ ∀ i₃ : Fin b, ∃ j₃ : Fin (D + 1),
        PIdx lev uB E r i₁ j₁ i₃ j₃ ∧ PIdx lev uB E r i₃ j₃ i₂ j₂

private lemma pIdx_iff_pVal {b D : Nat} (lev : Fin b → Fin (D + 1) → Int)
    (uB : Fin b → Fin (D + 1) → Prop) (E : Fin b → Int → Fin b → Int → Prop)
    (r : Nat) (i₁ : Fin b) (j₁ : Fin (D + 1)) (i₂ : Fin b) (j₂ : Fin (D + 1)) :
    PIdx lev uB E r i₁ j₁ i₂ j₂ ↔
      uB i₁ j₁ ∧ uB i₂ j₂ ∧
        PVal (fun i v => ∃ j, uB i j ∧ lev i j = v) E r i₁ (lev i₁ j₁) i₂ (lev i₂ j₂) := by
  induction r generalizing i₁ j₁ i₂ j₂ with
  | zero =>
    simp only [PIdx, PVal]
    constructor
    · rintro ⟨h1, h2, hE⟩; exact ⟨h1, h2, ⟨j₁, h1, rfl⟩, ⟨j₂, h2, rfl⟩, hE⟩
    · rintro ⟨h1, h2, _, _, hE⟩; exact ⟨h1, h2, hE⟩
  | succ r ih =>
    simp only [PIdx, PVal, ih]
    constructor
    · rintro ⟨⟨h1, h2, hP⟩, hstep⟩
      refine ⟨h1, h2, hP, fun i₃ => ?_⟩
      obtain ⟨j₃, ⟨_, _, hP1⟩, ⟨_, _, hP2⟩⟩ := hstep i₃
      exact ⟨lev i₃ j₃, hP1, hP2⟩
    · rintro ⟨h1, h2, hP, hstep⟩
      refine ⟨⟨h1, h2, hP⟩, fun i₃ => ?_⟩
      obtain ⟨v₃, hP1, hP2⟩ := hstep i₃
      obtain ⟨j₃, hj₃, hlev⟩ := (pVal_uV hP1).2
      subst hlev
      exact ⟨j₃, ⟨h1, hj₃, hP1⟩, ⟨hj₃, h2, hP2⟩⟩

private lemma pIdx_of_sat {b D : Nat} (lev : Fin b → Fin (D + 1) → Int)
    (uB : Fin b → Fin (D + 1) → Prop) (E : Fin b → Int → Fin b → Int → Prop)
    (js : Fin b → Fin (D + 1))
    (hu : ∀ i, uB i (js i)) (hE : ∀ i₁ i₂, E i₁ (lev i₁ (js i₁)) i₂ (lev i₂ (js i₂))) :
    ∀ r i₁ i₂, PIdx lev uB E r i₁ (js i₁) i₂ (js i₂) := by
  intro r
  induction r with
  | zero => intro i₁ i₂; exact ⟨hu i₁, hu i₂, hE i₁ i₂⟩
  | succ r ih => intro i₁ i₂; exact ⟨ih i₁ i₂, fun i₃ => ⟨js i₃, ih i₁ i₃, ih i₃ i₂⟩⟩

private lemma twoSat_completeness {b D : Nat} (lev : Fin b → Fin (D + 1) → Int)
    (uB : Fin b → Fin (D + 1) → Prop) (E : Fin b → Int → Fin b → Int → Prop)
    (hEsym : ∀ i₁ v₁ i₂ v₂, E i₁ v₁ i₂ v₂ → E i₂ v₂ i₁ v₁)
    (hEdiag : ∀ i v₁ v₂, E i v₁ i v₂ → v₁ = v₂)
    (hcard : ∀ i : Fin b, ((Finset.univ.filter fun j => uB i j).image (lev i)).card ≤ 2)
    {α : Type*} (S : Finset α) (cTB : α → Fin b → Int → Prop)
    (R : Nat) (hR : 2 * b ≤ 2 ^ R)
    (hpairs : ∀ x ∈ S, ∀ y ∈ S, ∀ i₁ i₂ : Fin b, ∃ j₁ j₂ : Fin (D + 1),
      cTB x i₁ (lev i₁ j₁) ∧ cTB y i₁ (lev i₁ j₁) ∧
      cTB x i₂ (lev i₂ j₂) ∧ cTB y i₂ (lev i₂ j₂) ∧
      PIdx lev uB E R i₁ j₁ i₂ j₂)
    (hbase : ∀ i₁ i₂ : Fin b, ∃ j₁ j₂ : Fin (D + 1), PIdx lev uB E R i₁ j₁ i₂ j₂) :
    ∃ js : Fin b → Fin (D + 1),
      (∀ i, uB i (js i)) ∧
      (∀ i₁ i₂, E i₁ (lev i₁ (js i₁)) i₂ (lev i₂ (js i₂))) ∧
      (∀ x ∈ S, ∀ i, cTB x i (lev i (js i))) := by
  let uV : Fin b → Int → Prop := fun i v => ∃ j, uB i j ∧ lev i j = v
  let Vset : Fin b → Finset Int := fun i => (Finset.univ.filter fun j => uB i j).image (lev i)
  have hmemV : ∀ i v, v ∈ Vset i ↔ uV i v := by
    intro i v
    simp only [Vset, uV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hVne : ∀ i : Fin b, (Vset i).Nonempty := by
    intro i
    obtain ⟨j₁, _, hP⟩ := hbase i i
    have h1 : uB i j₁ := (pIdx_iff_pVal lev uB E R i j₁ i _).mp hP |>.1
    exact ⟨lev i j₁, (hmemV i _).mpr ⟨j₁, h1, rfl⟩⟩
  let val0 : Fin b → Int := fun i => (hVne i).choose
  have hval0_mem : ∀ i, val0 i ∈ Vset i := fun i => (hVne i).choose_spec
  let hasTwo : Fin b → Prop := fun i => ∃ v ∈ Vset i, v ≠ val0 i
  let val1 : Fin b → Int := fun i => if h : hasTwo i then h.choose else val0 i
  have hval1_spec : ∀ i, hasTwo i → val1 i ∈ Vset i ∧ val1 i ≠ val0 i := by
    intro i h; simp only [val1, h, ↓reduceDIte]; exact h.choose_spec
  let validLit : Fin b × Bool → Prop := fun ℓ => if ℓ.2 then hasTwo ℓ.1 else True
  let valOf : Fin b × Bool → Int := fun ℓ => if ℓ.2 then val1 ℓ.1 else val0 ℓ.1
  have hvalOf_mem : ∀ ℓ, validLit ℓ → valOf ℓ ∈ Vset ℓ.1 := by
    rintro ⟨i, c⟩ hv
    cases c
    · exact hval0_mem i
    · exact (hval1_spec i hv).1
  have hV_cover : ∀ i v, v ∈ Vset i →
      (v = val0 i) ∨ (hasTwo i ∧ v = val1 i) := by
    intro i v hv
    by_cases hv0 : v = val0 i
    · exact Or.inl hv0
    · have h2 : hasTwo i := ⟨v, hv, hv0⟩
      right; refine ⟨h2, ?_⟩
      obtain ⟨hv1, hne1⟩ := hval1_spec i h2
      by_contra hne2
      have h3 : ({val0 i, val1 i, v} : Finset Int) ⊆ Vset i := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hval0_mem i
        · exact hv1
        · exact hv
      have hcard3 : ({val0 i, val1 i, v} : Finset Int).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hne2]
        · simp [Ne.symm hne1, Ne.symm hv0]
      have hle := Finset.card_le_card h3
      have hle2 : (Vset i).card ≤ 2 := hcard i
      omega
  have hlit_cover : ∀ (ℓ : Fin b × Bool) (v : Int), v ∈ Vset ℓ.1 →
      (validLit ℓ ∧ v = valOf ℓ) ∨ (validLit (flipLit ℓ) ∧ v = valOf (flipLit ℓ)) := by
    rintro ⟨i, c⟩ v hv
    rcases hV_cover i v hv with h0 | ⟨h2, h1⟩
    · cases c
      · exact Or.inl ⟨trivial, h0⟩
      · exact Or.inr ⟨trivial, h0⟩
    · cases c
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  let Imp : (Fin b × Bool) → (Fin b × Bool) → Prop := fun ℓ₁ ℓ₂ =>
    ¬ (validLit ℓ₁ ∧ validLit (flipLit ℓ₂) ∧ E ℓ₁.1 (valOf ℓ₁) ℓ₂.1 (valOf (flipLit ℓ₂)))
  have hskew : ∀ u v, Imp u v → Imp (flipLit v) (flipLit u) := by
    intro u v huv
    dsimp only [Imp] at huv ⊢
    rw [flipLit_invol]
    rintro ⟨h1, h2, hE⟩
    exact huv ⟨h2, h1, hEsym _ _ _ _ hE⟩
  have hkey : ∀ r ℓ₁ ℓ₂, ReachLen Imp (2 ^ r) ℓ₁ ℓ₂ →
      ¬ (validLit ℓ₁ ∧ validLit (flipLit ℓ₂) ∧
        PVal uV E r ℓ₁.1 (valOf ℓ₁) ℓ₂.1 (valOf (flipLit ℓ₂))) := by
    intro r
    induction r with
    | zero =>
      intro ℓ₁ ℓ₂ hr ⟨hv1, hv2, hP0⟩
      rcases hr with rfl | ⟨w, rfl, himp⟩
      · have hEq := hEdiag _ _ _ hP0.2.2
        rcases ℓ₁ with ⟨i, c⟩
        cases c
        · exact (hval1_spec i hv2).2 hEq.symm
        · exact (hval1_spec i hv1).2 hEq
      · exact himp ⟨hv1, hv2, hP0.2.2⟩
    | succ r ih =>
      intro ℓ₁ ℓ₂ hr ⟨hv1, hv2, hPr⟩
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rw [hpow] at hr
      obtain ⟨ℓ₃, hr1, hr2⟩ := reachLen_add_split (2 ^ r) (2 ^ r) hr
      obtain ⟨v₃, hP1, hP2⟩ := hPr.2 ℓ₃.1
      have hv3_mem : v₃ ∈ Vset ℓ₃.1 := (hmemV _ _).mpr (pVal_uV hP1).2
      rcases hlit_cover ℓ₃ v₃ hv3_mem with ⟨hvl, rfl⟩ | ⟨hvl, rfl⟩
      · exact ih ℓ₃ ℓ₂ hr2 ⟨hvl, hv2, hP2⟩
      · exact ih ℓ₁ ℓ₃ hr1 ⟨hv1, hvl, hP1⟩
  have hkey_rtg : ∀ ℓ₁ ℓ₂, Relation.ReflTransGen Imp ℓ₁ ℓ₂ →
      ¬ (validLit ℓ₁ ∧ validLit (flipLit ℓ₂) ∧
        PVal uV E R ℓ₁.1 (valOf ℓ₁) ℓ₂.1 (valOf (flipLit ℓ₂))) := by
    intro ℓ₁ ℓ₂ hrtg
    have hcard_L : Fintype.card (Fin b × Bool) = 2 * b := by simp [Nat.mul_comm]
    have hrl : ReachLen Imp (2 ^ R) ℓ₁ ℓ₂ :=
      reachLen_mono (by rw [hcard_L]; exact hR) (reachLen_of_rtg hrtg)
    exact hkey R ℓ₁ ℓ₂ hrl
  let Forced : Finset (Fin b × Bool) :=
    Finset.univ.filter fun ℓ => ∃ x ∈ S, validLit (flipLit ℓ) ∧ ¬ cTB x ℓ.1 (valOf (flipLit ℓ))
  have hGood : GoodSet Imp Forced := by
    constructor
    · intro ℓ ⟨h1, h2⟩
      obtain ⟨j₁, j₂, hP⟩ := hbase ℓ.1 ℓ.1
      have hPv := (pIdx_iff_pVal lev uB E R ℓ.1 j₁ ℓ.1 j₂).mp hP |>.2.2
      have hv_mem : lev ℓ.1 j₁ ∈ Vset ℓ.1 := (hmemV _ _).mpr (pVal_uV hPv).1
      have hEq_v : lev ℓ.1 j₁ = lev ℓ.1 j₂ := by
        have hP0 : ∀ m {a c : Int}, PVal uV E m ℓ.1 a ℓ.1 c → a = c := by
          intro m; induction m with
          | zero => intro a c h; exact hEdiag _ _ _ h.2.2
          | succ m ihm => intro a c h; exact ihm h.1
        exact hP0 R hPv
      rw [← hEq_v] at hPv
      rcases hlit_cover ℓ (lev ℓ.1 j₁) hv_mem with ⟨hvl, hveq⟩ | ⟨hvl, hveq⟩
      · rw [hveq] at hPv
        have hbad := hkey_rtg ℓ (flipLit ℓ) h1
        rw [flipLit_invol] at hbad
        exact hbad ⟨hvl, hvl, hPv⟩
      · rw [hveq] at hPv
        exact hkey_rtg (flipLit ℓ) ℓ h2 ⟨hvl, hvl, hPv⟩
    · intro s₁ hs₁ s₂ hs₂ hrtg
      simp only [Forced, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      obtain ⟨x₁, hx₁, hvf1, hnc1⟩ := hs₁
      obtain ⟨x₂, hx₂, hvf2, hnc2⟩ := hs₂
      obtain ⟨j₁, j₂, hc11, _, _, hc22, hP⟩ := hpairs x₁ hx₁ x₂ hx₂ s₁.1 s₂.1
      have hPv := (pIdx_iff_pVal lev uB E R s₁.1 j₁ s₂.1 j₂).mp hP |>.2.2
      have hm1 : lev s₁.1 j₁ ∈ Vset s₁.1 := (hmemV _ _).mpr (pVal_uV hPv).1
      have hm2 : lev s₂.1 j₂ ∈ Vset s₂.1 := (hmemV _ _).mpr (pVal_uV hPv).2
      have hs1_eq : validLit s₁ ∧ lev s₁.1 j₁ = valOf s₁ := by
        rcases hlit_cover s₁ (lev s₁.1 j₁) hm1 with h | ⟨_, hbad⟩
        · exact h
        · rw [hbad] at hc11; exact False.elim (hnc1 hc11)
      have hs2_eq : validLit s₂ ∧ lev s₂.1 j₂ = valOf s₂ := by
        rcases hlit_cover s₂ (lev s₂.1 j₂) hm2 with h | ⟨_, hbad⟩
        · exact h
        · rw [hbad] at hc22; exact False.elim (hnc2 hc22)
      rw [hs1_eq.2, hs2_eq.2] at hPv
      have hbad := hkey_rtg s₁ (flipLit s₂) hrtg
      rw [flipLit_invol] at hbad
      exact hbad ⟨hs1_eq.1, hs2_eq.1, hPv⟩
  obtain ⟨σ, hflip, himp, hForc⟩ := twoSat_of_goodSet hskew hGood
  have hpick : ∀ i : Fin b, ∃ c : Bool, σ (i, c) = true := by
    intro i
    cases h : σ (i, false)
    · refine ⟨true, ?_⟩
      have hf := hflip (i, false)
      simpa [flipLit, h] using hf
    · exact ⟨false, h⟩
  let lit : Fin b → Fin b × Bool := fun i => (i, (hpick i).choose)
  have hlit_true : ∀ i, σ (lit i) = true := fun i => (hpick i).choose_spec
  have hlit_valid : ∀ i, validLit (lit i) := by
    intro i
    by_contra hnv
    have hE_self : Imp (lit i) (flipLit (lit i)) := fun h => hnv h.1
    have hft := himp _ _ hE_self (hlit_true i)
    rw [hflip, hlit_true i] at hft
    exact Bool.false_ne_true hft
  have hlit_ex : ∀ i, ∃ j : Fin (D + 1), uB i j ∧ lev i j = valOf (lit i) := fun i =>
    (hmemV i (valOf (lit i))).mp (hvalOf_mem (lit i) (hlit_valid i))
  let js : Fin b → Fin (D + 1) := fun i => (hlit_ex i).choose
  have hjs_u : ∀ i, uB i (js i) := fun i => (hlit_ex i).choose_spec.1
  have hjs_lev : ∀ i, lev i (js i) = valOf (lit i) := fun i => (hlit_ex i).choose_spec.2
  refine ⟨js, hjs_u, ?_, ?_⟩
  · intro i₁ i₂
    rw [hjs_lev i₁, hjs_lev i₂]
    by_contra hno
    have hE_imp : Imp (lit i₁) (flipLit (lit i₂)) := by
      dsimp only [Imp]; rw [flipLit_invol]; exact fun h => hno h.2.2
    have hft := himp _ _ hE_imp (hlit_true i₁)
    rw [hflip, hlit_true i₂] at hft
    exact Bool.false_ne_true hft
  · intro x hx i
    rw [hjs_lev i]
    by_contra hnc
    have hmemF : flipLit (lit i) ∈ Forced := by
      simp only [Forced, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨x, hx, ?_, ?_⟩
      · rw [flipLit_invol]; exact hlit_valid i
      · rw [flipLit_invol]; exact hnc
    have hft := hForc (flipLit (lit i)) hmemF
    rw [hflip, hlit_true i] at hft
    exact Bool.false_ne_true hft

private def wireMDiff {t b q D K : Nat} (e : Fin q) (δ : Int) : Nat :=
  if 0 ≤ δ + (K : Int) ∧ (δ + (K : Int)).toNat < 2 * K + 1 then
    (t + b) * (D + 1) + e.val * (2 * K + 1) + (δ + (K : Int)).toNat
  else
    (t + b) * (D + 1) + q * (2 * K + 1)

private lemma wireMDiff_lt {t b q D K : Nat} (e : Fin q) (δ : Int) :
    wireMDiff (t := t) (b := b) (D := D) (K := K) e δ < (t + b) * (D + 1) + q * (2 * K + 1) + 2 := by
  unfold wireMDiff
  split_ifs with h
  · have he := e.isLt
    have hmul1 : (e.val + 1) * (2 * K + 1) ≤ q * (2 * K + 1) := Nat.mul_le_mul_right _ he
    have hmul2 : (e.val + 1) * (2 * K + 1) = e.val * (2 * K + 1) + (2 * K + 1) := by ring
    omega
  · omega

private lemma bitsOf_getD_wireMDiff {t b q D K : Nat}
    (A : (Fin t ⊕ Fin b) → Fin (D + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (e : Fin q) (δ : Int) :
    (bitsOf A M).getD (wireMDiff (t := t) (b := b) (D := D) (K := K) e δ) false = true ↔
      ∃ k : Fin (2 * K + 1), M e k = true ∧ ((k.val : Int) - (K : Int)) = δ := by
  unfold wireMDiff
  split_ifs with h
  · let k₀ : Fin (2 * K + 1) := ⟨(δ + (K : Int)).toNat, h.2⟩
    have hk₀_eq : (k₀.val : Int) - (K : Int) = δ := by dsimp only [k₀]; omega
    rw [show (t + b) * (D + 1) + e.val * (2 * K + 1) + (δ + (K : Int)).toNat =
        (t + b) * (D + 1) + e.val * (2 * K + 1) + k₀.val from rfl]
    rw [bitsOf_getD_M A M e k₀]
    constructor
    · intro hM; exact ⟨k₀, hM, hk₀_eq⟩
    · rintro ⟨k, hM, hkeq⟩
      have : k = k₀ := Fin.ext (by dsimp only [k₀]; omega)
      rwa [← this]
  · rw [bitsOf_getD_false]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k _ hkeq
    apply h
    have hklt := k.isLt
    omega

private lemma wireAT_lt {t b q D K : Nat} (i : Fin t) (j : Fin (D + 1)) :
    i.val * (D + 1) + j.val < (t + b) * (D + 1) + q * (2 * K + 1) + 2 := by
  have hi := i.isLt; have hj := j.isLt
  have h1 : (i.val + 1) * (D + 1) ≤ (t + b) * (D + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (i.val + 1) * (D + 1) = i.val * (D + 1) + (D + 1) := by ring
  omega

private lemma wireAB_lt {t b q D K : Nat} (i : Fin b) (j : Fin (D + 1)) :
    (t + i.val) * (D + 1) + j.val < (t + b) * (D + 1) + q * (2 * K + 1) + 2 := by
  have hi := i.isLt; have hj := j.isLt
  have h1 : (t + i.val + 1) * (D + 1) ≤ (t + b) * (D + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (t + i.val + 1) * (D + 1) = (t + i.val) * (D + 1) + (D + 1) := by ring
  omega

private lemma size_bound_core (t b q D M : Nat)
    (hM : 2 ≤ M) (hb : b ≤ M) (ht : t ≤ M) (hq : q ≤ M) (hD : D + 1 ≤ M) :
    b * (D + 1) * (b * (D + 1)) * (4 * q + 5) +
    (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) +
    (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) +
    (t * (D + 1) + 1) * (t * (D + 1) + 1) * (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1)) ≤
    (32 * M) ^ 12 := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : M * M = M ^ 2 := by rw [Nat.pow_two]
  have h1 : b * (D + 1) ≤ M ^ 2 := by
    rw [← hM2]; exact Nat.mul_le_mul hb hD
  have h2' : t * (D + 1) + 1 ≤ 2 * M ^ 2 := by
    have htd : t * (D + 1) ≤ M ^ 2 := by rw [← hM2]; exact Nat.mul_le_mul ht hD
    have h1M : 1 ≤ M ^ 2 := by rw [← hM2]; exact Nat.mul_le_mul hM1 hM1
    omega
  have hs1 : b * (D + 1) * (b * (D + 1)) * (4 * q + 5) ≤ 9 * M ^ 5 := by
    have hq5 : 4 * q + 5 ≤ 9 * M := by omega
    calc b * (D + 1) * (b * (D + 1)) * (4 * q + 5)
        ≤ M ^ 2 * M ^ 2 * (9 * M) := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hq5
      _ = 9 * M ^ 5 := by ring
  have hs2 : (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) ≤ 12 * M ^ 7 := by
    have hb2 : 2 * b + 2 ≤ 3 * M := by omega
    have hD3 : 2 * (D + 1) + 1 ≤ 3 * M := by omega
    have hin : b * (2 * (D + 1) + 1) + b ≤ 4 * M ^ 2 := by
      have ha : b * (2 * (D + 1) + 1) ≤ M * (3 * M) := Nat.mul_le_mul hb hD3
      have hbM : b ≤ M * M := le_trans hb (Nat.le_mul_self M)
      calc b * (2 * (D + 1) + 1) + b ≤ M * (3 * M) + M * M := Nat.add_le_add ha hbM
        _ = 4 * M ^ 2 := by ring
    calc (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b))
        ≤ (3 * M) * (M ^ 2 * M ^ 2 * (4 * M ^ 2)) :=
          Nat.mul_le_mul hb2 (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hin)
      _ = 12 * M ^ 7 := by ring
  have hs3 : (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) ≤ 6 * M ^ 5 := by
    have hq3 : 2 * q + 1 ≤ 3 * M := by omega
    calc (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1)
        ≤ (2 * M ^ 2) * M ^ 2 * (3 * M) := Nat.mul_le_mul (Nat.mul_le_mul h2' h1) hq3
      _ = 6 * M ^ 5 := by ring
  have hs4 : (t * (D + 1) + 1) * (t * (D + 1) + 1) * (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1)) ≤ 64 * M ^ 8 := by
    have hq6 : 4 * q + 6 ≤ 10 * M ^ 4 := by
      have hM4 : M ≤ M ^ 4 := by
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
      omega
    have hD2 : 5 * ((D + 1) * (D + 1)) + 1 ≤ 6 * M ^ 2 := by
      have ha : (D + 1) * (D + 1) ≤ M ^ 2 := by rw [← hM2]; exact Nat.mul_le_mul hD hD
      have h1M : 1 ≤ M ^ 2 := by rw [← hM2]; exact Nat.mul_le_mul hM1 hM1
      omega
    have hbb : b * b * (5 * ((D + 1) * (D + 1)) + 1) ≤ 6 * M ^ 4 := by
      have hbbM : b * b ≤ M ^ 2 := by rw [← hM2]; exact Nat.mul_le_mul hb hb
      calc b * b * (5 * ((D + 1) * (D + 1)) + 1)
          ≤ M ^ 2 * (6 * M ^ 2) := Nat.mul_le_mul hbbM hD2
        _ = 6 * M ^ 4 := by ring
    have hsum : 4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1) ≤ 16 * M ^ 4 := by omega
    calc (t * (D + 1) + 1) * (t * (D + 1) + 1) * (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1))
        ≤ (2 * M ^ 2) * (2 * M ^ 2) * (16 * M ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul h2' h2') hsum
      _ = 64 * M ^ 8 := by ring
  have hp5 : M ^ 5 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by decide)
  have hp7 : M ^ 7 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by decide)
  have hs1' : b * (D + 1) * (b * (D + 1)) * (4 * q + 5) ≤ 9 * M ^ 8 :=
    le_trans hs1 (Nat.mul_le_mul_left 9 hp5)
  have hs2' : (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) ≤ 12 * M ^ 8 :=
    le_trans hs2 (Nat.mul_le_mul_left 12 hp7)
  have hs3' : (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) ≤ 6 * M ^ 8 :=
    le_trans hs3 (Nat.mul_le_mul_left 6 hp5)
  have hsumAll := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs1' hs2') hs3') hs4
  have h91 : 9 * M ^ 8 + 12 * M ^ 8 + 6 * M ^ 8 + 64 * M ^ 8 ≤ 100 * M ^ 8 := by omega
  have h100 : 100 * M ^ 8 ≤ (32 * M) ^ 12 := by
    have h32a : 100 ≤ 32 ^ 2 := by decide
    have h32b : 32 ^ 2 ≤ 32 ^ 12 := Nat.pow_le_pow_right (by decide) (by decide)
    have hp8 : M ^ 8 ≤ M ^ 12 := Nat.pow_le_pow_right hM1 (by decide)
    calc 100 * M ^ 8 ≤ 32 ^ 12 * M ^ 12 := Nat.mul_le_mul (le_trans h32a h32b) hp8
      _ = (32 * M) ^ 12 := (Nat.mul_pow 32 M 12).symm
  exact le_trans (le_trans hsumAll h91) h100

private lemma size_bound_aux (n t b q D K : Nat) :
    let M := n + t + b + q + D + K + 2
    b * (D + 1) * (b * (D + 1)) * (4 * q + 5) +
    (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) +
    (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) +
    (t * (D + 1) + 1) * (t * (D + 1) + 1) * (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1)) ≤
    (32 * M) ^ 12 :=
  size_bound_core t b q D (n + t + b + q + D + K + 2) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma main_2826 (n t b q D K : Nat)
    (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n)
    (tip : (Fin t ⊕ Fin b) → Fin n) (u v : Fin q → (Fin t ⊕ Fin b))
    (lev : (Fin t ⊕ Fin b) → Fin (D + 1) → Int)
    (hconn : G.Connected) (hroot : side root = false)
    (hbip : ∀ x y, G.Adj x y → side x ≠ side y) (htip : ∀ i, side (tip i) = false) :
    let T := Fin t
    let B := Fin b
    let P := T ⊕ B
    let J := Fin (D + 1)
    let W := Fin (2 * K + 1)
    let inputs := (t + b) * (D + 1) + q * (2 * K + 1) + 2
    let Key := Option (T × J)
    ∃ (C : Circuit) (out : Key → Key → Nat),
      Monotone2 C ∧ NestedCover.ReadsBack inputs C ∧
      C.size ≤ (32 * (n + t + b + q + D + K + 2)) ^ 12 ∧ (∀ x y, out x y < inputs + C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := bitsOf A M
        let physical := fun (S : Finset T) (a : T → J) =>
          let live := fun i : P => Sum.elim (fun j => j ∈ S) (fun _ => True) i
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
            (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
            (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6 * lev (.inl i) (a i)) ∧
            (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6 * lev (.inr i) j) ∧
            ∀ e, live (u e) → live (v e) →
              mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
              ∃ k : W, M e k = true ∧ H (tip (v e)) - H (tip (u e)) = 6 * ((k.val : Int) - K)
        (∀ i : B, ((Finset.univ.filter (fun j => A (.inr i) j = true)).image (lev (.inr i))).card ≤ 2) →
        ∀ a : T → J,
          let key := fun x : Option T => x.map (fun i => (i, a i))
          let answer := fun x y : Option T => (C.wires bits).getD (out (key x) (key y)) false = true
          (∀ x y, answer x y ↔ physical (x.toList ++ y.toList).toFinset a) ∧
          (physical Finset.univ a ↔ ∀ x y, answer x y) := by
  let T := Fin t
  let B := Fin b
  let P := T ⊕ B
  let J := Fin (D + 1)
  let W := Fin (2 * K + 1)
  let inputs := (t + b) * (D + 1) + q * (2 * K + 1) + 2
  let Key := Option (T × J)
  let Inst := (P → J → Bool) × (Fin q → W → Bool)
  let enc : Inst → List Bool := fun I => bitsOf I.1 I.2
  have henc : ∀ I : Inst, (enc I).length = inputs := fun I => bitsOf_length I.1 I.2
  let wF : Nat := (t + b) * (D + 1) + q * (2 * K + 1)
  let wT : Nat := (t + b) * (D + 1) + q * (2 * K + 1) + 1
  have hwF_lt : wF < inputs := by dsimp only [wF, inputs]; omega
  have hwT_lt : wT < inputs := by dsimp only [wT, inputs]; omega
  let wBool : Bool → Nat := fun c => if c then wT else wF
  have hwBool_lt : ∀ c, wBool c < inputs := fun c => by cases c <;> simp [wBool, hwF_lt, hwT_lt]
  have hwBool_eval : ∀ (I : Inst) (c : Bool), (enc I).getD (wBool c) false = c := by
    intro I c; cases c
    · simpa [enc, wBool, wF] using bitsOf_getD_false I.1 I.2
    · simpa [enc, wBool, wT] using bitsOf_getD_true I.1 I.2
  let dG := distG G hconn
  let edgeOk : (Fin q → W → Bool) → P → Int → P → Int → Prop := fun M p₁ v₁ p₂ v₂ =>
    ∀ e : Fin q, u e = p₁ → v e = p₂ →
      ∃ k : W, M e k = true ∧ ((k.val : Int) - (K : Int)) = v₂ - v₁
  let pairOk : (Fin q → W → Bool) → P → Int → P → Int → Prop := fun M p₁ v₁ p₂ v₂ =>
    |6 * v₁ - 6 * v₂| ≤ (dG (tip p₁) (tip p₂) : Int) ∧
    edgeOk M p₁ v₁ p₂ v₂ ∧ edgeOk M p₂ v₂ p₁ v₁
  let rootOk : (Fin q → W → Bool) → P → Int → Prop := fun M p₁ v₁ =>
    |6 * v₁| ≤ (dG root (tip p₁) : Int) ∧ edgeOk M p₁ v₁ p₁ v₁
  let pairWires : P → Int → P → Int → List Nat := fun p₁ v₁ p₂ v₂ =>
    wBool (decide (|6 * v₁ - 6 * v₂| ≤ (dG (tip p₁) (tip p₂) : Int))) ::
    (((List.finRange q).map fun e =>
      if u e = p₁ ∧ v e = p₂ then wireMDiff (t := t) (b := b) (D := D) (K := K) e (v₂ - v₁) else wT) ++
    ((List.finRange q).map fun e =>
      if u e = p₂ ∧ v e = p₁ then wireMDiff (t := t) (b := b) (D := D) (K := K) e (v₁ - v₂) else wT))
  have hpairWires_len : ∀ p₁ v₁ p₂ v₂, (pairWires p₁ v₁ p₂ v₂).length = 2 * q + 1 := by
    intro p₁ v₁ p₂ v₂
    simp only [pairWires, List.length_cons, List.length_append, List.length_map, List.length_finRange]
    omega
  have hpairWires_lt : ∀ p₁ v₁ p₂ v₂ w, w ∈ pairWires p₁ v₁ p₂ v₂ → w < inputs := by
    intro p₁ v₁ p₂ v₂ w hw
    simp only [pairWires, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact hwBool_lt _
    · split_ifs
      · exact wireMDiff_lt e _
      · exact hwT_lt
    · split_ifs
      · exact wireMDiff_lt e _
      · exact hwT_lt
  have hpairWires_eval : ∀ (I : Inst) p₁ v₁ p₂ v₂,
      (∀ w ∈ pairWires p₁ v₁ p₂ v₂, (enc I).getD w false = true) ↔ pairOk I.2 p₁ v₁ p₂ v₂ := by
    intro I p₁ v₁ p₂ v₂
    simp only [pairWires, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro hall
      have hd : |6 * v₁ - 6 * v₂| ≤ (dG (tip p₁) (tip p₂) : Int) := by
        have := hall _ (Or.inl rfl)
        rwa [hwBool_eval, decide_eq_true_eq] at this
      refine ⟨hd, ?_, ?_⟩
      · intro e hu hv
        have := hall _ (Or.inr (Or.inl ⟨e, rfl⟩))
        simp only [hu, hv, and_self, ↓reduceIte] at this
        exact (bitsOf_getD_wireMDiff I.1 I.2 e _).mp this
      · intro e hu hv
        have := hall _ (Or.inr (Or.inr ⟨e, rfl⟩))
        simp only [hu, hv, and_self, ↓reduceIte] at this
        exact (bitsOf_getD_wireMDiff I.1 I.2 e _).mp this
    · rintro ⟨hd, h1, h2⟩ w hw
      rcases hw with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [hwBool_eval, decide_eq_true_eq]; exact hd
      · split_ifs with h
        · exact (bitsOf_getD_wireMDiff I.1 I.2 e _).mpr (h1 e h.1 h.2)
        · exact bitsOf_getD_true I.1 I.2
      · split_ifs with h
        · exact (bitsOf_getD_wireMDiff I.1 I.2 e _).mpr (h2 e h.1 h.2)
        · exact bitsOf_getD_true I.1 I.2
  let rootWires : P → Int → List Nat := fun p₁ v₁ =>
    wBool (decide (|6 * v₁| ≤ (dG root (tip p₁) : Int))) ::
    ((List.finRange q).map fun e =>
      if u e = p₁ ∧ v e = p₁ then wireMDiff (t := t) (b := b) (D := D) (K := K) e 0 else wT)
  have hrootWires_len : ∀ p₁ v₁, (rootWires p₁ v₁).length = q + 1 := by
    intro p₁ v₁; simp [rootWires]
  have hrootWires_lt : ∀ p₁ v₁ w, w ∈ rootWires p₁ v₁ → w < inputs := by
    intro p₁ v₁ w hw
    simp only [rootWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with rfl | ⟨e, rfl⟩
    · exact hwBool_lt _
    · split_ifs
      · exact wireMDiff_lt e _
      · exact hwT_lt
  have hrootWires_eval : ∀ (I : Inst) p₁ v₁,
      (∀ w ∈ rootWires p₁ v₁, (enc I).getD w false = true) ↔ rootOk I.2 p₁ v₁ := by
    intro I p₁ v₁
    simp only [rootWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro hall
      have hd : |6 * v₁| ≤ (dG root (tip p₁) : Int) := by
        have := hall _ (Or.inl rfl)
        rwa [hwBool_eval, decide_eq_true_eq] at this
      refine ⟨hd, fun e hu hv => ?_⟩
      have := hall _ (Or.inr ⟨e, rfl⟩)
      simp only [hu, hv, and_self, ↓reduceIte] at this
      simpa using (bitsOf_getD_wireMDiff I.1 I.2 e 0).mp this
    · rintro ⟨hd, h1⟩ w hw
      rcases hw with rfl | ⟨e, rfl⟩
      · rw [hwBool_eval, decide_eq_true_eq]; exact hd
      · split_ifs with h
        · exact (bitsOf_getD_wireMDiff I.1 I.2 e 0).mpr (by simpa using h1 e h.1 h.2)
        · exact bitsOf_getD_true I.1 I.2
  have hget_in : ∀ (gs : List Gate) (I : Inst) (w : Nat), w < inputs →
      (wiresOf gs (enc I)).getD w false = (enc I).getD w false := fun gs I w hw => by
    rw [wiresOf_getD_prefix (List.nil_prefix : [] <+: gs) (enc I) (by rw [henc I]; simpa using hw), wiresOf_nil]
  let levB : B → J → Int := fun i j => lev (.inr i) j
  let uBOf : Inst → B → J → Prop := fun I i j =>
    I.1 (.inr i) j = true ∧ rootOk I.2 (.inr i) (levB i j)
  let EOf : Inst → B → Int → B → Int → Prop := fun I i₁ v₁ i₂ v₂ =>
    pairOk I.2 (.inr i₁) v₁ (.inr i₂) v₂
  let R : Nat := Nat.log2 (2 * b + 1) + 1
  have hR_pow : 2 * b ≤ 2 ^ R := by
    have hlt : 2 * b + 1 < 2 ^ (Nat.log2 (2 * b + 1) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    dsimp only [R]; omega
  have hR_le : R ≤ 2 * b + 2 := by
    have hlog := Nat.log2_self_le (show 2 * b + 1 ≠ 0 by omega)
    dsimp only [R]
    have hlin : Nat.log2 (2 * b + 1) < 2 ^ Nat.log2 (2 * b + 1) := Nat.lt_two_pow_self
    omega
  let allBJ : List (B × J) := (List.finRange b).flatMap fun i => (List.finRange (D + 1)).map fun j => (i, j)
  have hallBJ_len : allBJ.length = b * (D + 1) := by
    simp only [allBJ, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [List.length_finRange, List.length_finRange]
  have hallBJ_mem : ∀ i j, (i, j) ∈ allBJ := fun i j => by
    simp only [allBJ, List.mem_flatMap, List.mem_map]
    exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
  let allPairsBJ : List ((B × J) × (B × J)) :=
    allBJ.flatMap fun p₁ => allBJ.map fun p₂ => (p₁, p₂)
  have hallPairsBJ_len : allPairsBJ.length = b * (D + 1) * (b * (D + 1)) := by
    simp [allPairsBJ, List.length_flatMap, hallBJ_len, List.map_const', List.sum_replicate, smul_eq_mul]
  have hallPairsBJ_mem : ∀ i₁ j₁ i₂ j₂, ((i₁, j₁), (i₂, j₂)) ∈ allPairsBJ := by
    intro i₁ j₁ i₂ j₂; simp [allPairsBJ, hallBJ_mem]
  have hstage1 : ∃ (gs₁ : List Gate) (wP0 : ((B × J) × (B × J)) → Nat),
      GoodMono inputs gs₁ ∧
      gs₁.length ≤ b * (D + 1) * (b * (D + 1)) * (4 * q + 5) ∧
      (∀ p, wP0 p < inputs + gs₁.length) ∧
      ∀ (I : Inst) i₁ j₁ i₂ j₂,
        (wiresOf gs₁ (enc I)).getD (wP0 ((i₁, j₁), (i₂, j₂))) false = true ↔
          PIdx levB (uBOf I) (EOf I) 0 i₁ j₁ i₂ j₂ := by
    obtain ⟨gs₁, wP0, _, hg₁, hlen₁, hlt₁, hev₁⟩ :=
      build_table_dom enc henc allPairsBJ wF [] (goodMono_nil inputs) (by simpa using hwF_lt)
        (fun I p => PIdx levB (uBOf I) (EOf I) 0 p.1.1 p.1.2 p.2.1 p.2.2) (4 * q + 5)
        (fun gs _ hg p _ => by
          rcases p with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
          let ws : List Nat :=
            ((t + i₁.val) * (D + 1) + j₁.val) ::
            ((t + i₂.val) * (D + 1) + j₂.val) ::
            (rootWires (.inr i₁) (levB i₁ j₁) ++
             rootWires (.inr i₂) (levB i₂ j₂) ++
             pairWires (.inr i₁) (levB i₁ j₁) (.inr i₂) (levB i₂ j₂))
          have hws_lt : ∀ w ∈ ws, w < inputs + gs.length := fun w hw => by
            have hlt : w < inputs := by
              simp only [ws, List.mem_cons, List.mem_append] at hw
              rcases hw with rfl | rfl | (h1 | h2) | h3
              · exact wireAB_lt i₁ j₁
              · exact wireAB_lt i₂ j₂
              · exact hrootWires_lt _ _ w h1
              · exact hrootWires_lt _ _ w h2
              · exact hpairWires_lt _ _ _ _ w h3
            omega
          have hws_len : ws.length = 4 * q + 5 := by
            simp only [ws, List.length_cons, List.length_append, hrootWires_len, hpairWires_len]; omega
          obtain ⟨gs', w, hp', hg', hlen', hw', hev'⟩ :=
            build_and_fold gs hg wT (by omega) ws hws_lt
          refine ⟨gs', w, hp', hg', by rw [hlen', hws_len], hw', fun I => ?_⟩
          rw [hev' (enc I) (henc I)]
          rw [hget_in gs I wT hwT_lt, bitsOf_getD_true]
          simp only [true_and, ws, List.mem_cons, List.mem_append, forall_eq_or_imp]
          rw [hget_in gs I _ (wireAB_lt i₁ j₁), bitsOf_getD_AB]
          rw [hget_in gs I _ (wireAB_lt i₂ j₂), bitsOf_getD_AB]
          have hr1 : (∀ w ∈ rootWires (.inr i₁) (levB i₁ j₁), (wiresOf gs (enc I)).getD w false = true) ↔
              rootOk I.2 (.inr i₁) (levB i₁ j₁) := by
            rw [← hrootWires_eval I]; constructor <;> intro h w hw
            · rw [← hget_in gs I w (hrootWires_lt _ _ w hw)]; exact h w hw
            · rw [hget_in gs I w (hrootWires_lt _ _ w hw)]; exact h w hw
          have hr2 : (∀ w ∈ rootWires (.inr i₂) (levB i₂ j₂), (wiresOf gs (enc I)).getD w false = true) ↔
              rootOk I.2 (.inr i₂) (levB i₂ j₂) := by
            rw [← hrootWires_eval I]; constructor <;> intro h w hw
            · rw [← hget_in gs I w (hrootWires_lt _ _ w hw)]; exact h w hw
            · rw [hget_in gs I w (hrootWires_lt _ _ w hw)]; exact h w hw
          have hp12 : (∀ w ∈ pairWires (.inr i₁) (levB i₁ j₁) (.inr i₂) (levB i₂ j₂),
              (wiresOf gs (enc I)).getD w false = true) ↔
              pairOk I.2 (.inr i₁) (levB i₁ j₁) (.inr i₂) (levB i₂ j₂) := by
            rw [← hpairWires_eval I]; constructor <;> intro h w hw
            · rw [← hget_in gs I w (hpairWires_lt _ _ _ _ w hw)]; exact h w hw
            · rw [hget_in gs I w (hpairWires_lt _ _ _ _ w hw)]; exact h w hw
          constructor
          · rintro ⟨ha1, ha2, hall⟩
            exact ⟨⟨ha1, hr1.mp fun w hw => hall w (Or.inl (Or.inl hw))⟩,
                   ⟨ha2, hr2.mp fun w hw => hall w (Or.inl (Or.inr hw))⟩,
                   hp12.mp fun w hw => hall w (Or.inr hw)⟩
          · rintro ⟨⟨ha1, hok1⟩, ⟨ha2, hok2⟩, hok12⟩
            refine ⟨ha1, ha2, fun w hw => ?_⟩
            rcases hw with (hw | hw) | hw
            · exact hr1.mpr hok1 w hw
            · exact hr2.mpr hok2 w hw
            · exact hp12.mpr hok12 w hw)
    refine ⟨gs₁, wP0, hg₁, by rw [hallPairsBJ_len] at hlen₁; simpa using hlen₁, hlt₁, ?_⟩
    intro I i₁ j₁ i₂ j₂
    exact hev₁ I ((i₁, j₁), (i₂, j₂)) (hallPairsBJ_mem i₁ j₁ i₂ j₂)
  obtain ⟨gs₁, wP0, hg₁, hlen₁, hlt₁, hev₁⟩ := hstage1
  have hstage2_step : ∀ (r : Nat) (gs₀ : List Gate) (wP : ((B × J) × (B × J)) → Nat),
      GoodMono inputs gs₀ → (∀ p, wP p < inputs + gs₀.length) →
      (∀ (I : Inst) i₁ j₁ i₂ j₂,
        (wiresOf gs₀ (enc I)).getD (wP ((i₁, j₁), (i₂, j₂))) false = true ↔
          PIdx levB (uBOf I) (EOf I) r i₁ j₁ i₂ j₂) →
      ∃ (gs' : List Gate) (wP' : ((B × J) × (B × J)) → Nat),
        GoodMono inputs gs' ∧
        gs'.length ≤ gs₀.length + b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b) ∧
        (∀ p, wP' p < inputs + gs'.length) ∧
        ∀ (I : Inst) i₁ j₁ i₂ j₂,
          (wiresOf gs' (enc I)).getD (wP' ((i₁, j₁), (i₂, j₂))) false = true ↔
            PIdx levB (uBOf I) (EOf I) (r + 1) i₁ j₁ i₂ j₂ := by
    intro r gs₀ wP hg₀ hlt₀ hev₀
    obtain ⟨gs', wP', _, hg', hlen', hlt', hev'⟩ :=
      build_table_dom enc henc allPairsBJ wF gs₀ hg₀ (by omega)
        (fun I p => PIdx levB (uBOf I) (EOf I) (r + 1) p.1.1 p.1.2 p.2.1 p.2.2)
        (b * (2 * (D + 1) + 1) + b)
        (fun gs hp hg p _ => by
          rcases p with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
          obtain ⟨gsA, wsB, hpA, hgA, hlenA, hwlenA, hltA, hallA, _⟩ :=
            build_list_dom enc henc (List.finRange b) gs hg
              (fun I i₃ => ∃ j₃ : J,
                PIdx levB (uBOf I) (EOf I) r i₁ j₁ i₃ j₃ ∧
                PIdx levB (uBOf I) (EOf I) r i₃ j₃ i₂ j₂)
              (2 * (D + 1) + 1)
              (fun gsB hpB hgB i₃ _ => by
                obtain ⟨gsC, wsJ, hpC, hgC, hlenC, hwlenC, hltC, _, hexC⟩ :=
                  build_list_dom enc henc (List.finRange (D + 1)) gsB hgB
                    (fun I j₃ => PIdx levB (uBOf I) (EOf I) r i₁ j₁ i₃ j₃ ∧
                      PIdx levB (uBOf I) (EOf I) r i₃ j₃ i₂ j₂)
                    1
                    (fun gsD hpD hgD j₃ _ => by
                      have hpre : gs₀ <+: gsD := (hp.trans hpB).trans hpD
                      have hlen_le := hpre.length_le
                      have h1 : wP ((i₁, j₁), (i₃, j₃)) < inputs + gsD.length := by have := hlt₀ ((i₁, j₁), (i₃, j₃)); omega
                      have h2 : wP ((i₃, j₃), (i₂, j₂)) < inputs + gsD.length := by have := hlt₀ ((i₃, j₃), (i₂, j₂)); omega
                      let gsE := gsD ++ [⟨GateOp.and, [wP ((i₁, j₁), (i₃, j₃)), wP ((i₃, j₃), (i₂, j₂))]⟩]
                      refine ⟨gsE, inputs + gsD.length, List.prefix_append gsD _,
                        goodMono_snoc hgD (Or.inl rfl) h1 h2, by simp [gsE], by simp [gsE], fun I => ?_⟩
                      rw [wiresOf_snoc_and gsD _ _ (enc I) (henc I)]
                      rw [wiresOf_getD_prefix hpre (enc I) (by rw [henc I]; exact hlt₀ _)]
                      rw [wiresOf_getD_prefix hpre (enc I) (by rw [henc I]; exact hlt₀ _)]
                      simp only [Bool.and_eq_true, hev₀])
                obtain ⟨gsD, wOr, hpD, hgD, hlenD, hwOr, hevOr⟩ :=
                  build_or_fold gsC hgC wF (by omega) wsJ hltC
                refine ⟨gsD, wOr, hpC.trans hpD, hgD, ?_, hwOr, fun I => ?_⟩
                · simp only [List.length_finRange] at hlenC hwlenC; omega
                · rw [hevOr (enc I) (henc I), hget_in gsC I wF hwF_lt, bitsOf_getD_false]
                  simp only [Bool.false_eq_true, false_or, hexC I, List.mem_finRange, true_and]
                  rfl)
          have hpreA : gs₀ <+: gsA := hp.trans hpA
          have hwself : wP ((i₁, j₁), (i₂, j₂)) < inputs + gsA.length := by
            have := hlt₀ ((i₁, j₁), (i₂, j₂)); have := hpreA.length_le; omega
          obtain ⟨gsF, wOut, hpF, hgF, hlenF, hwOut, hevF⟩ :=
            build_and_fold gsA hgA (wP ((i₁, j₁), (i₂, j₂))) hwself wsB hltA
          refine ⟨gsF, wOut, hpA.trans hpF, hgF, ?_, hwOut, fun I => ?_⟩
          · simp only [List.length_finRange] at hlenA hwlenA; omega
          · rw [hevF (enc I) (henc I)]
            rw [wiresOf_getD_prefix hpreA (enc I) (by rw [henc I]; exact hlt₀ _), hev₀]
            rw [hallA I]
            simp only [PIdx, List.mem_finRange, true_implies]
            rfl)
    refine ⟨gs', wP', hg', by rw [hallPairsBJ_len] at hlen'; exact hlen', hlt', fun I i₁ j₁ i₂ j₂ =>
      hev' I ((i₁, j₁), (i₂, j₂)) (hallPairsBJ_mem i₁ j₁ i₂ j₂)⟩
  have hstage2 : ∀ r, ∃ (gs₂ : List Gate) (wPR : ((B × J) × (B × J)) → Nat),
      GoodMono inputs gs₂ ∧
      gs₂.length ≤ gs₁.length + r * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) ∧
      (∀ p, wPR p < inputs + gs₂.length) ∧
      ∀ (I : Inst) i₁ j₁ i₂ j₂,
        (wiresOf gs₂ (enc I)).getD (wPR ((i₁, j₁), (i₂, j₂))) false = true ↔
          PIdx levB (uBOf I) (EOf I) r i₁ j₁ i₂ j₂ := by
    intro r
    induction r with
    | zero => exact ⟨gs₁, wP0, hg₁, by simp, hlt₁, hev₁⟩
    | succ r ih =>
      obtain ⟨gs, wP, hg, hlen, hlt, hev⟩ := ih
      obtain ⟨gs', wP', hg', hlen', hlt', hev'⟩ := hstage2_step r gs wP hg hlt hev
      refine ⟨gs', wP', hg', ?_, hlt', hev'⟩
      have hmul : (r + 1) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) =
          r * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) +
          b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b) := by ring
      omega
  obtain ⟨gs₂, wPR, hg₂, hlen₂, hlt₂, hev₂⟩ := hstage2 R
  let allKeys : List Key := none :: ((List.finRange t).flatMap fun i => (List.finRange (D + 1)).map fun j => some (i, j))
  have hallKeys_len : allKeys.length = t * (D + 1) + 1 := by
    simp only [allKeys, List.length_cons, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul]
    rw [List.length_finRange, List.length_finRange]
  have hallKeys_mem : ∀ k : Key, k ∈ allKeys := by
    intro k; cases k with
    | none => simp [allKeys]
    | some p =>
      simp only [allKeys, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, rfl⟩
  let compatKB : Inst → Key → B → J → Prop := fun I k i j =>
    Option.elim k True (fun p => pairOk I.2 (.inl p.1) (lev (.inl p.1) p.2) (.inr i) (levB i j))
  let allKBJ : List (Key × (B × J)) := allKeys.flatMap fun k => allBJ.map fun p => (k, p)
  have hallKBJ_len : allKBJ.length = (t * (D + 1) + 1) * (b * (D + 1)) := by
    simp [allKBJ, List.length_flatMap, hallKeys_len, hallBJ_len, List.map_const', List.sum_replicate, smul_eq_mul]
  have hallKBJ_mem : ∀ k i j, (k, (i, j)) ∈ allKBJ := by
    intro k i j; simp [allKBJ, hallKeys_mem, hallBJ_mem]
  obtain ⟨gs₃, wU, hp₃, hg₃, hlen₃, hlt₃, hev₃⟩ :=
    build_table_dom enc henc allKBJ wF gs₂ hg₂ (by omega)
      (fun I p => compatKB I p.1 p.2.1 p.2.2) (2 * q + 1)
      (fun gs _ hg p _ => by
        rcases p with ⟨k, ⟨i, j⟩⟩
        cases k with
        | none =>
          refine ⟨gs, wT, List.prefix_refl gs, hg, by omega, by omega, fun I => ?_⟩
          rw [hget_in gs I wT hwT_lt, bitsOf_getD_true]; simp [compatKB]
        | some pT =>
          let ws := pairWires (.inl pT.1) (lev (.inl pT.1) pT.2) (.inr i) (levB i j)
          have hws_lt : ∀ w ∈ ws, w < inputs + gs.length := fun w hw => by
            have := hpairWires_lt _ _ _ _ w hw; omega
          obtain ⟨gs', w, hp', hg', hlen', hw', hev'⟩ :=
            build_and_fold gs hg wT (by omega) ws hws_lt
          refine ⟨gs', w, hp', hg', by rw [hlen', hpairWires_len], hw', fun I => ?_⟩
          rw [hev' (enc I) (henc I), hget_in gs I wT hwT_lt, bitsOf_getD_true]
          simp only [true_and, compatKB, Option.elim_some]
          rw [← hpairWires_eval I]
          constructor <;> intro h w' hw'
          · rw [← hget_in gs I w' (hpairWires_lt _ _ _ _ w' hw')]; exact h w' hw'
          · rw [hget_in gs I w' (hpairWires_lt _ _ _ _ w' hw')]; exact h w' hw')
  let tCompat : Inst → Key → Key → Prop := fun I kx ky =>
    (Option.elim kx True fun p => I.1 (.inl p.1) p.2 = true ∧ rootOk I.2 (.inl p.1) (lev (.inl p.1) p.2)) ∧
    (Option.elim ky True fun p => I.1 (.inl p.1) p.2 = true ∧ rootOk I.2 (.inl p.1) (lev (.inl p.1) p.2)) ∧
    (Option.elim kx True fun p₁ => Option.elim ky True fun p₂ =>
      pairOk I.2 (.inl p₁.1) (lev (.inl p₁.1) p₁.2) (.inl p₂.1) (lev (.inl p₂.1) p₂.2))
  let pairAns : Inst → Key → Key → Prop := fun I kx ky =>
    tCompat I kx ky ∧
    ∀ i₁ i₂ : B, ∃ j₁ j₂ : J,
      compatKB I kx i₁ j₁ ∧ compatKB I ky i₁ j₁ ∧
      compatKB I kx i₂ j₂ ∧ compatKB I ky i₂ j₂ ∧
      PIdx levB (uBOf I) (EOf I) R i₁ j₁ i₂ j₂
  let allPairsK : List (Key × Key) := allKeys.flatMap fun kx => allKeys.map fun ky => (kx, ky)
  have hallPairsK_len : allPairsK.length = (t * (D + 1) + 1) * (t * (D + 1) + 1) := by
    simp [allPairsK, List.length_flatMap, hallKeys_len, List.map_const', List.sum_replicate, smul_eq_mul]
  have hallPairsK_mem : ∀ kx ky, (kx, ky) ∈ allPairsK := by
    intro kx ky; simp [allPairsK, hallKeys_mem]
  let allBB : List (B × B) := (List.finRange b).flatMap fun i₁ => (List.finRange b).map fun i₂ => (i₁, i₂)
  have hallBB_len : allBB.length = b * b := by
    simp only [allBB, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [List.length_finRange]
  let allJJ : List (J × J) := (List.finRange (D + 1)).flatMap fun j₁ => (List.finRange (D + 1)).map fun j₂ => (j₁, j₂)
  have hallJJ_len : allJJ.length = (D + 1) * (D + 1) := by
    simp only [allJJ, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [List.length_finRange]
  obtain ⟨gs₄, outTbl, hp₄, hg₄, hlen₄, hlt₄, hev₄⟩ :=
    build_table_dom enc henc allPairsK wF gs₃ hg₃ (by omega)
      (fun I p => pairAns I p.1 p.2)
      (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1))
      (fun gs hp hg p _ => by
        rcases p with ⟨kx, ky⟩
        let wsX : List Nat := Option.elim kx [] fun p =>
          (p.1.val * (D + 1) + p.2.val) :: rootWires (.inl p.1) (lev (.inl p.1) p.2)
        let wsY : List Nat := Option.elim ky [] fun p =>
          (p.1.val * (D + 1) + p.2.val) :: rootWires (.inl p.1) (lev (.inl p.1) p.2)
        let wsXY : List Nat := Option.elim kx [] fun p₁ => Option.elim ky [] fun p₂ =>
          pairWires (.inl p₁.1) (lev (.inl p₁.1) p₁.2) (.inl p₂.1) (lev (.inl p₂.1) p₂.2)
        let wsT : List Nat := wsX ++ wsY ++ wsXY
        have hwsT_len : wsT.length ≤ 4 * q + 6 := by
          have hxL : wsX.length ≤ q + 2 := by
            cases kx with
            | none => simp [wsX]
            | some p => simp [wsX, hrootWires_len]
          have hyL : wsY.length ≤ q + 2 := by
            cases ky with
            | none => simp [wsY]
            | some p => simp [wsY, hrootWires_len]
          have hxyL : wsXY.length ≤ 2 * q + 1 := by
            cases kx <;> cases ky <;> simp [wsXY, hpairWires_len]
          simp only [wsT, List.length_append]; omega
        have hwsT_lt : ∀ w ∈ wsT, w < inputs + gs.length := fun w hw => by
          have hlt : w < inputs := by
            simp only [wsT, List.mem_append] at hw
            rcases hw with (h | h) | h
            · cases kx with
              | none => simp [wsX] at h
              | some p =>
                simp only [wsX, Option.elim_some, List.mem_cons] at h
                rcases h with rfl | hr
                · exact wireAT_lt p.1 p.2
                · exact hrootWires_lt _ _ w hr
            · cases ky with
              | none => simp [wsY] at h
              | some p =>
                simp only [wsY, Option.elim_some, List.mem_cons] at h
                rcases h with rfl | hr
                · exact wireAT_lt p.1 p.2
                · exact hrootWires_lt _ _ w hr
            · cases kx <;> cases ky <;> simp [wsXY] at h
              exact hpairWires_lt _ _ _ _ w h
          omega
        obtain ⟨gsT, wTComp, hpT, hgT, hlenT, hwTComp, hevT⟩ :=
          build_and_fold gs hg wT (by omega) wsT hwsT_lt
        have hevT_iff : ∀ I : Inst, (wiresOf gsT (enc I)).getD wTComp false = true ↔ tCompat I kx ky := by
          intro I
          rw [hevT (enc I) (henc I), hget_in gs I wT hwT_lt, bitsOf_getD_true]
          simp only [true_and, wsT, List.mem_append]
          have hX : (∀ w ∈ wsX, (wiresOf gs (enc I)).getD w false = true) ↔
              Option.elim kx True (fun p => I.1 (.inl p.1) p.2 = true ∧ rootOk I.2 (.inl p.1) (lev (.inl p.1) p.2)) := by
            cases kx with
            | none => simp [wsX]
            | some p =>
              simp only [wsX, Option.elim_some, List.mem_cons, forall_eq_or_imp]
              rw [hget_in gs I _ (wireAT_lt p.1 p.2), bitsOf_getD_AT, ← hrootWires_eval I]
              constructor <;> rintro ⟨ha, hr⟩ <;> refine ⟨ha, fun w hw => ?_⟩
              · rw [← hget_in gs I w (hrootWires_lt _ _ w hw)]; exact hr w hw
              · rw [hget_in gs I w (hrootWires_lt _ _ w hw)]; exact hr w hw
          have hY : (∀ w ∈ wsY, (wiresOf gs (enc I)).getD w false = true) ↔
              Option.elim ky True (fun p => I.1 (.inl p.1) p.2 = true ∧ rootOk I.2 (.inl p.1) (lev (.inl p.1) p.2)) := by
            cases ky with
            | none => simp [wsY]
            | some p =>
              simp only [wsY, Option.elim_some, List.mem_cons, forall_eq_or_imp]
              rw [hget_in gs I _ (wireAT_lt p.1 p.2), bitsOf_getD_AT, ← hrootWires_eval I]
              constructor <;> rintro ⟨ha, hr⟩ <;> refine ⟨ha, fun w hw => ?_⟩
              · rw [← hget_in gs I w (hrootWires_lt _ _ w hw)]; exact hr w hw
              · rw [hget_in gs I w (hrootWires_lt _ _ w hw)]; exact hr w hw
          have hXY : (∀ w ∈ wsXY, (wiresOf gs (enc I)).getD w false = true) ↔
              (Option.elim kx True fun p₁ => Option.elim ky True fun p₂ =>
                pairOk I.2 (.inl p₁.1) (lev (.inl p₁.1) p₁.2) (.inl p₂.1) (lev (.inl p₂.1) p₂.2)) := by
            cases kx <;> cases ky <;> simp only [wsXY, Option.elim_none, Option.elim_some,
              List.not_mem_nil, false_implies, implies_true]
            rw [← hpairWires_eval I]
            constructor <;> intro h w hw
            · rw [← hget_in gs I w (hpairWires_lt _ _ _ _ w hw)]; exact h w hw
            · rw [hget_in gs I w (hpairWires_lt _ _ _ _ w hw)]; exact h w hw
          dsimp only [tCompat]
          rw [← hX, ← hY, ← hXY]
          constructor
          · intro hall
            exact ⟨fun w hw => hall w (Or.inl (Or.inl hw)),
                   fun w hw => hall w (Or.inl (Or.inr hw)),
                   fun w hw => hall w (Or.inr hw)⟩
          · rintro ⟨h1, h2, h3⟩ w hw
            rcases hw with (hw | hw) | hw
            · exact h1 w hw
            · exact h2 w hw
            · exact h3 w hw
        obtain ⟨gsBB, wsBB, hpBB, hgBB, hlenBB, hwlenBB, hltBB, hallBB, _⟩ :=
          build_list_dom enc henc allBB gsT hgT
            (fun I ib => ∃ j₁ j₂ : J,
              compatKB I kx ib.1 j₁ ∧ compatKB I ky ib.1 j₁ ∧
              compatKB I kx ib.2 j₂ ∧ compatKB I ky ib.2 j₂ ∧
              PIdx levB (uBOf I) (EOf I) R ib.1 j₁ ib.2 j₂)
            (5 * ((D + 1) * (D + 1)))
            (fun gsB hpB hgB ib _ => by
              rcases ib with ⟨i₁, i₂⟩
              obtain ⟨gsJ, wsJ, hpJ, hgJ, hlenJ, hwlenJ, hltJ, _, hexJ⟩ :=
                build_list_dom enc henc allJJ gsB hgB
                  (fun I jb =>
                    compatKB I kx i₁ jb.1 ∧ compatKB I ky i₁ jb.1 ∧
                    compatKB I kx i₂ jb.2 ∧ compatKB I ky i₂ jb.2 ∧
                    PIdx levB (uBOf I) (EOf I) R i₁ jb.1 i₂ jb.2)
                  4
                  (fun gsD hpD hgD jb _ => by
                    rcases jb with ⟨j₁, j₂⟩
                    have hpre3 : gs₃ <+: gsD := ((hp.trans hpT).trans hpB).trans hpD
                    have hpre2 : gs₂ <+: gsD := hp₃.trans hpre3
                    have hlen3 := hpre3.length_le
                    have hlen2 := hpre2.length_le
                    let w1 := wU (kx, (i₁, j₁))
                    let w2 := wU (ky, (i₁, j₁))
                    let w3 := wU (kx, (i₂, j₂))
                    let w4 := wU (ky, (i₂, j₂))
                    let w5 := wPR ((i₁, j₁), (i₂, j₂))
                    have hlt1' : w1 < inputs + gsD.length := by have := hlt₃ (kx, (i₁, j₁)); omega
                    have hlt2' : w2 < inputs + gsD.length := by have := hlt₃ (ky, (i₁, j₁)); omega
                    have hlt3' : w3 < inputs + gsD.length := by have := hlt₃ (kx, (i₂, j₂)); omega
                    have hlt4' : w4 < inputs + gsD.length := by have := hlt₃ (ky, (i₂, j₂)); omega
                    have hlt5' : w5 < inputs + gsD.length := by have := hlt₂ ((i₁, j₁), (i₂, j₂)); omega
                    obtain ⟨gsE, wA, hpE, hgE, hlenE, hwA, hevE⟩ :=
                      build_and_fold gsD hgD w5 hlt5' [w1, w2, w3, w4]
                        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                            rcases hw with rfl | rfl | rfl | rfl <;> assumption)
                    refine ⟨gsE, wA, hpE, hgE, by simp [hlenE], hwA, fun I => ?_⟩
                    rw [hevE (enc I) (henc I)]
                    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                    rw [wiresOf_getD_prefix hpre2 (enc I) (by rw [henc I]; exact hlt₂ _), hev₂]
                    rw [wiresOf_getD_prefix hpre3 (enc I) (by rw [henc I]; exact hlt₃ _), hev₃ I _ (hallKBJ_mem _ _ _)]
                    rw [wiresOf_getD_prefix hpre3 (enc I) (by rw [henc I]; exact hlt₃ _), hev₃ I _ (hallKBJ_mem _ _ _)]
                    rw [wiresOf_getD_prefix hpre3 (enc I) (by rw [henc I]; exact hlt₃ _), hev₃ I _ (hallKBJ_mem _ _ _)]
                    rw [wiresOf_getD_prefix hpre3 (enc I) (by rw [henc I]; exact hlt₃ _), hev₃ I _ (hallKBJ_mem _ _ _)]
                    tauto)
              obtain ⟨gsOr, wOr, hpOr, hgOr, hlenOr, hwOr, hevOr⟩ :=
                build_or_fold gsJ hgJ wF (by omega) wsJ hltJ
              refine ⟨gsOr, wOr, hpJ.trans hpOr, hgOr, ?_, hwOr, fun I => ?_⟩
              · rw [hallJJ_len] at hlenJ hwlenJ; omega
              · rw [hevOr (enc I) (henc I), hget_in gsJ I wF hwF_lt, bitsOf_getD_false]
                simp only [Bool.false_eq_true, false_or, hexJ I]
                constructor
                · rintro ⟨⟨j₁, j₂⟩, _, h⟩; exact ⟨j₁, j₂, h⟩
                · rintro ⟨j₁, j₂, h⟩
                  refine ⟨(j₁, j₂), ?_, h⟩
                  simp only [allJJ, List.mem_flatMap, List.mem_map]
                  exact ⟨j₁, List.mem_finRange j₁, j₂, List.mem_finRange j₂, rfl⟩)
        have hwTComp' : wTComp < inputs + gsBB.length := by have := hpBB.length_le; omega
        obtain ⟨gsF, wFOut, hpF, hgF, hlenF, hwFOut, hevF⟩ :=
          build_and_fold gsBB hgBB wTComp hwTComp' wsBB hltBB
        refine ⟨gsF, wFOut, (hpT.trans hpBB).trans hpF, hgF, ?_, hwFOut, fun I => ?_⟩
        · rw [hallBB_len] at hlenBB hwlenBB
          have : b * b * (5 * ((D + 1) * (D + 1)) + 1) = b * b * (5 * ((D + 1) * (D + 1))) + b * b := by ring
          omega
        · rw [hevF (enc I) (henc I)]
          rw [wiresOf_getD_prefix hpBB (enc I) (by rw [henc I]; exact hwTComp), hevT_iff I, hallBB I]
          constructor
          · rintro ⟨hTC, hall⟩
            refine ⟨hTC, fun i₁ i₂ => hall (i₁, i₂) ?_⟩
            simp only [allBB, List.mem_flatMap, List.mem_map]
            exact ⟨i₁, List.mem_finRange i₁, i₂, List.mem_finRange i₂, rfl⟩
          · rintro ⟨hTC, hall⟩
            exact ⟨hTC, fun ib _ => hall ib.1 ib.2⟩)
  let C : Circuit := ⟨gs₄, 0⟩
  have hC_size : C.size ≤ (32 * (n + t + b + q + D + K + 2)) ^ 12 := by
    have h4 : gs₄.length ≤ gs₃.length + (t * (D + 1) + 1) * (t * (D + 1) + 1) *
        (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1)) := by
      rw [hallPairsK_len] at hlen₄; exact hlen₄
    have h3 : gs₃.length ≤ gs₂.length + (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) := by
      rw [hallKBJ_len] at hlen₃; exact hlen₃
    have h2 : gs₂.length ≤ gs₁.length + (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) := by
      exact le_trans hlen₂ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hR_le) _)
    have hsum : gs₄.length ≤
        b * (D + 1) * (b * (D + 1)) * (4 * q + 5) +
        (2 * b + 2) * (b * (D + 1) * (b * (D + 1)) * (b * (2 * (D + 1) + 1) + b)) +
        (t * (D + 1) + 1) * (b * (D + 1)) * (2 * q + 1) +
        (t * (D + 1) + 1) * (t * (D + 1) + 1) * (4 * q + 6 + b * b * (5 * ((D + 1) * (D + 1)) + 1)) := by
      omega
    exact le_trans hsum (size_bound_aux n t b q D K)
  refine ⟨C, fun kx ky => outTbl (kx, ky), hg₄.1, hg₄.2, hC_size, fun kx ky => hlt₄ (kx, ky), ?_⟩
  intro A M
  dsimp only
  intro hprom a
  let I : Inst := (A, M)
  have hans_iff : ∀ x y : Option T,
      (C.wires (bitsOf A M)).getD (outTbl (x.map (fun i => (i, a i)), y.map (fun i => (i, a i)))) false = true ↔
      pairAns I (x.map (fun i => (i, a i))) (y.map (fun i => (i, a i))) := fun x y =>
    hev₄ I (x.map (fun i => (i, a i)), y.map (fun i => (i, a i))) (hallPairsK_mem _ _)
  have hphys_iff : ∀ S : Finset T,
      (∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
        (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
        (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6 * lev (.inl i) (a i)) ∧
        (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6 * lev (.inr i) j) ∧
        ∀ e, Sum.elim (fun j => j ∈ S) (fun _ => True) (u e) →
             Sum.elim (fun j => j ∈ S) (fun _ => True) (v e) →
          mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
          ∃ k : W, M e k = true ∧ H (tip (v e)) - H (tip (u e)) = 6 * ((k.val : Int) - K)) ↔
      ((∀ i ∈ S, A (.inl i) (a i) = true ∧ rootOk M (.inl i) (lev (.inl i) (a i))) ∧
       (∀ i₁ ∈ S, ∀ i₂ ∈ S, pairOk M (.inl i₁) (lev (.inl i₁) (a i₁)) (.inl i₂) (lev (.inl i₂) (a i₂))) ∧
       ∃ js : B → J,
         (∀ i, uBOf I i (js i)) ∧
         (∀ i₁ i₂, EOf I i₁ (levB i₁ (js i₁)) i₂ (levB i₂ (js i₂))) ∧
         (∀ iT ∈ S, ∀ iB : B, pairOk M (.inl iT) (lev (.inl iT) (a iT)) (.inr iB) (levB iB (js iB)))) := by
    intro S
    constructor
    · rintro ⟨H, f, mid, hHr, hHf, hHadj, hHS, hHB, hHe⟩
      let js : B → J := fun i => (hHB i).choose
      have hjs_A : ∀ i, A (.inr i) (js i) = true := fun i => (hHB i).choose_spec.1
      have hjs_H : ∀ i, H (tip (.inr i)) = 6 * levB i (js i) := fun i => (hHB i).choose_spec.2
      let L : P → Int := Sum.elim (fun i => lev (.inl i) (a i)) (fun i => levB i (js i))
      let Q : Finset P := (S.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
      have hHQ : ∀ p ∈ Q, H (tip p) = 6 * L p := by
        intro p hp
        simp only [Q, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
        · exact (hHS i hi).2
        · exact hjs_H i
      have hdist := (exists_height_iff G hconn side root hroot hbip Q tip htip L).mp ⟨H, hHr, hHadj, hHQ⟩
      have hlive_mem : ∀ p, p ∈ Q → Sum.elim (fun j => j ∈ S) (fun _ => True) p := by
        intro p hp
        simp only [Q, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
        · simp [hi]
        · simp
      have hedge_all : ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, edgeOk M p₁ (L p₁) p₂ (L p₂) := by
        intro p₁ hp₁ p₂ hp₂ e hu hv
        obtain ⟨_, _, k, hMk, hHdiff⟩ := hHe e (hu ▸ hlive_mem p₁ hp₁) (hv ▸ hlive_mem p₂ hp₂)
        rw [hu, hv, hHQ p₁ hp₁, hHQ p₂ hp₂] at hHdiff
        exact ⟨k, hMk, by omega⟩
      have hmemL : ∀ i ∈ S, (.inl i : P) ∈ Q := fun i hi =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      have hmemR : ∀ i : B, (.inr i : P) ∈ Q := fun i =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      refine ⟨fun i hi => ⟨(hHS i hi).1, hdist.1 _ (hmemL i hi), hedge_all _ (hmemL i hi) _ (hmemL i hi)⟩,
              fun i₁ hi₁ i₂ hi₂ => ⟨hdist.2 _ (hmemL i₁ hi₁) _ (hmemL i₂ hi₂),
                hedge_all _ (hmemL i₁ hi₁) _ (hmemL i₂ hi₂), hedge_all _ (hmemL i₂ hi₂) _ (hmemL i₁ hi₁)⟩,
              js,
              fun i => ⟨hjs_A i, hdist.1 _ (hmemR i), hedge_all _ (hmemR i) _ (hmemR i)⟩,
              fun i₁ i₂ => ⟨hdist.2 _ (hmemR i₁) _ (hmemR i₂),
                hedge_all _ (hmemR i₁) _ (hmemR i₂), hedge_all _ (hmemR i₂) _ (hmemR i₁)⟩,
              fun iT hiT iB => ⟨hdist.2 _ (hmemL iT hiT) _ (hmemR iB),
                hedge_all _ (hmemL iT hiT) _ (hmemR iB), hedge_all _ (hmemR iB) _ (hmemL iT hiT)⟩⟩
    · rintro ⟨hT1, hT2, js, hBu, hBE, hTB⟩
      let L : P → Int := Sum.elim (fun i => lev (.inl i) (a i)) (fun i => levB i (js i))
      let Q : Finset P := (S.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
      have hdist_ok : (∀ p ∈ Q, |6 * L p| ≤ (dG root (tip p) : Int)) ∧
          (∀ p₁ ∈ Q, ∀ p₂ ∈ Q, |6 * L p₁ - 6 * L p₂| ≤ (dG (tip p₁) (tip p₂) : Int)) := by
        constructor
        · intro p hp
          simp only [Q, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
          · exact (hT1 i hi).2.1
          · exact (hBu i).2.1
        · intro p₁ hp₁ p₂ hp₂
          simp only [Q, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
          rcases hp₁ with ⟨i₁, hi₁, rfl⟩ | ⟨i₁, rfl⟩ <;> rcases hp₂ with ⟨i₂, hi₂, rfl⟩ | ⟨i₂, rfl⟩
          · exact (hT2 i₁ hi₁ i₂ hi₂).1
          · exact (hTB i₁ hi₁ i₂).1
          · dsimp only [dG]; rw [abs_sub_comm, distG_comm]; exact (hTB i₂ hi₂ i₁).1
          · exact (hBE i₁ i₂).1
      obtain ⟨H, hHr, hHadj, hHQ⟩ :=
        (exists_height_iff G hconn side root hroot hbip Q tip htip L).mpr hdist_ok
      let f : Fin n → Fin 3 := fun x => ⟨(H x % 3).toNat, by omega⟩
      have hf_eq : ∀ x, H x % 3 = ((f x).val : Int) := fun x => by dsimp only [f]; omega
      have hf_zero : ∀ p ∈ Q, f (tip p) = 0 := fun p hp => by
        apply Fin.ext; dsimp only [f]; rw [hHQ p hp]; omega
      let mid : Fin q → Fin 3 := fun _ => ⟨1, by decide⟩
      refine ⟨H, f, mid, hHr, hf_eq, hHadj, ?_, ?_, ?_⟩
      · intro i hi
        exact ⟨(hT1 i hi).1, hHQ (.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))⟩
      · intro i
        exact ⟨js i, (hBu i).1, hHQ (.inr i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
      · intro e hlu hlv
        have hmemQ : ∀ p, Sum.elim (fun j => j ∈ S) (fun _ => True) p → p ∈ Q := by
          intro p hp; cases p with
          | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
          | inr i => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have huQ := hmemQ (u e) hlu
        have hvQ := hmemQ (v e) hlv
        refine ⟨by rw [hf_zero _ huQ]; decide, by rw [hf_zero _ hvQ]; decide, ?_⟩
        rw [hHQ _ huQ, hHQ _ hvQ]
        have hedge : edgeOk M (u e) (L (u e)) (v e) (L (v e)) := by
          cases hu' : u e with
          | inl i₁ =>
            have hi₁ : i₁ ∈ S := by simpa [hu'] using hlu
            cases hv' : v e with
            | inl i₂ =>
              have hi₂ : i₂ ∈ S := by simpa [hv'] using hlv
              exact (hT2 i₁ hi₁ i₂ hi₂).2.1
            | inr i₂ => exact (hTB i₁ hi₁ i₂).2.1
          | inr i₁ =>
            cases hv' : v e with
            | inl i₂ =>
              have hi₂ : i₂ ∈ S := by simpa [hv'] using hlv
              exact (hTB i₂ hi₂ i₁).2.2
            | inr i₂ => exact (hBE i₁ i₂).2.1
        obtain ⟨k, hMk, hkeq⟩ := hedge e rfl rfl
        exact ⟨k, hMk, by omega⟩
  have hEsym : ∀ i₁ v₁ i₂ v₂, EOf I i₁ v₁ i₂ v₂ → EOf I i₂ v₂ i₁ v₁ := by
    rintro i₁ v₁ i₂ v₂ ⟨hd, h1, h2⟩
    refine ⟨?_, h2, h1⟩
    dsimp only [dG]; rw [abs_sub_comm, distG_comm]; exact hd
  have hEdiag : ∀ i v₁ v₂, EOf I i v₁ i v₂ → v₁ = v₂ := by
    rintro i v₁ v₂ ⟨hd, _, _⟩
    have h0 : dG (tip (.inr i)) (tip (.inr i)) = 0 := distG_self G hconn _
    rw [h0] at hd
    have := abs_le.mp hd
    omega
  have hcard : ∀ i : B, ((Finset.univ.filter fun j => uBOf I i j).image (levB i)).card ≤ 2 := by
    intro i
    have hsub : (Finset.univ.filter fun j => uBOf I i j).image (levB i) ⊆
        (Finset.univ.filter fun j => A (.inr i) j = true).image (lev (.inr i)) := by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨j, hj, rfl⟩
      exact ⟨j, hj.1, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (hprom i)
  have hpair_eq : ∀ x y : Option T,
      pairAns I (x.map (fun i => (i, a i))) (y.map (fun i => (i, a i))) ↔
      ((∀ i ∈ (x.toList ++ y.toList).toFinset, A (.inl i) (a i) = true ∧ rootOk M (.inl i) (lev (.inl i) (a i))) ∧
       (∀ i₁ ∈ (x.toList ++ y.toList).toFinset, ∀ i₂ ∈ (x.toList ++ y.toList).toFinset,
         pairOk M (.inl i₁) (lev (.inl i₁) (a i₁)) (.inl i₂) (lev (.inl i₂) (a i₂))) ∧
       ∃ js : B → J,
         (∀ i, uBOf I i (js i)) ∧
         (∀ i₁ i₂, EOf I i₁ (levB i₁ (js i₁)) i₂ (levB i₂ (js i₂))) ∧
         (∀ iT ∈ (x.toList ++ y.toList).toFinset, ∀ iB : B,
           pairOk M (.inl iT) (lev (.inl iT) (a iT)) (.inr iB) (levB iB (js iB)))) := by
    intro x y
    let S := (x.toList ++ y.toList).toFinset
    have hmemS : ∀ i : T, i ∈ S ↔ x = some i ∨ y = some i := by
      intro i; simp [S, Option.mem_toList]
    have hcompat_pair : ∀ p₁ p₂ : P, ∀ v₁ v₂ : Int, pairOk M p₁ v₁ p₂ v₂ → pairOk M p₂ v₂ p₁ v₁ := by
      rintro p₁ p₂ v₁ v₂ ⟨hd, h1, h2⟩; refine ⟨?_, h2, h1⟩; dsimp only [dG]; rw [abs_sub_comm, distG_comm]; exact hd
    have hcompat_self : ∀ p₁ : P, ∀ v₁ : Int, rootOk M p₁ v₁ → pairOk M p₁ v₁ p₁ v₁ := by
      rintro p₁ v₁ ⟨_, he⟩; refine ⟨?_, he, he⟩; dsimp only [dG]; rw [distG_self]; simp
    constructor
    · rintro ⟨⟨hTx, hTy, hTxy⟩, hBpairs⟩
      have hT1 : ∀ i ∈ S, A (.inl i) (a i) = true ∧ rootOk M (.inl i) (lev (.inl i) (a i)) := by
        intro i hi
        rcases (hmemS i).mp hi with rfl | rfl
        · simpa using hTx
        · simpa using hTy
      have hT2 : ∀ i₁ ∈ S, ∀ i₂ ∈ S, pairOk M (.inl i₁) (lev (.inl i₁) (a i₁)) (.inl i₂) (lev (.inl i₂) (a i₂)) := by
        intro i₁ hi₁ i₂ hi₂
        rcases (hmemS i₁).mp hi₁ with rfl | rfl <;> rcases (hmemS i₂).mp hi₂ with h2 | h2
        · cases h2; exact hcompat_self _ _ (hT1 i₁ hi₁).2
        · subst h2; simpa using hTxy
        · subst h2; exact hcompat_pair _ _ _ _ (by simpa using hTxy)
        · cases h2; exact hcompat_self _ _ (hT1 i₁ hi₁).2
      have hcomp := twoSat_completeness levB (uBOf I) (EOf I) hEsym hEdiag (fun i => by convert hcard i) S
        (fun iT iB vB => pairOk M (.inl iT) (lev (.inl iT) (a iT)) (.inr iB) vB) R hR_pow
        (fun iT₁ hiT₁ iT₂ hiT₂ i₁ i₂ => by
          obtain ⟨j₁, j₂, h1x, h1y, h2x, h2y, hP⟩ := hBpairs i₁ i₂
          refine ⟨j₁, j₂, ?_, ?_, ?_, ?_, hP⟩
          · rcases (hmemS iT₁).mp hiT₁ with rfl | rfl <;> [simpa [compatKB] using h1x; simpa [compatKB] using h1y]
          · rcases (hmemS iT₂).mp hiT₂ with rfl | rfl <;> [simpa [compatKB] using h1x; simpa [compatKB] using h1y]
          · rcases (hmemS iT₁).mp hiT₁ with rfl | rfl <;> [simpa [compatKB] using h2x; simpa [compatKB] using h2y]
          · rcases (hmemS iT₂).mp hiT₂ with rfl | rfl <;> [simpa [compatKB] using h2x; simpa [compatKB] using h2y])
        (fun i₁ i₂ => by
          obtain ⟨j₁, j₂, _, _, _, _, hP⟩ := hBpairs i₁ i₂
          exact ⟨j₁, j₂, hP⟩)
      exact ⟨hT1, hT2, hcomp⟩
    · rintro ⟨hT1, hT2, js, hBu, hBE, hTB⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun i₁ i₂ => ?_⟩
      · cases x with
        | none => simp
        | some i => simpa using hT1 i ((hmemS i).mpr (Or.inl rfl))
      · cases y with
        | none => simp
        | some i => simpa using hT1 i ((hmemS i).mpr (Or.inr rfl))
      · cases x with
        | none => simp
        | some i₁ =>
          cases y with
          | none => simp
          | some i₂ => simpa using hT2 i₁ ((hmemS i₁).mpr (Or.inl rfl)) i₂ ((hmemS i₂).mpr (Or.inr rfl))
      · refine ⟨js i₁, js i₂, ?_, ?_, ?_, ?_, pIdx_of_sat levB (uBOf I) (EOf I) js hBu hBE R i₁ i₂⟩
        · cases x with
          | none => simp [compatKB]
          | some i => simpa [compatKB] using hTB i ((hmemS i).mpr (Or.inl rfl)) i₁
        · cases y with
          | none => simp [compatKB]
          | some i => simpa [compatKB] using hTB i ((hmemS i).mpr (Or.inr rfl)) i₁
        · cases x with
          | none => simp [compatKB]
          | some i => simpa [compatKB] using hTB i ((hmemS i).mpr (Or.inl rfl)) i₂
        · cases y with
          | none => simp [compatKB]
          | some i => simpa [compatKB] using hTB i ((hmemS i).mpr (Or.inr rfl)) i₂
  have hpart1 : ∀ x y : Option T,
      (C.wires (bitsOf A M)).getD (outTbl (x.map (fun i => (i, a i)), y.map (fun i => (i, a i)))) false = true ↔
      (∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
        (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
        (∀ i ∈ (x.toList ++ y.toList).toFinset, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6 * lev (.inl i) (a i)) ∧
        (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6 * lev (.inr i) j) ∧
        ∀ e, Sum.elim (fun j => j ∈ (x.toList ++ y.toList).toFinset) (fun _ => True) (u e) →
             Sum.elim (fun j => j ∈ (x.toList ++ y.toList).toFinset) (fun _ => True) (v e) →
          mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
          ∃ k : W, M e k = true ∧ H (tip (v e)) - H (tip (u e)) = 6 * ((k.val : Int) - K)) := fun x y => by
    rw [hans_iff x y, hpair_eq x y, ← hphys_iff]
  refine ⟨hpart1, ?_⟩
  rw [hphys_iff Finset.univ]
  constructor
  · rintro ⟨hT1, hT2, js, hBu, hBE, hTB⟩ x y
    rw [hans_iff x y, hpair_eq x y]
    exact ⟨fun i _ => hT1 i (Finset.mem_univ i),
           fun i₁ _ i₂ _ => hT2 i₁ (Finset.mem_univ i₁) i₂ (Finset.mem_univ i₂),
           js, hBu, hBE, fun iT _ iB => hTB iT (Finset.mem_univ iT) iB⟩
  · intro hall
    have hnone := (hans_iff none none).mp (hall none none)
    have hT1 : ∀ i ∈ (Finset.univ : Finset T), A (.inl i) (a i) = true ∧ rootOk M (.inl i) (lev (.inl i) (a i)) := by
      intro i _
      have h := (hans_iff (some i) none).mp (hall (some i) none)
      simpa using h.1.1
    have hT2 : ∀ i₁ ∈ (Finset.univ : Finset T), ∀ i₂ ∈ (Finset.univ : Finset T),
        pairOk M (.inl i₁) (lev (.inl i₁) (a i₁)) (.inl i₂) (lev (.inl i₂) (a i₂)) := by
      intro i₁ _ i₂ _
      have h := (hans_iff (some i₁) (some i₂)).mp (hall (some i₁) (some i₂))
      simpa using h.1.2.2
    have hcomp := twoSat_completeness levB (uBOf I) (EOf I) hEsym hEdiag (fun i => by convert hcard i) (Finset.univ : Finset T)
      (fun iT iB vB => pairOk M (.inl iT) (lev (.inl iT) (a iT)) (.inr iB) vB) R hR_pow
      (fun iT₁ _ iT₂ _ i₁ i₂ => by
        have h := (hans_iff (some iT₁) (some iT₂)).mp (hall (some iT₁) (some iT₂))
        obtain ⟨j₁, j₂, h11, h12, h21, h22, hP⟩ := h.2 i₁ i₂
        exact ⟨j₁, j₂, h11, h12, h21, h22, hP⟩)
      (fun i₁ i₂ => by
        obtain ⟨j₁, j₂, _, _, _, _, hP⟩ := hnone.2 i₁ i₂
        exact ⟨j₁, j₂, hP⟩)
    exact ⟨hT1, hT2, hcomp⟩

end

end PEqualNP.Outside.L_lib_2826_aux

theorem PEqualNP.Outside.L_lib_2826 : ∀ n t b q D K : Nat, let T := Fin t
  let B := Fin b
  let P := T ⊕ B
  let J := Fin (D+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n) (tip : P → Fin n)
      (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (t+b)*(D+1)+q*(2*K+1)+2
    let Key := Option (T × J)
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Key → Key → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ (32*(n+t+b+q+D+K+2))^12 ∧ (∀ x y, out x y < inputs+C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := (List.ofFn (fun i : T => List.ofFn (A (.inl i)))).flatten ++
          (List.ofFn (fun i : B => List.ofFn (A (.inr i)))).flatten ++
          (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
        let physical := fun (S : Finset T) (a : T → J) =>
          let live := fun i : P => Sum.elim (fun j => j ∈ S) (fun _ => True) i
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
            (∀ x y, G.Adj x y → |H x-H y|=1) ∧
            (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6*lev (.inl i) (a i)) ∧
            (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6*lev (.inr i) j) ∧
            ∀ e, live (u e) → live (v e) →
              mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
              ∃ k : W, M e k = true ∧ H (tip (v e))-H (tip (u e))=6*((k.val : Int)-K)
        (∀ i : B, ((Finset.univ.filter (fun j => A (.inr i) j = true)).image (lev (.inr i))).card ≤ 2) →
        ∀ a : T → J,
          let key := fun x : Option T => x.map (fun i => (i,a i))
          let answer := fun x y : Option T => (C.wires bits).getD (out (key x) (key y)) false = true
          (∀ x y, answer x y ↔ physical (x.toList ++ y.toList).toFinset a) ∧
          (physical Finset.univ a ↔ ∀ x y, answer x y) := by
  intro n t b q D K
  dsimp only
  intro G side root tip u v lev hconn hroot hbip htip
  exact PEqualNP.Outside.L_lib_2826_aux.main_2826 n t b q D K G side root tip u v lev hconn hroot hbip htip
