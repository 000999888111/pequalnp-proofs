import PEqualNP.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- Circuit support, equality case and monotonicity adapted from
-- e3ef1757eb9db103b42063e43fde9c2916887cb9:lean/PEqualNP/Outside/L_lib_853.lean.
-- The helper namespace is changed; the fixed-table root argument below is new.
namespace PEqualNP.Outside.L_meta_133853_aux

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_start gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def reads (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

theorem reads_le (g : Gate) : (reads g).length ≤ g.inputs.length := by
  cases h : g.op <;> simp [reads, h, Nat.min_le_right]

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  ((reads g).map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ reads g, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem eval_congr_reads (g : Gate) (w w' : List Bool)
    (h : ∀ a ∈ reads g, w.getD a false = w'.getD a false) :
    g.op.eval (g.inputs.map fun a => w.getD a false) =
      g.op.eval (g.inputs.map fun a => w'.getD a false) := by
  by_cases hn : g.op = .not
  · rw [hn]
    cases hi : g.inputs with
    | nil => simp [GateOp.eval, hi]
    | cons a l =>
      have ha := h a (by simp [reads, hn, hi])
      change (!w.getD a false) = !w'.getD a false
      rw [ha]
  · have he : g.inputs.map (fun a => w.getD a false) =
        g.inputs.map (fun a => w'.getD a false) := by
      apply List.map_congr_left
      intro a ha
      exact h a (by cases ho : g.op <;> simp_all [reads])
    rw [he]

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      apply eval_congr_reads
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ (reads g).toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) (le_trans (reads_le g) hg)) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ (reads g).toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self) h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this


theorem getD_take_eq (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).getD w false =
      (wiresFrom (C.gates.take k) (List.ofFn x)).getD w false := by
  change (wiresFrom C.gates (List.ofFn x)).getD w false = _
  conv_lhs => rw [← List.take_append_drop k C.gates]
  rw [wiresFrom_append]
  apply getD_wiresFrom
  rw [length_wiresFrom]
  simpa [List.length_take, Nat.min_eq_left hk] using hw

theorem wire_support (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ S : Finset (Fin n), S.card ≤ k + 1 ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) →
        (C.wires (List.ofFn x)).getD w false =
          (C.wires (List.ofFn y)).getD w false := by
  let S := (suppsFrom (C.gates.take k) (inputSupps n)).getD w ∅
  refine ⟨S, ?_, ?_⟩
  · have hc := cnt_suppsFrom (C.gates.take k) 0 (inputSupps n)
      (fun g hg => hfan g (List.mem_of_mem_take hg)) cnt_inputs {w}
    simpa only [Finset.singleton_biUnion, Finset.card_singleton, zero_add,
      List.length_take, Nat.min_eq_left hk] using hc
  · intro x y heq
    rw [getD_take_eq C n k w hk hw x, getD_take_eq C n k w hk hw y]
    exact (agree_wiresFrom x y (C.gates.take k) _ _ _ (agree_inputs x y)).2.2 w heq

theorem wire_essential_bound (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (E : Finset (Fin n))
    (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
        (C.wires (List.ofFn x)).getD w false ≠
          (C.wires (List.ofFn y)).getD w false) :
    E.card ≤ k + 1 := by
  obtain ⟨S, hcard, hdep⟩ := wire_support C n k w hk hw hfan
  apply le_trans (Finset.card_le_card (t := S) ?_) hcard
  intro i hi
  by_contra hni
  obtain ⟨x, y, hxy, hne⟩ := hsens i hi
  apply hne (hdep x y ?_)
  intro j hj
  apply hxy j
  intro hji
  subst j
  exact hni hj



/-- Read-once positive AND/OR formulas, indexed by their exact leaf set. -/
def RO (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ Q : Finset (Fin n) → ((Fin n → Bool) → Bool) → Prop,
    (∀ i : Fin n, Q {i} (fun x => x i)) →
    (∀ A B a b, Disjoint A B → Q A a → Q B b →
      Q (A ∪ B) (fun x => a x && b x) ∧ Q (A ∪ B) (fun x => a x || b x)) → Q S f

theorem ro_leaf (i : Fin n) : RO {i} (fun x => x i) := fun _ hl _ => hl i

theorem ro_and {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : RO A a) (hb : RO B b) :
    RO (A ∪ B) (fun x => a x && b x) :=
  fun Q hl hj => (hj A B a b hd (ha Q hl hj) (hb Q hl hj)).1

theorem ro_or {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : RO A a) (hb : RO B b) :
    RO (A ∪ B) (fun x => a x || b x) :=
  fun Q hl hj => (hj A B a b hd (ha Q hl hj) (hb Q hl hj)).2

def Fam (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) (W : Finset ℕ) : Prop :=
  (∀ w ∈ W, RO (L.getD w ∅) (F w)) ∧
  (∀ w ∈ W, ∀ v ∈ W, w ≠ v → Disjoint (L.getD w ∅) (L.getD v ∅))

def Tight (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card = t + W.card → Fam L F W

theorem tight_inputs : Tight 0 (inputSupps n) (fun j x => (List.ofFn x).getD j false) := by
  intro W heq
  have hvalid : ∀ j ∈ W, j < n := by
    intro j hj
    by_contra hn
    have hz : (inputSupps n).getD j ∅ = ∅ :=
      List.getD_eq_default _ _ (by simp [inputSupps]; omega)
    have he := heq
    rw [← Finset.insert_erase hj, Finset.biUnion_insert, hz, Finset.empty_union] at he
    rw [Finset.insert_erase hj] at he
    have hc := cnt_inputs (n := n) (W.erase j)
    have hcard := Finset.card_erase_add_one hj
    omega
  constructor
  · intro j hj
    have hv := hvalid j hj
    have hs : (inputSupps n).getD j ∅ = {⟨j, hv⟩} := by simp [inputSupps, hv]
    have hf : (fun x : Fin n → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j,hv⟩) := by
      funext x; simp [hv]
    rw [hs]
    change RO {⟨j,hv⟩} (fun x : Fin n → Bool => (List.ofFn x).getD j false)
    rw [hf]
    exact ro_leaf _
  · intro j hj k hk hne
    have hjn := hvalid j hj
    have hkn := hvalid k hk
    simpa [inputSupps, hjn, hkn, Fin.ext_iff] using hne


theorem union_step (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (hW : L.length ∈ W) :
    (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
      ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j => L.getD j ∅) := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j, hjW, hij⟩ := hi
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hij
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
      exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
    · rw [getD_snoc_ne _ _ _ _ hjl] at hij
      exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
  · intro hi
    obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp hi
    rcases Finset.mem_union.mp hj with hj | hj
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, ?_⟩
      rw [getD_snoc_ne _ _ _ _ (Finset.ne_of_mem_erase hj)]
      exact hi
    · refine Finset.mem_biUnion.mpr ⟨L.length,hW,?_⟩
      rw [getD_snoc_eq]
      exact (mem_gateSupp L g i).mpr ⟨j,List.mem_toFinset.mp hj,hi⟩

theorem binary_of_reads (g : Gate)
    (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hlen : g.inputs.length ≤ 2) (hcard : (reads g).toFinset.card = 2) :
    ∃ a b, g.inputs = [a,b] ∧ a ≠ b ∧ (g.op = .and ∨ g.op = .or) := by
  have hn : g.op ≠ .not := by
    intro hn
    have hc := List.toFinset_card_le (reads g)
    have hl : (reads g).length ≤ 1 := by simp [reads,hn]
    omega
  have hop : g.op = .and ∨ g.op = .or := by rcases ho with h | h | h <;> simp_all
  have hr : reads g = g.inputs := by rcases hop with h | h <;> simp [reads,h]
  rw [hr] at hcard
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [hi] at hcard
  · simp [hi] at hcard
  · refine ⟨a,b,rfl,?_,hop⟩
    intro hab
    simp [hi,hab] at hcard
  · simp [hi] at hlen

def nextF (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) (g : Gate)
    (j : ℕ) (x : Fin n → Bool) : Bool :=
  if j = L.length then g.op.eval (g.inputs.map fun a => F a x) else F j x

theorem tight_step (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool)
    (g : Gate) (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2)
    (hc : Cnt t L) (ht : Tight t L F) :
    Tight (t+1) (L ++ [gateSupp L g]) (nextF L F g) := by
  intro W heq
  have hW : L.length ∈ W := by
    by_contra hn
    have hU : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
        (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun h => hn (h ▸ hj))
    rw [hU] at heq
    have := hc W
    omega
  let E := W.erase L.length
  let B := (reads g).toFinset
  let P := E ∪ B
  have hEc : E.card+1 = W.card := Finset.card_erase_add_one hW
  have hBc : B.card ≤ 2 := le_trans (List.toFinset_card_le _) (le_trans (reads_le g) hlen)
  have hPc : P.card ≤ E.card + B.card := Finset.card_union_le _ _
  have hU : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
      (P.biUnion fun j => L.getD j ∅) := union_step L g W hW
  rw [hU] at heq
  have hcP := hc P
  have hB2 : B.card = 2 := by omega
  have hPexact : P.card = E.card + B.card := by omega
  have hTexact : (P.biUnion fun j => L.getD j ∅).card = t + P.card := by omega
  have hEB : Disjoint E B := Finset.card_union_eq_card_add_card.mp hPexact
  obtain ⟨a,b,hin,hab,hop⟩ := binary_of_reads g ho hlen hB2
  have hreads : reads g = [a,b] := by rcases hop with h | h <;> simp [reads,h,hin]
  have haB : a ∈ B := by simp [B,hreads]
  have hbB : b ∈ B := by simp [B,hreads]
  have haP : a ∈ P := Finset.mem_union_right _ haB
  have hbP : b ∈ P := Finset.mem_union_right _ hbB
  have hF := ht P hTexact
  have hEP : E ⊆ P := Finset.subset_union_left
  have hneA : ∀ w ∈ E, w ≠ a := by
    intro w hw hwa; subst w
    exact Finset.disjoint_left.mp hEB hw haB
  have hneB : ∀ w ∈ E, w ≠ b := by
    intro w hw hwb; subst w
    exact Finset.disjoint_left.mp hEB hw hbB
  have hS : gateSupp L g = L.getD a ∅ ∪ L.getD b ∅ := by simp [gateSupp,hreads]
  have hnew : RO (gateSupp L g) (nextF L F g L.length) := by
    rw [hS]
    have hd := hF.2 a haP b hbP hab
    rcases hop with hop | hop
    · have hf : nextF L F g L.length = (fun x => F a x && F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact ro_and hd (hF.1 a haP) (hF.1 b hbP)
    · have hf : nextF L F g L.length = (fun x => F a x || F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact ro_or hd (hF.1 a haP) (hF.1 b hbP)
  have hother : ∀ w ∈ E, (L ++ [gateSupp L g]).getD w ∅ = L.getD w ∅ :=
    fun w hw => getD_snoc_ne _ _ _ _ (Finset.ne_of_mem_erase hw)
  have hnewdis : ∀ w ∈ E, Disjoint (gateSupp L g) (L.getD w ∅) := by
    intro w hw
    rw [hS,Finset.disjoint_union_left]
    exact ⟨hF.2 a haP w (hEP hw) (hneA w hw).symm,
      hF.2 b hbP w (hEP hw) (hneB w hw).symm⟩
  constructor
  · intro w hw
    by_cases hwk : w = L.length
    · subst w
      rw [getD_snoc_eq]
      exact hnew
    · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      have hf : nextF L F g w = F w := by funext x; simp [nextF,hwk]
      rw [hf]
      exact hF.1 w (hEP hwE)
  · intro w hw v hv hne
    by_cases hwk : w = L.length
    · subst w
      have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      rw [getD_snoc_eq,hother v hvE]
      exact hnewdis v hvE
    · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      by_cases hvk : v = L.length
      · subst v
        rw [getD_snoc_eq]
        exact (hnewdis w hwE).symm
      · have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hvk,hv⟩
        rw [hother v hvE]
        exact hF.2 w (hEP hwE) v (hEP hvE) hne


theorem tight_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n)))
    (v : (Fin n → Bool) → List Bool), (∀ x, (v x).length = L.length) →
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
    Cnt t L → Tight t L (fun j x => (v x).getD j false) →
    Tight (t+gs.length) (suppsFrom gs L) (fun j x => (wiresFrom gs (v x)).getD j false) := by
  induction gs with
  | nil => intro t L v hv _ hc ht; exact ht
  | cons g gs ih =>
    intro t L v hv hg hc ht
    let v' := fun x : Fin n → Bool => v x ++ [g.op.eval (g.inputs.map fun a => (v x).getD a false)]
    have hv' : ∀ x, (v' x).length = (L ++ [gateSupp L g]).length := by
      intro x; simp [v',hv x]
    have hf : (fun j x => (v' x).getD j false) =
        nextF L (fun j x => (v x).getD j false) g := by
      funext j x
      by_cases hj : j = L.length
      · subst j
        simp only [nextF,ite_true]
        dsimp only [v']
        rw [← hv x,getD_snoc_eq]
      · simp only [nextF,hj,ite_false]
        exact getD_snoc_ne _ _ _ _ (by rw [hv x]; exact hj)
    have hgg := hg g List.mem_cons_self
    have ht' : Tight (t+1) (L ++ [gateSupp L g]) (fun j x => (v' x).getD j false) := by
      rw [hf]
      exact tight_step t L _ g hgg.1 hgg.2 hc ht
    have hres := ih (t+1) (L ++ [gateSupp L g]) v' hv'
      (fun g' h => hg g' (List.mem_cons_of_mem g h)) (cnt_step t L g hgg.2 hc) ht'
    simpa only [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega,
      suppsFrom,wiresFrom,List.foldl_cons,v'] using hres

/-- Equality in the fan-in-two input bound forces a positive read-once formula. -/
theorem wire_read_once (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n+k)
    (hfan : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (E : Finset (Fin n)) (hE : E.card = k+1)
    (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
      (C.wires (List.ofFn x)).getD w false ≠ (C.wires (List.ofFn y)).getD w false) :
    RO E (fun x => (C.wires (List.ofFn x)).getD w false) := by
  let gs := C.gates.take k
  let L := suppsFrom gs (inputSupps n)
  let S := L.getD w ∅
  have hlen : gs.length = k := by simp [gs,List.length_take,Nat.min_eq_left hk]
  have hfan' : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g hg => hfan g (List.mem_of_mem_take hg)
  have hc := cnt_suppsFrom gs 0 (inputSupps n) (fun g hg => (hfan' g hg).2) cnt_inputs
  have hSc : S.card ≤ k+1 := by
    have := hc {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using this
  have hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S,x i=y i) →
      (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false := by
    intro x y hxy
    rw [getD_take_eq C n k w hk hw x,getD_take_eq C n k w hk hw y]
    exact (agree_wiresFrom x y gs _ _ _ (agree_inputs x y)).2.2 w hxy
  have hsub : E ⊆ S := by
    intro i hi
    by_contra hni
    obtain ⟨x,y,hxy,hne⟩ := hsens i hi
    apply hne (hdep x y ?_)
    intro j hj
    exact hxy j (fun h => hni (h ▸ hj))
  have hES : E = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hT := tight_suppsFrom gs 0 (inputSupps n) (fun x => List.ofFn x)
    (fun x => by simp [inputSupps]) hfan' cnt_inputs tight_inputs
  have heq : (({w} : Finset ℕ).biUnion fun j => L.getD j ∅).card = (0+gs.length)+({w} : Finset ℕ).card := by
    have hS : S.card = k+1 := by rw [←hES]; exact hE
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using hS
  have hR := (hT {w} heq).1 w (Finset.mem_singleton_self w)
  change RO S _ at hR
  rw [←hES] at hR
  have hf : (fun x : Fin n → Bool => (wiresFrom gs (List.ofFn x)).getD w false) =
      (fun x => (C.wires (List.ofFn x)).getD w false) := by
    funext x; exact (getD_take_eq C n k w hk hw x).symm
  change RO E (fun x : Fin n → Bool => (wiresFrom gs (List.ofFn x)).getD w false) at hR
  rw [hf] at hR
  exact hR
open PEqualNP.MetaComplexity
theorem eval_gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (w w' : List Bool)
    (h : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp [GateOp.eval] at he ⊢
  · intro i hi
    exact h i hi (he i hi)
  · obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hi hv⟩

theorem wiresFrom_mono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ w w' : List Bool, w.length = w'.length →
    (∀ i, w.getD i false = true → w'.getD i false = true) →
    ∀ i, (wiresFrom gs w).getD i false = true → (wiresFrom gs w').getD i false = true := by
  induction gs with
  | nil => intro w w' hl h; exact h
  | cons g gs ih =>
    intro w w' hl h i hi
    apply ih (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg'))
      (w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)])
      (w' ++ [g.op.eval (g.inputs.map fun a => w'.getD a false)]) (by simp [hl]) ?_ i hi
    intro j hj
    by_cases he : j = w.length
    · rw [he, getD_snoc_eq] at hj
      rw [he, hl, getD_snoc_eq]
      exact eval_gate_mono g (hm g List.mem_cons_self) w w' (fun a _ => h a) hj
    · rw [getD_snoc_ne _ _ _ _ he] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

theorem circuit_mono {n : ℕ} (C : Circuit) (hm : Monotone2 C)
    (x y : Fin n → Bool) (h : ∀ i, x i = true → y i = true)
    (he : C.eval (List.ofFn x) = true) : C.eval (List.ofFn y) = true := by
  apply wiresFrom_mono C.gates (fun g hg => (hm g hg).1)
    (List.ofFn x) (List.ofFn y) (by simp) ?_ C.output he
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = true := by simpa [hjn] using hj
    simpa [hjn] using h ⟨j, hjn⟩ hx
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hj
    contradiction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev V := Fin (6 + 6)
private abbrev Assignment := V → Bool
private abbrev Fn := Assignment → Bool

private def table (i j : Fin 6) : Bool := Nat.testBit 16402689717 (6 * i.val + j.val)
private def row (i : Fin 6) : V := Fin.castAdd 6 i
private def col (j : Fin 6) : V := Fin.natAdd 6 j
private def single (u : V) : Assignment := fun t => decide (t = u)
private def pair (u v : V) : Assignment := fun t => decide (t = u) || decide (t = v)

private theorem view_pair (i j : Fin 6) : List.ofFn (pair (row i) (col j)) = oneEach i j := by
  have separated (a b : Fin 6) : row a ≠ col b := by
    intro h
    have hv := congrArg Fin.val h
    change a.val = 6 + b.val at hv
    omega
  have rowInj : Function.Injective row := by
    intro a b h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  have colInj : Function.Injective col := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change 6 + a.val = 6 + b.val at hv
    omega
  have he : pair (row i) (col j) =
      Fin.append (fun t : Fin 6 => decide (t = i)) (fun t : Fin 6 => decide (t = j)) := by
    funext v
    induction v using Fin.addCases with
    | left t =>
      rw [Fin.append_left]
      change (decide (row t = row i) || decide (row t = col j)) = decide (t = i)
      simp [separated, rowInj.eq_iff]
    | right t =>
      rw [Fin.append_right]
      change (decide (col t = row i) || decide (col t = col j)) = decide (t = j)
      simp [(separated i t).symm, colInj.eq_iff]
  rw [he, List.ofFn_fin_append]
  rfl

private theorem rowWitness : ∀ i : Fin 6, ∃ k j : Fin 6,
    table i j = true ∧ table k j = false := by decide

private theorem colWitness : ∀ j : Fin 6, ∃ i l : Fin 6,
    table i j = true ∧ table i l = false := by decide

private theorem rowZero : ∀ i : Fin 6, ∃ j : Fin 6, table i j = false := by decide
private theorem colZero : ∀ j : Fin 6, ∃ i : Fin 6, table i j = false := by decide

private def Increasing (f : Fn) : Prop :=
  ∀ x y : Assignment, (∀ t, x t = true → y t = true) → f x = true → f y = true

private theorem single_le_pair_left (u v : V) : ∀ t, single u t = true → pair u v t = true := by
  simp [single, pair]

private theorem single_le_pair_right (u v : V) : ∀ t, single v t = true → pair u v t = true := by
  simp [single, pair]

private theorem singleton_false (f : Fn) (hm : Increasing f)
    (hr : ∀ i j, f (pair (row i) (col j)) = table i j) : ∀ v, f (single v) = false := by
  intro v
  apply Bool.eq_false_iff.mpr
  intro ht
  induction v using Fin.addCases with
  | left i =>
    obtain ⟨j, hj⟩ := rowZero i
    have h := hm _ _ (single_le_pair_left (row i) (col j)) ht
    rw [hr, hj] at h
    contradiction
  | right j =>
    obtain ⟨i, hi⟩ := colZero j
    have h := hm _ _ (single_le_pair_right (row i) (col j)) ht
    rw [hr, hi] at h
    contradiction

private theorem sensitivity (f : Fn) (hm : Increasing f)
    (hr : ∀ i j, f (pair (row i) (col j)) = table i j) :
    ∀ v : V, ∃ x y : Assignment, (∀ t, t ≠ v → x t = y t) ∧ f x ≠ f y := by
  intro v
  have hs := singleton_false f hm hr
  induction v using Fin.addCases with
  | left i =>
    obtain ⟨k, j, hp, _⟩ := rowWitness i
    refine ⟨pair (row i) (col j), single (col j), ?_, ?_⟩
    · intro t ht
      change t ≠ row i at ht
      simp only [pair, single, decide_eq_false ht, Bool.false_or]
    · rw [hr, hp, hs]
      decide
  | right j =>
    obtain ⟨i, l, hp, _⟩ := colWitness j
    refine ⟨pair (row i) (col j), single (row i), ?_, ?_⟩
    · intro t ht
      change t ≠ col j at ht
      simp only [pair, single, decide_eq_false ht, Bool.or_false]
    · rw [hr, hp, hs]
      decide

-- A positive read-once subformula has nonempty support, depends only on its support,
-- and is false with every input off. Retain the two children at a non-leaf root.
private def Local (S : Finset V) (f : Fn) : Prop :=
  S.Nonempty ∧ (∀ x y, (∀ t ∈ S, x t = y t) → f x = f y) ∧ f (fun _ => false) = false

private def Root (S : Finset V) (f : Fn) : Prop :=
  Local S f ∧ ((∃ u, S = {u}) ∨
    ∃ A B a b, S = A ∪ B ∧ Disjoint A B ∧ Local A a ∧ Local B b ∧
      (f = (fun x => a x && b x) ∨ f = (fun x => a x || b x)))

private theorem root_of_ro {S : Finset V} {f : Fn} (hf : RO S f) : Root S f := by
  apply hf Root
  · intro i
    exact ⟨⟨⟨i, by simp⟩, fun x y h => h i (by simp), rfl⟩, Or.inl ⟨i, rfl⟩⟩
  · intro A B a b hd ha hb
    have hn : (A ∪ B).Nonempty := ha.1.1.mono Finset.subset_union_left
    have he (x y : Assignment) (h : ∀ t ∈ A ∪ B, x t = y t) : a x = a y ∧ b x = b y :=
      ⟨ha.1.2.1 x y (fun t ht => h t (Finset.mem_union_left B ht)),
        hb.1.2.1 x y (fun t ht => h t (Finset.mem_union_right A ht))⟩
    constructor
    · exact ⟨⟨hn, fun x y h => by simp only [(he x y h).1, (he x y h).2], by simp [ha.1.2.2]⟩,
        Or.inr ⟨A, B, a, b, rfl, hd, ha.1, hb.1, Or.inl rfl⟩⟩
    · exact ⟨⟨hn, fun x y h => by simp only [(he x y h).1, (he x y h).2], by simp [ha.1.2.2, hb.1.2.2]⟩,
        Or.inr ⟨A, B, a, b, rfl, hd, ha.1, hb.1, Or.inr rfl⟩⟩

private theorem pair_eq_left {S : Finset V} {f : Fn} (h : Local S f)
    (u : V) {v : V} (hv : v ∉ S) : f (pair u v) = f (single u) := by
  apply h.2.1
  intro t ht
  have hne : t ≠ v := fun e => hv (e ▸ ht)
  simp [pair, single, hne]

private theorem pair_eq_right {S : Finset V} {f : Fn} (h : Local S f)
    {u : V} (hu : u ∉ S) (v : V) : f (pair u v) = f (single v) := by
  apply h.2.1
  intro t ht
  have hne : t ≠ u := fun e => hu (e ▸ ht)
  simp [pair, single, hne]

private theorem single_eq_zero {S : Finset V} {f : Fn} (h : Local S f)
    {u : V} (hu : u ∉ S) : f (single u) = false := by
  rw [← h.2.2]
  apply h.2.1
  intro t ht
  have hne : t ≠ u := fun e => hu (e ▸ ht)
  simp [single, hne]

private theorem connected_certificate (p : V → Bool)
    (h : ∀ i j, table i j = true → p (row i) = p (col j)) : ∀ v, p v = p 0 := by
  have e06 : p 0 = p 6 := h 0 0 (by decide)
  have e08 : p 0 = p 8 := h 0 2 (by decide)
  have e0a : p 0 = p 10 := h 0 4 (by decide)
  have e0b : p 0 = p 11 := h 0 5 (by decide)
  have e36 : p 3 = p 6 := h 3 0 (by decide)
  have e37 : p 3 = p 7 := h 3 1 (by decide)
  have e39 : p 3 = p 9 := h 3 3 (by decide)
  have e46 : p 4 = p 6 := h 4 0 (by decide)
  have e56 : p 5 = p 6 := h 5 0 (by decide)
  have e17 : p 1 = p 7 := h 1 1 (by decide)
  have e27 : p 2 = p 7 := h 2 1 (by decide)
  have h3 := e36.trans e06.symm
  have h7 := e37.symm.trans h3
  intro v
  fin_cases v
  · rfl
  · exact e17.trans h7
  · exact e27.trans h7
  · exact h3
  · exact e46.trans e06.symm
  · exact e56.trans e06.symm
  · exact e06.symm
  · exact h7
  · exact e08.symm
  · exact e39.symm.trans h3
  · exact e0a.symm
  · exact e0b.symm

private theorem and_corner (p s : V → Bool)
    (h : ∀ i j, ((p (row i) != p (col j)) && s (row i) && s (col j)) = table i j) : False := by
  have h04 : ((p 0 != p 10) && s 0 && s 10) = true := h 0 4
  have h00 : ((p 0 != p 6) && s 0 && s 6) = true := h 0 0
  have h14 : ((p 1 != p 10) && s 1 && s 10) = true := h 1 4
  have h10 : ((p 1 != p 6) && s 1 && s 6) = false := h 1 0
  simp only [Bool.and_eq_true, bne_iff_ne] at h04 h00 h14
  rw [h14.1.2, h00.2, Bool.and_true, Bool.and_true] at h10
  have he : p 1 = p 0 := by
    cases h₁ : p 1 <;> cases h₀ : p 0 <;> cases h₁₀ : p 10 <;>
      simp_all
  rw [he] at h10
  have ht : (p 0 != p 6) = true := bne_iff_ne.mpr h00.1.1
  rw [ht] at h10
  contradiction

private theorem excludes_ro (f : Fn) (hf : RO (Finset.univ : Finset V) f)
    (hn : ∀ v, f (single v) = false)
    (hr : ∀ i j, f (pair (row i) (col j)) = table i j) : False := by
  rcases (root_of_ro hf).2 with ⟨u, hu⟩ | ⟨A, B, a, b, hAB, hd, ha, hb, hf | hf⟩
  · have h := congrArg Finset.card hu
    simp at h
  all_goals
    have partition (v : V) : v ∈ B ↔ v ∉ A := by
      constructor
      · exact fun hv hu => (Finset.disjoint_left.mp hd) hu hv
      · intro hnA
        have huv : v ∈ A ∪ B := hAB ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp huv).resolve_left hnA
    let p (v : V) : Bool := decide (v ∈ A)
  · let s (v : V) : Bool := if v ∈ A then a (single v) else b (single v)
    apply and_corner p s
    intro i j
    have h := hr i j
    rw [hf] at h
    let u := row i
    let v := col j
    change (a (pair u v) && b (pair u v)) = table i j at h
    change ((p u != p v) && s u && s v) = table i j
    rw [← h]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · have huB : u ∉ B := fun h => (partition u).mp h hu
      have hvB : v ∉ B := fun h => (partition v).mp h hv
      rw [pair_eq_left hb u hvB, single_eq_zero hb huB]
      simp [p, s, hu, hv]
    · have huB : u ∉ B := fun h => (partition u).mp h hu
      rw [pair_eq_left ha u hv, pair_eq_right hb huB v]
      simp [p, s, hu, hv]
    · have hvB : v ∉ B := fun h => (partition v).mp h hv
      rw [pair_eq_right ha hu v, pair_eq_left hb u hvB]
      simp [p, s, hu, hv, Bool.and_comm]
    · rw [pair_eq_left ha u hv, single_eq_zero ha hu]
      simp [p, s, hu, hv]
  · rw [hf] at hn hr
    have hsame (i j : Fin 6) (ht : table i j = true) : p (row i) = p (col j) := by
      have h := hr i j
      rw [ht] at h
      let u := row i
      let v := col j
      change (a (pair u v) || b (pair u v)) = true at h
      change p u = p v
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp [p, hu, hv]
      · have huB : u ∉ B := fun h => (partition u).mp h hu
        rw [pair_eq_left ha u hv, pair_eq_right hb huB v,
          (Bool.or_eq_false_iff.mp (hn u)).1, (Bool.or_eq_false_iff.mp (hn v)).2] at h
        contradiction
      · have hvB : v ∉ B := fun h => (partition v).mp h hv
        rw [pair_eq_right ha hu v, pair_eq_left hb u hvB,
          (Bool.or_eq_false_iff.mp (hn v)).1, (Bool.or_eq_false_iff.mp (hn u)).2] at h
        contradiction
      · simp [p, hu, hv]
    obtain ⟨u, hu⟩ := ha.1
    obtain ⟨v, hv⟩ := hb.1
    have e := (connected_certificate p hsame u).trans (connected_certificate p hsame v).symm
    simp [p, hu, (partition v).mp hv] at e

private theorem threshold (C : Circuit) (hm : Monotone2 C)
    (hrep : Represents table C) : 12 ≤ C.size := by
  by_contra hn
  let f : Fn := fun x => C.eval (List.ofFn x)
  have hr (i j : Fin 6) : f (pair (row i) (col j)) = table i j := by
    exact (congrArg C.eval (view_pair i j)).trans (hrep i j)
  have hfan (g : Gate) (hg : g ∈ C.gates) : g.op = .and ∨ g.op = .or := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm g hg).1
  have hmono : Increasing f := circuit_mono C hm
  have hs : ∀ v ∈ (Finset.univ : Finset V), ∃ x y : Assignment,
      (∀ t, t ≠ v → x t = y t) ∧
      (C.wires (List.ofFn x)).getD C.output false ≠ (C.wires (List.ofFn y)).getD C.output false :=
    fun v _ => sensitivity f hmono hr v
  have hout : C.output < 12 + C.gates.length := by
    by_contra h
    have ht : (C.wires (List.ofFn (pair (row 0) (col 0)))).getD C.output false = true := hr 0 0
    rw [List.getD_eq_default _ _ (by rw [wires_eq, length_wiresFrom]; simp; omega)] at ht
    contradiction
  have hb := wire_essential_bound C 12 C.gates.length C.output le_rfl hout
    (fun g hg => (hm g hg).2) Finset.univ hs
  have hc : (Finset.univ : Finset V).card = C.gates.length + 1 := by
    simp only [Finset.card_univ, Fintype.card_fin] at hb ⊢
    change ¬12 ≤ C.gates.length at hn
    omega
  have hf : RO (Finset.univ : Finset V) f :=
    wire_read_once C 12 C.gates.length C.output le_rfl hout
      (fun g hg => ⟨(hfan g hg).elim Or.inl (fun h => Or.inr (Or.inl h)), (hm g hg).2⟩)
      Finset.univ hc hs
  exact excludes_ro f hf (singleton_false f hmono hr) hr

end PEqualNP.Outside.L_meta_133853_aux

theorem PEqualNP.Outside.L_meta_133853 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16402689717 (6 * i.val + j.val)) C →
      12 ≤ C.size := by
  intro C hm _ hrep
  exact PEqualNP.Outside.L_meta_133853_aux.threshold C hm hrep
