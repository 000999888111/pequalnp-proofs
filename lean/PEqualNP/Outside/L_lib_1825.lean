import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1825

open PEqualNP.CircuitLowerBounds

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) : ∀ x : List Bool,
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [stp]
    omega

theorem fold_prefix (gs : List Gate) : ∀ (x : List Bool) (i : ℕ), i < x.length →
    (gs.foldl stp x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; rfl
  | cons g gs ih =>
    intro x i hi
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem fold_gate (pre post : List Gate) (g : Gate) (x : List Bool)
    (hr : ∀ i ∈ g.inputs, i < x.length + pre.length) :
    ((pre ++ g :: post).foldl stp x).getD (x.length + pre.length) false
      = g.op.eval (g.inputs.map fun i => ((pre ++ g :: post).foldl stp x).getD i false) := by
  have hlen := fold_length pre x
  simp only [List.foldl_append, List.foldl_cons]
  have hA : ∀ i, i < x.length + pre.length →
      (post.foldl stp (stp (pre.foldl stp x) g)).getD i false = (pre.foldl stp x).getD i false := by
    intro i hi
    rw [fold_prefix post _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ (by omega)
  have hm : (g.inputs.map fun i => (post.foldl stp (stp (pre.foldl stp x) g)).getD i false)
      = (g.inputs.map fun i => (pre.foldl stp x).getD i false) :=
    List.map_congr_left (fun i hi => hA i (hr i hi))
  rw [hm, fold_prefix post _ _ (by simp [stp]; omega), ← hlen]
  simp [stp, List.getD_eq_getElem?_getD]

def V (C : Circuit) (n w l : ℕ) : Bool :=
  (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false

def S (C : Circuit) (n w : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter (fun l => V C n w l = true)

theorem mem_S (C : Circuit) (n w l : ℕ) : l ∈ S C n w ↔ l < 2*n ∧ V C n w l = true := by
  simp [S]

theorem V_input (C : Circuit) (n w l : ℕ) (hw : w < 2*n) : V C n w l = decide (w = l) := by
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = C.gates.foldl stp (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := rfl
  unfold V
  rw [e, fold_prefix _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem V_gate (C : Circuit) (n j l a b : ℕ) (hj : j < C.gates.length)
    (hop : (C.gates[j]).op = GateOp.or) (hin : (C.gates[j]).inputs = [a, b])
    (ha : a < 2*n+j) (hb : b < 2*n+j) :
    V C n (2*n+j) l = (V C n a l || V C n b l) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hpl : (C.gates.take j).length = j := by
    rw [List.length_take]; omega
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = (C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1)).foldl stp
          (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := by
    rw [← hsplit]; rfl
  have h := fold_gate (C.gates.take j) (C.gates.drop (j+1)) (C.gates[j])
    (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
    (by
      intro i hi
      rw [hin] at hi
      simp only [List.length_ofFn, hpl]
      simp at hi
      omega)
  rw [← e] at h
  simp only [List.length_ofFn, hpl] at h
  unfold V
  rw [h, hop, hin]
  simp [GateOp.eval]

theorem S_input (C : Circuit) (n w : ℕ) (hw : w < 2*n) : S C n w = {w} := by
  ext l
  rw [mem_S, V_input C n w l hw, Finset.mem_singleton, decide_eq_true_iff]
  constructor
  · intro h; exact h.2.symm
  · intro h; subst h; exact ⟨hw, rfl⟩

def Good (C : Circuit) (n : ℕ) (level : ℕ → ℕ) : Prop :=
  (∀ w < 2*n, level w = 0) ∧
  ∀ j < C.gates.length, ∃ a b, a < 2*n+j ∧ b < 2*n+j ∧ level a < level (2*n+j) ∧
    level b < level (2*n+j) ∧ S C n (2*n+j) = S C n a ∪ S C n b

theorem card_le (C : Circuit) (n : ℕ) (level : ℕ → ℕ) (G : Good C n level) :
    ∀ w, w < 2*n+C.gates.length → (S C n w).card ≤ 2^(level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h : w < 2*n
    · rw [S_input C n w h, Finset.card_singleton]
      exact Nat.one_le_two_pow
    · obtain ⟨j, rfl⟩ : ∃ j, w = 2*n+j := ⟨w - 2*n, by omega⟩
      obtain ⟨a, b, ha, hb, la, lb, hS⟩ := G.2 j (by omega)
      have h1 := ih a ha (by omega)
      have h2 := ih b hb (by omega)
      obtain ⟨k, hk⟩ : ∃ k, level (2*n+j) = k+1 := ⟨level (2*n+j) - 1, by omega⟩
      have p1 : 2^(level a) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have p2 : 2^(level b) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have := Finset.card_union_le (S C n a) (S C n b)
      rw [hS, hk, pow_succ]
      omega

def Blocks (C : Circuit) (n u m : ℕ) (F : Finset ℕ) : Prop :=
  (∀ v ∈ F, v < 2*n+C.gates.length ∧ (S C n v).card = 2^m ∧ S C n v ⊆ S C n u) ∧
  (∀ l ∈ S C n u, ∃ v ∈ F, l ∈ S C n v) ∧
  (∀ v ∈ F, ∀ v' ∈ F, ∀ l, l ∈ S C n v → l ∈ S C n v' → v = v')

theorem blocks (C : Circuit) (n : ℕ) (level : ℕ → ℕ) (G : Good C n level) (m : ℕ) :
    ∀ k u, m ≤ k → u < 2*n+C.gates.length → level u ≤ k → (S C n u).card = 2^k →
      ∃ F, Blocks C n u m F := by
  intro k
  induction k with
  | zero =>
    intro u hm hu _ hc
    have : m = 0 := by omega
    subst this
    refine ⟨{u}, ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨hu, hc, Finset.Subset.refl _⟩
    · intro l hl
      exact ⟨u, Finset.mem_singleton_self _, hl⟩
    · intro v hv v' hv' l _ _
      rw [Finset.mem_singleton] at hv hv'
      rw [hv, hv']
  | succ k ih =>
    intro u hm hu hl hc
    by_cases hmk : m = k+1
    · refine ⟨{u}, ?_, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton] at hv
        subst hv
        rw [hmk]
        exact ⟨hu, hc, Finset.Subset.refl _⟩
      · intro l hl
        exact ⟨u, Finset.mem_singleton_self _, hl⟩
      · intro v hv v' hv' l _ _
        rw [Finset.mem_singleton] at hv hv'
        rw [hv, hv']
    have hu2 : ¬ u < 2*n := by
      intro h
      rw [S_input C n u h, Finset.card_singleton, pow_succ] at hc
      have : 1 ≤ 2^k := Nat.one_le_two_pow
      omega
    obtain ⟨j, rfl⟩ : ∃ j, u = 2*n+j := ⟨u - 2*n, by omega⟩
    obtain ⟨a, b, ha, hb, la, lb, hS⟩ := G.2 j (by omega)
    have h1 := card_le C n level G a (by omega)
    have h2 := card_le C n level G b (by omega)
    have p1 : 2^(level a) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
    have p2 : 2^(level b) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := Finset.card_union_add_card_inter (S C n a) (S C n b)
    rw [← hS, hc, pow_succ] at h3
    have ca : (S C n a).card = 2^k := by omega
    have cb : (S C n b).card = 2^k := by omega
    have ci : S C n a ∩ S C n b = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨Fa, A1, A2, A3⟩ := ih a (by omega) (by omega) (by omega) ca
    obtain ⟨Fb, B1, B2, B3⟩ := ih b (by omega) (by omega) (by omega) cb
    have disj : ∀ l, l ∈ S C n a → l ∈ S C n b → False := by
      intro l x y
      have : l ∈ S C n a ∩ S C n b := Finset.mem_inter.mpr ⟨x, y⟩
      rw [ci] at this
      simp at this
    refine ⟨Fa ∪ Fb, ?_, ?_, ?_⟩
    · intro v hv
      rw [hS]
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨(A1 v h).1, (A1 v h).2.1, (A1 v h).2.2.trans Finset.subset_union_left⟩
      · exact ⟨(B1 v h).1, (B1 v h).2.1, (B1 v h).2.2.trans Finset.subset_union_right⟩
    · intro l hl
      rw [hS] at hl
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨v, hv, x⟩ := A2 l h
        exact ⟨v, Finset.mem_union_left _ hv, x⟩
      · obtain ⟨v, hv, x⟩ := B2 l h
        exact ⟨v, Finset.mem_union_right _ hv, x⟩
    · intro v hv v' hv' l x y
      rcases Finset.mem_union.mp hv with h | h <;> rcases Finset.mem_union.mp hv' with h' | h'
      · exact A3 v h v' h' l x y
      · exact (disj l ((A1 v h).2.2 x) ((B1 v' h').2.2 y)).elim
      · exact (disj l ((A1 v' h').2.2 y) ((B1 v h).2.2 x)).elim
      · exact B3 v h v' h' l x y

theorem sum_levels : ∀ d a : ℕ,
    (∑ j ∈ Finset.Ico a (a+d), (2^(a+d+1-j) - 1)) + d + 4 = 2^(d+2) := by
  intro d
  induction d with
  | zero => intro a; simp
  | succ d ih =>
    intro a
    have h := ih (a+1)
    have e : a+1+d = a+(d+1) := by omega
    rw [e] at h
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a+(d+1))]
    have e2 : a+(d+1)+1-a = d+2 := by omega
    rw [e2]
    have : 1 ≤ 2^(d+2) := Nat.one_le_two_pow
    have e3 : 2^(d+1+2) = 2 * 2^(d+2) := by rw [pow_succ]; ring
    omega

theorem pure_arith (n t d K U q h j : ℕ) (hn : n = 2*t+1) (ht : t+1 = 2^h)
    (hd : d = 2^j) (hj : j < h) (hj1 : 1 ≤ j) (hq : q = h+1-j)
    (hU : U * (2*t) ≤ 2*n*(d-1)) (hK : n ≤ U + K*d) : n / d ≤ K := by
  have hd2 : 2 ≤ d := by
    rw [hd]
    calc 2 = 2^1 := rfl
      _ ≤ 2^j := Nat.pow_le_pow_right (by omega) hj1
  have hdt : d ≤ t := by
    have h1 : 2^j * 2 ≤ 2^h := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hU2 : U + 2 ≤ 2*d := by
    by_contra hc
    have h1 : (2*d-1) * t ≤ U * t := Nat.mul_le_mul_right t (by omega)
    have h2 : U * t ≤ n*(d-1) := by nlinarith
    obtain ⟨e, he⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
    have e1 : 2*d-1 = 2*e+1 := by omega
    have e2 : d-1 = e := by omega
    rw [e1] at h1
    rw [e2, hn] at h2
    nlinarith
  have hpow : 2^q * d = 2*t+2 := by
    rw [hd, hq, ← pow_add]
    have : h+1-j+j = h+1 := by omega
    rw [this, pow_succ]; omega
  have h3 : 2^q * d < (K+2) * d := by
    rw [hpow]
    nlinarith
  have h4 : 2^q < K+2 := Nat.lt_of_mul_lt_mul_right h3
  have h5 : n / d < 2^q := by
    rw [Nat.div_lt_iff_lt_mul (by omega), hpow]
    omega
  omega

end PEqualNP.Outside.L_lib_1825

open PEqualNP.Outside.L_lib_1825 in
theorem PEqualNP.Outside.L_lib_1825 : ∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h : Nat, 2 ≤ h → n+1 = 2^(h+1) →
  ∀ M C, fits M → makes M C → shallow C h →
    let on := fun (w l : Nat) => (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false
    let count := fun (g : Fin C.size) (b : Nat) =>
      (Finset.univ.filter (fun i : Fin n => on (2*n+g.val) (2*i.val+b) = true)).card
    n*h ≤ (Finset.univ.filter (fun g : Fin C.size => count g 1 = 1)).card ∧
    (∀ j : Nat, 1 ≤ j → j < h →
      n / 2^j ≤ (Finset.univ.filter (fun g : Fin C.size =>
        count g 1 = 0 ∧ count g 0 = 2^j)).card) ∧
    n*h+n ≤ C.size+h+2 := by
  intro n hn3 fits makes shallow h hh hn M C hf hm hs onw cnt
  obtain ⟨hrb, hor, hword⟩ := hm
  obtain ⟨level, hl0, hlev⟩ := hs
  have hsize : C.size = C.gates.length := rfl
  have G : Good C n level := by
    refine ⟨hl0, fun j hj => ?_⟩
    have hg : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    have ho := hor _ (List.getElem_mem hj)
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ho.2
    have hr := hrb j hj
    have hlv := (hlev j hj).2
    rw [hg, hab] at hr hlv
    have ha : a < 2*n+j := hr a (by simp)
    have hb : b < 2*n+j := hr b (by simp)
    refine ⟨a, b, ha, hb, hlv a (by simp), hlv b (by simp), ?_⟩
    ext l
    rw [Finset.mem_union, mem_S, mem_S, mem_S, V_gate C n j l a b hj ho.1 hab ha hb,
      Bool.or_eq_true]
    tauto
  have hlevh : ∀ w, w < 2*n+C.gates.length → level w ≤ h := by
    intro w hw
    by_cases hw2 : w < 2*n
    · rw [hl0 w hw2]; omega
    · have := (hlev (w - 2*n) (by omega)).1
      have e : 2*n+(w-2*n) = w := by omega
      rwa [e] at this
  obtain ⟨t, ht⟩ : ∃ t, t+1 = 2^h := ⟨2^h - 1, by
    have : 1 ≤ 2^h := Nat.one_le_two_pow
    omega⟩
  have hnt : n = 2*t+1 := by rw [pow_succ] at hn; omega
  have ht3 : 3 ≤ t := by
    have : 2^2 ≤ 2^h := Nat.pow_le_pow_right (by omega) hh
    omega
  -- words
  let lit : Fin n → Fin n → ℕ := fun i j => 2*j.val + (if j = i then 1 else 0)
  have lit_inj : ∀ i, Function.Injective (lit i) := by
    intro i x y e
    apply Fin.ext
    simp only [lit] at e
    split_ifs at e <;> omega
  choose W hW hWon using hword
  have hWS : ∀ b i, S C n (W b i) = (M b i).image (lit i) := by
    intro b i
    ext l
    rw [mem_S, Finset.mem_image]
    have key : ∀ hl : l < 2*n, V C n (W b i) l
        = decide (∃ j ∈ M b i, l = 2*j.val + (if j = i then 1 else 0)) := by
      intro hl
      have := hWon b i ⟨l, hl⟩
      have e : (fun h : Fin (2*n) => decide (h = ⟨l, hl⟩))
          = (fun h : Fin (2*n) => decide (h.val = l)) := by
        funext x
        simp [Fin.ext_iff]
      rw [e] at this
      exact this
    constructor
    · rintro ⟨hl, hv⟩
      rw [key hl, decide_eq_true_iff] at hv
      obtain ⟨j, hj, e⟩ := hv
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩
      have hl : l < 2*n := by
        have := j.isLt
        simp only [lit] at e
        split_ifs at e <;> omega
      refine ⟨hl, ?_⟩
      rw [key hl, decide_eq_true_iff]
      exact ⟨j, hj, e.symm⟩
  have hWc : ∀ b i, (S C n (W b i)).card = (M b i).card := by
    intro b i
    rw [hWS, Finset.card_image_of_injective _ (lit_inj i)]
  have hMle : ∀ b i, (M b i).card ≤ t+1 := by
    intro b i
    rw [← hWc, ht]
    exact (card_le C n level G _ (hW b i)).trans
      (Nat.pow_le_pow_right (by omega) (hlevh _ (hW b i)))
  have hpos : ∀ b i, i ∈ M b i := by
    intro b i
    by_contra hc
    have hsub : Finset.univ.erase i ⊆ M b i := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      cases b with
      | false =>
        obtain ⟨j, h1, h2, h3⟩ := hf i z hzi.symm
        by_cases e : j = i
        · exact (hc (e ▸ h1)).elim
        · have : j = z := by
            by_contra e2
            exact e (h3.mpr e2)
          exact this ▸ h1
      | true =>
        obtain ⟨j, h1, h2, h3⟩ := hf z i hzi
        by_cases e : j = i
        · exact (hc (e ▸ h2)).elim
        · have : j = z := by
            by_contra e2
            exact e2 (by
              by_contra e3
              exact e (by
                by_contra _
                exact e3 (h3.mpr e)))
          exact this ▸ h2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have := hMle b i
    omega
  let N : Bool → Fin n → Finset (Fin n) := fun b i => (M b i).erase i
  have hNle : ∀ b i, (N b i).card ≤ t := by
    intro b i
    simp only [N]
    rw [Finset.card_erase_of_mem (hpos b i)]
    have := hMle b i
    omega
  have hcover : ∀ i z : Fin n, i ≠ z → i ∈ N true z ∨ z ∈ N false i := by
    intro i z hiz
    obtain ⟨j, h1, h2, h3⟩ := hf i z hiz
    by_cases e : j = i
    · left
      exact Finset.mem_erase.mpr ⟨hiz, e ▸ h2⟩
    · right
      have : j = z := by
        by_contra e2
        exact e (h3.mpr e2)
      exact Finset.mem_erase.mpr ⟨hiz.symm, this ▸ h1⟩
  let d : Bool → Fin n → ℕ := fun b c => (Finset.univ.filter (fun i => c ∈ N b i)).card
  have hsum : ∀ b, (∑ c, d b c) = ∑ i, (N b i).card := by
    intro b
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
      (fun c i => c ∈ N b i)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_univ_mem] at this
    exact this
  have hsumle : ∀ b, (∑ c, d b c) ≤ ∑ _c : Fin n, t := by
    intro b
    rw [hsum]
    exact Finset.sum_le_sum (fun i _ => hNle b i)
  have herase : ∀ i : Fin n, (Finset.univ.erase i).card = 2*t := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hd1 : ∀ i, t ≤ d true i := by
    intro i
    have hsub : Finset.univ.erase i ⊆ N false i ∪ Finset.univ.filter (fun z => i ∈ N true z) := by
      intro z hz
      have hzi : z ≠ i := (Finset.mem_erase.mp hz).1
      rcases hcover i z hzi.symm with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_left _ h
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle false i
    simp only [d]
    omega
  have hd0 : ∀ z, t ≤ d false z := by
    intro z
    have hsub : Finset.univ.erase z ⊆ N true z ∪ Finset.univ.filter (fun i => z ∈ N false i) := by
      intro i hi
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      rcases hcover i z hiz with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [herase] at h1
    have := hNle true z
    simp only [d]
    omega
  have hNeq : ∀ b i, (N b i).card = t := by
    intro b i
    have hdb : ∀ c, t ≤ d b c := by
      cases b
      · exact hd0
      · exact hd1
    have h1 : (∑ _c : Fin n, t) ≤ ∑ c, d b c := Finset.sum_le_sum (fun c _ => hdb c)
    rw [hsum] at h1
    by_contra hc
    have : (∑ i, (N b i).card) < ∑ _c : Fin n, t :=
      Finset.sum_lt_sum (fun i _ => hNle b i)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hNle b i) hc⟩
    omega
  have hMeq : ∀ b i, (S C n (W b i)).card = 2^h := by
    intro b i
    have := hNeq b i
    simp only [N] at this
    rw [Finset.card_erase_of_mem (hpos b i)] at this
    have : 1 ≤ (M b i).card := Finset.card_pos.mpr ⟨i, hpos b i⟩
    rw [hWc]
    omega
  have hF : ∀ (m : ℕ), m ≤ h → ∀ b i, ∃ F, Blocks C n (W b i) m F := by
    intro m hm b i
    exact blocks C n level G m h (W b i) hm (hW b i) (hlevh _ (hW b i)) (hMeq b i)
  have hodd : ∀ b i, 2*i.val+1 ∈ S C n (W b i) := by
    intro b i
    rw [hWS]
    exact Finset.mem_image.mpr ⟨i, hpos b i, by simp [lit]⟩
  have honly : ∀ b (i c : Fin n), 2*c.val+1 ∈ S C n (W b i) → c = i := by
    intro b i c hc
    rw [hWS] at hc
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp hc
    simp only [lit] at e
    split_ifs at e with hji
    · rw [← hji]; apply Fin.ext; omega
    · omega
  have hcnt : ∀ (g : Fin C.size) (e : ℕ), e < 2 →
      cnt g e = (Finset.univ.filter (fun i : Fin n => 2*i.val+e ∈ S C n (2*n+g.val))).card := by
    intro g e he
    simp only [cnt]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [mem_S]
    have := i.isLt
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  have hcnt1 : ∀ (g : Fin C.size) b (i : Fin n), S C n (2*n+g.val) ⊆ S C n (W b i) →
      2*i.val+1 ∈ S C n (2*n+g.val) → cnt g 1 = 1 := by
    intro g b i hsub hi
    rw [hcnt g 1 (by omega), Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext c
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩
      exact honly b i c (hsub hc)
    · intro e
      subst e
      exact ⟨Finset.mem_univ _, hi⟩
  -- positive paths
  have hP1 : n*h ≤ (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1)).card := by
    have hch : ∀ p : Fin n × Fin h, ∃ g : Fin C.size, cnt g 1 = 1 ∧
        2*p.1.val+1 ∈ S C n (2*n+g.val) ∧ (S C n (2*n+g.val)).card = 2^(p.2.val+1) := by
      rintro ⟨i, m⟩
      obtain ⟨F, F1, F2, _⟩ := hF (m.val+1) m.isLt false i
      obtain ⟨v, hv, hiv⟩ := F2 _ (hodd false i)
      obtain ⟨v1, v2, v3⟩ := F1 v hv
      have hv2 : ¬ v < 2*n := by
        intro hlt
        rw [S_input C n v hlt, Finset.card_singleton, pow_succ] at v2
        have : 1 ≤ 2^m.val := Nat.one_le_two_pow
        omega
      have e : 2*n+(v-2*n) = v := by omega
      refine ⟨⟨v - 2*n, by omega⟩, ?_, ?_, ?_⟩
      · exact hcnt1 _ false i (by simp only [e]; exact v3) (by simp only [e]; exact hiv)
      · simp only [e]; exact hiv
      · simp only [e]; exact v2
    choose f f1 f2 f3 using hch
    have hinj : Function.Injective f := by
      intro p q e
      have hm : p.2 = q.2 := by
        have a := f3 p
        have b := f3 q
        rw [e, b] at a
        have := Nat.pow_right_injective (le_refl 2) a
        apply Fin.ext
        omega
      have hi : p.1 = q.1 := by
        have a := f1 p
        rw [hcnt _ 1 (by omega), Finset.card_eq_one] at a
        obtain ⟨x, hx⟩ := a
        have hp : p.1 ∈ ({x} : Finset (Fin n)) := by
          rw [← hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f2 p⟩
        have hq : q.1 ∈ ({x} : Finset (Fin n)) := by
          rw [← hx, e]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f2 q⟩
        rw [Finset.mem_singleton] at hp hq
        rw [hp, hq]
      exact Prod.ext hi hm
    have := Finset.card_le_card_of_injOn f (s := Finset.univ)
      (t := Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f1 p⟩) hinj.injOn
    simpa using this
  -- pure blocks
  have hP2 : ∀ j : Nat, 1 ≤ j → j < h →
      n / 2^j ≤ (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j)).card := by
    intro j hj1 hjh
    set P := Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j) with hP
    set E : Fin C.size → Finset (Fin n) := fun g =>
      Finset.univ.filter (fun c : Fin n => 2*c.val+0 ∈ S C n (2*n+g.val)) with hE
    set Cov := P.biUnion E with hCov
    have hCovle : Cov.card ≤ P.card * 2^j := by
      refine Finset.card_biUnion_le_card_mul _ _ _ (fun g hg => ?_)
      have := (Finset.mem_filter.mp hg).2.2
      rw [hcnt g 0 (by omega)] at this
      exact this.le
    set U := Finset.univ \ Cov with hUdef
    have hUC : n ≤ U.card + Cov.card := by
      have := Finset.card_sdiff_add_card (Finset.univ : Finset (Fin n)) Cov
      have h2 := Finset.card_le_card
        (Finset.subset_union_left (s₁ := (Finset.univ : Finset (Fin n))) (s₂ := Cov))
      rw [Finset.card_univ, Fintype.card_fin] at h2
      rw [hUdef]
      omega
    have hH : ∀ p : Bool × Fin n, ∃ H : Finset (Fin n), H.card ≤ 2^j - 1 ∧
        ∀ c ∈ U, c ∈ N p.1 p.2 → c ∈ H := by
      rintro ⟨b, i⟩
      obtain ⟨F, F1, F2, F3⟩ := hF j (by omega) b i
      obtain ⟨v, hv, hiv⟩ := F2 _ (hodd b i)
      obtain ⟨v1, v2, v3⟩ := F1 v hv
      refine ⟨Finset.univ.filter (fun c : Fin n => c ≠ i ∧ 2*c.val ∈ S C n v), ?_, ?_⟩
      · have hmap : (Finset.univ.filter (fun c : Fin n => c ≠ i ∧ 2*c.val ∈ S C n v)).card
            ≤ ((S C n v).erase (2*i.val+1)).card := by
          refine Finset.card_le_card_of_injOn (fun c : Fin n => 2*c.val) (fun c hc => ?_) ?_
          · have := (Finset.mem_filter.mp hc).2.2
            have ne : 2*c.val ≠ 2*i.val+1 := by omega
            exact Finset.mem_erase.mpr ⟨ne, this⟩
          · intro x _ y _ e
            apply Fin.ext
            simp only at e
            omega
        rw [Finset.card_erase_of_mem hiv, v2] at hmap
        exact hmap
      · intro c hcU hcN
        obtain ⟨hci, hcM⟩ := Finset.mem_erase.mp hcN
        have hcS : 2*c.val ∈ S C n (W b i) := by
          rw [hWS]
          exact Finset.mem_image.mpr ⟨c, hcM, by simp [lit, hci]⟩
        obtain ⟨u, hu, hcu⟩ := F2 _ hcS
        obtain ⟨u1, u2, u3⟩ := F1 u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, ?_⟩
        by_cases huv : u = v
        · rw [← huv]; exact hcu
        exfalso
        have hu2 : ¬ u < 2*n := by
          intro hlt
          rw [S_input C n u hlt, Finset.card_singleton] at u2
          have : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by omega) hj1
          omega
        have e : 2*n+(u-2*n) = u := by omega
        let g : Fin C.size := ⟨u - 2*n, by omega⟩
        have hge : 2*n+g.val = u := e
        have g1 : cnt g 1 = 0 := by
          rw [hcnt g 1 (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hx
          rw [hge] at hx
          have := honly b i x (u3 hx)
          subst this
          exact huv (F3 u hu v hv _ hx hiv)
        have g0 : cnt g 0 = 2^j := by
          rw [hcnt g 0 (by omega), hge, ← u2]
          refine Finset.card_bij (fun c _ => 2*c.val) (fun c hc => ?_) ?_ ?_
          · exact (Finset.mem_filter.mp hc).2
          · intro x _ y _ e
            apply Fin.ext
            omega
          · intro l hl
            have hlW := u3 hl
            rw [hWS] at hlW
            obtain ⟨y, _, ey⟩ := Finset.mem_image.mp hlW
            simp only [lit] at ey
            split_ifs at ey with hyi
            · exfalso
              subst hyi
              rw [← ey] at hl
              exact huv (F3 u hu v hv _ hl hiv)
            · have el : 2*y.val = l := by omega
              refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, el⟩
              rw [Nat.add_zero, el]
              exact hl
        have hgP : g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g1, g0⟩
        have hcCov : c ∈ Cov := by
          refine Finset.mem_biUnion.mpr ⟨g, hgP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [Nat.add_zero, hge]
          exact hcu
        exact (Finset.mem_sdiff.mp hcU).2 hcCov
    choose H hHc hHm using hH
    have hcount : U.card * (2*t) ≤ 2*n*(2^j-1) := by
      have h1 : ∀ c ∈ U, 2*t ≤ (Finset.univ.filter (fun p : Bool × Fin n => c ∈ H p)).card := by
        intro c hc
        let A := Finset.univ.filter (fun i => c ∈ N false i)
        let B := Finset.univ.filter (fun i => c ∈ N true i)
        have hsub : A.image (Prod.mk false) ∪ B.image (Prod.mk true)
            ⊆ Finset.univ.filter (fun p : Bool × Fin n => c ∈ H p) := by
          intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hp with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hHm _ c hc (Finset.mem_filter.mp hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
            exact hHm _ c hc (Finset.mem_filter.mp hi).2
        have hdis : Disjoint (A.image (Prod.mk false)) (B.image (Prod.mk true)) := by
          rw [Finset.disjoint_left]
          intro p hp hq
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨k, _, e⟩ := Finset.mem_image.mp hq
          simp at e
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdis,
          Finset.card_image_of_injective _ (Prod.mk_right_injective false),
          Finset.card_image_of_injective _ (Prod.mk_right_injective true)] at this
        have a : t ≤ A.card := hd0 c
        have b : t ≤ B.card := hd1 c
        omega
      have h2 := Finset.card_mul_le_card_mul (fun (c : Fin n) (p : Bool × Fin n) => c ∈ H p)
        (s := U) (t := Finset.univ) (m := 2*t) (n := 2^j-1)
        (fun c hc => h1 c hc)
        (fun p _ => by
          refine (Finset.card_le_card ?_).trans (hHc p)
          intro c hc
          exact (Finset.mem_filter.mp hc).2)
      simpa [Finset.card_univ, Fintype.card_prod] using h2
    exact pure_arith n t (2^j) P.card U.card (h+1-j) h j hnt ht rfl hjh hj1 rfl hcount
      (by omega)
  refine ⟨hP1, hP2, ?_⟩
  let Q : ℕ → Finset (Fin C.size) := fun j =>
    Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 0 ∧ cnt g 0 = 2^j)
  have hdisj : (↑(Finset.Ico 1 h) : Set ℕ).PairwiseDisjoint Q := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro g hx hy
    have a := (Finset.mem_filter.mp hx).2.2
    have b := (Finset.mem_filter.mp hy).2.2
    rw [a] at b
    exact hxy (Nat.pow_right_injective (le_refl 2) b)
  have hdis2 : Disjoint (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1))
      ((Finset.Ico 1 h).biUnion Q) := by
    rw [Finset.disjoint_left]
    intro g hg hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    have a := (Finset.mem_filter.mp hg).2
    have b := (Finset.mem_filter.mp hj).2.1
    omega
  have htot := Finset.card_le_univ
    (Finset.univ.filter (fun g : Fin C.size => cnt g 1 = 1) ∪ (Finset.Ico 1 h).biUnion Q)
  rw [Finset.card_union_of_disjoint hdis2, Finset.card_biUnion hdisj, Fintype.card_fin] at htot
  have hQ : (∑ j ∈ Finset.Ico 1 h, (2^(h+1-j) - 1)) ≤ ∑ j ∈ Finset.Ico 1 h, (Q j).card := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hj
    have e : n / 2^j = 2^(h+1-j) - 1 := by
      have hm : 2^(h+1-j) * 2^j = n+1 := by
        rw [← pow_add, hn]
        congr 1
        omega
      have p : 2 ≤ 2^j := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^j := Nat.pow_le_pow_right (by omega) a
      obtain ⟨q, hq⟩ : ∃ q, 2^(h+1-j) = q+1 := ⟨2^(h+1-j) - 1, by
        have : 1 ≤ 2^(h+1-j) := Nat.one_le_two_pow
        omega⟩
      rw [hq] at hm ⊢
      rw [Nat.add_sub_cancel]
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [← e]
    exact hP2 j a b
  have hs := sum_levels (h-1) 1
  have e1 : 1+(h-1) = h := by omega
  have e2 : h-1+2 = h+1 := by omega
  rw [e1, e2, ← hn] at hs
  omega
