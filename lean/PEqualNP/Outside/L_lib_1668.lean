import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1668

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) : ∀ L : List Bool,
    (gs.foldl stepW L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; simp
  | cons g gs ih =>
    intro L
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [stepW]
    omega

theorem fold_prefix (gs : List Gate) : ∀ (L : List Bool) (i : ℕ), i < L.length →
    (gs.foldl stepW L).getD i false = L.getD i false := by
  induction gs with
  | nil => intro L i _; rfl
  | cons g gs ih =>
    intro L i hi
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stepW]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem fold_gate (L : List Bool) (d : Gate) (gs : List Gate)
    (hR : ∀ j < gs.length, ∀ i ∈ (gs.getD j d).inputs, i < L.length + j)
    (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepW L).getD (L.length + j) false
      = (gs.getD j d).op.eval
          ((gs.getD j d).inputs.map fun i => (gs.foldl stepW L).getD i false) := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hg : gs.getD j d = gs[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hlen : ((gs.take j).foldl stepW L).length = L.length + j := by
    rw [fold_length, List.length_take]; omega
  have hF : gs.foldl stepW L
      = (gs.drop (j + 1)).foldl stepW (stepW ((gs.take j).foldl stepW L) gs[j]) := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hlow : ∀ i < L.length + j,
      (gs.foldl stepW L).getD i false = ((gs.take j).foldl stepW L).getD i false := by
    intro i hi
    rw [hF, fold_prefix _ _ i (by simp [stepW, hlen]; omega)]
    exact List.getD_append _ _ _ _ (by omega)
  have htop : (gs.foldl stepW L).getD (L.length + j) false
      = gs[j].op.eval (gs[j].inputs.map fun i => ((gs.take j).foldl stepW L).getD i false) := by
    rw [hF, fold_prefix _ _ _ (by simp [stepW, hlen])]
    rw [← hlen]
    simp [stepW, List.getD_eq_getElem?_getD]
  rw [htop, hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (hlow i (hR j hj i (by rw [hg]; exact hi))).symm

def val (C : Circuit) (x : List Bool) (w : ℕ) : Bool := (C.wires x).getD w false

theorem val_input (C : Circuit) (x : List Bool) (w : ℕ) (h : w < x.length) :
    val C x w = x.getD w false :=
  fold_prefix C.gates x w h

theorem val_ge (C : Circuit) (x : List Bool) (w : ℕ) (h : x.length + C.size ≤ w) :
    val C x w = false := by
  have hl : (C.wires x).length = x.length + C.size := fold_length C.gates x
  unfold val
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem val_gate (C : Circuit) (x : List Bool) (N : ℕ) (hx : x.length = N)
    (hR : ReadsBack N C) (j : ℕ) (hj : j < C.size) :
    val C x (N + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (val C x)) := by
  subst hx
  exact fold_gate x ⟨GateOp.or, []⟩ C.gates hR j hj

theorem or_two (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  simp [GateOp.eval]

theorem and_two (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  simp [GateOp.eval]

theorem one_length {m n : ℕ} (u : Fin m) (v : Fin n) :
    (PEqualNP.Represents.oneEach u v).length = m + n := by
  simp [PEqualNP.Represents.oneEach]

theorem one_getD {m n : ℕ} (u : Fin m) (v : Fin n) (w : Fin (m + n)) :
    (PEqualNP.Represents.oneEach u v).getD w.val false = true
      ↔ (w = Fin.castAdd n u ∨ w = Fin.natAdd m v) := by
  unfold PEqualNP.Represents.oneEach
  rw [Fin.ext_iff, Fin.ext_iff]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  have hw := w.isLt
  have hu := u.isLt
  by_cases h : w.val < m
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h, Fin.ext_iff]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have h2 : w.val - m < n := by omega
    simp [List.getD_eq_getElem?_getD, h2, Fin.ext_iff]
    omega

def hit {m n : ℕ} (S : Finset (Fin (m + n))) (e : Fin m × Fin n) : Prop :=
  Fin.castAdd n e.1 ∈ S ∨ Fin.natAdd m e.2 ∈ S

-- The circuit built from two vertex sets per product.
def gf (N k : ℕ) (w : ℕ → ℕ) (U : ℕ → ℕ → Bool) (j : ℕ) : Gate :=
  if j < 2 * k * (N + 1) then
    if j % (N + 1) = 0 then ⟨GateOp.or, [w (j / (N + 1)), w (j / (N + 1))]⟩
    else ⟨GateOp.or, [N + j - 1,
      if U (j / (N + 1)) (j % (N + 1) - 1) = true then j % (N + 1) - 1 else N + j - 1]⟩
  else if j < 2 * k * (N + 1) + k then
    ⟨GateOp.and, [N + (2 * (j - 2 * k * (N + 1))) * (N + 1) + N,
      N + (2 * (j - 2 * k * (N + 1)) + 1) * (N + 1) + N]⟩
  else if j - (2 * k * (N + 1) + k) = 0 then
    ⟨GateOp.or, [N + 2 * k * (N + 1), N + 2 * k * (N + 1)]⟩
  else ⟨GateOp.or, [N + j - 1, N + 2 * k * (N + 1) + (j - (2 * k * (N + 1) + k))]⟩

def circ (N k : ℕ) (w : ℕ → ℕ) (U : ℕ → ℕ → Bool) : Circuit :=
  ⟨(List.range (2 * k * (N + 1) + k + k)).map (gf N k w U),
    N + (2 * k * (N + 1) + k + (k - 1))⟩

theorem circ_size (N k : ℕ) (w : ℕ → ℕ) (U : ℕ → ℕ → Bool) :
    (circ N k w U).size = 2 * k * (N + 1) + k + k := by
  simp [circ, Circuit.size]

theorem circ_gate (N k : ℕ) (w : ℕ → ℕ) (U : ℕ → ℕ → Bool) (j : ℕ)
    (hj : j < 2 * k * (N + 1) + k + k) : gateAt (circ N k w U) j = gf N k w U j := by
  simp [gateAt, circ, List.getD_eq_getElem?_getD, hj]

theorem chain_lt (N k c t : ℕ) (hc : c < 2 * k) (ht : t ≤ N) :
    c * (N + 1) + t < 2 * k * (N + 1) := by
  have h : (c + 1) * (N + 1) ≤ 2 * k * (N + 1) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem chain_dm (N c t : ℕ) (ht : t ≤ N) :
    (c * (N + 1) + t) / (N + 1) = c ∧ (c * (N + 1) + t) % (N + 1) = t := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem circ_reads (N k : ℕ) (w : ℕ → ℕ) (U : ℕ → ℕ → Bool) (hw : ∀ c, w c < N) :
    ∀ j < 2 * k * (N + 1) + k + k,
      (gf N k w U j).inputs.length = 2 ∧
      (if j < 2 * k * (N + 1) then (gf N k w U j).op = GateOp.or
       else if j < 2 * k * (N + 1) + k then (gf N k w U j).op = GateOp.and ∧
         ∀ i ∈ (gf N k w U j).inputs, i < N + 2 * k * (N + 1)
       else (gf N k w U j).op = GateOp.or ∧
         ∀ i ∈ (gf N k w U j).inputs, N + 2 * k * (N + 1) ≤ i) ∧
      ∀ i ∈ (gf N k w U j).inputs, i < N + j := by
  intro j hj
  by_cases h1 : j < 2 * k * (N + 1)
  · rw [if_pos h1]
    unfold gf
    rw [if_pos h1]
    by_cases h2 : j % (N + 1) = 0
    · rw [if_pos h2]
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      simp at hi
      have := hw (j / (N + 1))
      omega
    · rw [if_neg h2]
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      have hm : j % (N + 1) ≤ j := Nat.mod_le _ _
      have hm2 : j % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
      simp at hi
      rcases hi with hi | hi
      · omega
      · split at hi <;> omega
  · rw [if_neg h1]
    unfold gf
    rw [if_neg h1]
    by_cases h2 : j < 2 * k * (N + 1) + k
    · rw [if_pos h2, if_pos h2]
      have ha : 2 * (j - 2 * k * (N + 1)) < 2 * k := by omega
      have hb : 2 * (j - 2 * k * (N + 1)) + 1 < 2 * k := by omega
      have e1 := chain_lt N k _ N ha le_rfl
      have e2 := chain_lt N k _ N hb le_rfl
      refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : j - (2 * k * (N + 1) + k) = 0
      · rw [if_pos h3]
        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          omega
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          omega
      · rw [if_neg h3]
        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          omega
        · intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          omega

theorem build (m n k : ℕ) (hk : 0 < k) (S T : Fin k → Finset (Fin (m + n)))
    (hS : ∀ a, (S a).Nonempty) (hT : ∀ a, (T a).Nonempty) :
    ∃ (C : Circuit) (p q : ℕ),
      0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
      m+n+p ≤ C.output ∧ C.output < m+n+C.size ∧
      ReadsBack (m+n) C ∧
      (∀ j < C.size,
        let g := gateAt C j
        g.inputs.length = 2 ∧
        (if j < p then g.op = GateOp.or
         else if j < p+q then g.op = GateOp.and ∧
           ∀ w ∈ g.inputs, w < m+n+p
         else g.op = GateOp.or ∧
           ∀ w ∈ g.inputs, m+n+p ≤ w)) ∧
      ∀ (u : Fin m) (v : Fin n), C.eval (PEqualNP.Represents.oneEach u v) = true ↔
        ∃ a : Fin k, hit (S a) (u, v) ∧ hit (T a) (u, v) := by
  let N := m + n
  let V : ℕ → Finset (Fin (m + n)) := fun c =>
    if c % 2 = 0 then S ⟨(c / 2) % k, Nat.mod_lt _ hk⟩ else T ⟨(c / 2) % k, Nat.mod_lt _ hk⟩
  have hV : ∀ c, (V c).Nonempty := by
    intro c
    simp only [V]
    split
    · exact hS _
    · exact hT _
  let w : ℕ → ℕ := fun c => (hV c).choose.val
  let U : ℕ → ℕ → Bool := fun c v => decide (∃ h : v < m + n, (⟨v, h⟩ : Fin (m+n)) ∈ V c)
  have hw : ∀ c, w c < N := fun c => (hV c).choose.isLt
  have hsz : (circ N k w U).size = 2 * k * (N + 1) + k + k := circ_size N k w U
  have hR : ReadsBack N (circ N k w U) := by
    intro j hj i hi
    have hj' : j < 2 * k * (N + 1) + k + k := by
      rw [← hsz]; exact hj
    rw [circ_gate N k w U j hj'] at hi
    exact (circ_reads N k w U hw j hj').2.2 i hi
  refine ⟨circ N k w U, 2 * k * (N + 1), k, hk, le_rfl, by omega, ?_, ?_, hR, ?_, ?_⟩
  · show N + 2 * k * (N + 1) ≤ N + (2 * k * (N + 1) + k + (k - 1))
    omega
  · show N + (2 * k * (N + 1) + k + (k - 1)) < N + (circ N k w U).size
    omega
  · intro j hj
    have hj' : j < 2 * k * (N + 1) + k + k := by omega
    simp only [circ_gate N k w U j hj']
    exact ⟨(circ_reads N k w U hw j hj').1, (circ_reads N k w U hw j hj').2.1⟩
  · intro u v
    let C := circ N k w U
    let x := PEqualNP.Represents.oneEach u v
    have hx : x.length = N := one_length u v
    have hgate : ∀ j < 2 * k * (N + 1) + k + k,
        val C x (N + j) = (gf N k w U j).op.eval ((gf N k w U j).inputs.map (val C x)) := by
      intro j hj
      rw [val_gate C x N hx hR j (by show j < (circ N k w U).size; omega),
        circ_gate N k w U j hj]
    have hin : ∀ z : Fin (m + n), val C x z.val = true
        ↔ (z = Fin.castAdd n u ∨ z = Fin.natAdd m v) := by
      intro z
      rw [val_input C x z.val (by rw [hx]; exact z.isLt)]
      exact one_getD u v z
    have hchain : ∀ c < 2 * k, ∀ t ≤ N, (val C x (N + (c * (N + 1) + t)) = true ↔
        (val C x (w c) = true ∨ ∃ z < t, U c z = true ∧ val C x z = true)) := by
      intro c hc t
      induction t with
      | zero =>
        intro _
        have hlt := chain_lt N k c 0 hc (Nat.zero_le _)
        have hdm := chain_dm N c 0 (Nat.zero_le _)
        rw [hgate _ (by omega)]
        unfold gf
        rw [if_pos hlt, if_pos hdm.2, hdm.1]
        simp [or_two]
      | succ t ih =>
        intro ht
        have hlt := chain_lt N k c (t+1) hc ht
        have hdm := chain_dm N c (t+1) ht
        rw [hgate _ (by omega)]
        unfold gf
        rw [if_pos hlt, if_neg (by omega), hdm.1, hdm.2]
        have e1 : N + (c * (N + 1) + (t + 1)) - 1 = N + (c * (N + 1) + t) := by omega
        have e2 : t + 1 - 1 = t := by omega
        rw [e1, e2]
        simp only [List.map_cons, List.map_nil, or_two, Bool.or_eq_true]
        have ih' := ih (by omega)
        by_cases hU : U c t = true
        · rw [if_pos hU, ih']
          constructor
          · rintro ((h | ⟨z, hz, h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨z, by omega, h⟩
            · exact Or.inr ⟨t, by omega, hU, h⟩
          · rintro (h | ⟨z, hz, h⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hzt : z = t
              · subst hzt; exact Or.inr h.2
              · exact Or.inl (Or.inr ⟨z, by omega, h⟩)
        · rw [if_neg hU, or_self, ih']
          constructor
          · rintro (h | ⟨z, hz, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨z, by omega, h⟩
          · rintro (h | ⟨z, hz, h⟩)
            · exact Or.inl h
            · by_cases hzt : z = t
              · subst hzt; exact absurd h.1 hU
              · exact Or.inr ⟨z, by omega, h⟩
    have hend : ∀ c < 2 * k, (val C x (N + c * (N + 1) + N) = true ↔ hit (V c) (u, v)) := by
      intro c hc
      have e : N + c * (N + 1) + N = N + (c * (N + 1) + N) := by omega
      rw [e, hchain c hc N le_rfl]
      have key : ∀ z : Fin (m + n), z ∈ V c → val C x z.val = true → hit (V c) (u, v) := by
        intro z hz h
        rcases (hin z).mp h with h' | h'
        · exact Or.inl (h' ▸ hz)
        · exact Or.inr (h' ▸ hz)
      constructor
      · rintro (h | ⟨z, hz, hU, h⟩)
        · exact key _ (hV c).choose_spec h
        · obtain ⟨hz', hmem⟩ := of_decide_eq_true hU
          exact key ⟨z, hz'⟩ hmem h
      · intro h
        have go : ∀ z : Fin (m + n), z ∈ V c → (z = Fin.castAdd n u ∨ z = Fin.natAdd m v) →
            ∃ z < N, U c z = true ∧ val C x z = true := by
          intro z hz hz2
          exact ⟨z.val, z.isLt, decide_eq_true ⟨z.isLt, hz⟩, (hin z).mpr hz2⟩
        rcases h with h | h
        · exact Or.inr (go _ h (Or.inl rfl))
        · exact Or.inr (go _ h (Or.inr rfl))
    have hand : ∀ a : Fin k, (val C x (N + (2 * k * (N + 1) + a.val)) = true ↔
        hit (S a) (u, v) ∧ hit (T a) (u, v)) := by
      intro a
      have ha := a.isLt
      rw [hgate _ (by omega)]
      unfold gf
      rw [if_neg (by omega), if_pos (by omega)]
      have e : 2 * k * (N + 1) + a.val - 2 * k * (N + 1) = a.val := by omega
      rw [e]
      simp only [List.map_cons, List.map_nil, and_two, Bool.and_eq_true]
      rw [hend (2 * a.val) (by omega), hend (2 * a.val + 1) (by omega)]
      have v1 : V (2 * a.val) = S a := by
        simp only [V]
        rw [if_pos (by omega)]
        congr 1
        apply Fin.ext
        show (2 * a.val / 2) % k = a.val
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mod_eq_of_lt ha]
      have v2 : V (2 * a.val + 1) = T a := by
        simp only [V]
        rw [if_neg (by omega)]
        congr 1
        apply Fin.ext
        show ((2 * a.val + 1) / 2) % k = a.val
        have : (2 * a.val + 1) / 2 = a.val := by omega
        rw [this, Nat.mod_eq_of_lt ha]
      rw [v1, v2]
    have htop : ∀ i < k, (val C x (N + (2 * k * (N + 1) + k + i)) = true ↔
        ∃ a ≤ i, val C x (N + (2 * k * (N + 1) + a)) = true) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [hgate _ (by omega)]
        unfold gf
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp only [List.map_cons, List.map_nil, or_two, Bool.or_self]
        constructor
        · intro h
          exact ⟨0, le_rfl, h⟩
        · rintro ⟨a, ha, h⟩
          obtain rfl : a = 0 := by omega
          exact h
      | succ i ih =>
        intro hi
        rw [hgate _ (by omega)]
        unfold gf
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have e1 : N + (2 * k * (N + 1) + k + (i + 1)) - 1 = N + (2 * k * (N + 1) + k + i) := by
          omega
        have e2 : N + 2 * k * (N + 1) + (2 * k * (N + 1) + k + (i + 1) - (2 * k * (N + 1) + k))
            = N + (2 * k * (N + 1) + (i + 1)) := by omega
        rw [e1, e2]
        simp only [List.map_cons, List.map_nil, or_two, Bool.or_eq_true]
        rw [ih (by omega)]
        constructor
        · rintro (⟨a, ha, h⟩ | h)
          · exact ⟨a, by omega, h⟩
          · exact ⟨i + 1, le_rfl, h⟩
        · rintro ⟨a, ha, h⟩
          by_cases hai : a = i + 1
          · subst hai; exact Or.inr h
          · exact Or.inl ⟨a, by omega, h⟩
    show val C x (N + (2 * k * (N + 1) + k + (k - 1))) = true ↔ _
    rw [htop (k - 1) (by omega)]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, by omega⟩, (hand ⟨a, by omega⟩).mp h⟩
    · rintro ⟨a, h⟩
      have := a.isLt
      exact ⟨a.val, by omega, (hand a).mpr h⟩

end PEqualNP.Outside.L_lib_1668

open PEqualNP.Outside.L_lib_1668 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_lib_1668 :
    let layer := fun (m n k : Nat) (P Z : Finset (Fin m × Fin n)) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    m+n+p ≤ C.output ∧ C.output < m+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < m+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, m+n+p ≤ w)) ∧
    (∀ e ∈ P, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = true) ∧
    ∀ e ∈ Z, C.eval (PEqualNP.Represents.oneEach e.1 e.2) = false
∀ (m n k : Nat) (P Z : Finset (Fin m × Fin n)), 0 < k → P.Nonempty → Disjoint P Z →
  (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
  let H := P.filter (fun e =>
    (∃ j : Fin n, (e.1,j) ∈ Z) ∧ (∃ i : Fin m, (i,e.2) ∈ Z))
  layer m n k P Z ↔ ∃ color : (Fin m × Fin n) → Fin (2*k),
    ∀ e ∈ H, ∀ f ∈ H, (e.1,f.2) ∈ Z ∨ (f.1,e.2) ∈ Z → color e ≠ color f := by
  intro layer m n k P Z hk hP hdis hmat H
  simp only [layer]
  constructor
  · rintro ⟨C, p, q, hq, hqk, hpq, hout, hout2, hR, hgates, hPt, hZf⟩
    have hlen : ∀ e : Fin m × Fin n,
        (PEqualNP.Represents.oneEach e.1 e.2).length = m + n := fun e => one_length _ _
    -- lower layer wires are ORs of vertex sets
    have hlow : ∀ w < m + n + p, ∃ S : Finset (Fin (m + n)), ∀ e : Fin m × Fin n,
        (val C (PEqualNP.Represents.oneEach e.1 e.2) w = true ↔ hit S e) := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw
        by_cases h : w < m + n
        · refine ⟨{⟨w, h⟩}, fun e => ?_⟩
          rw [val_input C _ w (by rw [hlen]; exact h), one_getD e.1 e.2 ⟨w, h⟩]
          unfold hit
          rw [Finset.mem_singleton, Finset.mem_singleton, eq_comm (a := Fin.castAdd n e.1),
            eq_comm (a := Fin.natAdd m e.2)]
        · obtain ⟨j, rfl⟩ : ∃ j, w = m + n + j := ⟨w - (m + n), by omega⟩
          have hj : j < C.size := by omega
          have hg := hgates j hj
          skip
          rw [if_pos (by omega : j < p)] at hg
          obtain ⟨hl, hop⟩ := hg
          obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
          have ha : a < m + n + j := hR j hj a (by rw [hab]; simp)
          have hb : b < m + n + j := hR j hj b (by rw [hab]; simp)
          obtain ⟨Sa, hSa⟩ := ih a ha (by omega)
          obtain ⟨Sb, hSb⟩ := ih b hb (by omega)
          refine ⟨Sa ∪ Sb, fun e => ?_⟩
          rw [val_gate C _ (m+n) (hlen e) hR j hj, hop, hab]
          simp only [List.map_cons, List.map_nil, or_two, Bool.or_eq_true]
          rw [hSa e, hSb e]
          unfold hit
          simp only [Finset.mem_union]
          tauto
    -- a true upper wire is witnessed by a product that feeds it
    have hup : ∀ w, m + n + p ≤ w → ∀ e : Fin m × Fin n,
        val C (PEqualNP.Represents.oneEach e.1 e.2) w = true →
        ∃ j, p ≤ j ∧ j < p + q ∧
          val C (PEqualNP.Represents.oneEach e.1 e.2) (m + n + j) = true ∧
          ∀ f : Fin m × Fin n, val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j) = true →
            val C (PEqualNP.Represents.oneEach f.1 f.2) w = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw e he
        by_cases hbig : m + n + C.size ≤ w
        · rw [val_ge C _ w (by rw [hlen]; exact hbig)] at he
          exact absurd he (by simp)
        · obtain ⟨j, rfl⟩ : ∃ j, w = m + n + j := ⟨w - (m + n), by omega⟩
          have hj : j < C.size := by omega
          by_cases h2 : j < p + q
          · exact ⟨j, by omega, h2, he, fun f hf => hf⟩
          · have hg := hgates j hj
            skip
            rw [if_neg (by omega : ¬ j < p), if_neg h2] at hg
            obtain ⟨hl, hop, hin⟩ := hg
            obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
            have hform : ∀ f : Fin m × Fin n,
                val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j)
                  = (val C (PEqualNP.Represents.oneEach f.1 f.2) a ||
                     val C (PEqualNP.Represents.oneEach f.1 f.2) b) := by
              intro f
              rw [val_gate C _ (m+n) (hlen f) hR j hj, hop, hab]
              simp only [List.map_cons, List.map_nil, or_two]
            rw [hform e, Bool.or_eq_true] at he
            have key : ∀ i ∈ (gateAt C j).inputs,
                val C (PEqualNP.Represents.oneEach e.1 e.2) i = true →
                (∀ f : Fin m × Fin n, val C (PEqualNP.Represents.oneEach f.1 f.2) i = true →
                  val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j) = true) →
                ∃ j', p ≤ j' ∧ j' < p + q ∧
                  val C (PEqualNP.Represents.oneEach e.1 e.2) (m + n + j') = true ∧
                  ∀ f : Fin m × Fin n,
                    val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j') = true →
                    val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j) = true := by
              intro i hi hie himp
              obtain ⟨j', h1, h3, h4, h5⟩ := ih i (hR j hj i hi) (hin i hi) e hie
              exact ⟨j', h1, h3, h4, fun f hf => himp f (h5 f hf)⟩
            rcases he with he | he
            · exact key a (by rw [hab]; simp) he (fun f hf => by rw [hform f, hf]; rfl)
            · exact key b (by rw [hab]; simp) he
                (fun f hf => by rw [hform f, hf, Bool.or_true])
    have hcol2 : ∀ e : Fin m × Fin n, ∃ c : Fin (2*k), e ∈ H →
        ∃ j, ∃ b : Bool, c.val = 2 * (j - p) + (if b then 1 else 0) ∧ p ≤ j ∧ j < p + q ∧
          ∀ a1 a2, (gateAt C j).inputs = [a1, a2] →
            ∃ S T : Finset (Fin (m+n)),
              (∀ f : Fin m × Fin n,
                (val C (PEqualNP.Represents.oneEach f.1 f.2) a1 = true ↔ hit S f)) ∧
              (∀ f : Fin m × Fin n,
                (val C (PEqualNP.Represents.oneEach f.1 f.2) a2 = true ↔ hit T f)) ∧
              (∀ f : Fin m × Fin n, hit S f → hit T f → f ∉ Z) ∧
              (if b then Fin.castAdd n e.1 ∈ T ∧ Fin.natAdd m e.2 ∈ S
                else Fin.castAdd n e.1 ∈ S ∧ Fin.natAdd m e.2 ∈ T) := by
      intro e
      by_cases he : e ∈ H
      swap
      · exact ⟨⟨0, by omega⟩, fun h => absurd h he⟩
      obtain ⟨heP, ⟨z, hz⟩, ⟨y, hy⟩⟩ := Finset.mem_filter.mp he
      have htrue : val C (PEqualNP.Represents.oneEach e.1 e.2) C.output = true := hPt e heP
      obtain ⟨j, h1, h2, h3, h4⟩ := hup C.output hout e htrue
      have hj : j < C.size := by omega
      have hg := hgates j hj
      skip
      rw [if_neg (by omega : ¬ j < p), if_pos h2] at hg
      obtain ⟨hl, hop, hin⟩ := hg
      obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
      obtain ⟨S, hS⟩ := hlow a (hin a (by rw [hab]; simp))
      obtain ⟨T, hT⟩ := hlow b (hin b (by rw [hab]; simp))
      have hform : ∀ f : Fin m × Fin n,
          (val C (PEqualNP.Represents.oneEach f.1 f.2) (m + n + j) = true
            ↔ hit S f ∧ hit T f) := by
        intro f
        rw [val_gate C _ (m+n) (hlen f) hR j hj, hop, hab]
        simp only [List.map_cons, List.map_nil, and_two, Bool.and_eq_true]
        rw [hS f, hT f]
      have hzero : ∀ f : Fin m × Fin n, hit S f → hit T f → f ∉ Z := by
        intro f hfS hfT hfZ
        have h5 : C.eval (PEqualNP.Represents.oneEach f.1 f.2) = true :=
          h4 f ((hform f).mpr ⟨hfS, hfT⟩)
        rw [hZf f hfZ] at h5
        exact absurd h5 (by simp)
      have hrow : Fin.castAdd n e.1 ∈ S → Fin.castAdd n e.1 ∈ T → False :=
        fun hs ht => hzero (e.1, z) (Or.inl hs) (Or.inl ht) hz
      have hcolm : Fin.natAdd m e.2 ∈ S → Fin.natAdd m e.2 ∈ T → False :=
        fun hs ht => hzero (y, e.2) (Or.inr hs) (Or.inr ht) hy
      obtain ⟨hs, ht⟩ := (hform e).mp h3
      have hor : (Fin.castAdd n e.1 ∈ S ∧ Fin.natAdd m e.2 ∈ T) ∨
          (Fin.castAdd n e.1 ∈ T ∧ Fin.natAdd m e.2 ∈ S) := by
        rcases hs with hs | hs <;> rcases ht with ht | ht
        · exact (hrow hs ht).elim
        · exact Or.inl ⟨hs, ht⟩
        · exact Or.inr ⟨ht, hs⟩
        · exact (hcolm hs ht).elim
      have pack : ∀ a1 a2, (gateAt C j).inputs = [a1, a2] → a1 = a ∧ a2 = b := by
        intro a1 a2 h
        rw [hab] at h
        simp only [List.cons.injEq, and_true] at h
        exact ⟨h.1.symm, h.2.symm⟩
      rcases hor with h | h
      · refine ⟨⟨2 * (j - p), by omega⟩, fun _ => ⟨j, false, by simp, h1, h2, ?_⟩⟩
        intro a1 a2 h12
        obtain ⟨rfl, rfl⟩ := pack a1 a2 h12
        exact ⟨S, T, hS, hT, hzero, by simpa using h⟩
      · refine ⟨⟨2 * (j - p) + 1, by omega⟩, fun _ => ⟨j, true, by simp, h1, h2, ?_⟩⟩
        intro a1 a2 h12
        obtain ⟨rfl, rfl⟩ := pack a1 a2 h12
        exact ⟨S, T, hS, hT, hzero, by simpa using h⟩
    choose color2 hcolor2 using hcol2
    refine ⟨color2, fun e he f hf hz heq => ?_⟩
    obtain ⟨j, b, hc, hpj, hjq, hsp⟩ := hcolor2 e he
    obtain ⟨j', b', hc', hpj', _, hsp'⟩ := hcolor2 f hf
    have hv : (color2 e).val = (color2 f).val := by rw [heq]
    have hbb : b = b' ∧ j = j' := by
      rw [hc, hc'] at hv
      cases b <;> cases b' <;> simp at hv ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := hbb
    have hg := hgates j (by omega)
    skip
    obtain ⟨a1, a2, h12⟩ := List.length_eq_two.mp hg.1
    obtain ⟨S, T, hS, hT, hzero, hmem⟩ := hsp a1 a2 h12
    obtain ⟨S', T', hS', hT', _, hmem'⟩ := hsp' a1 a2 h12
    have trS : ∀ g : Fin m × Fin n, hit S' g → hit S g :=
      fun g h => (hS g).mp ((hS' g).mpr h)
    have trT : ∀ g : Fin m × Fin n, hit T' g → hit T g :=
      fun g h => (hT g).mp ((hT' g).mpr h)
    cases b
    · simp only [Bool.false_eq_true, if_false] at hmem hmem'
      rcases hz with hz | hz
      · exact hzero (e.1, f.2) (Or.inl hmem.1) (trT (e.1, f.2) (Or.inr hmem'.2)) hz
      · exact hzero (f.1, e.2) (trS (f.1, e.2) (Or.inl hmem'.1)) (Or.inr hmem.2) hz
    · simp only [if_true] at hmem hmem'
      rcases hz with hz | hz
      · exact hzero (e.1, f.2) (trS (e.1, f.2) (Or.inr hmem'.2)) (Or.inl hmem.1) hz
      · exact hzero (f.1, e.2) (Or.inr hmem.2) (trT (f.1, e.2) (Or.inl hmem'.1)) hz
  · rintro ⟨color, hcolor⟩
    classical
    let safeL : Finset (Fin m) := Finset.univ.filter (fun i => ∀ j, (i, j) ∉ Z)
    let safeR : Finset (Fin n) := Finset.univ.filter (fun j => ∀ i, (i, j) ∉ Z)
    let safe : Finset (Fin (m+n)) := (P.image Prod.fst ∩ safeL).image (Fin.castAdd n)
      ∪ (P.image Prod.snd ∩ safeR).image (Fin.natAdd m)
    let name : Bool → Fin m × Fin n → Fin (m+n) := fun b e =>
      if b then Fin.natAdd m e.2 else Fin.castAdd n e.1
    -- the side b collects the left names of colours of parity b and the right names of the other
    let side : ℕ → ℕ → Finset (Fin (m+n)) := fun a s =>
      (H.filter (fun e => (color e).val = 2 * a)).image (name (decide (s = 1)))
      ∪ (H.filter (fun e => (color e).val = 2 * a + 1)).image (name (decide (s = 0)))
      ∪ (if a = 0 then safe else ∅)
    have hne : ∀ a, (side a 0).Nonempty → (side a 1).Nonempty := by
      intro a ⟨v, hv⟩
      simp only [side, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hv
      rcases hv with (⟨e, he, _⟩ | ⟨e, he, _⟩) | hv
      · exact ⟨name (decide ((1:ℕ) = 1)) e, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr he)))⟩
      · exact ⟨name (decide ((1:ℕ) = 0)) e, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr he)))⟩
      · exact ⟨v, Finset.mem_union_right _ hv⟩
    have hPhit : ∀ e ∈ P, ∃ a < k, hit (side a 0) e ∧ hit (side a 1) e := by
      intro e he
      by_cases hH : e ∈ H
      · have hc := (color e).isLt
        refine ⟨(color e).val / 2, by omega, ?_⟩
        have hcase : (color e).val = 2 * ((color e).val / 2) ∨
            (color e).val = 2 * ((color e).val / 2) + 1 := by omega
        rcases hcase with h | h
        · have hm : ∀ s : ℕ, name (decide (s = 1)) e ∈ side ((color e).val / 2) s := by
            intro s
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hH, h⟩)))
          have h0 := hm 0
          have h1 := hm 1
          simp [name] at h0 h1
          exact ⟨Or.inl h0, Or.inr h1⟩
        · have hm : ∀ s : ℕ, name (decide (s = 0)) e ∈ side ((color e).val / 2) s := by
            intro s
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hH, h⟩)))
          have h0 := hm 0
          have h1 := hm 1
          simp [name] at h0 h1
          exact ⟨Or.inr h0, Or.inl h1⟩
      · refine ⟨0, hk, ?_⟩
        have hs : hit safe e := by
          by_cases hr : ∀ j, (e.1, j) ∉ Z
          · refine Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_))
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
          · have hc : ∀ i, (i, e.2) ∉ Z := by
              intro i hi
              apply hH
              refine Finset.mem_filter.mpr ⟨he, ?_, ⟨i, hi⟩⟩
              by_contra hcon
              exact hr (fun j hj => hcon ⟨j, hj⟩)
            refine Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_))
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
        have up : ∀ s, hit (side 0 s) e := by
          intro s
          have sub : safe ⊆ side 0 s := by
            intro v hv
            refine Finset.mem_union_right _ ?_
            rw [if_pos rfl]
            exact hv
          rcases hs with h | h
          · exact Or.inl (sub h)
          · exact Or.inr (sub h)
        exact ⟨up 0, up 1⟩
    have hsafe : ∀ z ∈ Z, ¬ hit safe z := by
      intro z hz h
      rcases h with h | h
      · simp only [safe, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at h
        rcases h with ⟨i, ⟨_, hi⟩, heq⟩ | ⟨j, _, heq⟩
        · have : i = z.1 := Fin.castAdd_injective _ _ heq
          subst this
          exact (Finset.mem_filter.mp hi).2 z.2 hz
        · have h1 := congrArg Fin.val heq
          simp at h1
          have := z.1.isLt
          omega
      · simp only [safe, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at h
        rcases h with ⟨i, _, heq⟩ | ⟨j, ⟨_, hj⟩, heq⟩
        · have h1 := congrArg Fin.val heq
          simp at h1
          have := i.isLt
          omega
        · have : j = z.2 := Fin.natAdd_injective _ _ heq
          subst this
          exact (Finset.mem_filter.mp hj).2 z.1 hz
    -- a zero lights a guarded name only on its own line
    have hlight : ∀ a s, s ≤ 1 → ∀ z ∈ Z, hit (side a s) z →
        ∃ e ∈ H, ∃ left : Bool,
          (color e).val = 2 * a + (if left then s else 1 - s) ∧
          (if left then z.1 = e.1 else z.2 = e.2) := by
      intro a s hs z hz h
      have gen : ∀ v : Fin (m+n), (v = Fin.castAdd n z.1 ∨ v = Fin.natAdd m z.2) → v ∈ side a s →
          ∃ e ∈ H, ∃ left : Bool,
            (color e).val = 2 * a + (if left then s else 1 - s) ∧
            (if left then z.1 = e.1 else z.2 = e.2) := by
        intro v hv hmem
        have fin : ∀ (b : Bool) (e : Fin m × Fin n), name b e = v →
            (if (!b) then z.1 = e.1 else z.2 = e.2) := by
          intro b e hn
          have h1 := z.1.isLt
          have h2 := e.1.isLt
          cases b
          · simp [name] at hn
            rcases hv with hv | hv
            · rw [hv] at hn
              simp
              exact (Fin.castAdd_injective _ _ hn).symm
            · rw [hv] at hn
              have h3 := congrArg Fin.val hn
              simp at h3
              omega
          · simp [name] at hn
            rcases hv with hv | hv
            · rw [hv] at hn
              have h3 := congrArg Fin.val hn
              simp at h3
              omega
            · rw [hv] at hn
              simp
              exact (Fin.natAdd_injective _ _ hn).symm
        simp only [side, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hmem
        rcases hmem with (⟨e, ⟨he, hc⟩, hn⟩ | ⟨e, ⟨he, hc⟩, hn⟩) | hmem
        · have h3 := fin _ e hn
          refine ⟨e, he, !(decide (s = 1)), ?_, h3⟩
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simpa using hc
        · have h3 := fin _ e hn
          refine ⟨e, he, !(decide (s = 0)), ?_, h3⟩
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simpa using hc
        · exfalso
          split at hmem
          · apply hsafe z hz
            rcases hv with hv | hv
            · exact Or.inl (hv ▸ hmem)
            · exact Or.inr (hv ▸ hmem)
          · simp at hmem
      rcases h with h | h
      · exact gen _ (Or.inl rfl) h
      · exact gen _ (Or.inr rfl) h
    have hHP : ∀ e ∈ H, e ∈ P := fun e he => (Finset.mem_filter.mp he).1
    have hZhit : ∀ a, ∀ z ∈ Z, hit (side a 0) z → hit (side a 1) z → False := by
      intro a z hz h0 h1
      obtain ⟨e, he, l, hc, hl⟩ := hlight a 0 (by omega) z hz h0
      obtain ⟨f, hf, l', hc', hl'⟩ := hlight a 1 le_rfl z hz h1
      cases l <;> cases l' <;> simp at hc hc' hl hl'
      · -- both through the right name: different colours on one column
        have : e = f := hmat e (hHP e he) f (hHP f hf) (Or.inr (hl.symm.trans hl'))
        subst this
        omega
      · -- right name of e, left name of f, both of odd colour
        have heq : color f = color e := Fin.ext (by omega)
        have hzz : (f.1, e.2) ∈ Z := by
          rw [← hl, ← hl']
          exact hz
        exact hcolor f hf e he (Or.inl hzz) heq
      · have heq : color e = color f := Fin.ext (by omega)
        have hzz : (e.1, f.2) ∈ Z := by
          rw [← hl, ← hl']
          exact hz
        exact hcolor e he f hf (Or.inl hzz) heq
      · have : e = f := hmat e (hHP e he) f (hHP f hf) (Or.inl (hl.symm.trans hl'))
        subst this
        omega
    -- empty colour classes repeat a used one
    obtain ⟨e0, he0⟩ := hP
    obtain ⟨a0, ha0, hh0, _⟩ := hPhit e0 he0
    have ne0 : ∀ a e, hit (side a 0) e → (side a 0).Nonempty := by
      intro a e h
      rcases h with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    let r : ℕ → ℕ := fun a => if (side a 0).Nonempty then a else a0
    have hr : ∀ a, (side (r a) 0).Nonempty := by
      intro a
      simp only [r]
      split
      · assumption
      · exact ne0 a0 e0 hh0
    obtain ⟨C, p, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      build m n k hk (fun a => side (r a.val) 0) (fun a => side (r a.val) 1)
        (fun a => hr a.val) (fun a => hne _ (hr a.val))
    refine ⟨C, p, q, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
    · intro e he
      rw [h8]
      obtain ⟨a, ha, hs, ht⟩ := hPhit e he
      have hra : r a = a := if_pos (ne0 a e hs)
      refine ⟨⟨a, ha⟩, ?_⟩
      show hit (side (r a) 0) e ∧ hit (side (r a) 1) e
      rw [hra]
      exact ⟨hs, ht⟩
    · intro z hz
      rw [Bool.eq_false_iff]
      intro h
      rw [h8] at h
      obtain ⟨a, hs, ht⟩ := h
      exact hZhit (r a.val) z hz hs ht
