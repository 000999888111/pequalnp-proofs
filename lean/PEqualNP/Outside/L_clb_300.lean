import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_clb_300_aux

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def stepD (d : List ℕ) (g : Gate) : List ℕ :=
  d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]

def rm (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

def rho (N p : ℕ) (σ : ℕ → ℕ) (q : ℕ) : ℕ := if q < N then σ q else q - N + p

theorem read_val (N p S : ℕ) (σ : ℕ → ℕ) (X P : List Bool) (hX : X.length = N)
    (hP : P.length = p) (hσ : ∀ q < N, σ q < p ∨ p + S ≤ σ q)
    (hXP : ∀ q < N, X.getD q false = P.getD (σ q) false)
    (V : List Bool) (hV : V.length ≤ S) (q : ℕ) :
    (P ++ V).getD (rho N p σ q) false = (X ++ V).getD q false := by
  unfold rho
  split_ifs with h
  · rw [show (X ++ V).getD q false = X.getD q false from List.getD_append _ _ _ _ (by omega), hXP q h]
    rcases hσ q h with h1 | h1
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega

theorem sim_val (N p S : ℕ) (σ : ℕ → ℕ) (X P : List Bool) (hX : X.length = N)
    (hP : P.length = p) (hσ : ∀ q < N, σ q < p ∨ p + S ≤ σ q)
    (hXP : ∀ q < N, X.getD q false = P.getD (σ q) false) :
    ∀ (gs : List Gate) (V : List Bool), V.length + gs.length ≤ S →
      ∃ W : List Bool, W.length ≤ S ∧ gs.foldl stepW (X ++ V) = X ++ W ∧
        (gs.map (rm (rho N p σ))).foldl stepW (P ++ V) = P ++ W := by
  intro gs
  induction gs with
  | nil => intro V hV; exact ⟨V, by simpa using hV, rfl, rfl⟩
  | cons g t ih =>
    intro V hV
    simp only [List.length_cons] at hV
    obtain ⟨W, hW, h1, h2⟩ := ih (V ++ [g.op.eval (g.inputs.map fun i => (X ++ V).getD i false)])
      (by simp; omega)
    refine ⟨W, hW, ?_, ?_⟩
    · simp only [List.foldl_cons, stepW, List.append_assoc] at h1 ⊢
      exact h1
    · simp only [List.map_cons, List.foldl_cons, stepW, rm, List.append_assoc, List.map_map] at h2 ⊢
      have hm : ∀ l : List ℕ, l.map ((fun i => (P ++ V).getD i false) ∘ rho N p σ) =
          l.map (fun i => (X ++ V).getD i false) := fun l =>
        List.map_congr_left (fun i _ => read_val N p S σ X P hX hP hσ hXP V (by omega) i)
      rw [hm]; exact h2

theorem foldr_max_le (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ i, f i ≤ g i + 1) :
    (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 + 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    have := h a
    omega

theorem read_dep (N p S : ℕ) (σ : ℕ → ℕ) (DP : List ℕ)
    (hP : DP.length = p) (hDP : ∀ i, DP.getD i 0 ≤ 1) (hσ : ∀ q < N, σ q < p ∨ p + S ≤ σ q)
    (E E' : List ℕ) (hl : E.length = E'.length) (hE : E.length ≤ S)
    (hEE : ∀ t, E'.getD t 0 ≤ E.getD t 0 + 1) (q : ℕ) :
    (DP ++ E').getD (rho N p σ q) 0 ≤ (List.replicate N 0 ++ E).getD q 0 + 1 := by
  unfold rho
  split_ifs with h
  · rcases hσ q h with h1 | h1
    · rw [List.getD_append _ _ _ _ (by omega)]
      have := hDP (σ q); omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate]
    have := hEE (q - N)
    have e : q - N + p - p = q - N := by omega
    rw [hP, e]; exact this

theorem sim_dep (N p S : ℕ) (σ : ℕ → ℕ) (DP : List ℕ)
    (hP : DP.length = p) (hDP : ∀ i, DP.getD i 0 ≤ 1) (hσ : ∀ q < N, σ q < p ∨ p + S ≤ σ q) :
    ∀ (gs : List Gate) (E E' : List ℕ), E.length = E'.length → E.length + gs.length ≤ S →
      (∀ t, E'.getD t 0 ≤ E.getD t 0 + 1) →
      ∃ F F' : List ℕ, F.length = F'.length ∧ F.length ≤ S ∧ (∀ t, F'.getD t 0 ≤ F.getD t 0 + 1) ∧
        gs.foldl stepD (List.replicate N 0 ++ E) = List.replicate N 0 ++ F ∧
        (gs.map (rm (rho N p σ))).foldl stepD (DP ++ E') = DP ++ F' := by
  intro gs
  induction gs with
  | nil => intro E E' hl hE hEE; exact ⟨E, E', hl, by simpa using hE, hEE, rfl, rfl⟩
  | cons g t ih =>
    intro E E' hl hE hEE
    simp only [List.length_cons] at hE
    obtain ⟨F, F', h0, hF, hFF, h1, h2⟩ :=
      ih (E ++ [(g.inputs.map fun i => (List.replicate N 0 ++ E).getD i 0).foldr max 0 + 1])
        (E' ++ [((g.inputs.map (rho N p σ)).map fun i => (DP ++ E').getD i 0).foldr max 0 + 1])
        (by simp [hl]) (by simp; omega) (by
          intro s
          by_cases hs : s < E.length
          · rw [List.getD_append _ _ _ _ hs, List.getD_append _ _ _ _ (by omega)]; exact hEE s
          · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
            rw [hl] at hs ⊢
            have hs' : s - E'.length = 0 ∨ s - E'.length ≥ 1 := by omega
            rcases hs' with h | h
            · rw [h]; simp only [List.getD_cons_zero, List.map_map]
              have := foldr_max_le g.inputs ((fun i => (DP ++ E').getD i 0) ∘ rho N p σ)
                (fun i => (List.replicate N 0 ++ E).getD i 0)
                (fun i => read_dep N p S σ DP hP hDP hσ E E' hl (by omega) hEE i)
              simp only [Function.comp_def] at this ⊢
              omega
            · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
              omega)
    refine ⟨F, F', h0, hF, hFF, ?_, ?_⟩
    · simp only [List.foldl_cons, stepD, List.append_assoc] at h1 ⊢
      exact h1
    · simp only [List.map_cons, List.foldl_cons, stepD, rm, List.append_assoc] at h2 ⊢
      exact h2

theorem sim (C : Circuit) (N m : ℕ) (pre : List Gate) (b : List Bool)
    (σ : ℕ → ℕ) (X : List Bool) (hX : X.length = N)
    (hσ : ∀ q < N, σ q < (pre.foldl stepW b).length ∨ (pre.foldl stepW b).length + C.size ≤ σ q)
    (hXP : ∀ q < N, X.getD q false = (pre.foldl stepW b).getD (σ q) false)
    (hDP : ∀ i, (pre.foldl stepD (List.replicate m 0)).getD i 0 ≤ 1)
    (hlen : (pre.foldl stepD (List.replicate m 0)).length = (pre.foldl stepW b).length) :
    (Circuit.mk (pre ++ C.gates.map (rm (rho N (pre.foldl stepW b).length σ)))
        (rho N (pre.foldl stepW b).length σ C.output)).eval b = C.eval X ∧
    (Circuit.mk (pre ++ C.gates.map (rm (rho N (pre.foldl stepW b).length σ)))
        (rho N (pre.foldl stepW b).length σ C.output)).depth m ≤ C.depth N + 1 ∧
    (Circuit.mk (pre ++ C.gates.map (rm (rho N (pre.foldl stepW b).length σ)))
        (rho N (pre.foldl stepW b).length σ C.output)).size = pre.length + C.size := by
  set P := pre.foldl stepW b with hPdef
  set DP := pre.foldl stepD (List.replicate m 0) with hDPdef
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, hW, h1, h2⟩ := sim_val N P.length C.size σ X P hX rfl hσ hXP C.gates [] (by simp [Circuit.size])
    simp only [List.append_nil] at h1 h2
    have e1 : C.wires X = X ++ W := h1
    have e2 : (Circuit.mk (pre ++ C.gates.map (rm (rho N P.length σ)))
        (rho N P.length σ C.output)).wires b = P ++ W := by
      show (pre ++ C.gates.map (rm (rho N P.length σ))).foldl stepW b = _
      rw [List.foldl_append, ← hPdef, h2]
    simp only [Circuit.eval, e1, e2]
    exact read_val N P.length C.size σ X P hX rfl hσ hXP W hW C.output
  · obtain ⟨F, F', h0, hF, hFF, h1, h2⟩ := sim_dep N P.length C.size σ DP hlen hDP hσ C.gates [] []
      rfl (by simp [Circuit.size]) (by simp)
    simp only [List.append_nil] at h1 h2
    have e1 : C.depths N = List.replicate N 0 ++ F := h1
    have e2 : (Circuit.mk (pre ++ C.gates.map (rm (rho N P.length σ)))
        (rho N P.length σ C.output)).depths m = DP ++ F' := by
      show (pre ++ C.gates.map (rm (rho N P.length σ))).foldl stepD (List.replicate m 0) = _
      rw [List.foldl_append, ← hDPdef, h2]
    simp only [Circuit.depth, e1, e2]
    exact read_dep N P.length C.size σ DP hlen hDP hσ F F' h0 hF hFF C.output
  · simp [Circuit.size]

def flist {α : Type} (F : ℕ → ℕ → α) (v : ℕ) : List α :=
  (List.range v).flatMap (fun w => (List.range w).map (fun u => F u w))

theorem tri_succ (v : ℕ) : (v + 1) * (v + 1 - 1) / 2 = v * (v - 1) / 2 + v := by
  cases v with
  | zero => simp
  | succ n =>
    have h : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * n + (n + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
    simp

theorem flist_succ {α : Type} (F : ℕ → ℕ → α) (v : ℕ) :
    flist F (v + 1) = flist F v ++ (List.range v).map (fun u => F u v) := by
  simp [flist, List.range_succ, List.flatMap_append]

theorem flist_length {α : Type} (F : ℕ → ℕ → α) (v : ℕ) : (flist F v).length = v * (v - 1) / 2 := by
  induction v with
  | zero => simp [flist]
  | succ n ih => rw [flist_succ, List.length_append, ih, List.length_map, List.length_range, tri_succ]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_lt {i j k : ℕ} (hij : i < j) (hjk : j < k) : j * (j - 1) / 2 + i < k * (k - 1) / 2 := by
  have := tri_mono (show j + 1 ≤ k by omega)
  rw [tri_succ] at this
  omega

theorem flist_getD {α : Type} (F : ℕ → ℕ → α) (v : ℕ) (d : α) (u w : ℕ) (huw : u < w) (hw : w < v) :
    (flist F v).getD (w * (w - 1) / 2 + u) d = F u w := by
  induction v with
  | zero => omega
  | succ n ih =>
    rw [flist_succ]
    rcases Nat.lt_or_ge w n with h | h
    · rw [List.getD_append _ _ _ _ ?_, ih h]
      rw [flist_length]; exact tri_lt huw h
    · have hw' : w = n := by omega
      subst hw'
      rw [List.getD_append_right _ _ _ _ (by rw [flist_length]; omega), flist_length]
      simp [huw]

theorem flist_mem {α : Type} (F : ℕ → ℕ → α) (v : ℕ) (a : α) (h : a ∈ flist F v) :
    ∃ u w, u < w ∧ w < v ∧ a = F u w := by
  simp only [flist, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨w, hw, u, hu, rfl⟩ := h
  exact ⟨u, w, hu, hw, rfl⟩

theorem flist_map {α β : Type} (F : ℕ → ℕ → α) (G : α → β) (v : ℕ) :
    (flist F v).map G = flist (fun u w => G (F u w)) v := by
  simp [flist, List.map_flatMap, Function.comp_def]

theorem getD_mem_or {α : Type} (l : List α) (d : α) (q : ℕ) : l.getD q d ∈ l ∨ l.getD q d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[q]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

def notg (t : ℕ) : Gate := ⟨GateOp.not, [t]⟩

def pre (m : ℕ) : List Gate := (List.range m).map notg ++ [⟨GateOp.and, []⟩]

theorem pre_wires_aux (B : List Bool) (m : ℕ) (hB : B.length = m) :
    ∀ j ≤ m, ((List.range j).map notg).foldl stepW B = B ++ (List.range j).map (fun t => !B.getD t false) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stepW, notg, GateOp.eval,
      List.headD_cons, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    simp

theorem pre_wires (B : List Bool) (m : ℕ) (hB : B.length = m) :
    (pre m).foldl stepW B = B ++ (List.range m).map (fun t => !B.getD t false) ++ [true] := by
  rw [pre, List.foldl_append, pre_wires_aux B m hB m le_rfl]
  simp [stepW, GateOp.eval]

theorem pre_depths_aux (m : ℕ) :
    ∀ j ≤ m, ((List.range j).map notg).foldl stepD (List.replicate m 0) =
      List.replicate m 0 ++ List.replicate j 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stepD, notg,
      List.append_assoc, List.foldr_cons, List.foldr_nil]
    rw [List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.replicate_succ']

theorem pre_depths (m : ℕ) :
    (pre m).foldl stepD (List.replicate m 0) = List.replicate m 0 ++ List.replicate m 1 ++ [1] := by
  rw [pre, List.foldl_append, pre_depths_aux m m le_rfl]
  simp [stepD]

theorem pre_depths_le (m i : ℕ) : ((pre m).foldl stepD (List.replicate m 0)).getD i 0 ≤ 1 := by
  rw [pre_depths]
  rcases getD_mem_or (List.replicate m 0 ++ List.replicate m 1 ++ [1]) 0 i with h | h
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h
    omega
  · omega

def fsig (k m Big u w : ℕ) : ℕ :=
  if u / 2 = w / 2 then (if u / 2 < k / 2 then 2 * m else Big)
  else if u % 2 = w % 2 then m + ((w / 2) * (w / 2 - 1) / 2 + u / 2)
  else (w / 2) * (w / 2 - 1) / 2 + u / 2

def adjB (k : ℕ) (β : ℕ → Bool) (u w : ℕ) : Bool :=
  if u / 2 = w / 2 then decide (u / 2 < k / 2)
  else if u % 2 = w % 2 then !β ((w / 2) * (w / 2 - 1) / 2 + u / 2)
  else β ((w / 2) * (w / 2 - 1) / 2 + u / 2)

def sadj (k : ℕ) (β : ℕ → Bool) (u w : ℕ) : Bool :=
  if u / 2 = w / 2 then decide (u / 2 < k / 2)
  else if u % 2 = w % 2 then !β ((max (u / 2) (w / 2)) * (max (u / 2) (w / 2) - 1) / 2 + min (u / 2) (w / 2))
  else β ((max (u / 2) (w / 2)) * (max (u / 2) (w / 2) - 1) / 2 + min (u / 2) (w / 2))

theorem adjB_sadj (k : ℕ) (β : ℕ → Bool) (u w : ℕ) (h : u < w) : adjB k β u w = sadj k β u w := by
  have h1 : u / 2 ≤ w / 2 := Nat.div_le_div_right h.le
  simp [adjB, sadj, max_eq_right h1, min_eq_left h1]

theorem sadj_same (k : ℕ) (β : ℕ → Bool) (u w : ℕ) (h : u / 2 = w / 2) :
    sadj k β u w = decide (u / 2 < k / 2) := by
  simp [sadj, h]

theorem sadj_diff (k : ℕ) (β : ℕ → Bool) (u w : ℕ) (h : u / 2 ≠ w / 2) :
    sadj k β u w = (if u % 2 = w % 2
      then !β ((max (u / 2) (w / 2)) * (max (u / 2) (w / 2) - 1) / 2 + min (u / 2) (w / 2))
      else β ((max (u / 2) (w / 2)) * (max (u / 2) (w / 2) - 1) / 2 + min (u / 2) (w / 2))) := by
  simp [sadj, h]

theorem sadj_comm (k : ℕ) (β : ℕ → Bool) (u w : ℕ) : sadj k β u w = sadj k β w u := by
  by_cases h1 : u / 2 = w / 2
  · rw [sadj_same _ _ _ _ h1, sadj_same _ _ _ _ h1.symm, h1]
  · rw [sadj_diff _ _ _ _ h1, sadj_diff _ _ _ _ (Ne.symm h1), max_comm, min_comm]
    by_cases h2 : u % 2 = w % 2
    · simp [h2]
    · simp [h2, Ne.symm h2]

def Pl (B : List Bool) (m : ℕ) : List Bool := B ++ (List.range m).map (fun t => !B.getD t false) ++ [true]

theorem Pl_length (B : List Bool) (m : ℕ) (hB : B.length = m) : (Pl B m).length = 2 * m + 1 := by
  simp [Pl, hB]; omega

theorem Pl_lo (B : List Bool) (m t : ℕ) (hB : B.length = m) (ht : t < m) :
    (Pl B m).getD t false = B.getD t false := by
  rw [Pl, List.append_assoc, List.getD_append _ _ _ _ (by omega)]

theorem Pl_mid (B : List Bool) (m t : ℕ) (hB : B.length = m) (ht : t < m) :
    (Pl B m).getD (m + t) false = !B.getD t false := by
  rw [Pl, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hB,
    List.getD_append _ _ _ _ (by simp; omega)]
  simp [ht]

theorem Pl_top (B : List Bool) (m : ℕ) (hB : B.length = m) : (Pl B m).getD (2 * m) false = true := by
  rw [Pl, List.getD_append_right _ _ _ _ (by simp [hB]; omega)]
  simp [hB, show 2 * m - (m + m) = 0 by omega]

theorem Pl_big (B : List Bool) (m q : ℕ) (hB : B.length = m) (hq : 2 * m + 1 ≤ q) :
    (Pl B m).getD q false = false := by
  rw [List.getD_eq_default _ _ (by rw [Pl_length B m hB]; omega)]

theorem Pl_fsig (k m Big : ℕ) (B : List Bool) (hB : B.length = m) (hm : m = k * (k - 1) / 2)
    (hBig : 2 * m + 1 ≤ Big) (u w : ℕ) (huw : u < w) (hw : w < 2 * k) :
    (Pl B m).getD (fsig k m Big u w) false = adjB k (fun t => B.getD t false) u w := by
  unfold fsig adjB
  have h1 : u / 2 ≤ w / 2 := Nat.div_le_div_right huw.le
  split_ifs with ha hb hc
  · rw [Pl_top B m hB]; simp [hb]
  · rw [Pl_big B m _ hB hBig]; simp [hb]
  · rw [Pl_mid B m _ hB (by rw [hm]; exact tri_lt (by omega) (by omega))]
  · rw [Pl_lo B m _ hB (by rw [hm]; exact tri_lt (by omega) (by omega))]

theorem fsig_range (k m Big : ℕ) (hm : m = k * (k - 1) / 2) (hBig : 2 * m + 1 ≤ Big) (u w : ℕ)
    (huw : u < w) (hw : w < 2 * k) : fsig k m Big u w < 2 * m + 1 ∨ Big ≤ fsig k m Big u w := by
  unfold fsig
  have h1 : u / 2 ≤ w / 2 := Nat.div_le_div_right huw.le
  split_ifs with ha hb hc
  · left; omega
  · right; exact le_rfl
  · left; have := tri_lt (show u / 2 < w / 2 by omega) (show w / 2 < k by omega); omega
  · left; have := tri_lt (show u / 2 < w / 2 by omega) (show w / 2 < k by omega); omega

theorem sum_pairs (n : ℕ) (g : ℕ → ℕ) :
    ∑ w ∈ Finset.range (2 * n), g w = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem sum_ite_one (n i c : ℕ) (hi : i < n) :
    ∑ j ∈ Finset.range n, (if j = i then c else 1) = (n - 1) + c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge i n with h | h
    · rw [ih h, if_neg (by omega)]; omega
    · have hin : i = n := by omega
      subst hin
      rw [if_pos rfl, Finset.sum_congr rfl (g := fun _ => 1) (fun j hj => by
        simp at hj; rw [if_neg (by omega)])]
      simp

theorem sum_lt_ind (n a : ℕ) : ∑ j ∈ Finset.range n, (if j < a then 1 else 0) = min n a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

theorem bit_cases (u : ℕ) : u % 2 = 0 ∨ u % 2 = 1 := by omega

theorem degree (k : ℕ) (β : ℕ → Bool) (u : ℕ) (hu : u < 2 * k) :
    ∑ w ∈ Finset.range (2 * k), (if w ≠ u ∧ sadj k β u w = true then 1 else 0) =
      (if u < 2 * (k / 2) then k else k - 1) := by
  rw [sum_pairs]
  have key : ∀ j ∈ Finset.range k,
      ((if 2 * j ≠ u ∧ sadj k β u (2 * j) = true then 1 else 0) +
        (if 2 * j + 1 ≠ u ∧ sadj k β u (2 * j + 1) = true then 1 else 0)) =
      (if j = u / 2 then (if u / 2 < k / 2 then 1 else 0) else 1) := by
    intro j _
    have e1 : 2 * j / 2 = j := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    have e3 : 2 * j % 2 = 0 := by omega
    have e4 : (2 * j + 1) % 2 = 1 := by omega
    by_cases hj : j = u / 2
    · rw [if_pos hj, sadj_same k β u _ (by omega), sadj_same k β u _ (by omega)]
      rcases bit_cases u with h | h
      · have a1 : 2 * j = u := by omega
        have a2 : 2 * j + 1 ≠ u := by omega
        by_cases hc : u / 2 < k / 2 <;> simp [hc, a1, a2]
      · have a1 : 2 * j ≠ u := by omega
        have a2 : 2 * j + 1 = u := by omega
        by_cases hc : u / 2 < k / 2 <;> simp [hc, a1, a2]
    · rw [if_neg hj, sadj_diff k β u _ (by omega), sadj_diff k β u _ (by omega)]
      rw [e1, e2, e3, e4]
      have a1 : 2 * j ≠ u := by omega
      have a2 : 2 * j + 1 ≠ u := by omega
      generalize β _ = z
      rcases bit_cases u with h | h <;> cases z <;> simp [h, a1, a2]
  rw [Finset.sum_congr rfl key, sum_ite_one k (u / 2) _ (by omega)]
  split_ifs <;> omega

theorem count_flist (H : ℕ → ℕ → Bool) (v : ℕ) : ∀ V ≤ v,
    ∑ e ∈ Finset.range (V * (V - 1) / 2), (if (flist H v).getD e false = true then 1 else 0) =
      ∑ w ∈ Finset.range V, ∑ u ∈ Finset.range w, (if H u w = true then 1 else 0) := by
  intro V
  induction V with
  | zero => intro _; simp
  | succ V ih =>
    intro hV
    rw [tri_succ, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_range] at hu
    rw [flist_getD H v false u V hu (by omega)]

theorem adjB_pair (k : ℕ) (β : ℕ → Bool) (i w : ℕ) (hi : i < w / 2) :
    (if adjB k β (2 * i) w = true then 1 else 0) + (if adjB k β (2 * i + 1) w = true then 1 else 0) = 1 := by
  have e1 : 2 * i / 2 = i := by omega
  have e2 : (2 * i + 1) / 2 = i := by omega
  have e3 : 2 * i % 2 = 0 := by omega
  have e4 : (2 * i + 1) % 2 = 1 := by omega
  unfold adjB
  simp only [e1, e2, e3, e4]
  rw [if_neg (show i ≠ w / 2 by omega), if_neg (show i ≠ w / 2 by omega)]
  generalize β _ = z
  rcases bit_cases w with h | h <;> cases z <;> simp [h]

theorem inner_sum (k : ℕ) (β : ℕ → Bool) (w : ℕ) :
    ∑ u ∈ Finset.range w, (if adjB k β u w = true then 1 else 0) =
      w / 2 + (if w % 2 = 1 ∧ w / 2 < k / 2 then 1 else 0) := by
  have base : ∀ j w, j = w / 2 →
      ∑ u ∈ Finset.range (2 * j), (if adjB k β u w = true then 1 else 0) = j := by
    intro j w hj
    subst hj
    rw [sum_pairs, Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
      simp only [Finset.mem_range] at hi; exact adjB_pair k β i w hi)]
    simp
  rcases bit_cases w with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, w = 2 * j := ⟨w / 2, by omega⟩
    rw [base j (2 * j) (by omega), show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, w = 2 * j + 1 := ⟨w / 2, by omega⟩
    rw [Finset.sum_range_succ, base j (2 * j + 1) (by omega)]
    have ha : adjB k β (2 * j) (2 * j + 1) = decide (j < k / 2) := by
      unfold adjB
      rw [if_pos (by omega), show 2 * j / 2 = j by omega]
    rw [ha, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
    by_cases hc : j < k / 2 <;> simp [hc]

theorem edges (k : ℕ) (hk : 1 ≤ k) (β : ℕ → Bool) :
    ∑ w ∈ Finset.range (2 * k), ∑ u ∈ Finset.range w, (if adjB k β u w = true then 1 else 0) =
      2 * k * (2 * k - 1) / 2 / 2 := by
  simp only [inner_sum]
  rw [sum_pairs]
  have hj : ∀ j ∈ Finset.range k, ((2 * j / 2 + if 2 * j % 2 = 1 ∧ 2 * j / 2 < k / 2 then 1 else 0) +
      ((2 * j + 1) / 2 + if (2 * j + 1) % 2 = 1 ∧ (2 * j + 1) / 2 < k / 2 then 1 else 0)) =
      2 * j + (if j < k / 2 then 1 else 0) := by
    intro j _
    rw [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega,
      show (2 * j + 1) % 2 = 1 by omega]
    by_cases hc : j < k / 2 <;> simp [hc] <;> omega
  rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, sum_lt_ind, ← Finset.mul_sum]
  have hid := Finset.sum_range_id_mul_two k
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (n + 1) * (2 * (n + 1) - 1) = 2 * (2 * ((n + 1) * n) + (n + 1)) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
  rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [show n + 1 - 1 = n by omega] at hid
  have h2 : min (n + 1) ((n + 1) / 2) = (n + 1) / 2 := by omega
  rw [h2]
  omega

theorem half_mk (i : ℕ) (c : Bool) : (2 * i + (if c then 1 else 0)) / 2 = i := by
  cases c <;> simp <;> omega

theorem bit_mk (i : ℕ) (c : Bool) : (2 * i + (if c then 1 else 0)) % 2 = (if c then 1 else 0) := by
  cases c <;> simp <;> omega

theorem clique_iff (k r : ℕ) (hr : 3 ≤ r) (β : ℕ → Bool) :
    (∃ S : Finset (Fin (2 * k)), S.card = r ∧
      ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → sadj k β i j = true) ↔
    (∃ R : Finset (Fin k), R.card = r ∧ ∃ s : Fin k → Bool, ∀ i ∈ R, ∀ j ∈ R, (i : ℕ) < (j : ℕ) →
      β ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) = Bool.xor (s i) (s j)) := by
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hsym : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → sadj k β a b = true := by
      intro a ha b hb hab
      have hv : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hv with h | h
      · exact hcl a ha b hb h
      · rw [sadj_comm]; exact hcl b hb a ha h
    have hinj : ∀ a ∈ S, ∀ b ∈ S, (a : ℕ) / 2 = (b : ℕ) / 2 → a = b := by
      intro a ha b hb hab
      by_contra hne
      have hv : (a : ℕ) ≠ (b : ℕ) := fun h => hne (Fin.ext h)
      have hc1 : 1 ≤ ((S.erase a).erase b).card := by
        have h1 := Finset.card_erase_of_mem ha
        have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, hb⟩)
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.1 hc1
      simp only [Finset.mem_erase] at hc
      obtain ⟨hcb, hca, hcS⟩ := hc
      have hcb' : (c : ℕ) ≠ (b : ℕ) := fun h => hcb (Fin.ext h)
      have hca' : (c : ℕ) ≠ (a : ℕ) := fun h => hca (Fin.ext h)
      have hh : (c : ℕ) / 2 ≠ (a : ℕ) / 2 := by omega
      have e1 := hsym c hcS a ha hca
      have e2 := hsym c hcS b hb hcb
      rw [sadj_diff _ _ _ _ hh] at e1
      rw [sadj_diff _ _ _ _ (hab ▸ hh)] at e2
      rw [← hab] at e2
      have hpar : (a : ℕ) % 2 ≠ (b : ℕ) % 2 := by omega
      generalize β _ = z at e1 e2
      split_ifs at e1 e2 with h1 h2 h2 <;> first | omega | (cases z <;> simp_all)
    let f : Fin (2 * k) → Fin k := fun a => ⟨(a : ℕ) / 2, by omega⟩
    have hfinj : Set.InjOn f S := by
      intro a ha b hb heq
      exact hinj a ha b hb (by simpa [f] using congrArg Fin.val heq)
    refine ⟨S.image f, by rw [Finset.card_image_of_injOn hfinj, hS], fun i =>
      decide ((⟨2 * (i : ℕ) + 1, by omega⟩ : Fin (2 * k)) ∈ S), ?_⟩
    have hbit : ∀ a ∈ S, decide ((⟨2 * ((a : ℕ) / 2) + 1, by omega⟩ : Fin (2 * k)) ∈ S) =
        decide ((a : ℕ) % 2 = 1) := by
      intro a ha
      rcases bit_cases (a : ℕ) with h | h
      · have : (⟨2 * ((a : ℕ) / 2) + 1, by omega⟩ : Fin (2 * k)) ∉ S := by
          intro hm
          have := hinj _ hm a ha (by simp; omega)
          have := congrArg Fin.val this
          simp at this; omega
        simp [this, h]
      · have : (⟨2 * ((a : ℕ) / 2) + 1, by omega⟩ : Fin (2 * k)) = a := Fin.ext (by simp; omega)
        simp [this, ha, h]
    intro i hi j hj hij
    simp only [Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    simp only [f] at hij ⊢
    have hab : (a : ℕ) < (b : ℕ) := by omega
    have e := hcl a ha b hb hab
    rw [sadj_diff _ _ _ _ (by omega), max_eq_right (by omega), min_eq_left (by omega)] at e
    rw [hbit a ha, hbit b hb]
    generalize β _ = z at e ⊢
    rcases bit_cases (a : ℕ) with h1 | h1 <;> rcases bit_cases (b : ℕ) with h2 | h2 <;>
      cases z <;> simp_all
  · rintro ⟨R, hR, s, hs⟩
    let f : Fin k → Fin (2 * k) := fun i => ⟨2 * (i : ℕ) + (if s i then 1 else 0), by
      have := i.isLt; split_ifs <;> omega⟩
    have hf : Function.Injective f := by
      intro i j h
      have h' := congrArg Fin.val h
      simp only [f] at h'
      have := half_mk i (s i)
      have := half_mk j (s j)
      exact Fin.ext (by rw [h'] at *; omega)
    refine ⟨R.image f, by rw [Finset.card_image_of_injective _ hf, hR], ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_image] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have hab' : 2 * (i : ℕ) + (if s i then 1 else 0) < 2 * (j : ℕ) + (if s j then 1 else 0) := hab
    show sadj k β (2 * (i : ℕ) + (if s i then 1 else 0)) (2 * (j : ℕ) + (if s j then 1 else 0)) = true
    have hi2 := half_mk i (s i)
    have hj2 := half_mk j (s j)
    have hij : (i : ℕ) < (j : ℕ) := by
      have hne : (i : ℕ) ≠ (j : ℕ) := by
        intro h
        have : i = j := Fin.ext h
        subst this
        exact lt_irrefl _ hab'
      have c1 : (if s i then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have c2 : (if s j then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    rw [sadj_diff _ _ _ _ (by omega), hi2, hj2, max_eq_right hij.le, min_eq_left hij.le,
      bit_mk, bit_mk, hs i hi j hj hij]
    cases s i <;> cases s j <;> simp

theorem getD_map_lt {α β : Type} (l : List α) (g : α → β) (q : ℕ) (d : α) (e : β) (h : q < l.length) :
    (l.map g).getD q e = g (l.getD q d) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ofFn_getD (X : List Bool) (n : ℕ) (h : X.length = n) :
    List.ofFn (fun e : Fin n => X.getD (e : ℕ) false) = X := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h2]

end PEqualNP.Outside.L_clb_300_aux

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_300_aux in
theorem PEqualNP.Outside.L_clb_300 : (
  ∀ (k r : ℕ), 3 ≤ k → 3 ≤ r →
  let v := 2 * k;
  let N := v * (v - 1) / 2;
  let l := N / 2;
  let m := k * (k - 1) / 2;
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin N → Bool,
      (Finset.univ.filter (fun e : Fin N => x e = true)).card = l →
      (∀ u : Fin v,
        (Finset.univ.filter (fun w : Fin v =>
          if (u : ℕ) < (w : ℕ) then (List.ofFn x).getD ((w : ℕ) * ((w : ℕ) - 1) / 2 + (u : ℕ)) false = true
          else if (w : ℕ) < (u : ℕ) then (List.ofFn x).getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (w : ℕ)) false = true
          else False)).card = (if (u : ℕ) < 2 * (k / 2) then k else k - 1)) →
      (C.eval (List.ofFn x) = true ↔
        ∃ S : Finset (Fin v), S.card = r ∧
          ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo D ∧
      D.size ≤ C.size + m + 1 ∧
      D.depth m ≤ C.depth N + 1 ∧
      ∀ b : Fin m → Bool,
        D.eval (List.ofFn b) = true ↔
          ∃ R : Finset (Fin k), R.card = r ∧ ∃ s : Fin k → Bool,
            ∀ i ∈ R, ∀ j ∈ R, (i : ℕ) < (j : ℕ) →
              (List.ofFn b).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = Bool.xor (s i) (s j)
  ) := by
  intro k r hk hr
  dsimp only
  intro C hC hyp
  have hσ' : ∀ (Big : ℕ), 2 * (k * (k - 1) / 2) + 1 ≤ Big → ∀ q,
      (flist (fsig k (k * (k - 1) / 2) Big) (2 * k)).getD q Big < 2 * (k * (k - 1) / 2) + 1 ∨
      Big ≤ (flist (fsig k (k * (k - 1) / 2) Big) (2 * k)).getD q Big := by
    intro Big hBig q
    rcases getD_mem_or (flist (fsig k (k * (k - 1) / 2) Big) (2 * k)) Big q with h | h
    · obtain ⟨u, w, huw, hw, he⟩ := flist_mem _ _ _ h
      rw [he]; exact fsig_range k _ Big rfl hBig u w huw hw
    · right; rw [h]

  have main : ∀ B : List Bool, B.length = k * (k - 1) / 2 →
      (Circuit.mk (pre (k * (k - 1) / 2) ++ C.gates.map (rm (rho (2 * k * (2 * k - 1) / 2)
          (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size)))))
        (rho (2 * k * (2 * k - 1) / 2) (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size))
          C.output)).eval B =
        C.eval (flist (fun u w => (Pl B (k * (k - 1) / 2)).getD
          (fsig k (k * (k - 1) / 2) (2 * (k * (k - 1) / 2) + 1 + C.size) u w) false) (2 * k)) ∧
      (Circuit.mk (pre (k * (k - 1) / 2) ++ C.gates.map (rm (rho (2 * k * (2 * k - 1) / 2)
          (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size)))))
        (rho (2 * k * (2 * k - 1) / 2) (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size))
          C.output)).depth (k * (k - 1) / 2) ≤ C.depth (2 * k * (2 * k - 1) / 2) + 1 ∧
      (Circuit.mk (pre (k * (k - 1) / 2) ++ C.gates.map (rm (rho (2 * k * (2 * k - 1) / 2)
          (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size)))))
        (rho (2 * k * (2 * k - 1) / 2) (2 * (k * (k - 1) / 2) + 1) (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size))
          C.output)).size = (pre (k * (k - 1) / 2)).length + C.size := by
    intro B hB
    have hw : (pre (k * (k - 1) / 2)).foldl stepW B = Pl B (k * (k - 1) / 2) := pre_wires B _ hB
    have hlenP : ((pre (k * (k - 1) / 2)).foldl stepW B).length = 2 * (k * (k - 1) / 2) + 1 := by
      rw [hw, Pl_length B _ hB]
    have := sim C (2 * k * (2 * k - 1) / 2) (k * (k - 1) / 2) (pre (k * (k - 1) / 2)) B
      (fun q => (flist (fsig k (k * (k - 1) / 2)
            (2 * (k * (k - 1) / 2) + 1 + C.size)) (2 * k)).getD q (2 * (k * (k - 1) / 2) + 1 + C.size))
      (flist (fun u w => (Pl B (k * (k - 1) / 2)).getD
          (fsig k (k * (k - 1) / 2) (2 * (k * (k - 1) / 2) + 1 + C.size) u w) false) (2 * k))
      (flist_length _ _)
      (by intro q _; rw [hlenP]; exact hσ' _ le_self_add q |>.imp id id)
      (by
        intro q hq
        rw [hw, ← flist_map (fsig k (k * (k - 1) / 2) (2 * (k * (k - 1) / 2) + 1 + C.size))
          (fun s => (Pl B (k * (k - 1) / 2)).getD s false)]
        apply getD_map_lt
        rw [flist_length]; exact hq)
      (pre_depths_le _)
      (by rw [hlenP, pre_depths]; simp; omega)
    rw [hlenP] at this
    exact this
  have m0 := main (List.replicate (k * (k - 1) / 2) false) (by simp)
  refine ⟨_, ?_, ?_, m0.2.1, ?_⟩
  · intro g hg
    simp only [List.mem_append, pre, List.mem_map, List.mem_singleton, List.mem_range] at hg
    rcases hg with (⟨t, _, rfl⟩ | rfl) | ⟨g', hg', rfl⟩
    · simp [notg]
    · simp
    · obtain ⟨h1, h2⟩ := hC g' hg'
      exact ⟨h1, by simpa [rm] using h2⟩
  · rw [m0.2.2]; simp [pre]; omega
  · intro b
    have hB : (List.ofFn b).length = k * (k - 1) / 2 := by simp
    rw [(main _ hB).1]
    generalize hXdef : flist (fun u w => (Pl (List.ofFn b) (k * (k - 1) / 2)).getD
          (fsig k (k * (k - 1) / 2) (2 * (k * (k - 1) / 2) + 1 + C.size) u w) false) (2 * k) = X
    have hX : X.length = 2 * k * (2 * k - 1) / 2 := by rw [← hXdef, flist_length]
    have hofn := ofFn_getD X _ hX
    have hH : ∀ u w, u < w → w < 2 * k → (Pl (List.ofFn b) (k * (k - 1) / 2)).getD
          (fsig k (k * (k - 1) / 2) (2 * (k * (k - 1) / 2) + 1 + C.size) u w) false =
          adjB k (fun t => (List.ofFn b).getD t false) u w := by
      intro u w h1 h2
      exact Pl_fsig k _ _ _ hB rfl (by omega) u w h1 h2
    have hXadj : ∀ u w, u < w → w < 2 * k →
        X.getD (w * (w - 1) / 2 + u) false = sadj k (fun t => (List.ofFn b).getD t false) u w := by
      intro u w h1 h2
      rw [← hXdef, flist_getD _ _ _ _ _ h1 h2, hH u w h1 h2, adjB_sadj _ _ _ _ h1]
    have hcard : (Finset.univ.filter (fun e : Fin (2 * k * (2 * k - 1) / 2) =>
        X.getD (e : ℕ) false = true)).card = 2 * k * (2 * k - 1) / 2 / 2 := by
      rw [Finset.card_filter,
        Fin.sum_univ_eq_sum_range (fun e => if X.getD e false = true then 1 else 0), ← hXdef,
        count_flist _ (2 * k) (2 * k) le_rfl]
      rw [← edges k (by omega) (fun t => (List.ofFn b).getD t false)]
      apply Finset.sum_congr rfl
      intro w hw
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Finset.mem_range] at hw hu
      rw [hH u w hu hw]
    have hdeg : ∀ u : Fin (2 * k),
        (Finset.univ.filter (fun w : Fin (2 * k) =>
          if (u : ℕ) < (w : ℕ) then (List.ofFn (fun e : Fin (2 * k * (2 * k - 1) / 2) =>
            X.getD (e : ℕ) false)).getD ((w : ℕ) * ((w : ℕ) - 1) / 2 + (u : ℕ)) false = true
          else if (w : ℕ) < (u : ℕ) then (List.ofFn (fun e : Fin (2 * k * (2 * k - 1) / 2) =>
            X.getD (e : ℕ) false)).getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (w : ℕ)) false = true
          else False)).card = (if (u : ℕ) < 2 * (k / 2) then k else k - 1) := by
      intro u
      rw [hofn]
      have hp : ∀ w : Fin (2 * k), ((if (u : ℕ) < (w : ℕ) then
            X.getD ((w : ℕ) * ((w : ℕ) - 1) / 2 + (u : ℕ)) false = true
          else if (w : ℕ) < (u : ℕ) then X.getD ((u : ℕ) * ((u : ℕ) - 1) / 2 + (w : ℕ)) false = true
          else False) ↔ ((w : ℕ) ≠ (u : ℕ) ∧ sadj k (fun t => (List.ofFn b).getD t false) u w = true)) := by
        intro w
        split_ifs with h1 h2
        · rw [hXadj _ _ h1 w.isLt]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
        · rw [hXadj _ _ h2 u.isLt, sadj_comm]; exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
        · exact ⟨False.elim, fun h => by omega⟩
      rw [Finset.filter_congr (fun w _ => hp w), Finset.card_filter]
      exact (Fin.sum_univ_eq_sum_range (fun w : ℕ => if w ≠ (u : ℕ) ∧
        sadj k (fun t => (List.ofFn b).getD t false) u w = true then 1 else 0) (2 * k)).trans
        (degree k _ u u.isLt)
    have hyp' := hyp (fun e => X.getD (e : ℕ) false) hcard hdeg
    rw [hofn] at hyp'
    rw [hyp']
    have hcl : (∃ S : Finset (Fin (2 * k)), S.card = r ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        X.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        (∃ S : Finset (Fin (2 * k)), S.card = r ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          sadj k (fun t => (List.ofFn b).getD t false) i j = true) := by
      apply exists_congr
      intro S
      apply and_congr Iff.rfl
      constructor
      · intro h i hi j hj hij
        rw [← hXadj _ _ hij j.isLt]; exact h i hi j hj hij
      · intro h i hi j hj hij
        rw [hXadj _ _ hij j.isLt]; exact h i hi j hj hij
    rw [hcl, clique_iff k r hr]
