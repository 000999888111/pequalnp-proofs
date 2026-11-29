import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1879

open PEqualNP.CircuitLowerBounds

theorem fold_prefix {α : Type} (F : List α → Gate → α) (gs : List Gate) (acc : List α) :
    ∃ t, gs.foldl (fun w g => w ++ [F w g]) acc = acc ++ t ∧ t.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (acc ++ [F acc g])
    refine ⟨[F acc g] ++ t, ?_, ?_⟩
    · simp [List.foldl_cons, ht]
    · simp [hl]

theorem fold_at {α : Type} (F : List α → Gate → α) (gs : List Gate) (g : Gate) (j : ℕ)
    (hj : gs[j]? = some g) (acc : List α) (d : α) :
    ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).length = acc.length + j ∧
    (gs.foldl (fun w g => w ++ [F w g]) acc).getD (acc.length + j) d =
      F ((gs.take j).foldl (fun w g => w ++ [F w g]) acc) g ∧
    ∀ a < acc.length + j, (gs.foldl (fun w g => w ++ [F w g]) acc).getD a d =
      ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).getD a d := by
  have hjl : j < gs.length := by
    rcases Nat.lt_or_ge j gs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hg : gs[j] = g := by
    rw [List.getElem?_eq_getElem hjl] at hj; exact Option.some.inj hj
  have hsplit : gs = gs.take j ++ g :: gs.drop (j+1) := by
    rw [← hg, ← List.drop_eq_getElem_cons hjl, List.take_append_drop]
  have htl : (gs.take j).length = j := by simp; omega
  obtain ⟨t, ht, hl⟩ := fold_prefix F (gs.take j) acc
  set mid := (gs.take j).foldl (fun w g => w ++ [F w g]) acc with hmid
  have hml : mid.length = acc.length + j := by rw [ht]; simp [hl, htl]
  obtain ⟨u, hu, -⟩ := fold_prefix F (gs.drop (j+1)) (mid ++ [F mid g])
  have hres : gs.foldl (fun w g => w ++ [F w g]) acc = mid ++ [F mid g] ++ u := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, ← hmid, hu]
  refine ⟨hml, ?_, ?_⟩
  · rw [hres, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp [hml]
  · intro a ha
    rw [hres, List.append_assoc, List.getD_append _ _ _ _ (by omega)]

def wv (gs : List Gate) (x : List Bool) (w : ℕ) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ x).getD w false

theorem wv_input (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    wv gs x w = x.getD w false := by
  unfold wv Circuit.wires
  obtain ⟨t, ht, -⟩ := fold_prefix
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs x
  simp only at ht ⊢
  rw [ht, List.getD_append _ _ _ _ hw]

theorem wv_or (gs : List Gate) (x : List Bool) (j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < x.length + j) (hb : b < x.length + j) :
    wv gs x (x.length + j) = (wv gs x a || wv gs x b) := by
  unfold wv Circuit.wires
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs _ j hj x false
  simp only at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp [GateOp.eval]

theorem wv_or2 (gs : List Gate) (x : List Bool) (N j a b : ℕ) (hx : x.length = N)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < N + j) (hb : b < N + j) :
    wv gs x (N + j) = (wv gs x a || wv gs x b) := by
  subst hx; exact wv_or gs x j a b hj ha hb

def cc (W q : ℕ) : ℕ := if q < W then q else 0

def wr (N n W : ℕ) (L : ℕ → ℕ → ℕ) (t i p : ℕ) : ℕ :=
  if t = 0 then L i p else N + (t-1)*(n*W) + i*W + p

def gt (N n W : ℕ) (L : ℕ → ℕ → ℕ) (g : ℕ) : Gate :=
  ⟨GateOp.or, [wr N n W L (g/(n*W)) (g%(n*W)/W) (cc W (2*(g%W))),
    wr N n W L (g/(n*W)) (g%(n*W)/W) (cc W (2*(g%W)+1))]⟩

def gts (N n W h : ℕ) (L : ℕ → ℕ → ℕ) : List Gate := (List.range (h*(n*W))).map (gt N n W L)

theorem gts_get (N n W h : ℕ) (L : ℕ → ℕ → ℕ) (j : ℕ) (hj : j < h*(n*W)) :
    (gts N n W h L)[j]? = some (gt N n W L j) := by
  simp [gts, List.getElem?_range hj]

theorem cc_lt (W q : ℕ) (hW : 0 < W) : cc W q < W := by
  unfold cc; split_ifs <;> omega

theorem dec3 (n W t i p : ℕ) (hW : 0 < W) (hi : i < n) (hp : p < W) :
    (t*(n*W) + i*W + p) / (n*W) = t ∧ (t*(n*W) + i*W + p) % (n*W) / W = i ∧
      (t*(n*W) + i*W + p) % W = p := by
  have hnW : 0 < n*W := Nat.mul_pos (by omega) hW
  have hlt : i*W + p < n*W := by nlinarith
  have e1 : t*(n*W) + i*W + p = (n*W)*t + (i*W + p) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, Nat.mul_add_div hnW, Nat.div_eq_of_lt hlt]; simp
  · rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [show i*W + p = W*i + p by ring, Nat.mul_add_div hW, Nat.div_eq_of_lt hp]; simp
  · rw [show t*(n*W) + i*W + p = W*(t*n + i) + p by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

theorem wr_lt (N n W : ℕ) (L : ℕ → ℕ → ℕ) (hL : ∀ i r, L i r < N) (g : ℕ) (hW : 0 < W)
    (hn : 0 < n) (q : ℕ) (hq : q < W) : wr N n W L (g/(n*W)) (g%(n*W)/W) q < N + g := by
  have hnW : 0 < n*W := Nat.mul_pos hn hW
  unfold wr
  split_ifs with h0
  · have := hL (g%(n*W)/W) q; omega
  · have h1 : g % (n*W) / W < n :=
      (Nat.div_lt_iff_lt_mul hW).mpr (Nat.mod_lt _ hnW)
    have h2 : (g % (n*W) / W) * W + q < n*W := by nlinarith
    have h4 := Nat.div_add_mod g (n*W)
    have h5 : (g/(n*W) - 1)*(n*W) + n*W = (n*W)*(g/(n*W)) := by
      rw [mul_comm (n*W) (g/(n*W)), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    generalize (g/(n*W) - 1)*(n*W) = A at h5 ⊢
    generalize (n*W)*(g/(n*W)) = B at h4 h5
    omega

theorem ofFn_getD (N : ℕ) (l : Fin N) (w : ℕ) (hw : w < N) :
    (List.ofFn (fun h : Fin N => decide (h = l))).getD w false = decide (w = l.val) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hw, Fin.ext_iff]

theorem sem (n h : ℕ) (hn : 0 < n) (L : ℕ → ℕ → ℕ) (hL : ∀ i r, L i r < 2*n) (l : Fin (2*n)) :
    ∀ t ≤ h, ∀ i < n, ∀ p, p*2^t + 2^t ≤ 2^h →
      wv (gts (2*n) n (2^h) h L) (List.ofFn (fun h : Fin (2*n) => decide (h = l)))
        (wr (2*n) n (2^h) L t i p) = decide (∃ r < 2^t, L i (p*2^t + r) = l.val) := by
  have hW : 0 < 2^h := Nat.two_pow_pos h
  have hxl : (List.ofFn (fun h : Fin (2*n) => decide (h = l))).length = 2*n := by simp
  intro t
  induction t with
  | zero =>
    intro _ i _ p _
    simp only [wr, ite_true]
    rw [wv_input _ _ _ (by rw [hxl]; exact hL i p), ofFn_getD _ l _ (hL i p)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · intro e; exact ⟨0, by omega, by simpa using e⟩
    · rintro ⟨r, hr, e⟩; obtain rfl : r = 0 := by omega
      simpa using e
  | succ t ih =>
    intro ht i hi p hp
    have hP : 2^(t+1) = 2 * 2^t := by rw [pow_succ]; ring
    have hP0 : 0 < 2^t := Nat.two_pow_pos t
    have hpW : p < 2^h := by nlinarith
    have h2p : 2*p+1 < 2^h := by nlinarith
    have hj : t*(n*2^h) + i*2^h + p < h*(n*2^h) := by
      have : i*2^h + p < n*2^h := by nlinarith
      have : (t+1)*(n*2^h) ≤ h*(n*2^h) := Nat.mul_le_mul_right _ ht
      nlinarith
    obtain ⟨d1, d2, d3⟩ := dec3 n (2^h) t i p hW hi hpW
    have hg := gts_get (2*n) n (2^h) h L _ hj
    have ra := wr_lt (2*n) n (2^h) L hL (t*(n*2^h) + i*2^h + p) hW hn _ (cc_lt _ (2*p) hW)
    have rb := wr_lt (2*n) n (2^h) L hL (t*(n*2^h) + i*2^h + p) hW hn _ (cc_lt _ (2*p+1) hW)
    rw [d1, d2] at ra rb
    unfold gt at hg
    rw [d1, d2, d3] at hg
    have c1 : cc (2^h) (2*p) = 2*p := by unfold cc; simp; omega
    have c2 : cc (2^h) (2*p+1) = 2*p+1 := by unfold cc; simp; omega
    rw [c1] at hg ra
    rw [c2] at hg rb
    have hw : wr (2*n) n (2^h) L (t+1) i p = 2*n + (t*(n*2^h) + i*2^h + p) := by
      simp [wr]; ring
    rw [hw, wv_or2 _ _ _ _ _ _ hxl hg ra rb, ih (by omega) i hi (2*p) (by nlinarith),
      ih (by omega) i hi (2*p+1) (by nlinarith)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [hP]
    constructor
    · rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩)
      · exact ⟨r, by omega, by rw [← e]; congr 1; ring⟩
      · exact ⟨2^t + r, by omega, by rw [← e]; congr 1; ring⟩
    · rintro ⟨r, hr, e⟩
      rcases Nat.lt_or_ge r (2^t) with hr2 | hr2
      · left; exact ⟨r, hr2, by rw [← e]; congr 1; ring⟩
      · right
        refine ⟨r - 2^t, by omega, ?_⟩
        rw [← e]; congr 1
        have : r = 2^t + (r - 2^t) := by omega
        conv_rhs => rw [this]
        ring

theorem orckt (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (L : ℕ → ℕ → ℕ) (hL : ∀ i r, L i r < 2*n) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ i < n, ∃ w < 2*n + C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ r < 2^h, L i r = l.val)) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j) := by
  have hW : 0 < 2^h := Nat.two_pow_pos h
  have hnW : 0 < n * 2^h := Nat.mul_pos hn hW
  have gat : ∀ j < h*(n*2^h), PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gts (2*n) n (2^h) h L, 0⟩ j =
      gt (2*n) n (2^h) L j := by
    intro j hj
    simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, gts_get _ _ _ _ _ j hj]
  have glen : (gts (2*n) n (2^h) h L).length = h*(n*2^h) := by simp [gts]
  refine ⟨⟨gts (2*n) n (2^h) h L, 0⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj w hw
    simp only [glen] at hj
    rw [gat j hj] at hw
    simp only [gt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wr_lt _ _ _ L hL j hW hn _ (cc_lt _ _ hW)
    · exact wr_lt _ _ _ L hL j hW hn _ (cc_lt _ _ hW)
  · intro g hg
    simp only [gts, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg
    simp [gt]
  · intro i hi
    refine ⟨wr (2*n) n (2^h) L h i 0, ?_, ?_⟩
    · have : i*2^h < n*2^h := Nat.mul_lt_mul_of_pos_right hi hW
      have e : (h-1+1)*(n*2^h) = h*(n*2^h) := by rw [Nat.sub_add_cancel hh]
      have hh0 : h ≠ 0 := by omega
      simp only [wr, hh0, ite_false, Circuit.size, glen]
      nlinarith
    · intro l
      have := sem n h hn L hL l h le_rfl i hi 0 (by simp)
      simp only [zero_mul, zero_add] at this
      exact this
  · refine ⟨fun w => if w < 2*n then 0 else (w - 2*n)/(n*2^h) + 1, fun w hw => by simp [hw], ?_⟩
    intro j hj
    simp only [Circuit.size, glen] at hj
    have hlv : ∀ j, (if 2*n + j < 2*n then 0 else (2*n + j - 2*n)/(n*2^h) + 1) = j/(n*2^h) + 1 := by
      intro j; simp
    refine ⟨?_, ?_⟩
    · show (if 2*n + j < 2*n then 0 else (2*n + j - 2*n)/(n*2^h) + 1) ≤ h
      rw [hlv]
      have : j/(n*2^h) < h := (Nat.div_lt_iff_lt_mul hnW).mpr hj
      omega
    · intro w hw
      show (if w < 2*n then 0 else (w - 2*n)/(n*2^h) + 1) <
        (if 2*n + j < 2*n then 0 else (2*n + j - 2*n)/(n*2^h) + 1)
      rw [hlv]
      rw [gat j hj] at hw
      simp only [gt, List.mem_cons, List.not_mem_nil, or_false] at hw
      have key : ∀ q < 2^h, (if wr (2*n) n (2^h) L (j/(n*2^h)) (j%(n*2^h)/2^h) q < 2*n then 0 else
          (wr (2*n) n (2^h) L (j/(n*2^h)) (j%(n*2^h)/2^h) q - 2*n)/(n*2^h) + 1) < j/(n*2^h) + 1 := by
        intro q hq
        unfold wr
        split_ifs with h0 h1
        · omega
        · exact absurd (hL _ _) h1
        · omega
        · have h1 : j % (n*2^h) / 2^h < n :=
            (Nat.div_lt_iff_lt_mul hW).mpr (Nat.mod_lt _ hnW)
          have := (dec3 n (2^h) (j/(n*2^h) - 1) (j%(n*2^h)/2^h) q hW h1 hq).1
          rw [show 2*n + (j/(n*2^h) - 1)*(n*2^h) + j%(n*2^h)/2^h*2^h + q - 2*n =
            (j/(n*2^h) - 1)*(n*2^h) + j%(n*2^h)/2^h*2^h + q by omega, this]
          have hne : ¬ (j/(n*2^h) = 0) := by assumption
          have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
          omega
      rcases hw with rfl | rfl
      · exact key _ (cc_lt _ _ hW)
      · exact key _ (cc_lt _ _ hW)

theorem amgm (a μ : ℝ) (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    ∀ k : ℕ, a^k * ((k+1)*μ - k*a) ≤ μ^(k+1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have key : a*(((k:ℝ)+1+1)*μ - ((k:ℝ)+1)*a) ≤ μ*(((k:ℝ)+1)*μ - k*a) := by
      nlinarith [sq_nonneg (μ-a)]
    have hak : 0 ≤ a^k := pow_nonneg ha k
    push_cast
    calc a^(k+1) * (((k:ℝ)+1+1)*μ - ((k:ℝ)+1)*a)
        = a^k * (a*(((k:ℝ)+1+1)*μ - ((k:ℝ)+1)*a)) := by ring
      _ ≤ a^k * (μ*(((k:ℝ)+1)*μ - k*a)) := mul_le_mul_of_nonneg_left key hak
      _ = μ * (a^k * (((k:ℝ)+1)*μ - k*a)) := by ring
      _ ≤ μ * μ^(k+1) := mul_le_mul_of_nonneg_left ih hμ
      _ = μ^(k+1+1) := by ring

theorem alg (e1 e0 y s : ℝ) (N k : ℕ) (hN : 0 < N) (hy : 0 ≤ y) (he1 : 0 ≤ e1) (he0 : 0 ≤ e0)
    (hs : 0 ≤ s) (i1 : e1 * (N:ℝ)^(k+1) ≤ (N.choose (k+1)) * s^(k+1))
    (i0 : e0 * (N:ℝ)^k ≤ (N.choose k) * s^k) :
    (e1 + y*e0) * ((N:ℝ)+1)^(k+1) ≤ ((N+1).choose (k+1)) * (y+s)^(k+1) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ : ∃ a, a = s / N := ⟨_, rfl⟩
  have hsa : s = N * a := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg hs hNr.le
  have b1 : e1 ≤ (N.choose (k+1)) * a^(k+1) := by
    rw [hsa, mul_pow] at i1
    have hpos : (0:ℝ) < (N:ℝ)^(k+1) := pow_pos hNr _
    nlinarith
  have b0 : e0 ≤ (N.choose k) * a^k := by
    rw [hsa, mul_pow] at i0
    have hpos : (0:ℝ) < (N:ℝ)^k := pow_pos hNr _
    nlinarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (N*a + y)/(N+1) := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hyμ : y = (N+1)*μ - N*a := by rw [hμ]; field_simp; ring
  have hsy : y + s = (N+1)*μ := by rw [hsa, hyμ]; ring
  rw [hsy, mul_pow]
  have hq : (0:ℝ) ≤ ((N:ℝ)+1)^(k+1) := by positivity
  suffices hsuf : e1 + y * e0 ≤ ((N+1).choose (k+1) : ℝ) * μ^(k+1) by
    nlinarith
  have c2 : ((N+1).choose (k+1) : ℝ) * (k+1) = (N+1) * N.choose k := by
    have := Nat.add_one_mul_choose_eq N k
    exact_mod_cast this.symm
  rcases Nat.lt_or_ge N k with hkN | hkN
  · have z0 : N.choose k = 0 := Nat.choose_eq_zero_of_lt hkN
    have z1 : N.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [z0, Nat.cast_zero, zero_mul] at b0
    rw [z1, Nat.cast_zero, zero_mul] at b1
    have q0 : e0 = 0 := le_antisymm b0 he0
    have q1 : e1 = 0 := le_antisymm b1 he1
    rw [q0, q1]
    have : (0:ℝ) ≤ ((N+1).choose (k+1) : ℝ) * μ^(k+1) := by positivity
    linarith
  have c1 : (N.choose (k+1) : ℝ) * (k+1) = N.choose k * ((N:ℝ) - k) := by
    have := Nat.choose_succ_right_eq N k
    have h3 : ((N - k : ℕ) : ℝ) = (N:ℝ) - k := by rw [Nat.cast_sub hkN]
    rw [← h3]; exact_mod_cast this
  have am := amgm a μ ha0 hμ0 k
  have hB : (0:ℝ) ≤ N.choose k := by positivity
  have hk1 : (0:ℝ) < k+1 := by positivity
  have t1 : e1 * (k+1) ≤ (N.choose (k+1)) * a^(k+1) * (k+1) :=
    mul_le_mul_of_nonneg_right b1 hk1.le
  have t2 : y * e0 * (k+1) ≤ y * ((N.choose k) * a^k) * (k+1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b0 hy) hk1.le
  have e3 : (N.choose (k+1) : ℝ) * a^(k+1) * (k+1) + y * ((N.choose k) * a^k) * (k+1) =
      (N.choose k) * (N+1) * (a^k * ((k+1)*μ - k*a)) := by
    rw [show (N.choose (k+1) : ℝ) * a^(k+1) * (k+1) = (N.choose (k+1) * (k+1)) * a^(k+1) by ring,
      c1, hyμ]; ring
  have step2 : (N.choose k : ℝ) * (N+1) * (a^k * ((k+1)*μ - k*a)) ≤ (N.choose k) * (N+1) * μ^(k+1) :=
    mul_le_mul_of_nonneg_left am (by positivity)
  have : (e1 + y*e0) * (k+1) ≤ ((N+1).choose (k+1) : ℝ) * μ^(k+1) * (k+1) := by
    rw [show ((N+1).choose (k+1) : ℝ) * μ^(k+1) * (k+1) = ((N+1).choose (k+1) * (k+1)) * μ^(k+1) by ring, c2]
    linarith
  exact le_of_mul_le_mul_right this hk1

theorem mac {α : Type} [DecidableEq α] (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) (U : Finset α) :
    ∀ k, (∑ S ∈ U.powersetCard k, ∏ e ∈ S, c e) * (U.card:ℝ)^k ≤
      (U.card.choose k) * (∑ e ∈ U, c e)^k := by
  induction U using Finset.induction_on with
  | empty => intro k; cases k <;> simp
  | insert x U hx ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image,
        Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
      rotate_left
      · intro S hS T hT hST
        have h1 : x ∉ S := fun h => hx ((Finset.mem_powersetCard.mp hS).1 h)
        have h2 : x ∉ T := fun h => hx ((Finset.mem_powersetCard.mp hT).1 h)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
        exact congrArg (fun z => Finset.erase z x) hST
      · rw [Finset.disjoint_left]
        intro S hS hS2
        obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS2
        exact hx ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self x T))
      have hp : ∀ S ∈ U.powersetCard k, ∏ e ∈ insert x S, c e = c x * ∏ e ∈ S, c e := by
        intro S hS
        exact Finset.prod_insert (fun h => hx ((Finset.mem_powersetCard.mp hS).1 h))
      rw [Finset.sum_congr rfl hp, ← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos U.card with hN | hN
      · have hU : U = ∅ := Finset.card_eq_zero.mp hN
        subst hU
        have z : ∀ j, (∅ : Finset α).powersetCard (j+1) = ∅ :=
          fun j => Finset.powersetCard_eq_empty.mpr (by simp)
        cases k <;> simp [z]
        have := hc x
        positivity
      push_cast
      exact alg _ _ _ _ _ k hN (hc x)
        (Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun e _ => hc e)))
        (Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun e _ => hc e)))
        (Finset.sum_nonneg (fun e _ => hc e)) (ih (k+1)) (ih k)

abbrev cr (m i j : ℕ) : Prop := i < 2*m ∧ j < 2*m ∧ i/2 ≠ j/2

abbrev ky (i j : ℕ) : Finset ℕ := {i/2, j/2}

abbrev db (i j : ℕ) : Prop := (i%2 = j%2 ↔ i/2 < j/2)

def outN (m : ℕ) (T : Finset (Finset ℕ)) (i b : ℕ) : ℕ :=
  if i/2 = m then 2*b else if b = i/2 then (if i%2 = 0 then i+1 else 2*m)
  else 2*b + (if (db i (2*b) ↔ ({i/2, b} : Finset ℕ) ∈ T) then 0 else 1)

theorem sub (m : ℕ) (T : Finset (Finset ℕ)) (i j : ℕ) (h : cr m i j) (hd : db i j ↔ ky i j ∈ T) :
    j/2 < m ∧ outN m T i (j/2) = j := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, ?_⟩
  have e1 : i/2 ≠ m := by omega
  have e2 : j/2 ≠ i/2 := fun e => h3 e.symm
  simp only [outN, e1, e2, ite_false]
  have e3 : (2*(j/2))/2 = j/2 := by omega
  have e4 : (2*(j/2))%2 = 0 := by omega
  simp only [ky] at hd
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have : db i (2*(j/2)) ↔ db i j := by simp only [db, e3, e4, hj]
    rw [if_pos (this.trans hd)]; omega
  · have : db i (2*(j/2)) ↔ ¬ db i j := by simp only [db, e3, e4, hj]; omega
    rw [if_neg (fun hh => by tauto)]; omega

theorem tour (n m : ℕ) (hn : n = 2*m ∨ n = 2*m+1) (T : Finset (Finset ℕ)) (i z : ℕ)
    (hi : i < n) (hz : z < n) (hiz : i ≠ z) :
    (∃ b < m, outN m T i b = z) ∨ (∃ b < m, outN m T z b = i) := by
  by_cases hi2 : i/2 = m
  · have hz2 : z/2 ≠ m := by omega
    rcases Nat.mod_two_eq_zero_or_one z with hzp | hzp
    · left; exact ⟨z/2, by omega, by simp only [outN, hi2, ite_true]; omega⟩
    · right; refine ⟨z/2, by omega, ?_⟩
      simp only [outN, hz2, ite_false, ite_true, hzp, one_ne_zero, ite_false]; omega
  by_cases hz2 : z/2 = m
  · rcases Nat.mod_two_eq_zero_or_one i with hip | hip
    · right; exact ⟨i/2, by omega, by simp only [outN, hz2, ite_true]; omega⟩
    · left; refine ⟨i/2, by omega, ?_⟩
      simp only [outN, hi2, ite_false, ite_true, hip, one_ne_zero, ite_false]; omega
  by_cases hb : i/2 = z/2
  · rcases Nat.mod_two_eq_zero_or_one i with hip | hip
    · left; refine ⟨i/2, by omega, ?_⟩
      simp only [outN, hi2, ite_false, ite_true, hip, one_ne_zero, ite_false]; omega
    · right; refine ⟨z/2, by omega, ?_⟩
      have hzp : z%2 = 0 := by omega
      simp only [outN, hz2, ite_false, ite_true, hzp, one_ne_zero, ite_false]; omega
  have hc : ({z/2, i/2} : Finset ℕ) = {i/2, z/2} := Finset.pair_comm _ _
  have hb' : z/2 ≠ i/2 := fun e => hb e.symm
  have q1 : (2*(z/2))/2 = z/2 := by omega
  have q2 : (2*(z/2))%2 = 0 := by omega
  have q3 : (2*(i/2))/2 = i/2 := by omega
  have q4 : (2*(i/2))%2 = 0 := by omega
  by_cases ht : ({i/2, z/2} : Finset ℕ) ∈ T
  · by_cases hd : db i z
    · left; refine ⟨z/2, by omega, ?_⟩
      simp only [outN, hi2, hb', ite_false]
      rcases Nat.mod_two_eq_zero_or_one z with hzp | hzp
      · rw [if_pos]; omega
        simp only [db, q1, q2, ht, iff_true] at hd ⊢; omega
      · rw [if_neg]; omega
        simp only [db, q1, q2, ht, iff_true, iff_false] at hd ⊢; omega
    · right; refine ⟨i/2, by omega, ?_⟩
      simp only [outN, hz2, hb, ite_false, hc]
      rcases Nat.mod_two_eq_zero_or_one i with hip | hip
      · rw [if_pos]; omega
        simp only [db, q3, q4, ht, iff_true, iff_false] at hd ⊢; omega
      · rw [if_neg]; omega
        simp only [db, q3, q4, ht, iff_true, iff_false] at hd ⊢; omega
  · by_cases hd : db i z
    · right; refine ⟨i/2, by omega, ?_⟩
      simp only [outN, hz2, hb, ite_false, hc]
      rcases Nat.mod_two_eq_zero_or_one i with hip | hip
      · rw [if_pos]; omega
        simp only [db, q3, q4, ht, iff_true, iff_false] at hd ⊢; omega
      · rw [if_neg]; omega
        simp only [db, q3, q4, ht, iff_true, iff_false] at hd ⊢; omega
    · left; refine ⟨z/2, by omega, ?_⟩
      simp only [outN, hi2, hb', ite_false]
      rcases Nat.mod_two_eq_zero_or_one z with hzp | hzp
      · rw [if_pos]; omega
        simp only [db, q1, q2, ht, iff_true, iff_false] at hd ⊢; omega
      · rw [if_neg]; omega
        simp only [db, q1, q2, ht, iff_true, iff_false] at hd ⊢; omega

def fib (n m : ℕ) (e : Finset ℕ) (b : Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => cr m p.1 p.2 ∧ ky p.1 p.2 = e ∧ (db p.1 p.2 ↔ b = true))

theorem pair_of (m : ℕ) (e : Finset ℕ) (he : e ∈ (Finset.range m).powersetCard 2) :
    ∃ a c, a < m ∧ c < m ∧ a ≠ c ∧ e = {a, c} := by
  rw [Finset.mem_powersetCard] at he
  obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp he.2
  have ha := he.1 (Finset.mem_insert_self a {c})
  have hc := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  simp only [Finset.mem_range] at ha hc
  exact ⟨a, c, ha, hc, hac, rfl⟩

theorem blk_card (n m a c : ℕ) (hm : 2*m ≤ n) (ha : a < m) (hc : c < m) (hac : a ≠ c) :
    (Finset.univ.filter (fun i : Fin n => i.val/2 ∈ ({a, c} : Finset ℕ))).card = 4 := by
  have hinj : Set.InjOn (fun i : Fin n => i.val)
      (Finset.univ.filter (fun i : Fin n => i.val/2 ∈ ({a, c} : Finset ℕ)) : Set (Fin n)) :=
    fun x _ y _ hxy => Fin.ext hxy
  rw [← Finset.card_image_of_injOn hinj]
  have : (Finset.univ.filter (fun i : Fin n => i.val/2 ∈ ({a, c} : Finset ℕ))).image (fun i : Fin n => i.val)
      = {2*a, 2*a+1, 2*c, 2*c+1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hx; exact ⟨⟨x, by omega⟩, by simp only; omega, rfl⟩
  rw [this]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_pair (by omega)]

theorem fib_card (n m : ℕ) (hm : 2*m ≤ n) (e : Finset ℕ) (he : e ∈ (Finset.range m).powersetCard 2)
    (b : Bool) : (fib n m e b).card = 4 := by
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := pair_of m e he
  have hinj : Set.InjOn Prod.fst (fib n m {a, c} b : Set (Fin n × Fin n)) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
    simp only at hpq
    subst hpq
    simp only [fib, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hp
    obtain ⟨⟨g1, g2, g3⟩, g4, g5⟩ := hq
    have hj : j.val/2 = j'.val/2 := by
      have m1 : j.val/2 ∈ ({i.val/2, j'.val/2} : Finset ℕ) := by
        rw [ky] at h4 g4; rw [g4, ← h4]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1
      omega
    have hd := h5.trans g5.symm
    simp only [db, hj] at hd
    have : j.val = j'.val := by omega
    rw [Fin.ext this]
  rw [← Finset.card_image_of_injOn hinj, ← blk_card n m a c hm ha hc hac]
  congr 1
  ext i
  simp only [fib, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨j, -, h4, -⟩
    rw [← h4]; simp
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨o, ho, hoe⟩ : ∃ o, o < m ∧ o ≠ i.val/2 ∧ ({i.val/2, o} : Finset ℕ) = {a, c} := by
      rcases hi with hi | hi
      · exact ⟨c, hc, by omega, by rw [hi]⟩
      · exact ⟨a, ha, by omega, by rw [hi, Finset.pair_comm]⟩
    have hi2 : i.val < 2*m := by
      have : i.val/2 < m := by rcases hi with hi | hi <;> omega
      omega
    by_cases hb : (db i.val (2*o) ↔ b = true)
    · refine ⟨⟨2*o, by omega⟩, ⟨hi2, by simp only; omega, by simp only; omega⟩, ?_, ?_⟩
      · simp only [ky]; rw [show 2*o/2 = o by omega]; exact hoe.2
      · exact hb
    · refine ⟨⟨2*o+1, by omega⟩, ⟨hi2, by simp only; omega, by simp only; omega⟩, ?_, ?_⟩
      · simp only [ky]; rw [show (2*o+1)/2 = o by omega]; exact hoe.2
      · simp only [db] at hb ⊢
        rw [show (2*o+1)/2 = o by omega]
        rw [show (2*o)/2 = o by omega] at hb
        cases b <;> simp at hb ⊢ <;> omega

def pr (n m : ℕ) (S T : Finset (Finset ℕ)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j = i ∨ (cr m i j ∧ ky i j ∈ S ∧ (db i j ↔ ky i j ∈ T)))

def tA (n m : ℕ) (T : Finset (Finset ℕ)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val ∈ insert i.val ((Finset.range m).image (outN m T i.val)))

theorem pr_sub (n m : ℕ) (S T : Finset (Finset ℕ)) (i : Fin n) : pr n m S T i ⊆ tA n m T i := by
  intro j hj
  simp only [pr, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [tA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range]
  rcases hj with rfl | ⟨h1, -, h3⟩
  · left; rfl
  · right; exact ⟨_, (sub m T i j h1 h3).1, (sub m T i j h1 h3).2⟩

theorem tA_self (n m : ℕ) (T : Finset (Finset ℕ)) (i : Fin n) : i ∈ tA n m T i := by
  simp [tA]

theorem tA_tour (n m : ℕ) (hn : n = 2*m ∨ n = 2*m+1) (T : Finset (Finset ℕ)) (i z : Fin n)
    (hiz : i ≠ z) : z ∈ tA n m T i ∨ i ∈ tA n m T z := by
  have hv : i.val ≠ z.val := fun e => hiz (Fin.ext e)
  simp only [tA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range]
  rcases tour n m hn T i z i.2 z.2 hv with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
  · left; right; exact ⟨b, hb, e⟩
  · right; right; exact ⟨b, hb, e⟩

theorem tA_card (n m : ℕ) (T : Finset (Finset ℕ)) (i : Fin n) : (tA n m T i).card ≤ m + 1 := by
  have hinj : Set.InjOn (fun j : Fin n => j.val) (tA n m T i : Set (Fin n)) :=
    fun x _ y _ hxy => Fin.ext hxy
  have h1 : (tA n m T i).image (fun j : Fin n => j.val) ⊆
      insert i.val ((Finset.range m).image (outN m T i.val)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [tA, Finset.mem_filter] at hj
    exact hj.2
  calc (tA n m T i).card = ((tA n m T i).image (fun j : Fin n => j.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (insert i.val ((Finset.range m).image (outN m T i.val))).card := Finset.card_le_card h1
    _ ≤ ((Finset.range m).image (outN m T i.val)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.range m).card + 1 := by
        have := Finset.card_image_le (s := Finset.range m) (f := outN m T i.val); omega
    _ = m + 1 := by simp

theorem pr_sum (n m : ℕ) (hm : 2*m ≤ n) (S T : Finset (Finset ℕ))
    (hS : S ⊆ (Finset.range m).powersetCard 2) :
    Finset.univ.sum (fun i : Fin n => ((pr n m S T i).erase i).card) = 4 * S.card := by
  have h1 : ∀ i : Fin n, ((pr n m S T i).erase i).card =
      (Finset.univ.filter (fun j : Fin n => cr m i j ∧ ky i j ∈ S ∧ (db i j ↔ ky i j ∈ T))).card := by
    intro i
    congr 1
    ext j
    simp only [pr, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, rfl | h⟩
      · exact absurd rfl hne
      · exact h
    · intro h
      refine ⟨fun e => ?_, Or.inr h⟩
      subst e; exact h.1.2.2 rfl
  simp only [h1]
  have h2 : Finset.univ.sum (fun i : Fin n =>
      (Finset.univ.filter (fun j : Fin n => cr m i j ∧ ky i j ∈ S ∧ (db i j ↔ ky i j ∈ T))).card) =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        cr m p.1 p.2 ∧ ky p.1 p.2 ∈ S ∧ (db p.1 p.2 ↔ ky p.1 p.2 ∈ T))).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.card_filter]
  rw [h2, Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => ky p.1 p.2) (t := S)]
  · rw [Finset.sum_const_nat (m := 4)]
    · ring
    intro e he
    rw [← fib_card n m hm e (hS he) (decide (e ∈ T))]
    congr 1
    ext p
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rw [h4] at h3; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩
      rw [← h4] at h3 ⊢; exact ⟨⟨h1, h4 ▸ he, h3⟩, rfl⟩
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    exact hp.2.1

theorem fib_mem (n m : ℕ) (S T : Finset (Finset ℕ)) (e : Finset ℕ) (he : e ∈ S) (p : Fin n × Fin n)
    (hp : p ∈ fib n m e (decide (e ∈ T))) : p.2 ∈ pr n m S T p.1 := by
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [pr, Finset.mem_filter, Finset.mem_univ, true_and]
  right; rw [h2]; exact ⟨h1, he, h3⟩

theorem pr_rec (n m : ℕ) (hm : 2*m ≤ n) (S T S' T' : Finset (Finset ℕ))
    (hS : S ⊆ (Finset.range m).powersetCard 2) (heq : pr n m S T = pr n m S' T') :
    ∀ e ∈ S, e ∈ S' ∧ (e ∈ T ↔ e ∈ T') := by
  intro e he
  have hc := fib_card n m hm e (hS he) (decide (e ∈ T))
  obtain ⟨p, hp⟩ : (fib n m e (decide (e ∈ T))).Nonempty := by
    rw [← Finset.card_pos, hc]; omega
  have h1 := fib_mem n m S T e he p hp
  rw [heq] at h1
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
  simp only [pr, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨g1, g2, g3⟩ := hp
  rcases h1 with h1 | ⟨-, h2, h3⟩
  · exact absurd (congrArg Fin.val h1) (fun e => g1.2.2 (by rw [e]))
  · rw [g2] at h2 h3
    exact ⟨h2, g3.symm.trans h3⟩

abbrev al (n m : ℕ) (A : Fin n → Finset (Fin n)) (e : Finset ℕ) (b : Bool) : Prop :=
  ∀ p ∈ fib n m e b, p.2 ∈ A p.1

def cv (n m : ℕ) (A : Fin n → Finset (Fin n)) (e : Finset ℕ) : ℕ :=
  (if al n m A e true then 1 else 0) + (if al n m A e false then 1 else 0)

theorem cnt_S (n m : ℕ) (A : Fin n → Finset (Fin n)) (S : Finset (Finset ℕ)) :
    (S.powerset.filter (fun T => ∀ i, pr n m S T i ⊆ A i)).card ≤ ∏ e ∈ S, cv n m A e := by
  unfold cv
  rw [Finset.prod_add, Finset.card_filter]
  apply Finset.sum_le_sum
  intro T hT
  rw [Finset.prod_boole, Finset.prod_boole, ite_zero_mul_ite_zero]
  split_ifs with h1 h2
  · simp
  · exfalso; apply h2
    have hT' := Finset.mem_powerset.mp hT
    constructor
    · intro e he p hp
      have := fib_mem n m S T e (hT' he) p (by simpa [he] using hp)
      exact h1 p.1 this
    · intro e he p hp
      have he' := Finset.mem_sdiff.mp he
      have := fib_mem n m S T e he'.1 p (by simpa [he'.2] using hp)
      exact h1 p.1 this
  · simp
  · simp

theorem ky_mem (m i j : ℕ) (h : cr m i j) : ky i j ∈ (Finset.range m).powersetCard 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Finset.mem_powersetCard]
  refine ⟨?_, Finset.card_pair h3⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_range]; omega

theorem ubd (n m : ℕ) (hm : 2*m ≤ n) (A : Fin n → Finset (Fin n)) :
    4 * ((Finset.range m).powersetCard 2).sum (fun e => cv n m A e) +
      Finset.univ.sum (fun i : Fin n => (Finset.univ.filter (fun j : Fin n =>
        i.val < 2*m ∧ j.val < 2*m ∧ i.val/2 ≠ j.val/2 ∧ j ∉ A i)).card) ≤
      8 * ((Finset.range m).powersetCard 2).card := by
  set P := (Finset.range m).powersetCard 2
  have h2 : Finset.univ.sum (fun i : Fin n => (Finset.univ.filter (fun j : Fin n =>
        i.val < 2*m ∧ j.val < 2*m ∧ i.val/2 ≠ j.val/2 ∧ j ∉ A i)).card) =
      (Finset.univ.filter (fun p : Fin n × Fin n => cr m p.1 p.2 ∧ p.2 ∉ A p.1)).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.card_filter, cr, and_assoc]
  rw [h2, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n => (ky p.1 p.2, decide (db p.1 p.2))) (t := P ×ˢ Finset.univ)]
  rotate_left
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ky_mem m _ _ hp.1, Finset.mem_univ _⟩)
  have h3 : P.sum (fun e => cv n m A e) = (P ×ˢ (Finset.univ : Finset Bool)).sum
      (fun q => if al n m A q.1 q.2 then 1 else 0) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]; rfl
  have h4 : 8 * P.card = (P ×ˢ (Finset.univ : Finset Bool)).sum (fun _ => 4) := by
    simp [Finset.card_product]; ring
  rw [h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨e, b⟩ hq
  have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => cr m p.1 p.2 ∧ p.2 ∉ A p.1)).filter
      (fun p => (ky p.1 p.2, decide (db p.1 p.2)) = (e, b)) ⊆ fib n m e b := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hp
    refine ⟨h1, h2, ?_⟩
    rw [← h3]; simp
  have hc := fib_card n m hm e (Finset.mem_product.mp hq).1 b
  have hle := Finset.card_le_card hsub
  split_ifs with ha
  · have : (Finset.univ.filter (fun p : Fin n × Fin n => cr m p.1 p.2 ∧ p.2 ∉ A p.1)).filter
        (fun p => (ky p.1 p.2, decide (db p.1 p.2)) = (e, b)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h5 := hsub hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp.1.2 (ha p h5)
    rw [this]; simp
  · omega

theorem getD_cases (lst : List ℕ) (r d : ℕ) : lst.getD r d ∈ lst ∨ lst.getD r d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases hc : lst[r]? with
  | none => right; rfl
  | some x => left; exact List.mem_of_getElem? hc

theorem mk (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (A : Fin n → Finset (Fin n)) (hA : ∀ i, i ∈ A i)
    (hc : ∀ i, (A i).card ≤ 2^h) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ (b : Bool) (i : Fin n), ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ (fun (_ : Bool) => A) b i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j) := by
  let lst : Fin n → List ℕ := fun i => (A i).toList.map (fun j => 2*j.val + if j = i then 1 else 0)
  let L : ℕ → ℕ → ℕ := fun i r => if hi : i < n then (lst ⟨i, hi⟩).getD r (2*i+1) else 0
  have hmem : ∀ (i : Fin n) v, v ∈ lst i ↔ ∃ j ∈ A i, v = 2*j.val + (if j = i then 1 else 0) := by
    intro i v
    simp only [lst, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  have hL : ∀ i r, L i r < 2*n := by
    intro i r
    simp only [L]
    split_ifs with hi
    · rcases getD_cases (lst ⟨i, hi⟩) r (2*i+1) with h1 | h1
      · obtain ⟨j, -, hj⟩ := (hmem _ _).mp h1
        rw [hj]; have := j.2; split_ifs <;> omega
      · rw [h1]; omega
    · omega
  obtain ⟨C, c1, c2, c3, c4⟩ := orckt n h hn hh L hL
  refine ⟨C, ⟨c1, c2, ?_⟩, c4⟩
  intro b i
  obtain ⟨w, hw, hv⟩ := c3 i.val i.2
  refine ⟨w, hw, fun l => ?_⟩
  rw [hv l]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hLi : ∀ r, L i.val r = (lst i).getD r (2*i.val+1) := by
    intro r; simp only [L, dif_pos i.2]
  constructor
  · rintro ⟨r, -, hr⟩
    rw [hLi] at hr
    rcases getD_cases (lst i) r (2*i.val+1) with h1 | h1
    · rw [hr] at h1; exact (hmem i _).mp h1
    · exact ⟨i, hA i, by rw [← hr, h1]; simp⟩
  · intro hx
    have h1 := (hmem i _).mpr hx
    obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp h1
    have hlen : (lst i).length ≤ 2^h := by
      simp only [lst, List.length_map, Finset.length_toList]; exact hc i
    exact ⟨r, by omega, by rw [hLi, List.getD_eq_getElem _ _ hr, e]⟩

end PEqualNP.Outside.L_lib_1879

open PEqualNP.Outside.L_lib_1879 in
theorem PEqualNP.Outside.L_lib_1879 :
∀ n : Nat, 3 ≤ n →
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
  ∀ h k : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  let E := (n/2).choose 2
  k ≤ E → ∃ F : Finset (Fin n → Finset (Fin n)),
    F.card = E.choose k * 2^k ∧
    (∀ P ∈ F, (∀ i, i ∈ P i) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4*k ∧
      ∃ A : Fin n → Finset (Fin n), (∀ i, P i ⊆ A i) ∧
        fits (fun _ => A) ∧ ∃ C, makes (fun _ => A) C ∧ shallow C h) ∧
    ∀ A : Fin n → Finset (Fin n),
      let u := Finset.univ.sum (fun i : Fin n =>
        (Finset.univ.filter (fun j : Fin n =>
          i.val < 2*(n/2) ∧ j.val < 2*(n/2) ∧ i.val/2 ≠ j.val/2 ∧ j ∉ A i)).card)
      (F.filter (fun P => ∀ i, P i ⊆ A i)).card * (8*E)^k ≤
        F.card * (8*E-u)^k := by
  intro n hn fits makes shallow h k hh h1 h2 E hk
  have hm : 2*(n/2) ≤ n := by omega
  have hn2 : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  have hE : E = ((Finset.range (n/2)).powersetCard 2).card := by
    simp [E, Finset.card_powersetCard]
  have hinj : Set.InjOn (fun x : (_ : Finset (Finset ℕ)) × Finset (Finset ℕ) => pr n (n/2) x.1 x.2)
      ((((Finset.range (n/2)).powersetCard 2).powersetCard k).sigma (fun S => S.powerset) :
        Set ((_ : Finset (Finset ℕ)) × Finset (Finset ℕ))) := by
    rintro ⟨S, T⟩ hx ⟨S', T'⟩ hy hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.mem_powerset] at hx hy
    simp only at hxy
    have r1 := pr_rec n (n/2) hm S T S' T' hx.1.1 hxy
    have r2 := pr_rec n (n/2) hm S' T' S T hy.1.1 hxy.symm
    have eS : S = S' := Finset.ext (fun e => ⟨fun he => (r1 e he).1, fun he => (r2 e he).1⟩)
    have eT : T = T' := Finset.ext (fun e => ⟨fun he => ((r1 e (hx.2 he)).2).mp he,
      fun he => ((r2 e (hy.2 he)).2).mp he⟩)
    subst eS; subst eT; rfl
  refine ⟨((((Finset.range (n/2)).powersetCard 2).powersetCard k).sigma (fun S => S.powerset)).image
    (fun x => pr n (n/2) x.1 x.2), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 2^k)]
    · rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, hE]
    · intro S hS
      rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hS).2]
  · intro P hP
    obtain ⟨⟨S, T⟩, hx, rfl⟩ := Finset.mem_image.mp hP
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hx
    refine ⟨fun i => by simp [pr], ?_, tA n (n/2) T, fun i => pr_sub n (n/2) S T i, ?_, ?_⟩
    · simp only
      rw [pr_sum n (n/2) hm S T hx.1.1, hx.1.2]
    · intro i z hiz
      rcases tA_tour n (n/2) hn2 T i z hiz with hz | hz
      · exact ⟨z, hz, tA_self n (n/2) T z, ⟨fun e => absurd e.symm hiz, fun e => absurd rfl e⟩⟩
      · exact ⟨i, tA_self n (n/2) T i, hz, ⟨fun _ => hiz, fun _ => rfl⟩⟩
    · have hc : ∀ i, (tA n (n/2) T i).card ≤ 2^h := by
        intro i
        have := tA_card n (n/2) T i
        have : n/2 + 1 ≤ 2^h := by rw [pow_succ] at h2; omega
        omega
      exact mk n h (by omega) (by omega) (tA n (n/2) T) (tA_self n (n/2) T) hc
  · intro A u
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.card_image_of_injOn hinj]
    have hcnt : ((((((Finset.range (n/2)).powersetCard 2).powersetCard k).sigma
        (fun S => S.powerset))).filter (fun x => ∀ i, pr n (n/2) x.1 x.2 i ⊆ A i)).card ≤
        (((Finset.range (n/2)).powersetCard 2).powersetCard k).sum
          (fun S => ∏ e ∈ S, cv n (n/2) A e) := by
      rw [Finset.card_filter, Finset.sum_sigma]
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.card_filter]
      exact cnt_S n (n/2) A S
    have hmac := mac (fun e => (cv n (n/2) A e : ℝ)) (fun _ => Nat.cast_nonneg _)
      ((Finset.range (n/2)).powersetCard 2) k
    have hmacN : (((Finset.range (n/2)).powersetCard 2).powersetCard k).sum
          (fun S => ∏ e ∈ S, cv n (n/2) A e) * ((Finset.range (n/2)).powersetCard 2).card^k ≤
        ((Finset.range (n/2)).powersetCard 2).card.choose k *
          (((Finset.range (n/2)).powersetCard 2).sum (fun e => cv n (n/2) A e))^k := by
      rw [← Nat.cast_le (α := ℝ)]; push_cast; exact hmac
    have hub := ubd n (n/2) hm A
    have hcard : ((((Finset.range (n/2)).powersetCard 2).powersetCard k).sigma
        (fun S => S.powerset)).card = E.choose k * 2^k := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2^k)]
      · rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, hE]
      · intro S hS
        rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hS).2]
    rw [hcard]
    rw [← hE] at hmacN hub
    generalize (((Finset.range (n/2)).powersetCard 2).powersetCard k).sum
      (fun S => ∏ e ∈ S, cv n (n/2) A e) = es at hcnt hmacN
    generalize ((Finset.range (n/2)).powersetCard 2).sum (fun e => cv n (n/2) A e) = X at hmacN hub
    have hu : 4 * X ≤ 8 * E - u := by
      have : 4 * X + u ≤ 8 * E := hub
      omega
    calc _ ≤ es * (8*E)^k := Nat.mul_le_mul_right _ hcnt
      _ = 8^k * (es * E^k) := by rw [mul_pow]; ring
      _ ≤ 8^k * (E.choose k * X^k) := Nat.mul_le_mul_left _ hmacN
      _ = E.choose k * 2^k * (4*X)^k := by
        rw [mul_pow, show (8:ℕ) = 2*4 by norm_num, mul_pow]; ring
      _ ≤ E.choose k * 2^k * (8*E-u)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu k)
