import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2079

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

theorem wv_and (gs : List Gate) (x : List Bool) (j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.and, [a, b]⟩) (ha : a < x.length + j) (hb : b < x.length + j) :
    wv gs x (x.length + j) = (wv gs x a && wv gs x b) := by
  unfold wv Circuit.wires
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs _ j hj x false
  simp only at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp [GateOp.eval]

def dv (gs : List Gate) (N : ℕ) (w : ℕ) : ℕ :=
  ((⟨gs, 0⟩ : Circuit).depths N).getD w 0

theorem dv_input (gs : List Gate) (N w : ℕ) (hw : w < N) : dv gs N w = 0 := by
  unfold dv Circuit.depths
  obtain ⟨t, ht, -⟩ := fold_prefix
    (fun d g => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) gs (List.replicate N 0)
  simp only at ht ⊢
  rw [ht, List.getD_append _ _ _ _ (by simpa using hw)]
  simp [hw]

theorem dv_and (gs : List Gate) (N j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.and, [a, b]⟩) (ha : a < N + j) (hb : b < N + j) :
    dv gs N (N + j) = max (dv gs N a) (dv gs N b) + 1 := by
  unfold dv Circuit.depths
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun d g => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) gs _ j hj
    (List.replicate N 0) 0
  simp only [List.length_replicate] at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp

theorem dlen (gs : List Gate) (N : ℕ) : ((⟨gs, 0⟩ : Circuit).depths N).length = N + gs.length := by
  unfold Circuit.depths
  obtain ⟨t, ht, hl⟩ := fold_prefix
    (fun d g => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) gs (List.replicate N 0)
  simp only at ht ⊢
  rw [ht]; simp [hl]

theorem pw2 {k d : ℕ} (h : d + 1 ≤ k) : 2^(k-d) = 2 * 2^(k-(d+1)) := by
  rw [← pow_succ']; congr 1; omega

theorem scanT (k : ℕ) (f t : ℕ → Bool) (ht0 : ∀ e < 2^k, t (2^k+e) = f e)
    (ht1 : ∀ v, 1 ≤ v → v < 2^k → t v = (t (2*v) && t (2*v+1))) :
    ∀ d ≤ k, ∀ j < 2^(k-d), (t (2^(k-d) + j) = true ↔
      ∀ e, j*2^d ≤ e → e < (j+1)*2^d → f e = true) := by
  intro d
  induction d with
  | zero =>
    intro _ j hj
    simp only [Nat.sub_zero, pow_zero, mul_one] at hj ⊢
    rw [ht0 j hj]
    constructor
    · intro h e h1 h2; rwa [show e = j by omega]
    · intro h; exact h j le_rfl (by omega)
  | succ d ih =>
    intro hd j hj
    have e1 := pw2 hd
    have hpk : 2^(k-(d+1)) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM : 2^(d+1) = 2 * 2^d := by rw [pow_succ']
    rw [ht1 _ (by have := Nat.one_le_two_pow (n := k-(d+1)); omega) (by
      have : 2^(k-d) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)]
    have a1 := ih (by omega) (2*j) (by omega)
    have a2 := ih (by omega) (2*j+1) (by omega)
    rw [show 2 * (2^(k-(d+1)) + j) = 2^(k-d) + 2*j by omega,
      show 2^(k-d) + 2*j + 1 = 2^(k-d) + (2*j+1) by omega, Bool.and_eq_true, a1, a2, hM]
    have r1 : 2*j*2^d = 2*(j*2^d) := by ring
    have r2 : (2*j+1)*2^d = 2*(j*2^d) + 2^d := by ring
    have r3 : (2*j+1+1)*2^d = 2*(j*2^d) + 2*2^d := by ring
    have r4 : j*(2*2^d) = 2*(j*2^d) := by ring
    have r5 : (j+1)*(2*2^d) = 2*(j*2^d) + 2*2^d := by ring
    rw [r1, r2, r3, r4, r5]
    constructor
    · rintro ⟨h1, h2⟩ e he1 he2
      rcases Nat.lt_or_ge e (2*(j*2^d) + 2^d) with h | h
      · exact h1 e he1 h
      · exact h2 e h he2
    · intro h
      exact ⟨fun e a b => h e a (by omega), fun e a b => h e (by omega) b⟩

theorem scanP (k : ℕ) (f t p : ℕ → Bool) (ht0 : ∀ e < 2^k, t (2^k+e) = f e)
    (ht1 : ∀ v, 1 ≤ v → v < 2^k → t v = (t (2*v) && t (2*v+1)))
    (hp1 : p 1 = true)
    (hp : ∀ v, 2 ≤ v → v < 2^(k+1) → p v = (p (v/2) && (if v%2 = 1 then t (v-1) else true))) :
    ∀ e < 2^k, (p (2^k+e) = true ↔ ∀ e' < e, f e' = true) := by
  have T := scanT k f t ht0 ht1
  have main : ∀ l ≤ k, ∀ j < 2^l, (p (2^l + j) = true ↔ ∀ e < j * 2^(k-l), f e = true) := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      simp at hj; subst hj
      simp [hp1]
    | succ l ih =>
      intro hl j hj
      have hL : 2^(l+1) = 2*2^l := by rw [pow_succ']
      have hK : 2^(k-l) = 2 * 2^(k-(l+1)) := pw2 hl
      have hk1 : 2^(l+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hl
      have hk2 : 2^(k+1) = 2*2^k := by rw [pow_succ']
      rw [hp _ (by have := Nat.one_le_two_pow (n := l); omega) (by omega)]
      rw [show (2^(l+1) + j)/2 = 2^l + j/2 by omega, show (2^(l+1) + j) % 2 = j % 2 by omega]
      have a := ih (by omega) (j/2) (by omega)
      rw [hK] at a
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · rw [show 2*q/2 = q by omega] at a ⊢
        rw [show 2*q % 2 = 0 by omega, if_neg (by norm_num), Bool.and_true, a]
        rw [show q * (2 * 2 ^ (k - (l + 1))) = 2*q * 2^(k-(l+1)) by ring]
      · rw [show (2*q+1)/2 = q by omega] at a ⊢
        rw [show (2*q+1) % 2 = 1 by omega, if_pos rfl, Bool.and_eq_true, a]
        have hd : k - (l+1) ≤ k := by omega
        have b := T (k-(l+1)) hd (2*q) (by rw [show k - (k-(l+1)) = l+1 by omega]; omega)
        rw [show k - (k-(l+1)) = l+1 by omega] at b
        rw [show 2 ^ (l + 1) + (2 * q + 1) - 1 = 2^(l+1) + 2*q by omega, b]
        have r1 : q * (2 * 2 ^ (k - (l + 1))) = 2*q*2^(k-(l+1)) := by ring
        have r2 : (2*q+1) * 2 ^ (k - (l + 1)) = 2*q*2^(k-(l+1)) + 2^(k-(l+1)) := by ring
        rw [r1, r2]
        constructor
        · rintro ⟨h1, h2⟩ e he
          rcases Nat.lt_or_ge e (2*q*2^(k-(l+1))) with h | h
          · exact h1 e h
          · exact h2 e h he
        · intro h
          exact ⟨fun e a => h e (by omega), fun e a b => h e b⟩
  intro e he
  have := main k le_rfl e he
  simpa using this

theorem scanQ (k : ℕ) (f t p : ℕ → Bool) (ht0 : ∀ e < 2^k, t (2^k+e) = f e)
    (ht1 : ∀ v, 1 ≤ v → v < 2^k → t v = (t (2*v) && t (2*v+1)))
    (hp1 : p 1 = true)
    (hp : ∀ v, 2 ≤ v → v < 2^(k+1) → p v = (p (v/2) && (if v%2 = 0 then t (v+1) else true))) :
    ∀ e < 2^k, (p (2^k+e) = true ↔ ∀ e', e < e' → e' < 2^k → f e' = true) := by
  have T := scanT k f t ht0 ht1
  have main : ∀ l ≤ k, ∀ j < 2^l, (p (2^l + j) = true ↔
      ∀ e, (j+1) * 2^(k-l) ≤ e → e < 2^k → f e = true) := by
    intro l
    induction l with
    | zero =>
      intro _ j hj
      simp at hj; subst hj
      simp only [pow_zero, Nat.add_zero, hp1, Nat.sub_zero, zero_add, one_mul, true_iff]
      intro e h1 h2; omega
    | succ l ih =>
      intro hl j hj
      have hL : 2^(l+1) = 2*2^l := by rw [pow_succ']
      have hK : 2^(k-l) = 2 * 2^(k-(l+1)) := pw2 hl
      have hk1 : 2^(l+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hl
      have hk2 : 2^(k+1) = 2*2^k := by rw [pow_succ']
      rw [hp _ (by have := Nat.one_le_two_pow (n := l); omega) (by omega)]
      rw [show (2^(l+1) + j)/2 = 2^l + j/2 by omega, show (2^(l+1) + j) % 2 = j % 2 by omega]
      have a := ih (by omega) (j/2) (by omega)
      rw [hK] at a
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · rw [show 2*q/2 = q by omega] at a ⊢
        rw [show 2*q % 2 = 0 by omega, if_pos rfl, Bool.and_eq_true, a]
        have hd : k - (l+1) ≤ k := by omega
        have b := T (k-(l+1)) hd (2*q+1) (by rw [show k - (k-(l+1)) = l+1 by omega]; omega)
        rw [show k - (k-(l+1)) = l+1 by omega] at b
        rw [show 2 ^ (l + 1) + 2 * q + 1 = 2^(l+1) + (2*q+1) by omega, b]
        have r1 : (q+1) * (2 * 2 ^ (k - (l + 1))) = 2*q*2^(k-(l+1)) + 2 * 2^(k-(l+1)) := by ring
        have r2 : (2*q+1) * 2 ^ (k - (l + 1)) = 2*q*2^(k-(l+1)) + 2^(k-(l+1)) := by ring
        have r3 : (2*q+1+1) * 2 ^ (k - (l + 1)) = 2*q*2^(k-(l+1)) + 2 * 2^(k-(l+1)) := by ring
        have r4 : (2*q+1) * 2 ^ (k - (l + 1)) = 2*q*2^(k-(l+1)) + 2^(k-(l+1)) := by ring
        rw [r1, r3, r4]
        constructor
        · rintro ⟨h1, h2⟩ e he he2
          rcases Nat.lt_or_ge e (2*q*2^(k-(l+1)) + 2 * 2^(k-(l+1))) with h | h
          · exact h2 e he h
          · exact h1 e h he2
        · intro h
          exact ⟨fun e a b => h e (by omega) b, fun e a b => h e a (by
            have : (2*q+1+1) * 2^(k-(l+1)) ≤ 2^(l+1) * 2^(k-(l+1)) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [← pow_add, show l + 1 + (k - (l+1)) = k by omega] at this
            omega)⟩
      · rw [show (2*q+1)/2 = q by omega] at a ⊢
        rw [show (2*q+1) % 2 = 1 by omega, if_neg (by norm_num), Bool.and_true, a]
        rw [show (q+1) * (2 * 2 ^ (k - (l + 1))) = (2*q+1+1) * 2^(k-(l+1)) by ring]
  intro e he
  have := main k le_rfl e he
  simp only [Nat.sub_self, pow_zero, mul_one] at this
  rw [this]
  constructor
  · intro h e' a b; exact h e' (by omega) b
  · intro h e' a b; exact h e' (by omega) b

theorem dm {a b c : ℕ} (hc : c < b) : (a*b+c)/b = a ∧ (a*b+c)%b = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hc

theorem lg2 {v : ℕ} (hv : 2 ≤ v) : Nat.log 2 v = Nat.log 2 (v/2) + 1 :=
  Nat.log_of_one_lt_of_le (by norm_num) hv

theorem lglt {v k : ℕ} (hv : 1 ≤ v) (h : v < 2^k) : Nat.log 2 v < k :=
  Nat.log_lt_of_lt_pow (by omega) h

structure Par where
  n : ℕ
  N : ℕ
  kk : ℕ
  I : ℕ
  K : ℕ
  cf : ℕ → ℕ → ℕ
  ct : ℕ → ℕ → ℕ
  pe : ℕ → ℕ → ℕ → Bool → ℕ

namespace Par
variable (P : Par)

def Q0 : ℕ := 4*(P.n*P.n)
def Q1 : ℕ := (4*P.n)*(4*P.N)
def S : ℕ := P.Q0 + P.Q1 + 4*(P.n*P.n)
def pw (s k g x : ℕ) : ℕ := P.I + (((s*P.n + k)*P.n + g)*2 + x)
def bw (b o : ℕ) : ℕ := P.I + (P.Q0 + (b*(4*P.N) + o))
def Tw (b v : ℕ) : ℕ := if P.N ≤ v then P.bw b (v - P.N) else P.bw b (2*P.N - v)
def Pw (b v : ℕ) : ℕ := if v ≤ 1 then P.K else P.bw b (2*P.N + v)
def tw (i c r : ℕ) : ℕ := P.I + (P.Q0 + P.Q1 + ((i*P.n + c)*4 + r))
def sd (b : ℕ) : ℕ := if b/2 < P.n then 0 else 1
def ln (b : ℕ) : ℕ := if b/2 < P.n then b/2 else b/2 - P.n
def la (b e : ℕ) : ℕ := if b/2 < P.n ∧ e < P.n then P.cf (b/2) e else P.K
def lb (b e : ℕ) : ℕ :=
  if b % 2 = 0 then (if e + 1 < P.n then P.pw (P.sd b) (P.ln b) e 0 else P.K)
  else (if 1 ≤ e ∧ e < P.n then P.pw (P.sd b) (P.ln b) (e-1) 1 else P.K)
def pairIn (s k g x : ℕ) : ℕ × ℕ :=
  if x = 0 then (P.pe s k (2*g) true, P.pe s k (2*g+1) false)
  else (P.pe s k (2*g) false, P.pe s k (2*g+1) true)
def scanGate (b v : ℕ) : ℕ × ℕ :=
  if 2 ≤ v then (P.Pw b (v/2), if b % 2 = 0 then (if v % 2 = 1 then P.Tw b (v-1) else P.K)
    else (if v % 2 = 0 then P.Tw b (v+1) else P.K)) else (P.K, P.K)
def blkGate (b o : ℕ) : ℕ × ℕ :=
  if o < P.N then (P.la b o, P.lb b o)
  else if o < 2*P.N then (if 2*P.N - o < P.N then
    (P.Tw b (2*(2*P.N-o)), P.Tw b (2*(2*P.N-o)+1)) else (P.K, P.K))
  else P.scanGate b (o - 2*P.N)
def tapGate (i c r : ℕ) : ℕ × ℕ :=
  if r = 0 then (P.Pw (2*i) (P.N+c), P.Pw (2*i+1) (P.N+c))
  else if r = 1 then (P.Pw (2*(P.n+c)) (P.N+i), P.Pw (2*(P.n+c)+1) (P.N+i))
  else if r = 2 then (P.tw i c 0, P.tw i c 1) else (P.tw i c 2, P.ct i c)
def gate (g : ℕ) : ℕ × ℕ :=
  if g < P.Q0 then P.pairIn (g/2/P.n/P.n) (g/2/P.n%P.n) (g/2%P.n) (g%2)
  else if g < P.Q0 + P.Q1 then P.blkGate ((g-P.Q0)/(4*P.N)) ((g-P.Q0)%(4*P.N))
  else P.tapGate ((g-(P.Q0+P.Q1))/4/P.n) ((g-(P.Q0+P.Q1))/4%P.n) ((g-(P.Q0+P.Q1))%4)
def gs : List Gate :=
  (List.range P.S).map (fun g => ⟨GateOp.and, [(P.gate g).1, (P.gate g).2]⟩)
def blkRk (o : ℕ) : ℕ :=
  if o < P.N then 2 else if o < 2*P.N then
    (if 2*P.N - o < P.N then 2 + P.kk - Nat.log 2 (2*P.N-o) else 1)
  else (if 2 ≤ o - 2*P.N then 3 + P.kk + Nat.log 2 (o - 2*P.N) else 1)
def tapRk (r : ℕ) : ℕ :=
  if r = 0 ∨ r = 1 then 4 + 2*P.kk else if r = 2 then 5 + 2*P.kk else 6 + 2*P.kk
def rkg (g : ℕ) : ℕ :=
  if g < P.Q0 then 1 else if g < P.Q0 + P.Q1 then P.blkRk ((g-P.Q0)%(4*P.N))
  else P.tapRk ((g-(P.Q0+P.Q1))%4)
def rk (w : ℕ) : ℕ := if w < P.I then 0 else P.rkg (w - P.I)

structure Ok : Prop where
  hN : P.N = 2^P.kk
  hnN : P.n ≤ P.N
  hn : 1 ≤ P.n
  hK : P.K < P.I
  hcf : ∀ i c, P.cf i c < P.I
  hct : ∀ i c, P.ct i c < P.I
  hpe : ∀ s k t b, P.pe s k t b < P.I

variable {P}

theorem pair_lt {s k g x : ℕ} (hs : s < 2) (hk : k < P.n) (hg : g < P.n) (hx : x < 2) :
    ((s*P.n+k)*P.n+g)*2+x < P.Q0 := by
  unfold Q0
  have h1 : s*P.n+k < 2*P.n := by nlinarith
  have h2 : (s*P.n+k)*P.n+g < 2*(P.n*P.n) := by nlinarith
  omega

theorem blk_lt {b o : ℕ} (hb : b < 4*P.n) (ho : o < 4*P.N) : b*(4*P.N)+o < P.Q1 := by
  unfold Q1
  have := Nat.mul_le_mul_right (4*P.N) (show b+1 ≤ 4*P.n by omega)
  rw [add_mul, one_mul] at this
  omega

theorem tap_lt {i c r : ℕ} (hi : i < P.n) (hc : c < P.n) (hr : r < 4) :
    (i*P.n+c)*4+r < 4*(P.n*P.n) := by
  have : i*P.n + c < P.n*P.n := by nlinarith
  omega

theorem gate_pair {s k g x : ℕ} (hs : s < 2) (hk : k < P.n) (hg : g < P.n) (hx : x < 2) :
    P.gate (((s*P.n+k)*P.n+g)*2+x) = P.pairIn s k g x := by
  unfold gate; rw [if_pos (pair_lt hs hk hg hx)]
  obtain ⟨e1, e2⟩ := dm (a := (s*P.n+k)*P.n+g) hx
  obtain ⟨e3, e4⟩ := dm (a := s*P.n+k) hg
  obtain ⟨e5, e6⟩ := dm (a := s) hk
  rw [e1, e2, e3, e4, e5, e6]

theorem gate_blk {b o : ℕ} (hb : b < 4*P.n) (ho : o < 4*P.N) :
    P.gate (P.Q0 + (b*(4*P.N)+o)) = P.blkGate b o := by
  have := blk_lt hb ho
  unfold gate; rw [if_neg (by omega), if_pos (by omega)]
  rw [show P.Q0 + (b*(4*P.N)+o) - P.Q0 = b*(4*P.N)+o by omega]
  obtain ⟨e1, e2⟩ := dm (a := b) ho
  rw [e1, e2]

theorem gate_tap {i c r : ℕ} (hc : c < P.n) (hr : r < 4) :
    P.gate (P.Q0 + P.Q1 + ((i*P.n+c)*4+r)) = P.tapGate i c r := by
  unfold gate; rw [if_neg (by omega), if_neg (by omega)]
  rw [show P.Q0 + P.Q1 + ((i*P.n+c)*4+r) - (P.Q0 + P.Q1) = (i*P.n+c)*4+r by omega]
  obtain ⟨e1, e2⟩ := dm (a := i*P.n+c) hr
  obtain ⟨e3, e4⟩ := dm (a := i) hc
  rw [e1, e2, e3, e4]

theorem dec (h : P.Ok) (g : ℕ) (hg : g < P.S) :
    (∃ s k gg x, s < 2 ∧ k < P.n ∧ gg < P.n ∧ x < 2 ∧ g = ((s*P.n+k)*P.n+gg)*2+x) ∨
    (∃ b o, b < 4*P.n ∧ o < 4*P.N ∧ g = P.Q0 + (b*(4*P.N)+o)) ∨
    (∃ i c r, i < P.n ∧ c < P.n ∧ r < 4 ∧ g = P.Q0 + P.Q1 + ((i*P.n+c)*4+r)) := by
  have hn := h.hn
  have hN : 0 < P.N := by have := h.hnN; omega
  unfold S at hg
  rcases Nat.lt_or_ge g P.Q0 with h1 | h1
  · left
    unfold Q0 at h1
    have a1 := Nat.div_add_mod' g 2
    have a2 := Nat.div_add_mod' (g/2) P.n
    have a3 := Nat.div_add_mod' (g/2/P.n) P.n
    have b1 : g/2 < 2*(P.n*P.n) := by omega
    have b2 : g/2/P.n < 2*P.n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    have b3 : g/2/P.n/P.n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    refine ⟨g/2/P.n/P.n, g/2/P.n%P.n, g/2%P.n, g%2, b3, Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
    rw [a3, a2, a1]
  rcases Nat.lt_or_ge g (P.Q0 + P.Q1) with h2 | h2
  · right; left
    have a1 := Nat.div_add_mod' (g - P.Q0) (4*P.N)
    refine ⟨(g-P.Q0)/(4*P.N), (g-P.Q0)%(4*P.N), ?_, Nat.mod_lt _ (by omega), by omega⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)]; unfold Q1 at h2; omega
  · right; right
    have a1 := Nat.div_add_mod' (g - (P.Q0+P.Q1)) 4
    have a2 := Nat.div_add_mod' ((g - (P.Q0+P.Q1))/4) P.n
    have b1 : (g - (P.Q0+P.Q1))/4 < P.n*P.n := by omega
    have b2 : (g - (P.Q0+P.Q1))/4/P.n < P.n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact b1
    refine ⟨(g - (P.Q0+P.Q1))/4/P.n, (g - (P.Q0+P.Q1))/4%P.n, (g - (P.Q0+P.Q1))%4, b2,
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
    rw [a2, a1]; omega

theorem rk_in {w : ℕ} (hw : w < P.I) : P.rk w = 0 := by unfold rk; rw [if_pos hw]

theorem rk_pw {s k g x : ℕ} (hs : s < 2) (hk : k < P.n) (hg : g < P.n) (hx : x < 2) :
    P.rk (P.pw s k g x) = 1 := by
  unfold rk pw rkg; rw [if_neg (by omega), Nat.add_sub_cancel_left, if_pos (pair_lt hs hk hg hx)]

theorem pw_lt {s k g x : ℕ} (hs : s < 2) (hk : k < P.n) (hg : g < P.n) (hx : x < 2) :
    P.pw s k g x < P.I + P.Q0 := by
  have := pair_lt hs hk hg hx; unfold pw; omega

theorem rk_bw {b o : ℕ} (hb : b < 4*P.n) (ho : o < 4*P.N) :
    P.rk (P.bw b o) = P.blkRk o := by
  have := blk_lt hb ho
  unfold rk bw rkg; rw [if_neg (by omega), Nat.add_sub_cancel_left, if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left, (dm (a := b) ho).2]

theorem rk_tw {i c r : ℕ} (hr : r < 4) :
    P.rk (P.tw i c r) = P.tapRk r := by
  unfold rk tw rkg; rw [if_neg (by omega), Nat.add_sub_cancel_left, if_neg (by omega),
    if_neg (by omega), show P.Q0 + P.Q1 + ((i*P.n+c)*4+r) - (P.Q0 + P.Q1) = (i*P.n+c)*4+r by omega,
    (dm (a := i*P.n+c) hr).2]

theorem rkTw {b v : ℕ} (hb : b < 4*P.n) (hv : 1 ≤ v) (hv2 : v < 2*P.N) :
    P.rk (P.Tw b v) = (if P.N ≤ v then 2 else 2 + P.kk - Nat.log 2 v) ∧
    P.Tw b v < P.bw b (if P.N ≤ v then v - P.N + 1 else 2*P.N - v + 1) := by
  unfold Tw
  split_ifs with h1
  · rw [rk_bw hb (by omega)]; unfold blkRk; rw [if_pos (by omega)]
    unfold bw; exact ⟨rfl, by omega⟩
  · rw [rk_bw hb (by omega)]; unfold blkRk
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
      show 2*P.N - (2*P.N - v) = v by omega]
    unfold bw; exact ⟨rfl, by omega⟩

theorem rkPw (h : P.Ok) {b v : ℕ} (hb : b < 4*P.n) (hv2 : v < 2*P.N) :
    P.rk (P.Pw b v) = (if v ≤ 1 then 0 else 3 + P.kk + Nat.log 2 v) ∧
    P.Pw b v < P.bw b (2*P.N + v + 1) := by
  unfold Pw
  split_ifs with h1
  · exact ⟨rk_in h.hK, by unfold bw; have := h.hK; omega⟩
  · rw [rk_bw hb (by omega)]; unfold blkRk
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2*P.N + v - 2*P.N = v by omega]
    unfold bw; exact ⟨rfl, by omega⟩

theorem lgN (h : P.Ok) {v : ℕ} (hv : 1 ≤ v) (hv2 : v < 2*P.N) : Nat.log 2 v ≤ P.kk := by
  have := lglt (k := P.kk+1) hv (by rw [pow_succ, ← h.hN]; omega); omega

theorem good (h : P.Ok) (g : ℕ) (hg : g < P.S) :
    P.rk (P.gate g).1 < P.rkg g ∧ P.rk (P.gate g).2 < P.rkg g ∧
    (P.gate g).1 < P.I + g ∧ (P.gate g).2 < P.I + g := by
  have hn := h.hn
  have hnN := h.hnN
  have hK := h.hK
  have hKr : P.rk P.K = 0 := rk_in h.hK
  rcases dec h g hg with ⟨s, k, gg, x, hs, hk, hgg, hx, rfl⟩ | ⟨b, o, hb, ho, rfl⟩ |
    ⟨i, c, r, hi, hc, hr, rfl⟩
  · rw [gate_pair hs hk hgg hx]
    have hr1 : P.rkg (((s*P.n+k)*P.n+gg)*2+x) = 1 := by
      unfold rkg; rw [if_pos (pair_lt hs hk hgg hx)]
    rw [hr1]
    have q1 := h.hpe s k (2*gg) true
    have q2 := h.hpe s k (2*gg) false
    have q3 := h.hpe s k (2*gg+1) true
    have q4 := h.hpe s k (2*gg+1) false
    unfold pairIn
    split_ifs
    · simp only [rk_in q1, rk_in q4]; omega
    · simp only [rk_in q2, rk_in q3]; omega
  · have hbl := blk_lt hb ho
    rw [gate_blk hb ho]
    have hr1 : P.rkg (P.Q0 + (b*(4*P.N)+o)) = P.blkRk o := by
      unfold rkg; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
        (dm (a := b) ho).2]
    rw [hr1]
    have hIg : P.bw b o = P.I + (P.Q0 + (b*(4*P.N)+o)) := rfl
    have hsd : P.sd b < 2 := by unfold sd; split_ifs <;> omega
    have hln : P.ln b < P.n := by unfold ln; split_ifs <;> omega
    unfold blkGate blkRk
    by_cases h1 : o < P.N
    · rw [if_pos h1, if_pos h1]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold la; split_ifs
        · rw [rk_in (h.hcf _ _)]; omega
        · omega
      · unfold lb; split_ifs
        · rw [rk_pw hsd hln (by omega) (by omega)]; omega
        · omega
        · rw [rk_pw hsd hln (by omega) (by omega)]; omega
        · omega
      · unfold la; split_ifs
        · have := h.hcf (b/2) o; omega
        · omega
      · unfold lb; split_ifs
        · have := pw_lt hsd hln (show o < P.n by omega) (show 0 < 2 by omega); omega
        · omega
        · have := pw_lt hsd hln (show o - 1 < P.n by omega) (show 1 < 2 by omega); omega
        · omega
    rw [if_neg h1, if_neg h1]
    by_cases h2 : o < 2*P.N
    · rw [if_pos h2, if_pos h2]
      by_cases h3 : 2*P.N - o < P.N
      · rw [if_pos h3, if_pos h3]
        have hv : 1 ≤ 2*P.N - o := by omega
        have hl1 := lglt hv (show 2*P.N - o < 2^P.kk by rw [← h.hN]; omega)
        obtain ⟨a1, a2⟩ := rkTw hb (v := 2*(2*P.N-o)) (by omega) (by omega)
        obtain ⟨b1, b2⟩ := rkTw hb (v := 2*(2*P.N-o)+1) (by omega) (by omega)
        have e1 := lg2 (v := 2*(2*P.N-o)) (by omega)
        have e2 := lg2 (v := 2*(2*P.N-o)+1) (by omega)
        rw [show 2*(2*P.N-o)/2 = 2*P.N-o by omega] at e1
        rw [show (2*(2*P.N-o)+1)/2 = 2*P.N-o by omega] at e2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [a1]; split_ifs with h5
          · omega
          · have := lglt (v := 2*(2*P.N-o)) (by omega) (show _ < 2^P.kk by rw [← h.hN]; omega)
            omega
        · rw [b1]; split_ifs with h5
          · omega
          · have := lglt (v := 2*(2*P.N-o)+1) (by omega) (show _ < 2^P.kk by rw [← h.hN]; omega)
            omega
        · unfold bw at a2 hIg; split_ifs at a2 <;> omega
        · unfold bw at b2 hIg; split_ifs at b2 <;> omega
      · rw [if_neg h3, if_neg h3]; simp only [hKr]; omega
    · rw [if_neg h2, if_neg h2]
      unfold scanGate
      by_cases h4 : 2 ≤ o - 2*P.N
      · rw [if_pos h4, if_pos h4]
        dsimp only
        have hv1 : o - 2*P.N < 2*P.N := by omega
        obtain ⟨a1, a2⟩ := rkPw h hb (v := (o - 2*P.N)/2) (by omega)
        have e1 := lg2 h4
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [a1]; split_ifs <;> omega
        · split_ifs
          · rw [(rkTw hb (v := o - 2*P.N - 1) (by omega) (by omega)).1]; split_ifs <;> omega
          · omega
          · rw [(rkTw hb (v := o - 2*P.N + 1) (by omega) (by omega)).1]; split_ifs <;> omega
          · omega
        · unfold bw at a2 hIg; omega
        · split_ifs
          · have := (rkTw hb (v := o - 2*P.N - 1) (by omega) (by omega)).2
            unfold bw at this hIg; split_ifs at this <;> omega
          · omega
          · have := (rkTw hb (v := o - 2*P.N + 1) (by omega) (by omega)).2
            unfold bw at this hIg; split_ifs at this <;> omega
          · omega
      · rw [if_neg h4, if_neg h4]; simp only [hKr]; omega
  · rw [gate_tap hc hr]
    have hr1 : P.rkg (P.Q0 + P.Q1 + ((i*P.n+c)*4+r)) = P.tapRk r := by
      unfold rkg; rw [if_neg (by omega), if_neg (by omega),
        show P.Q0 + P.Q1 + ((i*P.n+c)*4+r) - (P.Q0 + P.Q1) = (i*P.n+c)*4+r by omega,
        (dm (a := i*P.n+c) hr).2]
    rw [hr1]
    have lg1 := lgN h (v := P.N + c) (by omega) (by omega)
    have lg2' := lgN h (v := P.N + i) (by omega) (by omega)
    have Pa : ∀ b v, b < 4*P.n → 1 ≤ v → v < 2*P.N → Nat.log 2 v ≤ P.kk →
        P.rk (P.Pw b v) ≤ 3 + 2*P.kk ∧ P.Pw b v < P.I + (P.Q0 + P.Q1) := by
      intro b v hb hv hv2 hl
      obtain ⟨a1, a2⟩ := rkPw h hb hv2
      have := blk_lt hb (show 2*P.N + v < 4*P.N by omega)
      refine ⟨by rw [a1]; split_ifs <;> omega, ?_⟩
      unfold bw at a2; omega
    have t1 := Pa (2*i) (P.N+c) (by omega) (by omega) (by omega) lg1
    have t2 := Pa (2*i+1) (P.N+c) (by omega) (by omega) (by omega) lg1
    have t3 := Pa (2*(P.n+c)) (P.N+i) (by omega) (by omega) (by omega) lg2'
    have t4 := Pa (2*(P.n+c)+1) (P.N+i) (by omega) (by omega) (by omega) lg2'
    have w0 : P.rk (P.tw i c 0) = 4 + 2*P.kk := by rw [rk_tw (by omega)]; rfl
    have w1 : P.rk (P.tw i c 1) = 4 + 2*P.kk := by rw [rk_tw (by omega)]; rfl
    have w2 : P.rk (P.tw i c 2) = 5 + 2*P.kk := by rw [rk_tw (by omega)]; rfl
    have hct := h.hct i c
    have hctr := rk_in hct
    unfold tapGate tapRk
    unfold tw at w0 w1 w2 ⊢
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [if_true, true_or]; omega
    · simp only [if_true, or_true, one_ne_zero, if_false]; omega
    · simp only [show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, or_self, if_false, if_true]
      omega
    · simp only [show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 2 by omega,
        or_self, if_false]
      omega

theorem gs_get (g : ℕ) (hg : g < P.S) :
    P.gs[g]? = some ⟨GateOp.and, [(P.gate g).1, (P.gate g).2]⟩ := by
  simp [gs, hg]

theorem gs_len : P.gs.length = P.S := by simp [gs]

theorem depth_le (h : P.Ok) : ∀ w, w < P.I + P.S → dv P.gs P.I w ≤ P.rk w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hw
  rcases Nat.lt_or_ge w P.I with h1 | h1
  · rw [dv_input _ _ _ h1]; exact Nat.zero_le _
  · obtain ⟨g, rfl⟩ : ∃ g, w = P.I + g := ⟨w - P.I, by omega⟩
    obtain ⟨r1, r2, b1, b2⟩ := good h g (by omega)
    rw [dv_and _ _ _ _ _ (gs_get g (by omega)) b1 b2]
    have := ih _ b1 (by omega)
    have := ih _ b2 (by omega)
    have hr : P.rk (P.I + g) = P.rkg g := by
      unfold rk; rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [hr]; omega

theorem rk_le (h : P.Ok) (w : ℕ) : P.rk w ≤ 2*P.kk + 6 := by
  have hn := h.hn
  have hnN := h.hnN
  unfold rk rkg
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have ho := Nat.mod_lt (w - P.I - P.Q0) (show 0 < 4*P.N by omega)
    unfold blkRk; split_ifs with a1 a2 a3 a4
    · omega
    · omega
    · omega
    · have := lgN h (v := (w - P.I - P.Q0) % (4*P.N) - 2*P.N) (by omega) (by omega); omega
    · omega
  · unfold tapRk; split_ifs <;> omega

theorem S_le (h : P.Ok) (N0 : ℕ) (h2 : P.N < 2*P.n) : P.S ≤ 64*P.n*P.n := by
  unfold S Q0 Q1
  have : P.n * P.N ≤ P.n * (2*P.n) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

section sem
variable (xs : List Bool)

theorem W_gate (h : P.Ok) (hx : xs.length = P.I) (g : ℕ) (hg : g < P.S) :
    wv P.gs xs (P.I + g) = (wv P.gs xs (P.gate g).1 && wv P.gs xs (P.gate g).2) := by
  obtain ⟨-, -, b1, b2⟩ := good h g hg
  rw [← hx] at b1 b2 ⊢
  exact wv_and _ _ _ _ _ (gs_get g hg) b1 b2

theorem W_blk (h : P.Ok) (hx : xs.length = P.I) {b o : ℕ} (hb : b < 4*P.n) (ho : o < 4*P.N) :
    wv P.gs xs (P.bw b o) = (wv P.gs xs (P.blkGate b o).1 && wv P.gs xs (P.blkGate b o).2) := by
  have := blk_lt hb ho
  unfold bw
  rw [W_gate xs h hx _ (by unfold S; omega), gate_blk hb ho]

theorem W_tw (h : P.Ok) (hx : xs.length = P.I) {i c r : ℕ} (hi : i < P.n) (hc : c < P.n)
    (hr : r < 4) :
    wv P.gs xs (P.tw i c r) = (wv P.gs xs (P.tapGate i c r).1 && wv P.gs xs (P.tapGate i c r).2) := by
  have := tap_lt hi hc hr
  unfold tw
  rw [W_gate xs h hx _ (by unfold S; omega), gate_tap hc hr]

theorem W_pw (h : P.Ok) (hx : xs.length = P.I) {s k g x : ℕ} (hs : s < 2) (hk : k < P.n)
    (hg : g < P.n) (hx2 : x < 2) :
    wv P.gs xs (P.pw s k g x) = (xs.getD (P.pairIn s k g x).1 false &&
      xs.getD (P.pairIn s k g x).2 false) := by
  have := pair_lt hs hk hg hx2
  unfold pw
  rw [W_gate xs h hx _ (by unfold S; omega), gate_pair hs hk hg hx2]
  have e1 : (P.pairIn s k g x).1 < xs.length := by
    rw [hx]; unfold pairIn; split_ifs <;> exact h.hpe _ _ _ _
  have e2 : (P.pairIn s k g x).2 < xs.length := by
    rw [hx]; unfold pairIn; split_ifs <;> exact h.hpe _ _ _ _
  rw [wv_input _ _ _ e1, wv_input _ _ _ e2]

theorem scan (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {b : ℕ}
    (hb : b < 4*P.n) :
    (b % 2 = 0 → ∀ e < P.N, (wv P.gs xs (P.Pw b (P.N + e)) = true ↔
      ∀ e' < e, (wv P.gs xs (P.la b e') && wv P.gs xs (P.lb b e')) = true)) ∧
    (b % 2 = 1 → ∀ e < P.N, (wv P.gs xs (P.Pw b (P.N + e)) = true ↔
      ∀ e', e < e' → e' < P.N → (wv P.gs xs (P.la b e') && wv P.gs xs (P.lb b e')) = true)) := by
  have WK : wv P.gs xs P.K = true := by rw [wv_input _ _ _ (by rw [hx]; exact h.hK), hK]
  have hN := h.hN
  have ht0 : ∀ e < 2^P.kk, wv P.gs xs (P.Tw b (2^P.kk + e)) =
      (wv P.gs xs (P.la b e) && wv P.gs xs (P.lb b e)) := by
    intro e he
    rw [← hN] at he ⊢
    unfold Tw
    rw [if_pos (by omega), show P.N + e - P.N = e by omega, W_blk xs h hx hb (by omega)]
    unfold blkGate; rw [if_pos he]
  have ht1 : ∀ v, 1 ≤ v → v < 2^P.kk → wv P.gs xs (P.Tw b v) =
      (wv P.gs xs (P.Tw b (2*v)) && wv P.gs xs (P.Tw b (2*v+1))) := by
    intro v hv hv2
    rw [← hN] at hv2
    rw [show P.Tw b v = P.bw b (2*P.N - v) by unfold Tw; rw [if_neg (by omega)]]
    rw [W_blk xs h hx hb (by omega)]
    unfold blkGate
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show 2*P.N - (2*P.N - v) = v by omega]
  have hp1 : wv P.gs xs (P.Pw b 1) = true := by unfold Pw; rw [if_pos le_rfl]; exact WK
  have hp : ∀ v, 2 ≤ v → v < 2^(P.kk+1) → wv P.gs xs (P.Pw b v) =
      (wv P.gs xs (P.Pw b (v/2)) && wv P.gs xs (if b % 2 = 0 then (if v % 2 = 1 then P.Tw b (v-1) else P.K)
        else (if v % 2 = 0 then P.Tw b (v+1) else P.K))) := by
    intro v hv hv2
    rw [pow_succ, ← hN] at hv2
    rw [show P.Pw b v = P.bw b (2*P.N + v) by unfold Pw; rw [if_neg (by omega)]]
    rw [W_blk xs h hx hb (by omega)]
    unfold blkGate
    rw [if_neg (by omega), if_neg (by omega), show 2*P.N + v - 2*P.N = v by omega]
    unfold scanGate; rw [if_pos hv]
  constructor
  · intro hb0
    have := scanP P.kk (fun e => wv P.gs xs (P.la b e) && wv P.gs xs (P.lb b e))
      (fun v => wv P.gs xs (P.Tw b v)) (fun v => wv P.gs xs (P.Pw b v)) ht0 ht1 hp1 (by
        intro v hv hv2
        rw [hp v hv hv2, if_pos hb0]
        split_ifs <;> simp [WK])
    rw [← hN] at this
    exact this
  · intro hb0
    have := scanQ P.kk (fun e => wv P.gs xs (P.la b e) && wv P.gs xs (P.lb b e))
      (fun v => wv P.gs xs (P.Tw b v)) (fun v => wv P.gs xs (P.Pw b v)) ht0 ht1 hp1 (by
        intro v hv hv2
        rw [hp v hv hv2, if_neg (by omega)]
        split_ifs <;> simp [WK])
    rw [← hN] at this
    exact this

theorem tapsem (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {i c : ℕ}
    (hi : i < P.n) (hc : c < P.n) :
    wv P.gs xs (P.tw i c 3) = true ↔
      (∀ e < c, (wv P.gs xs (P.la (2*i) e) && wv P.gs xs (P.lb (2*i) e)) = true) ∧
      (∀ e, c < e → e < P.N → (wv P.gs xs (P.la (2*i+1) e) && wv P.gs xs (P.lb (2*i+1) e)) = true) ∧
      (∀ e < i, (wv P.gs xs (P.la (2*(P.n+c)) e) && wv P.gs xs (P.lb (2*(P.n+c)) e)) = true) ∧
      (∀ e, i < e → e < P.N →
        (wv P.gs xs (P.la (2*(P.n+c)+1) e) && wv P.gs xs (P.lb (2*(P.n+c)+1) e)) = true) ∧
      xs.getD (P.ct i c) false = true := by
  have hnN := h.hnN
  rw [W_tw xs h hx hi hc (show 3 < 4 by omega)]
  unfold tapGate; simp only [show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 1 by omega,
    show (3:ℕ) ≠ 2 by omega, if_false]
  rw [W_tw xs h hx hi hc (show 2 < 4 by omega)]
  unfold tapGate; simp only [show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, if_false, if_true]
  rw [W_tw xs h hx hi hc (show 0 < 4 by omega), W_tw xs h hx hi hc (show 1 < 4 by omega)]
  unfold tapGate; simp only [if_true, one_ne_zero, if_false]
  rw [wv_input P.gs xs (P.ct i c) (by rw [hx]; exact h.hct i c)]
  simp only [Bool.and_eq_true]
  rw [(scan xs h hx hK (b := 2*i) (by omega)).1 (by omega) c (by omega),
    (scan xs h hx hK (b := 2*i+1) (by omega)).2 (by omega) c (by omega),
    (scan xs h hx hK (b := 2*(P.n+c)) (by omega)).1 (by omega) i (by omega),
    (scan xs h hx hK (b := 2*(P.n+c)+1) (by omega)).2 (by omega) i (by omega)]
  simp only [Bool.and_eq_true]
  tauto

end sem

section leaf
variable (xs : List Bool)

theorem leafRP (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {i e : ℕ}
    (hi : i < P.n) :
    (wv P.gs xs (P.la (2*i) e) && wv P.gs xs (P.lb (2*i) e)) = true ↔
      ((e < P.n → xs.getD (P.cf i e) false = true) ∧ (e + 1 < P.n →
        xs.getD (P.pe 0 i (2*e) true) false = true ∧ xs.getD (P.pe 0 i (2*e+1) false) false = true)) := by
  have WK : wv P.gs xs P.K = true := by rw [wv_input _ _ _ (by rw [hx]; exact h.hK), hK]
  have Wc : wv P.gs xs (P.cf i e) = xs.getD (P.cf i e) false := wv_input _ _ _ (by rw [hx]; exact h.hcf _ _)
  unfold la lb sd ln
  rw [show 2*i/2 = i by omega, show 2*i%2 = 0 by omega]
  by_cases he : e < P.n
  · by_cases he2 : e + 1 < P.n
    · simp only [hi, he, he2, and_self, if_true, ite_true]
      rw [W_pw xs h hx (s := 0) (x := 0) (by omega) hi he (by omega), Wc]
      simp [he, he2, pairIn]
    · simp [hi, he, he2, Wc, WK]
  · have he2 : ¬ e + 1 < P.n := by omega
    simp [hi, he, he2, WK]

theorem leafRS (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {i e : ℕ}
    (hi : i < P.n) :
    (wv P.gs xs (P.la (2*i+1) e) && wv P.gs xs (P.lb (2*i+1) e)) = true ↔
      ((e < P.n → xs.getD (P.cf i e) false = true) ∧ (1 ≤ e ∧ e < P.n →
        xs.getD (P.pe 0 i (2*(e-1)) false) false = true ∧
        xs.getD (P.pe 0 i (2*(e-1)+1) true) false = true)) := by
  have WK : wv P.gs xs P.K = true := by rw [wv_input _ _ _ (by rw [hx]; exact h.hK), hK]
  have Wc : wv P.gs xs (P.cf i e) = xs.getD (P.cf i e) false := wv_input _ _ _ (by rw [hx]; exact h.hcf _ _)
  unfold la lb sd ln
  rw [show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]
  by_cases he : e < P.n
  · by_cases he2 : 1 ≤ e
    · simp only [hi, he, he2, and_self, if_true, ite_true, one_ne_zero, if_false, ite_false]
      rw [W_pw xs h hx (s := 0) (x := 1) (by omega) hi (show e - 1 < P.n by omega) (by omega), Wc]
      simp [he, he2, pairIn]
    · simp [hi, he, he2, Wc, WK]
  · simp [hi, he, WK]

theorem leafCP (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {c e : ℕ}
    (hc : c < P.n) :
    (wv P.gs xs (P.la (2*(P.n+c)) e) && wv P.gs xs (P.lb (2*(P.n+c)) e)) = true ↔
      (e + 1 < P.n →
        xs.getD (P.pe 1 c (2*e) true) false = true ∧ xs.getD (P.pe 1 c (2*e+1) false) false = true) := by
  have WK : wv P.gs xs P.K = true := by rw [wv_input _ _ _ (by rw [hx]; exact h.hK), hK]
  unfold la lb sd ln
  rw [show 2*(P.n+c)/2 = P.n + c by omega, show 2*(P.n+c)%2 = 0 by omega,
    show P.n + c - P.n = c by omega]
  have hnc : ¬ P.n + c < P.n := by omega
  by_cases he2 : e + 1 < P.n
  · simp only [hnc, he2, and_self, if_true, ite_true, if_false, ite_false]
    rw [W_pw xs h hx (s := 1) (x := 0) (by omega) hc (show e < P.n by omega) (by omega)]
    simp [he2, WK, pairIn]
  · simp [hnc, he2, WK]

theorem leafCS (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true) {c e : ℕ}
    (hc : c < P.n) :
    (wv P.gs xs (P.la (2*(P.n+c)+1) e) && wv P.gs xs (P.lb (2*(P.n+c)+1) e)) = true ↔
      (1 ≤ e ∧ e < P.n →
        xs.getD (P.pe 1 c (2*(e-1)) false) false = true ∧
        xs.getD (P.pe 1 c (2*(e-1)+1) true) false = true) := by
  have WK : wv P.gs xs P.K = true := by rw [wv_input _ _ _ (by rw [hx]; exact h.hK), hK]
  unfold la lb sd ln
  rw [show (2*(P.n+c)+1)/2 = P.n + c by omega, show (2*(P.n+c)+1)%2 = 1 by omega,
    show P.n + c - P.n = c by omega]
  have hnc : ¬ P.n + c < P.n := by omega
  by_cases he2 : 1 ≤ e ∧ e < P.n
  · simp only [hnc, he2, and_self, if_true, ite_true, if_false, ite_false, one_ne_zero]
    rw [W_pw xs h hx (s := 1) (x := 1) (by omega) hc (show e - 1 < P.n by omega) (by omega)]
    simp [he2, WK, pairIn]
  · simp [hnc, he2, WK]

end leaf

end Par

def pat (j t : ℕ) : Bool := decide (t % 2 = if t < 2*j then 0 else 1)

theorem pathL (n N j : ℕ) (hj : j < n) (hnN : n ≤ N) (F : ℕ → Bool → Prop) :
    ((∀ e < j, e + 1 < n → F (2*e) true ∧ F (2*e+1) false) ∧
      (∀ e, j < e → e < N → 1 ≤ e ∧ e < n → F (2*(e-1)) false ∧ F (2*(e-1)+1) true)) ↔
    ∀ t < 2*(n-1), F t (pat j t) := by
  constructor
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.lt_or_ge (t/2) j with hg | hg
    · obtain ⟨a, b⟩ := h1 (t/2) hg (by omega)
      rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
      · rw [show 2*q/2 = q by omega] at a
        rwa [show pat j (2*q) = true from decide_eq_true (by rw [if_pos (by omega)]; omega)]
      · rw [show (2*q+1)/2 = q by omega] at b
        rwa [show pat j (2*q+1) = false from decide_eq_false (by rw [if_pos (by omega)]; omega)]
    · obtain ⟨a, b⟩ := h2 (t/2+1) (by omega) (by omega) (by omega)
      rw [show t/2+1-1 = t/2 by omega] at a b
      rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
      · rw [show 2*q/2 = q by omega] at a
        rwa [show pat j (2*q) = false from decide_eq_false (by rw [if_neg (by omega)]; omega)]
      · rw [show (2*q+1)/2 = q by omega] at b
        rwa [show pat j (2*q+1) = true from decide_eq_true (by rw [if_neg (by omega)]; omega)]
  · intro h
    refine ⟨fun e he he2 => ⟨?_, ?_⟩, fun e he he2 he3 => ⟨?_, ?_⟩⟩
    · have := h (2*e) (by omega)
      rwa [show pat j (2*e) = true from decide_eq_true (by rw [if_pos (by omega)]; omega)] at this
    · have := h (2*e+1) (by omega)
      rwa [show pat j (2*e+1) = false from decide_eq_false (by rw [if_pos (by omega)]; omega)] at this
    · have := h (2*(e-1)) (by omega)
      rwa [show pat j (2*(e-1)) = false from decide_eq_false (by rw [if_neg (by omega)]; omega)] at this
    · have := h (2*(e-1)+1) (by omega)
      rwa [show pat j (2*(e-1)+1) = true from decide_eq_true (by rw [if_neg (by omega)]; omega)] at this

theorem rowL (n N c : ℕ) (hc : c < n) (hnN : n ≤ N) (Cc : ℕ → Prop) (X Y : ℕ → Prop) :
    ((∀ e < c, (e < n → Cc e) ∧ (e + 1 < n → X e)) ∧
      (∀ e, c < e → e < N → (e < n → Cc e) ∧ (1 ≤ e ∧ e < n → Y e))) ↔
    (∀ e < n, e ≠ c → Cc e) ∧ ((∀ e < c, e + 1 < n → X e) ∧
      (∀ e, c < e → e < N → 1 ≤ e ∧ e < n → Y e)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he hne => ?_, fun e he => (h1 e he).2, fun e a b => (h2 e a b).2⟩
    rcases Nat.lt_or_ge e c with h | h
    · exact (h1 e h).1 he
    · exact (h2 e (by omega) (by omega)).1 he
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e he => ⟨fun a => h1 e a (by omega), h2 e he⟩,
      fun e a b => ⟨fun d => h1 e d (by omega), h3 e a b⟩⟩

namespace Par
variable {P : Par}

theorem tapcond (xs : List Bool) (h : P.Ok) (hx : xs.length = P.I) (hK : xs.getD P.K false = true)
    {i c : ℕ} (hi : i < P.n) (hc : c < P.n) :
    wv P.gs xs (P.tw i c 3) = true ↔ xs.getD (P.ct i c) false = true ∧
      (∀ e < P.n, e ≠ c → xs.getD (P.cf i e) false = true) ∧
      (∀ t < 2*(P.n-1), xs.getD (P.pe 0 i t (pat c t)) false = true) ∧
      (∀ t < 2*(P.n-1), xs.getD (P.pe 1 c t (pat i t)) false = true) := by
  rw [tapsem xs h hx hK hi hc]
  simp only [leafRP xs h hx hK hi, leafRS xs h hx hK hi, leafCP xs h hx hK hc, leafCS xs h hx hK hc]
  have R := rowL P.n P.N c hc h.hnN (fun e => xs.getD (P.cf i e) false = true)
    (fun e => xs.getD (P.pe 0 i (2*e) true) false = true ∧ xs.getD (P.pe 0 i (2*e+1) false) false = true)
    (fun e => xs.getD (P.pe 0 i (2*(e-1)) false) false = true ∧
      xs.getD (P.pe 0 i (2*(e-1)+1) true) false = true)
  have F1 := pathL P.n P.N c hc h.hnN (fun t b => xs.getD (P.pe 0 i t b) false = true)
  have F2 := pathL P.n P.N i hi h.hnN (fun t b => xs.getD (P.pe 1 c t b) false = true)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨c1, p1⟩ := R.1 ⟨h1, h2⟩
    exact ⟨h5, c1, F1.1 p1, F2.1 ⟨h3, h4⟩⟩
  · rintro ⟨h5, c1, p1, p2⟩
    obtain ⟨d1, d2⟩ := R.2 ⟨c1, F1.2 p1⟩
    obtain ⟨b1, b2⟩ := F2.2 p2
    exact ⟨d1, d2, b1, b2, h5⟩

end Par

abbrev Ety (n : ℕ) : Type := Sum (Fin n × Fin n) (Bool × Fin n × Fin (2*(n-1)))

def inp {n m : ℕ} (idx : Fin m ≃ Ety n) (e : Ety n) (b : Bool) : ℕ :=
  2*(idx.symm e).val + (if b then 1 else 0)

def mkP (n m : ℕ) (idx : Fin m ≃ Ety n) : Par where
  n := n
  N := 2^(Nat.clog 2 n)
  kk := Nat.clog 2 n
  I := 2*m+1
  K := 2*m
  cf := fun i c => if h : i < n ∧ c < n then inp idx (Sum.inl (⟨i, h.1⟩, ⟨c, h.2⟩)) false else 2*m
  ct := fun i c => if h : i < n ∧ c < n then inp idx (Sum.inl (⟨i, h.1⟩, ⟨c, h.2⟩)) true else 2*m
  pe := fun s k t b => if h : k < n ∧ t < 2*(n-1) then
    inp idx (Sum.inr (decide (s = 1), ⟨k, h.1⟩, ⟨t, h.2⟩)) b else 2*m

theorem inp_lt {n m : ℕ} (idx : Fin m ≃ Ety n) (e : Ety n) (b : Bool) : inp idx e b < 2*m+1 := by
  unfold inp; have := (idx.symm e).isLt; split_ifs <;> omega

theorem mkOk {n m : ℕ} (idx : Fin m ≃ Ety n) (hn : 1 ≤ n) : (mkP n m idx).Ok where
  hN := rfl
  hnN := Nat.le_pow_clog (by norm_num) n
  hn := hn
  hK := by show 2*m < 2*m+1; omega
  hcf := by
    intro i c; dsimp only [mkP]; split_ifs
    · exact inp_lt _ _ _
    · omega
  hct := by
    intro i c; dsimp only [mkP]; split_ifs
    · exact inp_lt _ _ _
    · omega
  hpe := by
    intro s k t b; dsimp only [mkP]; split_ifs
    · exact inp_lt _ _ _
    · omega

theorem mk_cf {n m : ℕ} (idx : Fin m ≃ Ety n) (i : Fin n) (e : ℕ) (he : e < n) :
    (mkP n m idx).cf i e = inp idx (Sum.inl (i, ⟨e, he⟩)) false := by
  simp [mkP, he]

theorem mk_ct {n m : ℕ} (idx : Fin m ≃ Ety n) (i c : Fin n) :
    (mkP n m idx).ct i c = inp idx (Sum.inl (i, c)) true := by
  simp [mkP]

theorem mk_pe0 {n m : ℕ} (idx : Fin m ≃ Ety n) (k : Fin n) (t : ℕ) (ht : t < 2*(n-1)) (b : Bool) :
    (mkP n m idx).pe 0 k t b = inp idx (Sum.inr (false, k, ⟨t, ht⟩)) b := by
  simp [mkP, ht]

theorem mk_pe1 {n m : ℕ} (idx : Fin m ≃ Ety n) (k : Fin n) (t : ℕ) (ht : t < 2*(n-1)) (b : Bool) :
    (mkP n m idx).pe 1 k t b = inp idx (Sum.inr (true, k, ⟨t, ht⟩)) b := by
  simp [mkP, ht]

theorem fm_len {α : Type} (F : α → Bool → Bool) (l : List α) :
    (l.flatMap (fun a => [F a false, F a true])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem fm_get {α : Type} (F : α → Bool → Bool) : ∀ (l : List α) (i : ℕ) (hi : i < l.length)
    (b : Bool), (l.flatMap (fun a => [F a false, F a true])).getD (2*i + (if b then 1 else 0)) false =
      F l[i] b := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi b
    rw [List.flatMap_cons]
    rcases i with _ | i
    · cases b <;> simp
    · rw [List.getD_append_right _ _ _ _ (by
        rw [show [F a false, F a true].length = 2 from rfl]; split_ifs <;> omega)]
      rw [show [F a false, F a true].length = 2 from rfl,
        show 2*(i+1) + (if b then 1 else 0) - 2 = 2*i + (if b then 1 else 0) by split_ifs <;> omega]
      rw [ih i (by simp at hi; omega) b]
      simp

def xsOf {n m : ℕ} (idx : Fin m ≃ Ety n) (A : Ety n → Bool → Bool) : List Bool :=
  (List.finRange m).flatMap (fun i => [A (idx i) false, A (idx i) true]) ++ [true]

theorem xs_len {n m : ℕ} (idx : Fin m ≃ Ety n) (A : Ety n → Bool → Bool) :
    (xsOf idx A).length = 2*m+1 := by
  unfold xsOf
  rw [List.length_append, fm_len (fun i b => A (idx i) b)]
  simp

theorem xs_get {n m : ℕ} (idx : Fin m ≃ Ety n) (A : Ety n → Bool → Bool) (e : Ety n) (b : Bool) :
    (xsOf idx A).getD (inp idx e b) false = A e b := by
  have hl := fm_len (fun i b => A (idx i) b) (List.finRange m)
  have hi := (idx.symm e).isLt
  unfold xsOf inp
  rw [List.getD_append _ _ _ _ (by
    rw [hl, List.length_finRange]; split_ifs <;> omega)]
  have := fm_get (fun i b => A (idx i) b) (List.finRange m) (idx.symm e).val (by simp) b
  rw [this]
  simp

theorem xs_K {n m : ℕ} (idx : Fin m ≃ Ety n) (A : Ety n → Bool → Bool) :
    (xsOf idx A).getD (2*m) false = true := by
  have hl := fm_len (fun i b => A (idx i) b) (List.finRange m)
  simp only [List.length_finRange] at hl
  unfold xsOf
  rw [List.getD_append_right _ _ _ _ (by rw [hl])]
  rw [hl, Nat.sub_self]
  rfl

theorem N_lt (n : ℕ) (hn : 1 ≤ n) : 2^(Nat.clog 2 n) < 2*n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have : 2^(Nat.clog 2 n) = 2 * 2^(Nat.clog 2 n).pred := by
      rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h2]
    omega
  · have : n = 1 := by omega
    subst this; simp

theorem aux (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (idx : Fin m ≃ Ety n) :
    ∃ (C : Circuit) (tap : Fin n × Fin n → ℕ),
      (∀ g ∈ C.gates, g.op = GateOp.and ∧ g.inputs.length = 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+1) C ∧ C.output < 2*m+1+C.size ∧
      (∀ z, tap z < 2*m+1+C.size) ∧ C.size ≤ 64*n*n ∧
      (∀ d ∈ C.depths (2*m+1), d ≤ 2*Nat.clog 2 n+8) ∧
      ∀ (A : Ety n → Bool → Bool) (p : Equiv.Perm (Fin n)) (U : Ety n → Bool),
        (∀ z : Fin n × Fin n, U (Sum.inl z) = true ↔ p z.1 = z.2) →
        (∀ (s : Bool) (k : Fin n) (t : Fin (2*(n-1))),
          U (Sum.inr (s, k, t)) = pat (if s then p.symm k else p k).val t.val) →
        ((∀ e, A e (U e) = true) ↔
          ∀ i : Fin n, (C.wires (xsOf idx A)).getD (tap (i, p i)) false = true) := by
  have h := mkOk idx hn
  have hS : (mkP n m idx).gs.length = (mkP n m idx).S := Par.gs_len
  refine ⟨⟨(mkP n m idx).gs, 0⟩, fun z => (mkP n m idx).tw z.1.val z.2.val 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Par.gs, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg
    exact ⟨rfl, rfl⟩
  · intro j hj i hi
    have hj' : j < (mkP n m idx).S := by rw [← hS]; exact hj
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt at hi
    rw [List.getD_eq_getElem?_getD, Par.gs_get j hj'] at hi
    simp only [Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨-, -, b1, b2⟩ := Par.good h j hj'
    rcases hi with rfl | rfl
    · exact b1
    · exact b2
  · show 0 < _; omega
  · intro z
    show (mkP n m idx).tw z.1.val z.2.val 3 < 2*m+1 + (mkP n m idx).gs.length
    rw [hS]
    have := Par.tap_lt (P := mkP n m idx) z.1.isLt z.2.isLt (show 3 < 4 by omega)
    unfold Par.tw Par.S
    show 2*m+1 + _ < 2*m+1 + _
    omega
  · show (mkP n m idx).gs.length ≤ 64*n*n
    rw [hS]
    exact Par.S_le h 0 (N_lt n hn)
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hd
    have e1 : dv (mkP n m idx).gs (2*m+1) w = _ := List.getD_eq_getElem _ _ hw
    have hw' : w < (mkP n m idx).I + (mkP n m idx).S := by
      rw [dlen, hS] at hw; exact hw
    have := Par.depth_le h w hw'
    have := Par.rk_le h w
    have e2 : dv (mkP n m idx).gs (mkP n m idx).I w = dv (mkP n m idx).gs (2*m+1) w := rfl
    have e3 : (mkP n m idx).kk = Nat.clog 2 n := rfl
    rw [← e1]
    omega
  · intro A p U hU1 hU2
    have hx : (xsOf idx A).length = (mkP n m idx).I := xs_len idx A
    have hK : (xsOf idx A).getD (mkP n m idx).K false = true := xs_K idx A
    constructor
    · intro H i
      refine (Par.tapcond (xsOf idx A) h hx hK (i := i.val) (c := (p i).val) i.isLt (p i).isLt).2
        ⟨?_, ?_, ?_, ?_⟩
      · rw [mk_ct, xs_get]
        have := H (Sum.inl (i, p i))
        rwa [(hU1 _).2 rfl] at this
      · intro e he hne
        have he' : e < n := he
        rw [mk_cf idx i e he', xs_get]
        have := H (Sum.inl (i, ⟨e, he'⟩))
        have hf : U (Sum.inl (i, ⟨e, he'⟩)) = false := by
          rw [Bool.eq_false_iff]
          intro h'
          have := (hU1 _).1 h'
          apply hne
          simp only at this
          rw [this]
        rwa [hf] at this
      · intro t ht
        have ht' : t < 2*(n-1) := ht
        rw [mk_pe0 idx i t ht', xs_get]
        have := H (Sum.inr (false, i, ⟨t, ht'⟩))
        rw [hU2] at this
        simpa using this
      · intro t ht
        have ht' : t < 2*(n-1) := ht
        rw [mk_pe1 idx (p i) t ht', xs_get]
        have := H (Sum.inr (true, p i, ⟨t, ht'⟩))
        rw [hU2] at this
        simpa using this
    · intro H e
      rcases e with ⟨r, c'⟩ | ⟨s, k, t⟩
      · have T := (Par.tapcond (xsOf idx A) h hx hK (i := r.val) (c := (p r).val) r.isLt
          (p r).isLt).1 (H r)
        by_cases hc' : p r = c'
        · rw [(hU1 _).2 hc']
          subst hc'
          have := T.1
          rwa [mk_ct, xs_get] at this
        · have hf : U (Sum.inl (r, c')) = false := by
            rw [Bool.eq_false_iff]
            intro h'
            exact hc' ((hU1 _).1 h')
          rw [hf]
          have := T.2.1 c'.val c'.isLt (fun h' => hc' (Fin.ext h'.symm))
          rwa [mk_cf idx r c'.val c'.isLt, xs_get] at this
      · cases s
        · have T := (Par.tapcond (xsOf idx A) h hx hK (i := k.val) (c := (p k).val) k.isLt
            (p k).isLt).1 (H k)
          have := T.2.2.1 t.val t.isLt
          rw [mk_pe0 idx k t.val t.isLt, xs_get] at this
          rw [hU2]
          simpa using this
        · have T := (Par.tapcond (xsOf idx A) h hx hK (i := (p.symm k).val)
            (c := (p (p.symm k)).val) (p.symm k).isLt (p (p.symm k)).isLt).1 (H (p.symm k))
          have := T.2.2.2 t.val t.isLt
          rw [mk_pe1 idx (p (p.symm k)) t.val t.isLt, xs_get] at this
          rw [hU2]
          simpa using this

end PEqualNP.Outside.L_lib_2079

theorem PEqualNP.Outside.L_lib_2079 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let B := Fin n × Fin n
  let E := Sum B (Bool × Fin n × Fin (2*(n-1)))
  let used := fun (p : Equiv.Perm (Fin n)) => Sum.elim
    (fun z : B => decide (p z.1 = z.2))
    (fun u : Bool × Fin n × Fin (2*(n-1)) =>
      let j := if u.1 then p.symm u.2.1 else p u.2.1
      decide (u.2.2.val % 2 = (if u.2.2.val < 2*j.val then 0 else 1)))
  let m := Fintype.card E
  let I := 2*m+1
  ∀ idx : Fin m ≃ E, ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : B → Nat),
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ g.inputs.length = 2) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ C.output < I+C.size ∧
    (∀ z, tap z < I+C.size) ∧ C.size ≤ 64*n*n ∧
    (∀ d ∈ C.depths I, d ≤ 2*Nat.clog 2 n+8) ∧
    ∀ A : E → Bool → Bool,
      let ws := C.wires (((List.finRange m).flatMap (fun i => [A (idx i) false, A (idx i) true])) ++ [true])
      ∀ p : Equiv.Perm (Fin n),
        (∀ e : E, A e (used p e) = true) ↔
        ∀ i : Fin n, ws.getD (tap (i,p i)) false = true := by
  intro n hn B E used m I idx
  obtain ⟨C, tap, h1, h2, h3, h4, h5, h6, h7⟩ := PEqualNP.Outside.L_lib_2079.aux n hn m idx
  refine ⟨C, tap, h1, h2, h3, h4, h5, h6, ?_⟩
  intro A ws p
  exact h7 A p (used p) (fun z => by simp [used]) (fun s k t => by
    cases s <;> simp [used, PEqualNP.Outside.L_lib_2079.pat])
