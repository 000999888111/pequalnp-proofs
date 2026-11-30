import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90267

open PEqualNP.CircuitLowerBounds

def m32 : ℕ := 2 ^ 32 - 1

def T : ℕ := 4278118632

def F : List ℕ :=
  [2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280,
   4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632,
   2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736,
   4278118632]

def S18 : List ℕ := F.take 18

def xs : List ℕ := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

def U : List ℕ := [0, m32] ++ xs ++ S18

def B1 : List (List ℕ) :=
[
  [],
  [3422604288, 4176539888, 4278124286, 4293453952, 4294901482],
  [3992977408, 4034953216],
  [2863267840, 4287168392, 4294443008, 4294901484, 4294954188],
  [3892314112, 4294962912],
  [4176539648, 4294901486, 4294967244],
  [3901261960, 4210752170],
  [2863311520, 3233857728],
  [4042322144, 4276150272],
  [4289374890],
  [4276939980, 4293848814, 4293918720],
  [2852170240, 4294901248, 4294901736],
  [],
  [4244438268, 4294836224],
  [3900702720],
  [2863311528, 3892346880, 4008372906, 4042260480, 4294901496],
  [2694881440, 3937053354, 4293984240],
  [4261412864, 4293853152],
  [3772833792, 4294962926],
  [2155905024, 4160749568, 4293980400, 4294961280],
  [4293984000],
  [2281736192, 4008241152, 4169697416, 4294967016],
  [],
  [],
  [2290649088, 3772833920, 4278253568],
  [2155905152, 4210752250, 4294769868, 4294967264],
  [2826993664, 3972844748, 4244438220],
  [3758096384, 4277729520, 4294508424],
  [2684354560, 3435710592, 3435921408],
  [2863179904, 4169138176],
  [2290649216, 2863311360, 4008636136, 4160782336, 4276808362],
  [4205488810, 4293853166],
  [4008636138, 4278124256, 4294967210],
  [4041269248, 4293459840, 4294967272],
  [4008636140, 4042322048, 4294936712],
  [4008241288, 4278255104],
  [2281701376, 3435710600, 3435973632, 4276676608, 4294965384],
  [2863179912, 4177066232, 4277071584, 4277729408],
  [],
  [2290614272, 2694881280, 4041269376, 4287137928, 4294967278],
  [4291611852],
  [3993036800, 4241280204],
  [4008635904, 4291624908],
  [4008181760],
  [4294963440],
  [2852126720, 3435973824, 4294638250],
  [2290089984, 4278124270, 4294934528],
  [2281734144, 4177066120],
  [3766517760, 4278124272, 4294963200],
  [4294945450, 4294967288],
  [4276676744, 4278251520],
  [4277071598, 4294506496, 4294967168, 4294967290],
  [3993038336, 4294901472],
  [3435973832, 4008574976, 4289396650, 4294967292],
  [3422552064, 4007714816],
  [3435184128, 4026593280, 4294506744],
  [2862653440, 3363864576, 4008504524, 4261472256],
  [4286643968, 4293848800, 4294506624],
  [3221225472, 4276617216, 4286611456],
  [3233857536, 3772834016, 4294967176],
  []
]

def U1 : List ℕ := B1.flatten

def inU1 (v : ℕ) : Bool := (B1.getD (v % 61) []).contains v

theorem mem_inU1 {v : ℕ} (h : inU1 v = true) : v ∈ U1 := by
  simp only [inU1, List.contains_eq_mem, decide_eq_true_eq] at h
  have hlt : v % 61 < B1.length := by
    have hl : B1.length = 61 := rfl
    omega
  rw [List.getD_eq_getElem _ _ hlt] at h
  exact List.mem_flatten.2 ⟨B1[v % 61], List.getElem_mem hlt, h⟩

def Usup : List ℕ := [4294967295, 4294967294, 4294901480]

def Usub : List ℕ := [0, 2290649224, 4026531840, 2290122752, 2147483648, 4169170944, 4008241280, 3900735488, 4276676736]

def U1sup : List ℕ := [
  4278124286, 4294901482, 4294901484, 4294901486, 4294901736, 4294901496, 4294962926, 4294967016, 4294967272, 4294967278, 4278124270, 4294967288,
  4294967290, 4294967292]

def U1sub : List ℕ := [
  3992977408, 4034953216, 2863267840, 3892314112, 3901261960, 3233857728, 4276150272, 3900702720, 3892346880, 4042260480, 2694881440, 4261412864,
  3772833792, 2155905024, 4160749568, 2281736192, 4008241152, 4169697416, 2290649088, 3772833920, 2155905152, 2826993664, 3758096384, 2684354560,
  3435710592, 3435921408, 2863179904, 4169138176, 2290649216, 4160782336, 4041269248, 4008241288, 2281701376, 3435710600, 4276676608, 2863179912,
  2290614272, 2694881280, 4041269376, 3993036800, 4008181760, 2852126720, 2290089984, 2281734144, 3766517760, 4276676744, 4008574976, 3422552064,
  4007714816, 3435184128, 2862653440, 3363864576, 4261472256, 3221225472, 4276617216, 3233857536, 3772834016]

set_option maxHeartbeats 0 in
theorem usup_eq : U.filter (fun v => decide (v &&& T = T)) = Usup := by decide +kernel

set_option maxHeartbeats 0 in
theorem usub_eq : U.filter (fun v => decide (v ||| T = T)) = Usub := by decide +kernel

set_option maxHeartbeats 0 in
theorem u1sup_eq : U1.filter (fun v => decide (v &&& T = T)) = U1sup := by decide +kernel

set_option maxHeartbeats 0 in
theorem u1sub_eq : U1.filter (fun v => decide (v ||| T = T)) = U1sub := by decide +kernel

def chkG2 (g2 g1 : ℕ) : Bool :=
  (!decide (g2 &&& T = T) || (!decide (g2 &&& g1 = T) && Usup.all fun v => decide (g2 &&& v ≠ T))) &&
    (!decide (g2 ||| T = T) || (!decide (g2 ||| g1 = T) && Usub.all fun v => decide (g2 ||| v ≠ T)))

set_option maxHeartbeats 0 in
theorem hT_U : T ∉ U := by decide +kernel

set_option maxHeartbeats 0 in
theorem hT_U1 : T ∉ U1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem hUUb : U.all (fun a => U.all fun b =>
    (U.contains (a &&& b) || inU1 (a &&& b)) && (U.contains (a ||| b) || inU1 (a ||| b))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hU1U1_and : U1sup.all (fun a => U1sup.all fun b => decide (a &&& b ≠ T)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hU1U1_or : U1sub.all (fun a => U1sub.all fun b => decide (a ||| b ≠ T)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hU1U_and : U1sup.all (fun a => Usup.all fun b => decide (a &&& b ≠ T)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hU1U_or : U1sub.all (fun a => Usub.all fun b => decide (a ||| b ≠ T)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hChain : U1.all (fun g1 => U.all fun u =>
    chkG2 (g1 &&& u) g1 && chkG2 (g1 ||| u) g1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem hS18_nd : S18.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem hS18_nxs : ∀ y ∈ S18, y ∉ xs := by decide +kernel

set_option maxHeartbeats 0 in
theorem hS18_U : ∀ y ∈ S18, y ∈ U := by decide +kernel

set_option maxHeartbeats 0 in
theorem hS18_len : S18.length = 18 := by decide +kernel

set_option maxHeartbeats 0 in
theorem hF_nz : 0 ∉ F := by decide +kernel

set_option maxHeartbeats 0 in
theorem hF_lt : ∀ y ∈ F, y < 2 ^ 32 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bit5 : ∀ p : Fin 32,
    ((((if (p : ℕ).testBit 0 = true then 2 ^ 0 else 0) +
        (if (p : ℕ).testBit 1 = true then 2 ^ 1 else 0)) +
          (if (p : ℕ).testBit 2 = true then 2 ^ 2 else 0)) +
            (if (p : ℕ).testBit 3 = true then 2 ^ 3 else 0)) +
              (if (p : ℕ).testBit 4 = true then 2 ^ 4 else 0) = (p : ℕ) := by decide +kernel

theorem sum_ok : ∀ p : Fin 32,
    (Finset.sum Finset.univ (fun i : Fin 5 => if (p : ℕ).testBit (i : ℕ) = true then 2 ^ (i : ℕ) else 0)) =
      (p : ℕ) := by
  intro p
  have h2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, h2, h3, h4]
  exact sum_bit5 p

set_option maxHeartbeats 0 in
theorem xs_bit : ∀ p : Fin 32,
    xs.map (fun x => x.testBit (p : ℕ)) = List.ofFn (fun i : Fin 5 => (p : ℕ).testBit (i : ℕ)) := by decide +kernel

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def gout : List Gate → List ℕ → List ℕ
  | [], _ => []
  | g :: gs, w =>
    let v := nv m32 g.op (g.inputs.map fun i => w.getD i 0)
    v :: gout gs (w ++ [v])

theorem sim_eq_append : ∀ (gs : List Gate) (w : List ℕ), sim m32 gs w = w ++ gout gs w
  | [], w => by simp [sim, gout]
  | g :: gs, w => by
    change sim m32 gs (w ++ [nv m32 g.op (g.inputs.map fun i => w.getD i 0)]) =
      w ++ nv m32 g.op (g.inputs.map fun i => w.getD i 0) ::
        gout gs (w ++ [nv m32 g.op (g.inputs.map fun i => w.getD i 0)])
    rw [sim_eq_append gs _, List.append_assoc, List.singleton_append]

theorem gout_len : ∀ (gs : List Gate) (w : List ℕ), (gout gs w).length = gs.length
  | [], _ => rfl
  | _ :: gs, w => by simp [gout, gout_len gs]

theorem getD_bit (w : List ℕ) (i j : ℕ) :
    (w.map fun x => x.testBit j).getD i false = (w.getD i 0).testBit j := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_P {p : ℕ → Prop} {w : List ℕ} (hw : ∀ x ∈ w, p x) (h0 : p 0) (i : ℕ) : p (w.getD i 0) := by
  induction w generalizing i with
  | nil => simpa using h0
  | cons x w ih =>
    cases i with
    | zero => simpa using hw x List.mem_cons_self
    | succ i => simpa using ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) i

theorem mem_of_getD_ne_zero {w : List ℕ} {i : ℕ} (h : w.getD i 0 ≠ 0) : w.getD i 0 ∈ w := by
  induction w generalizing i with
  | nil => simp at h
  | cons x w ih =>
    cases i with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem nv_bit {m j : ℕ} (hm : m.testBit j = true) (o : GateOp) (ho : o = .and ∨ o = .or) (l : List ℕ) :
    (nv m o l).testBit j = o.eval (l.map fun x => x.testBit j) := by
  rcases ho with rfl | rfl
  · induction l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l ih => simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_and, List.map_cons, List.all_cons, id] at ih ⊢; rw [ih]
  · induction l with
    | nil => simp [nv, GateOp.eval]
    | cons x l ih => simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_or, List.map_cons, List.any_cons, id] at ih ⊢; rw [ih]

theorem nv_lt {m L : ℕ} (hm : m < 2 ^ L) (o : GateOp) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ L) :
    nv m o l < 2 ^ L := by
  cases o with
  | and =>
    induction l with
    | nil => simpa [nv] using hm
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.and_lt_two_pow x (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | or =>
    induction l with
    | nil => simp [nv]
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.or_lt_two_pow (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | not => simp [nv]
  | mod _ => simp [nv]
  | maj => simp [nv]

theorem sim_lt {m L : ℕ} (hm : m < 2 ^ L) : ∀ (gs : List Gate) (w : List ℕ), (∀ x ∈ w, x < 2 ^ L) →
    ∀ x ∈ sim m gs w, x < 2 ^ L := by
  intro gs
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih _ ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · refine nv_lt hm _ _ ?_
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact getD_P hw (Nat.two_pow_pos L) i

theorem sim_bit {m j : ℕ} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) →
    (sim m gs w).map (fun x => x.testBit j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun x => x.testBit j) := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    simp only [sim, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [nv_bit hm g.op (hg g List.mem_cons_self)]
    simp only [List.map_map, Function.comp_def, getD_bit]

theorem xs_lt : ∀ x ∈ xs, x < 2 ^ 32 := by decide +kernel

theorem hm32 : m32 < 2 ^ 32 := by simp [m32]

def Rch : ℕ → Set ℕ → Prop
  | 0, A => T ∈ A
  | k + 1, A => T ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, Rch k (insert (a &&& b) A) ∨ Rch k (insert (a ||| b) A)

theorem rch_mono : ∀ {k k' : ℕ} {A B : Set ℕ}, k ≤ k' → A ⊆ B → Rch k A → Rch k' B := by
  intro k
  induction k with
  | zero =>
    intro k' A B _ hAB h
    cases k' with
    | zero => exact hAB h
    | succ k' => exact Or.inl (hAB h)
  | succ k ih =>
    intro k' A B hle hAB h
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rcases h with hT | ⟨a, ha, b, hb, hr | hr⟩
    · exact Or.inl (hAB hT)
    · exact Or.inr ⟨a, hAB ha, b, hAB hb, Or.inl (ih (by omega) (Set.insert_subset_insert hAB) hr)⟩
    · exact Or.inr ⟨a, hAB ha, b, hAB hb, Or.inr (ih (by omega) (Set.insert_subset_insert hAB) hr)⟩

theorem step_mem {A : Set ℕ} {w : List ℕ} {g : Gate} (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hw : ∀ x ∈ w, x ∈ A ∧ x < 2 ^ 32) (h0 : 0 ∈ A) (hm : m32 ∈ A) :
    nv m32 g.op (g.inputs.map fun i => w.getD i 0) ∈ A ∨
      ∃ a ∈ A, ∃ b ∈ A,
        nv m32 g.op (g.inputs.map fun i => w.getD i 0) = a &&& b ∨
        nv m32 g.op (g.inputs.map fun i => w.getD i 0) = a ||| b := by
  have hget : ∀ i, w.getD i 0 ∈ A ∧ w.getD i 0 < 2 ^ 32 :=
    getD_P hw ⟨h0, Nat.two_pow_pos 32⟩
  rcases hg with ⟨ho | ho, hlen⟩ <;> rw [ho]
  · cases hgi : g.inputs with
    | nil => left; simpa [nv] using hm
    | cons i l =>
      cases l with
      | nil =>
        left
        simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
        have hlt := (hget i).2
        have hand : w.getD i 0 &&& m32 = w.getD i 0 := by
          rw [m32, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
        rw [hand]; exact (hget i).1
      | cons j l' =>
        cases l' with
        | nil =>
          right
          refine ⟨w.getD i 0, (hget i).1, w.getD j 0, (hget j).1, Or.inl ?_⟩
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have hlt := (hget j).2
          have hand : w.getD j 0 &&& m32 = w.getD j 0 := by
            rw [m32, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
          rw [hand]
        | cons _ _ => simp [hgi] at hlen
  · cases hgi : g.inputs with
    | nil => left; simpa [nv] using h0
    | cons i l =>
      cases l with
      | nil =>
        left
        simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        exact (hget i).1
      | cons j l' =>
        cases l' with
        | nil =>
          right
          refine ⟨w.getD i 0, (hget i).1, w.getD j 0, (hget j).1, Or.inr ?_⟩
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        | cons _ _ => simp [hgi] at hlen

theorem gs_rch : ∀ (gs : List Gate) (w : List ℕ) (A : Set ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) →
    (∀ x ∈ w, x ∈ A ∧ x < 2 ^ 32) → 0 ∈ A → m32 ∈ A → (∀ x ∈ U, x ∈ A) →
    T ∈ sim m32 gs w → Rch ((gout gs w).countP fun v => !decide (v ∈ U)) A := by
  intro gs
  induction gs with
  | nil =>
    intro w A _ hw _ _ _ hT
    simp only [sim, List.foldl_nil, gout, List.countP_nil] at hT ⊢
    exact (hw T hT).1
  | cons g gs ih =>
    intro w A hg hw h0 hm hU hT
    have hg1 := hg g List.mem_cons_self
    have hgs := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    let v := nv m32 g.op (g.inputs.map fun i => w.getD i 0)
    have hvlt : v < 2 ^ 32 := by
      refine nv_lt hm32 g.op _ ?_
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy
      exact getD_P (fun x hx => (hw x hx).2) (Nat.two_pow_pos 32) i
    have hT' : T ∈ sim m32 gs (w ++ [v]) := by simpa [sim, v] using hT
    by_cases hvU : v ∈ U
    · have hvA : v ∈ A := hU v hvU
      have hw' : ∀ x ∈ w ++ [v], x ∈ A ∧ x < 2 ^ 32 := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact ⟨hvA, hvlt⟩
      have hd : (!decide (v ∈ U)) = false := by simp [hvU]
      have e : (gout (g :: gs) w).countP (fun v => !decide (v ∈ U)) =
          (gout gs (w ++ [v])).countP fun v => !decide (v ∈ U) := by
        change (v :: gout gs (w ++ [v])).countP (fun x => !decide (x ∈ U)) = _
        rw [List.countP_cons, hd]; simp
      rw [e]
      exact ih (w ++ [v]) A hgs hw' h0 hm hU hT'
    · have hw' : ∀ x ∈ w ++ [v], x ∈ insert v A ∧ x < 2 ^ 32 := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨Set.mem_insert_of_mem _ (hw x hx).1, (hw x hx).2⟩
        · exact ⟨Set.mem_insert _ _, hvlt⟩
      have hsub := ih (w ++ [v]) (insert v A) hgs hw' (Set.mem_insert_of_mem _ h0)
        (Set.mem_insert_of_mem _ hm) (fun x hx => Set.mem_insert_of_mem _ (hU x hx)) hT'
      have hd : (!decide (v ∈ U)) = true := by simp [hvU]
      have e : (gout (g :: gs) w).countP (fun v => !decide (v ∈ U)) =
          ((gout gs (w ++ [v])).countP fun v => !decide (v ∈ U)) + 1 := by
        change (v :: gout gs (w ++ [v])).countP (fun x => !decide (x ∈ U)) = _
        rw [List.countP_cons, hd]; simp
      rw [e]
      rcases step_mem hg1 hw h0 hm with hvA | ⟨a, ha, b, hb, hvop | hvop⟩
      · have hAA : insert v A = A := Set.insert_eq_of_mem hvA
        rw [hAA] at hsub
        exact rch_mono (Nat.le_succ _) Set.Subset.rfl hsub
      · exact Or.inr ⟨a, ha, b, hb, Or.inl (hvop ▸ hsub)⟩
      · exact Or.inr ⟨a, ha, b, hb, Or.inr (hvop ▸ hsub)⟩

theorem hUU {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) :
    (a &&& b ∈ U ∨ a &&& b ∈ U1) ∧ (a ||| b ∈ U ∨ a ||| b ∈ U1) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 hUUb a ha) b hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact ⟨h.1.imp id mem_inU1, h.2.imp id mem_inU1⟩

theorem u_not_T {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) : a &&& b ≠ T ∧ a ||| b ≠ T := by
  have h := hUU ha hb
  exact ⟨fun e => h.1.elim (fun h1 => hT_U (e ▸ h1)) (fun h1 => hT_U1 (e ▸ h1)),
         fun e => h.2.elim (fun h1 => hT_U (e ▸ h1)) (fun h1 => hT_U1 (e ▸ h1))⟩

theorem and_eq_T {a b : ℕ} (h : a &&& b = T) : a &&& T = T ∧ b &&& T = T := by
  constructor <;> (
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and] at hi ⊢
    revert hi; cases a.testBit i <;> cases b.testBit i <;> cases T.testBit i <;> decide)

theorem or_eq_T {a b : ℕ} (h : a ||| b = T) : a ||| T = T ∧ b ||| T = T := by
  constructor <;> (
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_or] at hi ⊢
    revert hi; cases a.testBit i <;> cases b.testBit i <;> cases T.testBit i <;> decide)

theorem u1u1_not_T {a b : ℕ} (ha : a ∈ U1) (hb : b ∈ U1) : a &&& b ≠ T ∧ a ||| b ≠ T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := and_eq_T h
    have ha' : a ∈ U1sup := u1sup_eq ▸ List.mem_filter.2 ⟨ha, decide_eq_true h1⟩
    have hb' : b ∈ U1sup := u1sup_eq ▸ List.mem_filter.2 ⟨hb, decide_eq_true h2⟩
    exact absurd h (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hU1U1_and a ha') b hb'))
  · obtain ⟨h1, h2⟩ := or_eq_T h
    have ha' : a ∈ U1sub := u1sub_eq ▸ List.mem_filter.2 ⟨ha, decide_eq_true h1⟩
    have hb' : b ∈ U1sub := u1sub_eq ▸ List.mem_filter.2 ⟨hb, decide_eq_true h2⟩
    exact absurd h (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hU1U1_or a ha') b hb'))

theorem u1u_not_T {a b : ℕ} (ha : a ∈ U1) (hb : b ∈ U) : a &&& b ≠ T ∧ a ||| b ≠ T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := and_eq_T h
    have ha' : a ∈ U1sup := u1sup_eq ▸ List.mem_filter.2 ⟨ha, decide_eq_true h1⟩
    have hb' : b ∈ Usup := usup_eq ▸ List.mem_filter.2 ⟨hb, decide_eq_true h2⟩
    exact absurd h (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hU1U_and a ha') b hb'))
  · obtain ⟨h1, h2⟩ := or_eq_T h
    have ha' : a ∈ U1sub := u1sub_eq ▸ List.mem_filter.2 ⟨ha, decide_eq_true h1⟩
    have hb' : b ∈ Usub := usub_eq ▸ List.mem_filter.2 ⟨hb, decide_eq_true h2⟩
    exact absurd h (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hU1U_or a ha') b hb'))

theorem base1_not_T {g1 a b : ℕ} (hg1 : g1 ∈ U1) (ha : a = g1 ∨ a ∈ U) (hb : b = g1 ∨ b ∈ U) :
    a &&& b ≠ T ∧ a ||| b ≠ T := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact ⟨fun e => hT_U1 (by rw [← e, Nat.and_self]; exact hg1),
           fun e => hT_U1 (by rw [← e, Nat.or_self]; exact hg1)⟩
  · exact u1u_not_T hg1 hb
  · rw [Nat.land_comm a _, Nat.lor_comm a _]; exact u1u_not_T hg1 ha
  · exact u_not_T ha hb

theorem chkG2_not_T {g2 g1 c : ℕ} (hchk : chkG2 g2 g1 = true) (hc : c = g1 ∨ c ∈ U) :
    g2 &&& c ≠ T ∧ g2 ||| c ≠ T := by
  simp only [chkG2, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at hchk
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := and_eq_T h
    rcases hchk.1 with hn | ⟨hg1, hU⟩
    · exact hn h1
    · rcases hc with rfl | hc
      · exact hg1 h
      · exact absurd h (hU c (usup_eq ▸ List.mem_filter.2 ⟨hc, decide_eq_true h2⟩))
  · obtain ⟨h1, h2⟩ := or_eq_T h
    rcases hchk.2 with hn | ⟨hg1, hU⟩
    · exact hn h1
    · rcases hc with rfl | hc
      · exact hg1 h
      · exact absurd h (hU c (usub_eq ▸ List.mem_filter.2 ⟨hc, decide_eq_true h2⟩))

theorem chain_not_T {g1 g2 c : ℕ} (hg1 : g1 ∈ U1) (hg2 : ∃ u ∈ U, g2 = g1 &&& u ∨ g2 = g1 ||| u)
    (hc : c = g1 ∨ c ∈ U) : g2 ≠ T ∧ g2 &&& c ≠ T ∧ g2 ||| c ≠ T := by
  obtain ⟨u, hu, rfl | rfl⟩ := hg2
  · have hch := List.all_eq_true.1 (List.all_eq_true.1 hChain g1 hg1) u hu
    simp only [Bool.and_eq_true] at hch
    exact ⟨(u1u_not_T hg1 hu).1, chkG2_not_T hch.1 hc⟩
  · have hch := List.all_eq_true.1 (List.all_eq_true.1 hChain g1 hg1) u hu
    simp only [Bool.and_eq_true] at hch
    exact ⟨(u1u_not_T hg1 hu).2, chkG2_not_T hch.2 hc⟩

theorem rch1_false {A : Set ℕ} (hnotT : T ∉ A) (hpair : ∀ a ∈ A, ∀ b ∈ A, a &&& b ≠ T ∧ a ||| b ≠ T) :
    ¬ Rch 1 A := by
  intro h
  rcases h with hT | ⟨a, ha, b, hb, h0 | h0⟩
  · exact hnotT hT
  · simp only [Rch, Set.mem_insert_iff] at h0
    rcases h0 with e | hT
    · exact (hpair a ha b hb).1 e.symm
    · exact hnotT hT
  · simp only [Rch, Set.mem_insert_iff] at h0
    rcases h0 with e | hT
    · exact (hpair a ha b hb).2 e.symm
    · exact hnotT hT

theorem rch3_false : ¬ Rch 3 {x | x ∈ U} := by
  intro h3
  have step2 : ∀ {g1 : ℕ}, g1 ∈ U1 → ¬ Rch 2 (insert g1 {x | x ∈ U}) := by
    intro g1 hg1 h2
    have hm1 : ∀ x ∈ insert g1 {x | x ∈ U}, x = g1 ∨ x ∈ U := by simp
    have hnotT1 : T ∉ insert g1 {x | x ∈ U} := by
      rintro (rfl | hT); exact hT_U1 hg1; exact hT_U hT
    have hp1 : ∀ a ∈ insert g1 {x | x ∈ U}, ∀ b ∈ insert g1 {x | x ∈ U}, a &&& b ≠ T ∧ a ||| b ≠ T :=
      fun a ha b hb => base1_not_T hg1 (hm1 a ha) (hm1 b hb)
    rcases h2 with hT | ⟨a2, ha2, b2, hb2, h1 | h1⟩
    · exact hnotT1 hT
    · rcases hm1 a2 ha2 with rfl | ha2U <;> rcases hm1 b2 hb2 with rfl | hb2U
      · rw [Nat.and_self, Set.insert_eq_of_mem ha2] at h1
        exact rch1_false hnotT1 hp1 h1
      · refine rch1_false ?_ ?_ h1
        · rintro (e | hT); exact (chain_not_T hg1 ⟨b2, hb2U, Or.inl rfl⟩ (Or.inl rfl)).1 e.symm; exact hnotT1 hT
        · intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · simpa [Nat.and_self, Nat.or_self] using (chain_not_T hg1 ⟨b2, hb2U, Or.inl rfl⟩ (Or.inl rfl)).1
          · have hk := chain_not_T hg1 ⟨b2, hb2U, Or.inl rfl⟩ (hm1 y hy)
            exact ⟨hk.2.1, hk.2.2⟩
          · rw [Nat.land_comm x _, Nat.lor_comm x _]
            have hk := chain_not_T hg1 ⟨b2, hb2U, Or.inl rfl⟩ (hm1 x hx)
            exact ⟨hk.2.1, hk.2.2⟩
          · exact hp1 x hx y hy
      · rw [Nat.land_comm] at h1
        refine rch1_false ?_ ?_ h1
        · rintro (e | hT); exact (chain_not_T hg1 ⟨a2, ha2U, Or.inl rfl⟩ (Or.inl rfl)).1 e.symm; exact hnotT1 hT
        · intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · simpa [Nat.and_self, Nat.or_self] using (chain_not_T hg1 ⟨a2, ha2U, Or.inl rfl⟩ (Or.inl rfl)).1
          · have hk := chain_not_T hg1 ⟨a2, ha2U, Or.inl rfl⟩ (hm1 y hy)
            exact ⟨hk.2.1, hk.2.2⟩
          · rw [Nat.land_comm x _, Nat.lor_comm x _]
            have hk := chain_not_T hg1 ⟨a2, ha2U, Or.inl rfl⟩ (hm1 x hx)
            exact ⟨hk.2.1, hk.2.2⟩
          · exact hp1 x hx y hy
      · have hu := hUU ha2U hb2U
        rcases hu.1 with hmU | hmU1
        · have hIns : insert (a2 &&& b2) (insert g1 {x | x ∈ U}) = insert g1 {x | x ∈ U} :=
            Set.insert_eq_of_mem (Set.mem_insert_of_mem _ hmU)
          rw [hIns] at h1
          exact rch1_false hnotT1 hp1 h1
        · refine rch1_false ?_ ?_ h1
          · rintro (e | hT); exact hT_U1 (e ▸ hmU1); exact hnotT1 hT
          · intro x hx y hy
            simp only [Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact ⟨fun e => hT_U1 (by rw [← e, Nat.and_self]; exact hmU1),
                     fun e => hT_U1 (by rw [← e, Nat.or_self]; exact hmU1)⟩
            · rcases hm1 y hy with rfl | hyU; exact u1u1_not_T hmU1 hg1; exact u1u_not_T hmU1 hyU
            · rw [Nat.land_comm x _, Nat.lor_comm x _]
              rcases hm1 x hx with rfl | hxU; exact u1u1_not_T hmU1 hg1; exact u1u_not_T hmU1 hxU
            · exact hp1 x hx y hy
    · rcases hm1 a2 ha2 with rfl | ha2U <;> rcases hm1 b2 hb2 with rfl | hb2U
      · rw [Nat.or_self, Set.insert_eq_of_mem ha2] at h1
        exact rch1_false hnotT1 hp1 h1
      · refine rch1_false ?_ ?_ h1
        · rintro (e | hT); exact (chain_not_T hg1 ⟨b2, hb2U, Or.inr rfl⟩ (Or.inl rfl)).1 e.symm; exact hnotT1 hT
        · intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · simpa [Nat.and_self, Nat.or_self] using (chain_not_T hg1 ⟨b2, hb2U, Or.inr rfl⟩ (Or.inl rfl)).1
          · have hk := chain_not_T hg1 ⟨b2, hb2U, Or.inr rfl⟩ (hm1 y hy)
            exact ⟨hk.2.1, hk.2.2⟩
          · rw [Nat.land_comm x _, Nat.lor_comm x _]
            have hk := chain_not_T hg1 ⟨b2, hb2U, Or.inr rfl⟩ (hm1 x hx)
            exact ⟨hk.2.1, hk.2.2⟩
          · exact hp1 x hx y hy
      · rw [Nat.lor_comm a2 _] at h1
        refine rch1_false ?_ ?_ h1
        · rintro (e | hT); exact (chain_not_T hg1 ⟨a2, ha2U, Or.inr rfl⟩ (Or.inl rfl)).1 e.symm; exact hnotT1 hT
        · intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · simpa [Nat.and_self, Nat.or_self] using (chain_not_T hg1 ⟨a2, ha2U, Or.inr rfl⟩ (Or.inl rfl)).1
          · have hk := chain_not_T hg1 ⟨a2, ha2U, Or.inr rfl⟩ (hm1 y hy)
            exact ⟨hk.2.1, hk.2.2⟩
          · rw [Nat.land_comm x _, Nat.lor_comm x _]
            have hk := chain_not_T hg1 ⟨a2, ha2U, Or.inr rfl⟩ (hm1 x hx)
            exact ⟨hk.2.1, hk.2.2⟩
          · exact hp1 x hx y hy
      · have hu := hUU ha2U hb2U
        rcases hu.2 with hmU | hmU1
        · have hIns : insert (a2 ||| b2) (insert g1 {x | x ∈ U}) = insert g1 {x | x ∈ U} :=
            Set.insert_eq_of_mem (Set.mem_insert_of_mem _ hmU)
          rw [hIns] at h1
          exact rch1_false hnotT1 hp1 h1
        · refine rch1_false ?_ ?_ h1
          · rintro (e | hT); exact hT_U1 (e ▸ hmU1); exact hnotT1 hT
          · intro x hx y hy
            simp only [Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact ⟨fun e => hT_U1 (by rw [← e, Nat.and_self]; exact hmU1),
                     fun e => hT_U1 (by rw [← e, Nat.or_self]; exact hmU1)⟩
            · rcases hm1 y hy with rfl | hyU; exact u1u1_not_T hmU1 hg1; exact u1u_not_T hmU1 hyU
            · rw [Nat.land_comm x _, Nat.lor_comm x _]
              rcases hm1 x hx with rfl | hxU; exact u1u1_not_T hmU1 hg1; exact u1u_not_T hmU1 hxU
            · exact hp1 x hx y hy
  rcases h3 with hT | ⟨a1, ha1, b1, hb1, h2 | h2⟩
  · exact hT_U hT
  · have hu := hUU ha1 hb1
    rcases hu.1 with hmU | hmU1
    · have hIns : insert (a1 &&& b1) {x | x ∈ U} = {x | x ∈ U} := Set.insert_eq_of_mem hmU
      rw [hIns] at h2
      have hp0 : ∀ a ∈ ({x | x ∈ U} : Set ℕ), ∀ b ∈ ({x | x ∈ U} : Set ℕ), a &&& b ≠ T ∧ a ||| b ≠ T := fun _ ha _ hb => u_not_T ha hb
      rcases h2 with hT | ⟨a2, ha2, b2, hb2, h1 | h1⟩
      · exact hT_U hT
      · have hu2 := hUU ha2 hb2
        rcases hu2.1 with h2U | h2U1
        · rw [Set.insert_eq_of_mem h2U] at h1
          exact rch1_false hT_U hp0 h1
        · refine rch1_false (by rintro (e | hT); exact hT_U1 (e ▸ h2U1); exact hT_U hT) ?_ h1
          intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          exact base1_not_T h2U1 hx hy
      · have hu2 := hUU ha2 hb2
        rcases hu2.2 with h2U | h2U1
        · rw [Set.insert_eq_of_mem h2U] at h1
          exact rch1_false hT_U hp0 h1
        · refine rch1_false (by rintro (e | hT); exact hT_U1 (e ▸ h2U1); exact hT_U hT) ?_ h1
          intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          exact base1_not_T h2U1 hx hy
    · exact step2 hmU1 h2
  · have hu := hUU ha1 hb1
    rcases hu.2 with hmU | hmU1
    · have hIns : insert (a1 ||| b1) {x | x ∈ U} = {x | x ∈ U} := Set.insert_eq_of_mem hmU
      rw [hIns] at h2
      have hp0 : ∀ a ∈ ({x | x ∈ U} : Set ℕ), ∀ b ∈ ({x | x ∈ U} : Set ℕ), a &&& b ≠ T ∧ a ||| b ≠ T := fun _ ha _ hb => u_not_T ha hb
      rcases h2 with hT | ⟨a2, ha2, b2, hb2, h1 | h1⟩
      · exact hT_U hT
      · have hu2 := hUU ha2 hb2
        rcases hu2.1 with h2U | h2U1
        · rw [Set.insert_eq_of_mem h2U] at h1
          exact rch1_false hT_U hp0 h1
        · refine rch1_false (by rintro (e | hT); exact hT_U1 (e ▸ h2U1); exact hT_U hT) ?_ h1
          intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          exact base1_not_T h2U1 hx hy
      · have hu2 := hUU ha2 hb2
        rcases hu2.2 with h2U | h2U1
        · rw [Set.insert_eq_of_mem h2U] at h1
          exact rch1_false hT_U hp0 h1
        · refine rch1_false (by rintro (e | hT); exact hT_U1 (e ▸ h2U1); exact hT_U hT) ?_ h1
          intro x hx y hy
          simp only [Set.mem_insert_iff] at hx hy
          exact base1_not_T h2U1 hx hy
    · exact step2 hmU1 h2

theorem countP_compl {α : Type} (p : α → Bool) : ∀ l : List α, l.countP p + l.countP (fun x => !p x) = l.length
  | [] => rfl
  | x :: l => by
    have ih := countP_compl p l
    cases h : p x <;> simp [h] <;> omega

theorem main_proof : ∀ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 21 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  intro f hf ⟨gates, out, hlen, hg, hev⟩
  have hval : ∀ j : Fin 19, (sim m32 gates xs).getD (out j) 0 = F.getD j.val 0 := by
    intro j
    have hjlt : F.getD j.val 0 < 2 ^ 32 := by
      have hj : j.val < F.length := by simp [F]
      rw [List.getD_eq_getElem _ _ hj]
      exact hF_lt _ (List.getElem_mem _)
    have hslt : (sim m32 gates xs).getD (out j) 0 < 2 ^ 32 :=
      getD_P (sim_lt hm32 gates xs xs_lt) (Nat.two_pow_pos 32) (out j)
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < 32
    · let p' : Fin 32 := ⟨p, hp⟩
      have hm : m32.testBit p = true := by
        simp only [m32, Nat.testBit_two_pow_sub_one, hp, decide_true]
      rw [← getD_bit, sim_bit hm gates xs (fun g h => (hg g h).1), xs_bit p']
      have hev1 := hev j (fun i : Fin 5 => p.testBit i)
      simp only [Circuit.eval, Circuit.wires] at hev1
      rw [hev1, hf j (fun i : Fin 5 => p.testBit i)]
      have hs := sum_ok p'
      rw [show (p' : ℕ) = p from rfl] at hs
      rw [hs]
      rfl
    · have hp1 : 2 ^ 32 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hslt hp1),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hjlt hp1)]
  have hmemF : ∀ j : Fin 19, F.getD j.val 0 ∈ sim m32 gates xs := by
    intro j
    have hnz : F.getD j.val 0 ≠ 0 := by
      intro h0
      have hj : j.val < F.length := by rw [show F.length = 19 from rfl]; exact j.isLt
      exact hF_nz (by rw [← h0, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
    have hv := hval j
    rw [← hv] at hnz ⊢
    exact mem_of_getD_ne_zero hnz
  have hTmem : T ∈ sim m32 gates xs := hmemF ⟨18, by omega⟩
  have hS18_mem : ∀ y ∈ S18, y ∈ gout gates xs := by
    intro y hy
    simp only [S18, List.mem_take_iff_getElem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hFl : F.length = 19 := rfl
    have hj19 : j < 19 := by omega
    have hm := hmemF ⟨j, hj19⟩
    rw [List.getD_eq_getElem _ _ (by show j < F.length; omega)] at hm
    rw [sim_eq_append, List.mem_append] at hm
    rcases hm with hxs | hgo
    · exfalso
      have hys : F[j] ∈ S18 := List.mem_take_iff_getElem.2 ⟨j, hj, rfl⟩
      exact hS18_nxs _ hys hxs
    · exact hgo
  have hcntU : 18 ≤ (gout gates xs).countP (fun v => decide (v ∈ U)) := by
    have hsub : S18.toFinset ⊆ ((gout gates xs).filter fun v => decide (v ∈ U)).toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hS18_mem y hy, hS18_U y hy⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hS18_nd, hS18_len] at hcard
    have hle := List.toFinset_card_le ((gout gates xs).filter fun v => decide (v ∈ U))
    rw [List.countP_eq_length_filter]
    omega
  have hcnt3 : (gout gates xs).countP (fun v => !decide (v ∈ U)) ≤ 3 := by
    have hsum := countP_compl (fun v => decide (v ∈ U)) (gout gates xs)
    have hgl : (gout gates xs).length = gates.length := gout_len gates xs
    omega
  have hr : Rch ((gout gates xs).countP fun v => !decide (v ∈ U)) {x | x ∈ U} := by
    refine gs_rch gates xs {x | x ∈ U} hg ?_ (by simp [U]) (by simp [U]) (fun x hx => hx) hTmem
    intro x hx
    exact ⟨by simp [U, hx], xs_lt x hx⟩
  exact rch3_false (rch_mono hcnt3 Set.Subset.rfl hr)

end PEqualNP.Outside.L_meta_90267

theorem PEqualNP.Outside.L_meta_90267 : ∀ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 21 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) :=
  PEqualNP.Outside.L_meta_90267.main_proof
