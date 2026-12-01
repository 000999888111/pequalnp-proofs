import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114378.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M : ℕ := 33554431

def T : ℕ := 15959073

def base : List ℕ :=
  [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

def Gen (X : Multiset ℕ) (m : ℕ) : Prop :=
  m = M ∨ m = 0 ∨ ∃ a ∈ X, m = a ∨ m = a ^^^ M ∨ ∃ b ∈ X, ∃ d, m = op d a b

def Step (X Y : Multiset ℕ) : Prop :=
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ R) ∨
  (∃ d a b R, X = a ::ₘ b ::ₘ R ∧ Y = op d a b ::ₘ a ::ₘ R) ∨
  (∃ a R, X = a ::ₘ R ∧ Y = (a ^^^ M) ::ₘ R) ∨
  (∃ m, Gen X m ∧ Y = m ::ₘ X)

def Der : ℕ → Multiset ℕ → Multiset ℕ → Prop
  | 0, X, Z => X = Z
  | n + 1, X, Z => ∃ Y, Step X Y ∧ Der n Y Z

lemma der_snoc : ∀ (n : ℕ) (X Y Z : Multiset ℕ), Der n X Y → Step Y Z → Der (n + 1) X Z := by
  intro n
  induction n with
  | zero =>
    intro X Y Z h hs
    have hXY : X = Y := h
    subst hXY
    exact ⟨Z, hs, rfl⟩
  | succ n ih =>
    intro X Y Z h hs
    obtain ⟨W, hW, hd⟩ := h
    exact ⟨W, hW, ih W Y Z hd hs⟩

lemma step_card {X Y : Multiset ℕ} (h : Step X Y) : Multiset.card X ≤ Multiset.card Y + 1 := by
  rcases h with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, _, rfl⟩ <;>
    simp only [Multiset.card_cons] <;> omega

lemma der_card : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    Multiset.card X ≤ Multiset.card Z + n := by
  intro n
  induction n with
  | zero =>
    intro X Z h
    have hXZ : X = Z := h
    subst hXZ
    simp
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := step_card hs
    have h2 := ih Y Z hd
    omega

lemma M_bit : ∀ p, p < 25 → M.testBit p = true := by decide

def Ag (p q x : ℕ) : Prop := x.testBit p = x.testBit q

lemma ag_op {p q : ℕ} (d : Bool) {a b : ℕ} (ha : Ag p q a) (hb : Ag p q b) : Ag p q (op d a b) := by
  unfold Ag at *
  cases d <;> simp [op, Nat.testBit_and, Nat.testBit_or, ha, hb]

lemma ag_neg {p q : ℕ} (hp : p < 25) (hq : q < 25) {a : ℕ} (ha : Ag p q a) : Ag p q (a ^^^ M) := by
  unfold Ag at *
  simp [Nat.testBit_xor, ha, M_bit p hp, M_bit q hq]

lemma ag_M {p q : ℕ} (hp : p < 25) (hq : q < 25) : Ag p q M := by
  unfold Ag
  rw [M_bit p hp, M_bit q hq]

lemma ag_zero (p q : ℕ) : Ag p q 0 := by
  unfold Ag
  simp

lemma step_ag {p q : ℕ} (hp : p < 25) (hq : q < 25) {X Y : Multiset ℕ} (h : Step X Y)
    (hX : ∀ x ∈ X, Ag p q x) : ∀ y ∈ Y, Ag p q y := by
  rcases h with ⟨d, a, b, R, rfl, rfl⟩ | ⟨d, a, b, R, rfl, rfl⟩ | ⟨a, R, rfl, rfl⟩ | ⟨m, hm, rfl⟩
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_op d (hX a (by simp)) (hX b (by simp))
    · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_op d (hX a (by simp)) (hX b (by simp))
    · rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hX y (by simp)
      · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact ag_neg hp hq (hX a (by simp))
    · exact hX y (by simp [hy])
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · rcases hm with rfl | rfl | ⟨a, ha, rfl | rfl | ⟨b, hb, d, rfl⟩⟩
      · exact ag_M hp hq
      · exact ag_zero p q
      · exact hX y ha
      · exact ag_neg hp hq (hX a ha)
      · exact ag_op d (hX a ha) (hX b hb)
    · exact hX y hy

lemma der_ag {p q : ℕ} (hp : p < 25) (hq : q < 25) : ∀ (n : ℕ) (X Z : Multiset ℕ), Der n X Z →
    (∀ x ∈ X, Ag p q x) → ∀ z ∈ Z, Ag p q z := by
  intro n
  induction n with
  | zero =>
    intro X Z h hX
    have hXZ : X = Z := h
    subst hXZ
    exact hX
  | succ n ih =>
    intro X Z h hX
    obtain ⟨Y, hs, hd⟩ := h
    exact ih Y Z hd (step_ag hp hq hs hX)

def pairs : List (ℕ × ℕ) :=
  [(18, 23), (1, 16), (6, 16), (11, 16), (3, 23), (8, 23), (13, 23), (0, 1), (0, 2), (0, 3),
    (0, 4), (16, 18), (17, 18), (16, 19), (17, 19), (23, 24)]

def brk (X : List ℕ) : Bool :=
  pairs.all (fun pq => X.any (fun x => x.testBit pq.1 != x.testBit pq.2))

lemma pairs_ok : ∀ pq ∈ pairs, pq.1 < 25 ∧ pq.2 < 25 ∧ T.testBit pq.1 ≠ T.testBit pq.2 := by
  decide

lemma brk_of_der (n : ℕ) (X : List ℕ) (t : ℕ) (h : Der n (↑X) {t}) (ht : t &&& M = T) :
    brk X = true := by
  unfold brk
  rw [List.all_eq_true]
  intro pq hpq
  obtain ⟨hp, hq, hT⟩ := pairs_ok pq hpq
  by_contra hne
  have hall : ∀ x ∈ (↑X : Multiset ℕ), Ag pq.1 pq.2 x := by
    intro x hx
    have hx' : x ∈ X := Multiset.mem_coe.mp hx
    by_contra hx2
    apply hne
    rw [List.any_eq_true]
    exact ⟨x, hx', by simpa [Ag] using hx2⟩
  have htt : Ag pq.1 pq.2 t := der_ag hp hq n _ _ h hall t (by simp)
  apply hT
  rw [← ht]
  unfold Ag at htt
  simp [Nat.testBit_and, htt, M_bit _ hp, M_bit _ hq]

def goal : List ℕ → Bool
  | [x] => Nat.beq (x &&& M) T
  | _ => false

def search : ℕ → List ℕ → Bool
  | 0, X => goal X
  | f + 1, X =>
    goal X || (Nat.ble X.length (f + 2) && brk X &&
      (X.any (fun a => (X.erase a).any (fun b =>
          (Nat.ble a b && (search f ((a &&& b) :: (X.erase a).erase b) ||
            search f ((a ||| b) :: (X.erase a).erase b)))
          || (Nat.ble X.length (f + 1) && (search f ((a &&& b) :: X.erase b) ||
            search f ((a ||| b) :: X.erase b)))))
       || (Nat.ble X.length (f + 1) && X.any (fun a => search f ((a ^^^ M) :: X.erase a)))))

lemma search_succ (f : ℕ) (X : List ℕ) : search (f + 1) X =
    (goal X || (Nat.ble X.length (f + 2) && brk X &&
      (X.any (fun a => (X.erase a).any (fun b =>
          (Nat.ble a b && (search f ((a &&& b) :: (X.erase a).erase b) ||
            search f ((a ||| b) :: (X.erase a).erase b)))
          || (Nat.ble X.length (f + 1) && (search f ((a &&& b) :: X.erase b) ||
            search f ((a ||| b) :: X.erase b)))))
       || (Nat.ble X.length (f + 1) && X.any (fun a => search f ((a ^^^ M) :: X.erase a)))))) := by
  rw [search]

lemma search_op {f : ℕ} {d : Bool} {a b : ℕ} {L : List ℕ} (h : search f (op d a b :: L) = true) :
    (search f ((a &&& b) :: L) || search f ((a ||| b) :: L)) = true := by
  cases d
  · simp only [op, Bool.cond_false] at h
    simp [h]
  · simp only [op, Bool.cond_true] at h
    simp [h]

lemma coe_erase_head {X : List ℕ} {a : ℕ} {R : Multiset ℕ} (h : (↑X : Multiset ℕ) = a ::ₘ R) :
    a ∈ X ∧ (↑(X.erase a) : Multiset ℕ) = R := by
  constructor
  · have : a ∈ (↑X : Multiset ℕ) := by rw [h]; simp
    exact Multiset.mem_coe.mp this
  · rw [← Multiset.coe_erase, h, Multiset.erase_cons_head]

theorem search_complete : ∀ (n fuel : ℕ) (X : List ℕ) (t : ℕ), Der n (↑X) {t} → t &&& M = T →
    n ≤ fuel → fuel ≤ X.length → search fuel X = true := by
  intro n
  induction n with
  | zero =>
    intro fuel X t h ht _ _
    have hX : X = [t] := Multiset.coe_eq_singleton.mp h
    subst hX
    cases fuel with
    | zero => simp [search, goal, ht]
    | succ f => simp [search_succ, goal, ht]
  | succ n ih =>
    intro fuel X t h ht hn hfl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hbrk : brk X = true := brk_of_der (n + 1) X t h ht
    have hsz := der_card (n + 1) _ _ h
    simp only [Multiset.coe_card, Multiset.card_singleton] at hsz
    obtain ⟨Y, hstep, hder⟩ := h
    have hszY := der_card n _ _ hder
    simp only [Multiset.card_singleton] at hszY
    rw [search_succ]
    have hguard : Nat.ble X.length (f + 2) = true := Nat.ble_eq_true_of_le (by omega)
    have key : (X.any (fun a => (X.erase a).any (fun b =>
          (Nat.ble a b && (search f ((a &&& b) :: (X.erase a).erase b) ||
            search f ((a ||| b) :: (X.erase a).erase b)))
          || (Nat.ble X.length (f + 1) && (search f ((a &&& b) :: X.erase b) ||
            search f ((a ||| b) :: X.erase b)))))
       || (Nat.ble X.length (f + 1) && X.any (fun a => search f ((a ^^^ M) :: X.erase a)))) = true := by
      rcases hstep with ⟨d, a, b, R, hX, rfl⟩ | ⟨d, a, b, R, hX, rfl⟩ | ⟨a, R, hX, rfl⟩ | ⟨m, _, rfl⟩
      · have mk : ∀ a b : ℕ, a ≤ b → (↑X : Multiset ℕ) = a ::ₘ b ::ₘ R →
            Der n (op d a b ::ₘ R) {t} → (X.any (fun a => (X.erase a).any (fun b =>
          (Nat.ble a b && (search f ((a &&& b) :: (X.erase a).erase b) ||
            search f ((a ||| b) :: (X.erase a).erase b)))
          || (Nat.ble X.length (f + 1) && (search f ((a &&& b) :: X.erase b) ||
            search f ((a ||| b) :: X.erase b)))))
       || (Nat.ble X.length (f + 1) && X.any (fun a => search f ((a ^^^ M) :: X.erase a)))) = true := by
          intro a b hab hX hder
          obtain ⟨ha, hXa⟩ := coe_erase_head hX
          obtain ⟨hb, hXb⟩ := coe_erase_head hXa
          have hlen : X.length = ((X.erase a).erase b).length + 2 := by
            have h1 := congrArg Multiset.card hX
            have h2 := congrArg Multiset.card hXb
            simp only [Multiset.coe_card, Multiset.card_cons] at h1 h2
            omega
          have hs : search f (op d a b :: (X.erase a).erase b) = true := by
            apply ih f _ t _ ht (by omega) (by simp only [List.length_cons]; omega)
            rw [← Multiset.cons_coe, hXb]
            exact hder
          rw [Bool.or_eq_true]
          left
          rw [List.any_eq_true]
          refine ⟨a, ha, ?_⟩
          rw [List.any_eq_true]
          refine ⟨b, hb, ?_⟩
          rw [Bool.or_eq_true]
          left
          rw [Bool.and_eq_true]
          exact ⟨Nat.ble_eq_true_of_le hab, search_op hs⟩
        rcases le_total a b with hab | hab
        · exact mk a b hab hX hder
        · apply mk b a hab
          · rw [hX, Multiset.cons_swap]
          · rw [op_comm]
            exact hder
      · obtain ⟨ha, hXa⟩ := coe_erase_head hX
        obtain ⟨hb, _⟩ := coe_erase_head hXa
        have hXb : (↑(X.erase b) : Multiset ℕ) = a ::ₘ R := by
          rw [← Multiset.coe_erase, hX, Multiset.cons_swap, Multiset.erase_cons_head]
        have hlen : X.length = (X.erase b).length + 1 := by
          have h1 := congrArg Multiset.card hX
          have h2 := congrArg Multiset.card hXb
          simp only [Multiset.coe_card, Multiset.card_cons] at h1 h2
          omega
        have hcard : X.length ≤ f + 1 := by
          simp only [Multiset.card_cons] at hszY
          have h1 := congrArg Multiset.card hX
          simp only [Multiset.coe_card, Multiset.card_cons] at h1
          omega
        have hs : search f (op d a b :: X.erase b) = true := by
          apply ih f _ t _ ht (by omega) (by simp only [List.length_cons]; omega)
          rw [← Multiset.cons_coe, hXb]
          exact hder
        rw [Bool.or_eq_true]
        left
        rw [List.any_eq_true]
        refine ⟨a, ha, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b, hb, ?_⟩
        rw [Bool.or_eq_true]
        right
        rw [Bool.and_eq_true]
        exact ⟨Nat.ble_eq_true_of_le hcard, search_op hs⟩
      · obtain ⟨ha, hXa⟩ := coe_erase_head hX
        have hlen : X.length = (X.erase a).length + 1 := by
          have h1 := congrArg Multiset.card hX
          have h2 := congrArg Multiset.card hXa
          simp only [Multiset.coe_card, Multiset.card_cons] at h1 h2
          omega
        have hcard : X.length ≤ f + 1 := by
          simp only [Multiset.card_cons] at hszY
          have h1 := congrArg Multiset.card hX
          simp only [Multiset.coe_card, Multiset.card_cons] at h1
          omega
        have hs : search f ((a ^^^ M) :: X.erase a) = true := by
          apply ih f _ t _ ht (by omega) (by simp only [List.length_cons]; omega)
          rw [← Multiset.cons_coe, hXa]
          exact hder
        rw [Bool.or_eq_true]
        right
        rw [Bool.and_eq_true]
        refine ⟨Nat.ble_eq_true_of_le hcard, ?_⟩
        rw [List.any_eq_true]
        exact ⟨a, ha, hs⟩
      · exfalso
        simp only [Multiset.card_cons, Multiset.coe_card] at hszY
        omega
    rw [key, hguard, hbrk]
    simp

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (fun s => a :: s)

lemma mem_subs : ∀ (l s : List ℕ), s.Sublist l → s ∈ subs l := by
  intro l
  induction l with
  | nil =>
    intro s h
    have : s = [] := List.sublist_nil.mp h
    subst this
    simp [subs]
  | cons a l ih =>
    intro s h
    rw [List.sublist_cons_iff] at h
    simp only [subs, List.mem_append, List.mem_map]
    rcases h with h | ⟨r, rfl, hr⟩
    · exact Or.inl (ih s h)
    · exact Or.inr ⟨r, ih r hr, rfl⟩

def chk : Bool :=
  (subs base).all (fun S => !(brk S) || (Nat.ble 5 S.length && !(search 5 S)))

theorem chk_true : chk = true := by decide +kernel

def gm (g : Gate) (w : List ℕ) : ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [] => M
  | GateOp.and, [a] => w.getD a 0
  | GateOp.and, a :: b :: _ => w.getD a 0 &&& w.getD b 0
  | GateOp.or, [] => 0
  | GateOp.or, [a] => w.getD a 0
  | GateOp.or, a :: b :: _ => w.getD a 0 ||| w.getD b 0
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => w.getD a 0 ^^^ M
  | _, _ => 0

def mw (gs : List Gate) : List ℕ := gs.foldl (fun w g => w ++ [gm g w]) base

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map (fun m => m.testBit p)).getD i false = (w.getD i 0).testBit p := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

lemma gm_tb (p : ℕ) (hp : p < 25) (g : Gate) (hg : Ok g) (w : List ℕ) :
    (gm g w).testBit p =
      g.op.eval (g.inputs.map fun i => (w.map (fun m => m.testBit p)).getD i false) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  have hM := M_bit p hp
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_and]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_or]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h

lemma fold_tb (p : ℕ) (hp : p < 25) : ∀ (gs : List Gate) (wm : List ℕ), (∀ g ∈ gs, Ok g) →
    (gs.foldl (fun w g => w ++ [gm g w]) wm).map (fun m => m.testBit p) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wm.map (fun m => m.testBit p)) := by
  intro gs
  induction gs with
  | nil =>
    intro wm _
    rfl
  | cons g gs ih =>
    intro wm h
    simp only [List.foldl_cons]
    rw [ih (wm ++ [gm g wm]) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    rw [List.map_append, List.map_singleton, gm_tb p hp g (h g (by simp)) wm]

lemma base_tb : ∀ u v : Fin 5,
    base.map (fun m => m.testBit (5 * u.val + v.val)) = oneEach u v := by
  decide

lemma wires_tb (C : Circuit) (hC : FanInTwo C) (u v : Fin 5) :
    (mw C.gates).map (fun m => m.testBit (5 * u.val + v.val)) = C.wires (oneEach u v) := by
  unfold mw Circuit.wires
  rw [fold_tb _ (by omega) C.gates base (fun g hg => hC g hg), base_tb u v]

lemma out_mask (C : Circuit) (hC : FanInTwo C)
    (hR : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15959073 (5 * i.val + j.val)) C) :
    (mw C.gates).getD C.output 0 &&& M = T := by
  have key : ∀ u v : Fin 5, ((mw C.gates).getD C.output 0).testBit (5 * u.val + v.val) =
      T.testBit (5 * u.val + v.val) := by
    intro u v
    have h : C.eval (oneEach u v) = Nat.testBit 15959073 (5 * u.val + v.val) := hR u v
    unfold Circuit.eval at h
    rw [← wires_tb C hC u v, getD_tb] at h
    exact h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 25
  · have h := key ⟨i / 5, by omega⟩ ⟨i % 5, by omega⟩
    have e : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
    simp only [e] at h
    rw [h, M_bit i hi, Bool.and_true]
  · have h1 : M.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : M < 2 ^ 25)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : T.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : T < 2 ^ 25)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2, Bool.and_false]

lemma mw_snoc (gs : List Gate) (g : Gate) : mw (gs ++ [g]) = mw gs ++ [gm g (mw gs)] := by
  simp [mw, List.foldl_append]

lemma mw_length (gs : List Gate) : (mw gs).length = 10 + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [mw_snoc]
    simp only [List.length_append, List.length_singleton, ih]
    omega

lemma gate_cases (g : Gate) (hg : Ok g) :
    ((∀ w : List ℕ, gm g w = M) ∨ (∀ w : List ℕ, gm g w = 0)) ∨
    (∃ a ∈ g.inputs, (∀ w : List ℕ, gm g w = w.getD a 0) ∨
      (∀ w : List ℕ, gm g w = w.getD a 0 ^^^ M)) ∨
    (∃ a ∈ g.inputs, ∃ b ∈ g.inputs, a ≠ b ∧ ∃ d, ∀ w : List ℕ,
      gm g w = op d (w.getD a 0) (w.getD b 0)) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inl (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => rfl)⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => by simp [gm])⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, false, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inr (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => rfl)⟩)
    | [a, b], _ =>
      by_cases hab : a = b
      · subst hab
        exact Or.inr (Or.inl ⟨a, by simp, Or.inl (fun w => by simp [gm])⟩)
      · exact Or.inr (Or.inr ⟨a, by simp, b, by simp, hab, true, fun w => by simp [gm, op]⟩)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl (Or.inl (fun w => rfl))
    | [a], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inr (fun w => rfl)⟩)
    | [a, b], _ => exact Or.inr (Or.inl ⟨a, by simp, Or.inr (fun w => rfl)⟩)
    | _ :: _ :: _ :: _, h => simp at h

theorem frontier : ∀ (gs : List Gate), (∀ g ∈ gs, Ok g) →
    (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j) →
    ∀ W : Finset ℕ, (∀ w ∈ W, w < 10 + gs.length) →
    ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 10 ∧ ∃ n, n ≤ gs.length ∧
      Der n (W0.val.map (fun i => base.getD i 0)) (W.val.map (fun i => (mw gs).getD i 0)) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ W hW
    refine ⟨W, ?_, 0, le_refl _, rfl⟩
    intro w hw
    have := hW w hw
    simpa using this
  | append_singleton gs g ih =>
    intro hok hrb W hW
    have hok' : ∀ g' ∈ gs, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have hg : Ok g := hok g (by simp)
    have hrb' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < 10 + j := by
      intro j hj i hi
      apply hrb j (by simp only [List.length_append, List.length_singleton]; omega) i
      rwa [List.getD_append _ _ _ _ hj]
    have hin : ∀ i ∈ g.inputs, i < 10 + gs.length := by
      intro i hi
      apply hrb gs.length (by simp) i
      rw [List.getD_append_right _ _ _ _ (le_refl _)]
      simpa using hi
    have hlen : (mw gs).length = 10 + gs.length := mw_length gs
    have h1 : ∀ i < 10 + gs.length, (mw (gs ++ [g])).getD i 0 = (mw gs).getD i 0 := by
      intro i hi
      rw [mw_snoc, List.getD_append _ _ _ _ (by omega)]
    have h2 : (mw (gs ++ [g])).getD (10 + gs.length) 0 = gm g (mw gs) := by
      rw [mw_snoc, List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
    have hmap : ∀ A : Finset ℕ, (∀ w ∈ A, w < 10 + gs.length) →
        A.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          A.val.map (fun i => (mw gs).getD i 0) := by
      intro A hA
      apply Multiset.map_congr rfl
      intro w hw
      exact h1 w (hA w (Finset.mem_val.mp hw))
    have hlen2 : (gs ++ [g]).length = gs.length + 1 := by simp
    by_cases hNW : (10 + gs.length) ∈ W
    · have hAlt : ∀ w ∈ W.erase (10 + gs.length), w < 10 + gs.length := by
        intro w hw
        have hw' := Finset.mem_erase.mp hw
        have := hW w hw'.2
        rw [hlen2] at this
        have hne := hw'.1
        omega
      have hWval : W.val = (10 + gs.length) ::ₘ (W.erase (10 + gs.length)).val := by
        rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_val.mpr hNW)]
      have hWmap : W.val.map (fun i => (mw (gs ++ [g])).getD i 0) =
          gm g (mw gs) ::ₘ (W.erase (10 + gs.length)).val.map (fun i => (mw gs).getD i 0) := by
        rw [hWval, Multiset.map_cons, h2, hmap _ hAlt]
      rw [hWmap]
      generalize W.erase (10 + gs.length) = A at hAlt
      have ins : ∀ (a : ℕ) (B : Finset ℕ), a ∉ B →
          (insert a B).val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ B.val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
      have ers : ∀ (a : ℕ) (B : Finset ℕ), a ∈ B →
          B.val.map (fun i => (mw gs).getD i 0) =
            (mw gs).getD a 0 ::ₘ (B.erase a).val.map (fun i => (mw gs).getD i 0) := by
        intro a B ha
        rw [Finset.erase_val, ← Multiset.map_cons (fun i => (mw gs).getD i 0),
          Multiset.cons_erase (Finset.mem_val.mpr ha)]
      have finish : ∀ (W' : Finset ℕ), (∀ w ∈ W', w < 10 + gs.length) → ∀ Y : Multiset ℕ,
          Step (W'.val.map (fun i => (mw gs).getD i 0)) Y →
          ∃ W0 : Finset ℕ, W0 ⊆ Finset.range 10 ∧ ∃ n, n ≤ (gs ++ [g]).length ∧
            Der n (W0.val.map (fun i => base.getD i 0)) Y := by
        intro W' hW' Y hs
        obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' W' hW'
        exact ⟨W0, hW0, n + 1, by rw [hlen2]; omega, der_snoc n _ _ _ hD hs⟩
      have hinsLt : ∀ (a : ℕ) (B : Finset ℕ), a < 10 + gs.length →
          (∀ w ∈ B, w < 10 + gs.length) → ∀ w ∈ insert a B, w < 10 + gs.length := by
        intro a B ha hB w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        · exact hB w hw
      rcases gate_cases g hg with (hc | hc) | ⟨a, ha, hu⟩ | ⟨a, ha, b, hb, hab, d, hbin⟩
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr (Or.inr ⟨M, Or.inl rfl, rfl⟩)))
      · rw [hc]
        exact finish A hAlt _ (Or.inr (Or.inr (Or.inr ⟨0, Or.inr (Or.inl rfl), rfl⟩)))
      · have haN := hin a ha
        by_cases haA : a ∈ A
        · have hmem : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
            Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
          rcases hu with hu | hu
          · rw [hu]
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hmem, Or.inl rfl⟩), rfl⟩)))
          · rw [hu]
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hmem, Or.inr (Or.inl rfl)⟩), rfl⟩)))
        · have hW' := hinsLt a A haN hAlt
          rcases hu with hu | hu
          · rw [hu]
            obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' (insert a A) hW'
            refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
            rw [← ins a A haA]
            exact hD
          · rw [hu]
            apply finish (insert a A) hW'
            rw [ins a A haA]
            exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))
      · have haN := hin a ha
        have hbN := hin b hb
        rw [hbin]
        by_cases haA : a ∈ A
        · by_cases hbA : b ∈ A
          · have hma : (mw gs).getD a 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr haA)
            have hmb : (mw gs).getD b 0 ∈ A.val.map (fun i => (mw gs).getD i 0) :=
              Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hbA)
            exact finish A hAlt _ (Or.inr (Or.inr (Or.inr
              ⟨_, Or.inr (Or.inr ⟨_, hma, Or.inr (Or.inr ⟨_, hmb, d, rfl⟩)⟩), rfl⟩)))
          · apply finish (insert b A) (hinsLt b A hbN hAlt)
            rw [ins b A hbA, ers a A haA]
            exact Or.inr (Or.inl ⟨d, _, _, _, Multiset.cons_swap _ _ _, rfl⟩)
        · by_cases hbA : b ∈ A
          · apply finish (insert a A) (hinsLt a A haN hAlt)
            rw [ins a A haA, ers b A hbA]
            refine Or.inr (Or.inl ⟨d, (mw gs).getD b 0, (mw gs).getD a 0, _,
              Multiset.cons_swap _ _ _, ?_⟩)
            rw [op_comm]
          · have haB : a ∉ insert b A := by
              intro h
              rcases Finset.mem_insert.mp h with h | h
              · exact hab h
              · exact haA h
            apply finish (insert a (insert b A)) (hinsLt a _ haN (hinsLt b A hbN hAlt))
            rw [ins a _ haB, ins b A hbA]
            exact Or.inl ⟨d, _, _, _, rfl, rfl⟩
    · have hW' : ∀ w ∈ W, w < 10 + gs.length := by
        intro w hw
        have := hW w hw
        rw [hlen2] at this
        have hne : w ≠ 10 + gs.length := fun h => hNW (h ▸ hw)
        omega
      obtain ⟨W0, hW0, n, hn, hD⟩ := ih hok' hrb' W hW'
      refine ⟨W0, hW0, n, by rw [hlen2]; omega, ?_⟩
      rw [hmap W hW']
      exact hD

lemma start_list (W0 : Finset ℕ) (h : W0 ⊆ Finset.range 10) :
    ∃ S ∈ subs base, W0.val.map (fun i => base.getD i 0) = (↑S : Multiset ℕ) := by
  have hb : (List.range 10).map (fun i => base.getD i 0) = base := by decide
  have hs : (((List.range 10).filter (fun i => decide (i ∈ W0))).map
      (fun i => base.getD i 0)).Sublist ((List.range 10).map (fun i => base.getD i 0)) :=
    List.Sublist.map _ List.filter_sublist
  rw [hb] at hs
  refine ⟨_, mem_subs _ _ hs, ?_⟩
  have e : W0.val = (↑((List.range 10).filter (fun i => decide (i ∈ W0))) : Multiset ℕ) := by
    apply (Multiset.Nodup.ext W0.nodup
      (Multiset.coe_nodup.mpr (List.nodup_range.filter _))).mpr
    intro x
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨Finset.mem_range.mp (h hx), hx⟩
    · exact fun hx => hx.2
  rw [e, Multiset.map_coe]

theorem lower (C : Circuit) (h1 : FanInTwo C) (h2 : NestedCover.ReadsBack 10 C)
    (h3 : C.size ≤ 5)
    (h4 : Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 15959073 (5 * i.val + j.val)) C) : False := by
  have hT := out_mask C h1 h4
  have h3' : C.gates.length ≤ 5 := h3
  by_cases hout : C.output < 10 + C.gates.length
  · obtain ⟨W0, hW0, n, hn, hD⟩ := frontier C.gates (fun g hg => h1 g hg)
      (fun j hj i hi => h2 j hj i hi) {C.output} (by simpa using hout)
    simp only [Finset.singleton_val, Multiset.map_singleton] at hD
    obtain ⟨S, hS, hSeq⟩ := start_list W0 hW0
    rw [hSeq] at hD
    have hb := brk_of_der n S _ hD hT
    have hc := List.all_eq_true.mp chk_true S hS
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hc
    have hs := search_complete n 5 S _ hD hT (le_trans hn h3') (Nat.le_of_ble_eq_true hc.1)
    rw [hc.2] at hs
    exact Bool.false_ne_true hs
  · have h0 : (mw C.gates).getD C.output 0 = 0 :=
      List.getD_eq_default _ _ (by rw [mw_length]; omega)
    rw [h0] at hT
    revert hT
    decide

end PEqualNP.Outside.L_meta_114378.Helpers

theorem PEqualNP.Outside.L_meta_114378 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15959073 (5 * i.val + j.val)) C) := by
  intro h
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact PEqualNP.Outside.L_meta_114378.Helpers.lower C h1 h2 h3 h4
