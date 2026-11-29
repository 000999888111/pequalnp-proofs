import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61132.K

open PEqualNP.CircuitLowerBounds

-- The general search and soundness lemmas are adapted from L_meta_61125 under Apache-2.0.

/-! Kit of tools/refute_row.py. A wire is the vector of its values on the K points of the statement: a number below
2 ^ K (F = 2 ^ K - 1). `refute`: if the exhaustive search `go` fails from every subset of the input vectors and the two
constants, no circuit of at most B gates has all the targets among its wires. -/

def vop (F : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (fun a r => a &&& r) F
  | GateOp.or, l => l.foldr (fun a r => a ||| r) 0
  | GateOp.not, l => l.headD 0 ^^^ F
  | _, _ => 0

def step (F : ℕ) (w : List ℕ) (g : Gate) : List ℕ := w ++ [vop F g.op (g.inputs.map fun i => w.getD i 0)]

def sim (F : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (step F) w

def AON (o : GateOp) : Prop := o = GateOp.and ∨ o = GateOp.or ∨ o = GateOp.not

theorem all_bit (F t : ℕ) (hF : F.testBit t = true) (l : List ℕ) :
    (l.map fun v => v.testBit t).all id = (l.foldr (fun a r => a &&& r) F).testBit t := by
  induction l with
  | nil => simp [hF]
  | cons a l ih => simp only [List.map_cons, List.all_cons, List.foldr_cons, Nat.testBit_and, id]; rw [ih]

theorem any_bit (t : ℕ) (l : List ℕ) :
    (l.map fun v => v.testBit t).any id = (l.foldr (fun a r => a ||| r) 0).testBit t := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.foldr_cons, Nat.testBit_or, id]; rw [ih]

theorem vop_bit (F t : ℕ) (hF : F.testBit t = true) (o : GateOp) (ho : AON o) (l : List ℕ) :
    o.eval (l.map fun v => v.testBit t) = (vop F o l).testBit t := by
  rcases ho with rfl | rfl | rfl
  · simp only [GateOp.eval, vop]; exact all_bit F t hF l
  · simp only [GateOp.eval, vop]; exact any_bit t l
  · cases l with
    | nil => simp [GateOp.eval, vop, hF]
    | cons a l => simp [GateOp.eval, vop, Nat.testBit_xor, hF]

theorem getD_bit (t : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map fun v => v.testBit t).getD i false = (w.getD i 0).testBit t := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem wires_sim (F t : ℕ) (hF : F.testBit t = true) :
    ∀ (gs : List Gate) (w : List ℕ), (∀ g ∈ gs, AON g.op) →
      gs.foldl (fun (x : List Bool) g => x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
          (w.map fun v => v.testBit t)
        = (sim F gs w).map fun v => v.testBit t := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w h
    have hg := h g (List.mem_cons_self ..)
    have e : (w.map fun v => v.testBit t) ++
          [g.op.eval (g.inputs.map fun i => (w.map fun v => v.testBit t).getD i false)]
        = (step F w g).map fun v => v.testBit t := by
      have e2 : (g.inputs.map fun i => (w.map fun v => v.testBit t).getD i false)
          = (g.inputs.map fun i => w.getD i 0).map fun v => v.testBit t := by
        rw [List.map_map]; apply List.map_congr_left; intro i _; exact getD_bit t w i
      rw [e2, vop_bit F t hF g.op hg]; simp [step]
    simp only [List.foldl_cons, sim]
    rw [e]
    exact ih (step F w g) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

theorem sim_length (F : ℕ) : ∀ (gs : List Gate) (w : List ℕ), (sim F gs w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp [sim]
  | cons g gs ih => intro w; simp only [sim, List.foldl_cons] at ih ⊢; rw [ih]; simp [step]; omega

theorem and_lt (F T : ℕ) (hF : F < 2 ^ T) : ∀ l : List ℕ, l.foldr (fun a r => a &&& r) F < 2 ^ T := by
  intro l
  induction l with
  | nil => simpa using hF
  | cons a l ih => exact lt_of_le_of_lt Nat.and_le_right ih

theorem or_lt (T : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, v < 2 ^ T) → l.foldr (fun a r => a ||| r) 0 < 2 ^ T := by
  intro l
  induction l with
  | nil => intro _; exact Nat.two_pow_pos T
  | cons a l ih =>
    intro h
    exact Nat.or_lt_two_pow (h a (List.mem_cons_self ..)) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem vop_lt (F T : ℕ) (hF : F < 2 ^ T) (o : GateOp) (l : List ℕ) (hl : ∀ v ∈ l, v < 2 ^ T) :
    vop F o l < 2 ^ T := by
  cases o with
  | and => exact and_lt F T hF l
  | or => exact or_lt T l hl
  | not =>
    cases l with
    | nil => simpa [vop] using hF
    | cons a l => exact Nat.xor_lt_two_pow (hl a (List.mem_cons_self ..)) hF
  | mod m => exact Nat.two_pow_pos T
  | maj => exact Nat.two_pow_pos T

theorem sim_lt (F T : ℕ) (hF : F < 2 ^ T) :
    ∀ (gs : List Gate) (w : List ℕ), (∀ v ∈ w, v < 2 ^ T) → ∀ v ∈ sim F gs w, v < 2 ^ T := by
  intro gs
  induction gs with
  | nil => intro w hw v hv; exact hw v hv
  | cons g gs ih =>
    intro w hw v hv
    simp only [sim, List.foldl_cons] at hv
    refine ih (step F w g) ?_ v hv
    intro u hu
    simp only [step, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hw u hu
    · apply vop_lt F T hF
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [List.getD_eq_getElem?_getD]
      cases hi : w[i]? with
      | none => exact Nat.two_pow_pos T
      | some y => exact hw y (List.mem_of_getElem? hi)

theorem and_full (K F b : ℕ) (hF : F + 1 = 2 ^ K) (hb : b < 2 ^ K) : b &&& F = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < K
  · have h1 : F.testBit i = true := by
      have e : F = 2 ^ K - 1 := by omega
      rw [e, Nat.testBit_two_pow_sub_one]; simpa using hi
    rw [h1, Bool.and_true]
  · have h1 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, Bool.false_and]

def bop (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.and_comm, Nat.or_comm]

theorem bop_self (d : Bool) (a : ℕ) : bop d a a = a := by cases d <;> simp [bop]

/-- a gate the statement allows: AND or OR (NOT too when `nt`), reading at most two wires -/
def GOK (nt : Bool) (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ (nt = true ∧ g.op = GateOp.not)) ∧ g.inputs.length ≤ 2

/-- the plain model: a set of vectors that only grows, one new vector per gate -/
inductive Reach (F : ℕ) (tl : Finset ℕ) (nt : Bool) : ℕ → Finset ℕ → Prop
  | done {s : ℕ} {S : Finset ℕ} : tl ⊆ S → Reach F tl nt s S
  | bin {s : ℕ} {S : Finset ℕ} (d : Bool) {a b : ℕ} : a ∈ S → b ∈ S →
      Reach F tl nt s (insert (bop d a b) S) → Reach F tl nt (s + 1) S
  | neg {s : ℕ} {S : Finset ℕ} {a : ℕ} : nt = true → a ∈ S →
      Reach F tl nt s (insert (a ^^^ F) S) → Reach F tl nt (s + 1) S

theorem reach_of_sim (K F : ℕ) (tl : Finset ℕ) (nt : Bool) (hF : F + 1 = 2 ^ K) :
    ∀ (gs : List Gate) (w : List ℕ) (S : Finset ℕ) (s : ℕ),
      (∀ g ∈ gs, GOK nt g) → (∀ v ∈ w, v < 2 ^ K ∧ v ∈ S) → 0 ∈ S → F ∈ S → gs.length ≤ s →
      (∀ t ∈ tl, t ∈ sim F gs w) → Reach F tl nt s S := by
  have hFlt : F < 2 ^ K := by omega
  intro gs
  induction gs with
  | nil =>
    intro w S s _ hw _ _ _ hA
    refine Reach.done (fun t ht => ?_)
    have := hA t ht
    simp only [sim, List.foldl_nil] at this
    exact (hw t this).2
  | cons x gs ih =>
    intro w S s hgs hw h0 hFS hlen hA
    obtain ⟨hop, hin⟩ := hgs x (List.mem_cons_self ..)
    have hgs' : ∀ y ∈ gs, GOK nt y := fun y hy => hgs y (List.mem_cons_of_mem _ hy)
    have hget : ∀ i, w.getD i 0 < 2 ^ K ∧ w.getD i 0 ∈ S := by
      intro i
      rw [List.getD_eq_getElem?_getD]
      cases hi : w[i]? with
      | none => exact ⟨Nat.two_pow_pos K, h0⟩
      | some v => exact hw v (List.mem_of_getElem? hi)
    set l := x.inputs.map fun i => w.getD i 0 with hl
    have hl_mem : ∀ v ∈ l, v < 2 ^ K ∧ v ∈ S := by
      intro v hv
      simp only [hl, List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact hget i
    have hvlt : vop F x.op l < 2 ^ K := vop_lt F K hFlt x.op l (fun u hu => (hl_mem u hu).1)
    have hsim : sim F (x :: gs) w = sim F gs (w ++ [vop F x.op l]) := by simp [sim, step, hl]
    rw [hsim] at hA
    have hlen' : gs.length + 1 ≤ s := by simpa using hlen
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hrec : Reach F tl nt s' (insert (vop F x.op l) S) := by
      apply ih (w ++ [vop F x.op l]) (insert (vop F x.op l) S) s' hgs'
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact ⟨(hw u hu).1, Finset.mem_insert_of_mem (hw u hu).2⟩
        · simp only [List.mem_singleton] at hu
          subst hu
          exact ⟨hvlt, Finset.mem_insert_self _ _⟩
      · exact Finset.mem_insert_of_mem h0
      · exact Finset.mem_insert_of_mem hFS
      · omega
      · exact hA
    have hll : l.length ≤ 2 := by simpa [hl] using hin
    rcases hop with hx | hx | ⟨hnt, hx⟩
    · rw [hx] at hrec
      match l, hl_mem, hll, hrec with
      | [], _, _, hrec =>
        have e : vop F GateOp.and [] = bop false F F := by simp [vop, bop]
        rw [e] at hrec; exact Reach.bin false hFS hFS hrec
      | [a], hm, _, hrec =>
        have e : vop F GateOp.and [a] = bop false a F := by simp [vop, bop]
        rw [e] at hrec; exact Reach.bin false (hm a (by simp)).2 hFS hrec
      | [a, b], hm, _, hrec =>
        have e : vop F GateOp.and [a, b] = bop false a b := by
          simp [vop, bop, and_full K F b hF (hm b (by simp)).1]
        rw [e] at hrec; exact Reach.bin false (hm a (by simp)).2 (hm b (by simp)).2 hrec
      | _ :: _ :: _ :: _, _, hll, _ => simp at hll
    · rw [hx] at hrec
      match l, hl_mem, hll, hrec with
      | [], _, _, hrec =>
        have e : vop F GateOp.or [] = bop true 0 0 := by simp [vop, bop]
        rw [e] at hrec; exact Reach.bin true h0 h0 hrec
      | [a], hm, _, hrec =>
        have e : vop F GateOp.or [a] = bop true a 0 := by simp [vop, bop]
        rw [e] at hrec; exact Reach.bin true (hm a (by simp)).2 h0 hrec
      | [a, b], hm, _, hrec =>
        have e : vop F GateOp.or [a, b] = bop true a b := by simp [vop, bop]
        rw [e] at hrec; exact Reach.bin true (hm a (by simp)).2 (hm b (by simp)).2 hrec
      | _ :: _ :: _ :: _, _, hll, _ => simp at hll
    · rw [hx] at hrec
      match l, hl_mem, hrec with
      | [], _, hrec =>
        have e : vop F GateOp.not [] = 0 ^^^ F := by simp [vop]
        rw [e] at hrec; exact Reach.neg hnt h0 hrec
      | a :: r, hm, hrec =>
        have e : vop F GateOp.not (a :: r) = a ^^^ F := by simp [vop]
        rw [e] at hrec; exact Reach.neg hnt (hm a (by simp)).2 hrec

/-- the tight model: only the wires still needed are kept; a step uses two of them (or one, for NOT), drops any of the
ones it used, and adds a wire that is not there -/
inductive Tight (F : ℕ) (tl : Finset ℕ) (nt : Bool) : ℕ → Finset ℕ → Prop
  | done {s : ℕ} : Tight F tl nt s tl
  | bin {s : ℕ} {L : Finset ℕ} (d : Bool) {a b : ℕ} (D : Finset ℕ) : a ∈ L → b ∈ L → a ≠ b → D ⊆ {a, b} →
      bop d a b ∉ L \ D → Tight F tl nt s (insert (bop d a b) (L \ D)) → Tight F tl nt (s + 1) L
  | neg {s : ℕ} {L : Finset ℕ} {a : ℕ} (D : Finset ℕ) : nt = true → a ∈ L → D ⊆ {a} →
      (a ^^^ F) ∉ L \ D → Tight F tl nt s (insert (a ^^^ F) (L \ D)) → Tight F tl nt (s + 1) L

theorem Tight.up {F : ℕ} {tl : Finset ℕ} {nt : Bool} {s : ℕ} {L : Finset ℕ} (h : Tight F tl nt s L) :
    Tight F tl nt (s + 1) L := by
  induction h with
  | done => exact Tight.done
  | bin d D ha hb hab hD hn _ ih => exact Tight.bin d D ha hb hab hD hn ih
  | neg D hnt ha hD hn _ ih => exact Tight.neg D hnt ha hD hn ih

theorem tight_of_reach {F : ℕ} {tl : Finset ℕ} {nt : Bool} {s : ℕ} {S : Finset ℕ} (h : Reach F tl nt s S) :
    ∃ M, M ⊆ S ∧ Tight F tl nt s M := by
  induction h with
  | done hsub => exact ⟨tl, hsub, Tight.done⟩
  | @bin s S d a b ha hb _ ih =>
    obtain ⟨M, hM, ht⟩ := ih
    by_cases hc : bop d a b ∈ M
    · by_cases hab : a = b
      · subst hab
        rw [bop_self, Finset.insert_eq_of_mem ha] at hM
        exact ⟨M, hM, ht.up⟩
      · refine ⟨insert a (insert b (M.erase (bop d a b))), ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_erase] at hx
          rcases hx with rfl | rfl | ⟨hne, hxM⟩
          · exact ha
          · exact hb
          · have h2 := hM hxM
            simp only [Finset.mem_insert] at h2
            rcases h2 with h2 | h2
            · exact absurd h2 hne
            · exact h2
        · have key : insert a (insert b (M.erase (bop d a b))) \ (({a, b} : Finset ℕ) \ M.erase (bop d a b))
              = M.erase (bop d a b) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            tauto
          refine Tight.bin d (({a, b} : Finset ℕ) \ M.erase (bop d a b)) (by simp) (by simp) hab
            Finset.sdiff_subset ?_ ?_
          · rw [key]; simp
          · rw [key, Finset.insert_erase hc]; exact ht
    · refine ⟨M, fun x hx => ?_, ht.up⟩
      have h2 := hM hx
      simp only [Finset.mem_insert] at h2
      rcases h2 with h2 | h2
      · rw [h2] at hx; exact absurd hx hc
      · exact h2
  | @neg s S a hnt ha _ ih =>
    obtain ⟨M, hM, ht⟩ := ih
    by_cases hc : (a ^^^ F) ∈ M
    · refine ⟨insert a (M.erase (a ^^^ F)), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | ⟨hne, hxM⟩
        · exact ha
        · have h2 := hM hxM
          simp only [Finset.mem_insert] at h2
          rcases h2 with h2 | h2
          · exact absurd h2 hne
          · exact h2
      · have key : insert a (M.erase (a ^^^ F)) \ (({a} : Finset ℕ) \ M.erase (a ^^^ F)) = M.erase (a ^^^ F) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          tauto
        refine Tight.neg (({a} : Finset ℕ) \ M.erase (a ^^^ F)) hnt (by simp) Finset.sdiff_subset ?_ ?_
        · rw [key]; simp
        · rw [key, Finset.insert_erase hc]; exact ht
    · refine ⟨M, fun x hx => ?_, ht.up⟩
      have h2 := hM hx
      simp only [Finset.mem_insert] at h2
      rcases h2 with h2 | h2
      · rw [h2] at hx; exact absurd hx hc
      · exact h2

theorem Tight.card {F : ℕ} {tl : Finset ℕ} {nt : Bool} {s : ℕ} {L : Finset ℕ} (h : Tight F tl nt s L) :
    L.card ≤ s + tl.card := by
  induction h with
  | done => omega
  | @bin s L d a b D ha hb hab hD hn _ ih =>
    rw [Finset.card_insert_of_notMem hn] at ih
    have h1 : L.card - D.card ≤ (L \ D).card := Finset.le_card_sdiff D L
    have h2 : D.card ≤ 2 := le_trans (Finset.card_le_card hD) Finset.card_le_two
    omega
  | @neg s L a D hnt ha hD hn _ ih =>
    rw [Finset.card_insert_of_notMem hn] at ih
    have h1 : L.card - D.card ≤ (L \ D).card := Finset.le_card_sdiff D L
    have h2 : D.card ≤ 1 := le_trans (Finset.card_le_card hD) (by simp)
    omega

/-- a target is a function of the live wires: monotone, or (with NOT) any function -/
theorem Tight.det {F : ℕ} {tl : Finset ℕ} {nt : Bool} {s : ℕ} {L : Finset ℕ} (h : Tight F tl nt s L) :
    ∀ x y, F.testBit x = true → F.testBit y = true →
      (∀ w ∈ L, (w.testBit x = true → w.testBit y = true) ∧ (nt = true → w.testBit y = true → w.testBit x = true)) →
      ∀ T ∈ tl, T.testBit x = true → T.testBit y = true := by
  induction h with
  | done => intro x y _ _ hw T hT; exact (hw T hT).1
  | @bin s L d a b D ha hb hab hD hn _ ih =>
    intro x y hx hy hw
    apply ih x y hx hy
    intro w hwm
    simp only [Finset.mem_insert, Finset.mem_sdiff] at hwm
    rcases hwm with rfl | ⟨hwL, _⟩
    · have A := hw a ha
      have B := hw b hb
      cases d
      · simp only [bop, cond_false, Nat.testBit_and, Bool.and_eq_true]
        exact ⟨fun h => ⟨A.1 h.1, B.1 h.2⟩, fun hnt h => ⟨A.2 hnt h.1, B.2 hnt h.2⟩⟩
      · simp only [bop, cond_true, Nat.testBit_or, Bool.or_eq_true]
        exact ⟨fun h => h.elim (fun h => Or.inl (A.1 h)) (fun h => Or.inr (B.1 h)),
          fun hnt h => h.elim (fun h => Or.inl (A.2 hnt h)) (fun h => Or.inr (B.2 hnt h))⟩
    · exact hw w hwL
  | @neg s L a D hnt ha hD hn _ ih =>
    intro x y hx hy hw
    apply ih x y hx hy
    intro w hwm
    simp only [Finset.mem_insert, Finset.mem_sdiff] at hwm
    rcases hwm with rfl | ⟨hwL, _⟩
    · have A1 := (hw a ha).1
      have A2 := (hw a ha).2 hnt
      simp only [Nat.testBit_xor, hx, hy]
      cases hax : a.testBit x <;> cases hay : a.testBit y <;> simp_all
    · exact hw w hwL

/-- The points come in three blocks: `KB` base points, then `KQ` points (block E), then `KQ` points (block C); the row
pairs point `i` of E with point `i` of C so that the pairs run over all (base point x, base point y). Bit `i` of
`agw`: on every live wire, value at E `i` implies (with NOT: equals) value at C `i`. -/
def agw (nt : Bool) (KB KQ FKK : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc w => acc &&& (bif nt then ((w >>> KB) ^^^ (w >>> (KB + KQ))) ^^^ FKK
    else ((w >>> KB) ^^^ FKK) ||| (w >>> (KB + KQ)))) FKK

theorem agw_bit (nt : Bool) (KB KQ FKK i : ℕ) : ∀ (L : List ℕ) (acc : ℕ),
    (L.foldl (fun acc w => acc &&& (bif nt then ((w >>> KB) ^^^ (w >>> (KB + KQ))) ^^^ FKK
      else ((w >>> KB) ^^^ FKK) ||| (w >>> (KB + KQ)))) acc).testBit i = true →
    acc.testBit i = true ∧ ∀ w ∈ L, (bif nt then ((w >>> KB) ^^^ (w >>> (KB + KQ))) ^^^ FKK
      else ((w >>> KB) ^^^ FKK) ||| (w >>> (KB + KQ))).testBit i = true := by
  intro L
  induction L with
  | nil => intro acc h; exact ⟨h, fun w hw => by cases hw⟩
  | cons w L ih =>
    intro acc h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun w' hw' => ?_⟩
    rcases List.mem_cons.1 hw' with rfl | hw'
    · exact h1.2
    · exact h2 w' hw'

/-- the targets as (vector, the pairs i with the target 1 at E `i` and 0 at C `i`) -/
def TOK (KB KQ FKK : ℕ) (tg : List (ℕ × ℕ)) : Bool :=
  tg.all fun p => Nat.beq p.2 (((p.1 >>> KB) &&& FKK) &&& (((p.1 >>> (KB + KQ)) &&& FKK) ^^^ FKK))

def tm (nt : Bool) (KB KQ FKK : ℕ) (tg : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  tg.all fun p => Nat.beq (agw nt KB KQ FKK L &&& p.2) 0

theorem tm_true {F KB KQ FKK : ℕ} {nt : Bool} {tg : List (ℕ × ℕ)} (hF : F + 1 = 2 ^ (KB + 2 * KQ))
    (hFKK : FKK + 1 = 2 ^ KQ) (hok : TOK KB KQ FKK tg = true) {s : ℕ} {L : List ℕ}
    (h : Tight F (tg.map Prod.fst).toFinset nt s L.toFinset) : tm nt KB KQ FKK tg L = true := by
  simp only [tm, List.all_eq_true]
  intro p hp
  simp only [TOK, List.all_eq_true] at hok
  have hB : p.2 = ((p.1 >>> KB) &&& FKK) &&& (((p.1 >>> (KB + KQ)) &&& FKK) ^^^ FKK) :=
    Nat.eq_of_beq_eq_true (hok p hp)
  have hlow : ∀ j, FKK.testBit j = true → j < KQ := by
    intro j hj
    have e : FKK = 2 ^ KQ - 1 := by omega
    rw [e, Nat.testBit_two_pow_sub_one] at hj
    simpa using hj
  have hbitF : ∀ j, j < KB + 2 * KQ → F.testBit j = true := by
    intro j hj
    have e : F = 2 ^ (KB + 2 * KQ) - 1 := by omega
    rw [e, Nat.testBit_two_pow_sub_one]
    simpa using hj
  have hz : agw nt KB KQ FKK L &&& p.2 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_contra hne
    have hy : (agw nt KB KQ FKK L &&& p.2).testBit i = true := by simpa using hne
    rw [Nat.testBit_and, Bool.and_eq_true] at hy
    obtain ⟨hFi, hw⟩ := agw_bit nt KB KQ FKK i L FKK hy.1
    have hi : i < KQ := hlow i hFi
    have hp2 := hy.2
    rw [hB] at hp2
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight] at hp2
    rw [hFi] at hp2
    have hTa : p.1.testBit (KB + i) = true := by
      revert hp2; cases p.1.testBit (KB + i) <;> simp
    have hTb : p.1.testBit (KB + KQ + i) = false := by
      revert hp2; cases p.1.testBit (KB + KQ + i) <;> cases p.1.testBit (KB + i) <;> simp
    have hTy : p.1.testBit (KB + KQ + i) = true := by
      refine h.det (KB + i) (KB + KQ + i) (hbitF _ (by omega)) (hbitF _ (by omega)) ?_ p.1 ?_ hTa
      · intro w hwm
        have hwL : w ∈ L := List.mem_toFinset.1 hwm
        have h5 := hw w hwL
        rcases Bool.eq_false_or_eq_true nt with hnt | hnt
        · rw [hnt] at h5 ⊢
          simp only [Bool.cond_true, Nat.testBit_xor, Nat.testBit_shiftRight] at h5
          rw [hFi] at h5
          revert h5
          cases w.testBit (KB + i) <;> cases w.testBit (KB + KQ + i) <;> simp
        · rw [hnt] at h5 ⊢
          simp only [Bool.cond_false, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight] at h5
          rw [hFi] at h5
          revert h5
          cases w.testBit (KB + i) <;> cases w.testBit (KB + KQ + i) <;> simp
      · rw [List.mem_toFinset]
        exact List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hTb] at hTy
    cases hTy
  rw [hz]; rfl

/-- the live wires are exactly the targets -/
def isT (tl L : List ℕ) : Bool := L.all (fun w => tl.any (Nat.beq w)) && tl.all (fun t => L.any (Nat.beq t))

/-- `f n`, with `n` computed first (the kernel passes arguments unevaluated otherwise) -/
def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl

/-- `k L`, with the list `L` and its members computed first -/
def frc : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | x :: xs, k => st x (fun x' => frc xs (fun ys => k (x' :: ys)))

theorem frc_eq : ∀ (L : List ℕ) (k : List ℕ → Bool), frc L k = k L := by
  intro L
  induction L with
  | nil => intro k; rfl
  | cons x xs ih => intro k; simp only [frc, st_eq, ih]

/-- the exhaustive search of the tight model -/
def go (nt : Bool) (KB KQ FKK F : ℕ) (tg : List (ℕ × ℕ)) (tl : List ℕ) : ℕ → List ℕ → Bool
  | 0, L => isT tl L
  | s + 1, L => isT tl L ||
      (Nat.ble L.length (s + 1 + tl.length) && (tm nt KB KQ FKK tg L &&
        (L.any (fun a => L.any (fun b => Nat.blt a b && [false, true].any (fun d =>
            [(true, true), (true, false), (false, true), (false, false)].any (fun r =>
              st (bop d a b) (fun c => frc (L.filter (fun w => !((r.1 && Nat.beq w a) || (r.2 && Nat.beq w b))))
                (fun R => !R.any (Nat.beq c) && go nt KB KQ FKK F tg tl s (c :: R))))))) ||
         (nt && L.any (fun a => [true, false].any (fun r =>
              st (a ^^^ F) (fun c => frc (L.filter (fun w => !(r && Nat.beq w a)))
                (fun R => !R.any (Nat.beq c) && go nt KB KQ FKK F tg tl s (c :: R)))))))))

theorem isT_of {tl L : List ℕ} (h : L.toFinset = tl.toFinset) : isT tl L = true := by
  simp only [isT, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · intro w hw
    have h1 : w ∈ tl := by
      have h2 := List.mem_toFinset.2 hw
      rw [h] at h2
      exact List.mem_toFinset.1 h2
    exact ⟨w, h1, Nat.beq_refl w⟩
  · intro t ht
    have h1 : t ∈ L := by
      have h2 := List.mem_toFinset.2 ht
      rw [← h] at h2
      exact List.mem_toFinset.1 h2
    exact ⟨t, h1, Nat.beq_refl t⟩

theorem nany {R : List ℕ} {c : ℕ} (h : c ∉ R) : (!R.any (Nat.beq c)) = true := by
  rw [Bool.not_eq_true', List.any_eq_false]
  intro x hx hb
  exact h (Nat.eq_of_beq_eq_true hb ▸ hx)

theorem filt2 (L : List ℕ) (ra rb : Bool) (a b : ℕ) :
    (L.filter (fun w => !((ra && Nat.beq w a) || (rb && Nat.beq w b)))).toFinset =
      L.toFinset \ ((if ra = true then {a} else ∅) ∪ (if rb = true then {b} else ∅)) := by
  ext w
  have e1 : (Nat.beq w a = true) = (w = a) := Nat.beq_eq_true_eq w a
  have e2 : (Nat.beq w b = true) = (w = b) := Nat.beq_eq_true_eq w b
  have f1 : (Nat.beq w a = false) = (¬ w = a) := by rw [← e1, Bool.not_eq_true]
  have f2 : (Nat.beq w b = false) = (¬ w = b) := by rw [← e2, Bool.not_eq_true]
  cases ra <;> cases rb <;>
    simp [List.mem_filter, e1, e2, f1, f2]

theorem filt1 (L : List ℕ) (r : Bool) (a : ℕ) :
    (L.filter (fun w => !(r && Nat.beq w a))).toFinset = L.toFinset \ (if r = true then {a} else ∅) := by
  ext w
  have e1 : (Nat.beq w a = true) = (w = a) := Nat.beq_eq_true_eq w a
  have f1 : (Nat.beq w a = false) = (¬ w = a) := by rw [← e1, Bool.not_eq_true]
  cases r <;> simp [e1, f1]

theorem pair_sub {a b : ℕ} {D : Finset ℕ} (h : D ⊆ {a, b}) :
    ∃ ra rb : Bool, D = (if ra = true then {a} else ∅) ∪ (if rb = true then {b} else ∅) := by
  refine ⟨decide (a ∈ D), decide (b ∈ D), ?_⟩
  ext x
  have hx : x ∈ D → x = a ∨ x = b := fun hx => by simpa using h hx
  constructor
  · intro hxD
    rcases hx hxD with rfl | rfl
    · simp [hxD]
    · simp [hxD]
  · intro hxU
    rw [Finset.mem_union] at hxU
    rcases hxU with h1 | h1
    · by_cases ha : a ∈ D
      · simp [ha] at h1; rw [h1]; exact ha
      · simp [ha] at h1
    · by_cases hb : b ∈ D
      · simp [hb] at h1; rw [h1]; exact hb
      · simp [hb] at h1

theorem one_sub {a : ℕ} {D : Finset ℕ} (h : D ⊆ {a}) : ∃ r : Bool, D = (if r = true then {a} else ∅) := by
  rcases Finset.subset_singleton_iff.1 h with rfl | rfl
  · exact ⟨false, by simp⟩
  · exact ⟨true, by simp⟩

theorem go_true {F KB KQ FKK : ℕ} {nt : Bool} {tg : List (ℕ × ℕ)} (hF : F + 1 = 2 ^ (KB + 2 * KQ))
    (hFKK : FKK + 1 = 2 ^ KQ) (hok : TOK KB KQ FKK tg = true) :
    ∀ (s : ℕ) (L : List ℕ), L.Nodup → Tight F (tg.map Prod.fst).toFinset nt s L.toFinset →
      go nt KB KQ FKK F tg (tg.map Prod.fst) s L = true := by
  intro s
  induction s with
  | zero =>
    intro L _ h
    generalize hM : L.toFinset = M at h
    cases h with
    | done => simp only [go]; exact isT_of hM
  | succ s ih =>
    intro L hnd h
    have hcard := h.card
    have htm := tm_true hF hFKK hok h
    have hlen : Nat.ble L.length (s + 1 + (tg.map Prod.fst).length) = true := by
      apply Nat.ble_eq_true_of_le
      have h1 := List.toFinset_card_of_nodup hnd
      have h2 := List.toFinset_card_le (tg.map Prod.fst)
      omega
    -- one binary step with a < b
    have hbin : ∀ (d : Bool) (a b : ℕ) (D : Finset ℕ), a < b → a ∈ L → b ∈ L → D ⊆ {a, b} →
        bop d a b ∉ L.toFinset \ D →
        Tight F (tg.map Prod.fst).toFinset nt s (insert (bop d a b) (L.toFinset \ D)) →
        go nt KB KQ FKK F tg (tg.map Prod.fst) (s + 1) L = true := by
      intro d a b D hlt ha hb hD hn hsub
      obtain ⟨ra, rb, hDe⟩ := pair_sub hD
      have hR : (L.filter (fun w => !((ra && Nat.beq w a) || (rb && Nat.beq w b)))).toFinset = L.toFinset \ D := by
        rw [hDe]; exact filt2 L ra rb a b
      have hcR : bop d a b ∉ L.filter (fun w => !((ra && Nat.beq w a) || (rb && Nat.beq w b))) := by
        intro hmem
        apply hn
        rw [← hR]
        exact List.mem_toFinset.2 hmem
      have hrec := ih (bop d a b :: L.filter (fun w => !((ra && Nat.beq w a) || (rb && Nat.beq w b))))
        (List.nodup_cons.2 ⟨hcR, hnd.filter _⟩) (by rw [List.toFinset_cons, hR]; exact hsub)
      simp only [go, st_eq, frc_eq, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨hlen, htm, Or.inl ?_⟩
      rw [List.any_eq_true]
      refine ⟨a, ha, ?_⟩
      rw [List.any_eq_true]
      refine ⟨b, hb, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by rw [Nat.blt_eq]; exact hlt, ?_⟩
      rw [List.any_eq_true]
      refine ⟨d, by cases d <;> simp, ?_⟩
      rw [List.any_eq_true]
      refine ⟨(ra, rb), by cases ra <;> cases rb <;> simp, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨nany hcR, hrec⟩
    generalize hM : L.toFinset = M at h
    cases h with
    | done => simp only [go, Bool.or_eq_true]; exact Or.inl (isT_of hM)
    | bin d D ha hb hab hD hn hsub =>
      subst hM
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · exact hbin d _ _ D hlt (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hD hn hsub
      · rw [bop_comm] at hn hsub
        rw [Finset.pair_comm] at hD
        exact hbin d _ _ D hlt (List.mem_toFinset.1 hb) (List.mem_toFinset.1 ha) hD hn hsub
    | neg D hnt ha hD hn hsub =>
      subst hM
      rename_i a
      obtain ⟨r, hDe⟩ := one_sub hD
      have hR : (L.filter (fun w => !(r && Nat.beq w a))).toFinset = L.toFinset \ D := by
        rw [hDe]; exact filt1 L r a
      have hcR : (a ^^^ F) ∉ L.filter (fun w => !(r && Nat.beq w a)) := by
        intro hmem
        apply hn
        rw [← hR]
        exact List.mem_toFinset.2 hmem
      have hrec := ih ((a ^^^ F) :: L.filter (fun w => !(r && Nat.beq w a)))
        (List.nodup_cons.2 ⟨hcR, hnd.filter _⟩) (by rw [List.toFinset_cons, hR]; exact hsub)
      simp only [go, st_eq, frc_eq, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨hlen, htm, Or.inr ⟨hnt, ?_⟩⟩
      rw [List.any_eq_true]
      refine ⟨a, List.mem_toFinset.1 ha, ?_⟩
      rw [List.any_eq_true]
      refine ⟨r, by cases r <;> simp, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨nany hcR, hrec⟩

/-- `f` holds on every sublist of `xs` (each built in reverse, in front of `acc`) -/
def subAll (f : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], acc => f acc
  | x :: xs, acc => subAll f xs acc && subAll f xs (x :: acc)

theorem subAll_filter (f : List ℕ → Bool) (p : ℕ → Bool) : ∀ (xs acc : List ℕ), subAll f xs acc = true →
    f ((xs.filter p).reverse ++ acc) = true := by
  intro xs
  induction xs with
  | nil => intro acc h; simpa [subAll] using h
  | cons x xs ih =>
    intro acc h
    simp only [subAll, Bool.and_eq_true] at h
    by_cases hp : p x = true
    · have h1 := ih (x :: acc) h.2
      rw [List.filter_cons_of_pos hp, List.reverse_cons, List.append_assoc]
      exact h1
    · rw [List.filter_cons_of_neg hp]
      exact ih acc h.1

/-- no circuit: the search fails from every subset of the inputs and the two constants -/
theorem refute (K KB KQ FKK F B : ℕ) (nt : Bool) (tg : List (ℕ × ℕ)) (W0 : List ℕ) (hK : K = KB + 2 * KQ)
    (hFKK : FKK + 1 = 2 ^ KQ)
    (hF : F + 1 = 2 ^ K) (hok : TOK KB KQ FKK tg = true) (hnd : (W0 ++ [0, F]).Nodup) (hW : ∀ v ∈ W0, v < 2 ^ K)
    (hs : subAll (fun L => !go nt KB KQ FKK F tg (tg.map Prod.fst) B L) (W0 ++ [0, F]) [] = true)
    (gs : List Gate) (hg : ∀ g ∈ gs, GOK nt g) (hlen : gs.length ≤ B)
    (hA : ∀ t ∈ tg.map Prod.fst, t ∈ sim F gs W0) : False := by
  have hr : Reach F (tg.map Prod.fst).toFinset nt B (W0 ++ [0, F]).toFinset := by
    apply reach_of_sim K F _ nt hF gs W0 _ B hg
    · intro v hv
      exact ⟨hW v hv, by simp [hv]⟩
    · simp
    · simp
    · exact hlen
    · intro t ht
      exact hA t (List.mem_toFinset.1 ht)
  obtain ⟨M, hM, ht⟩ := tight_of_reach hr
  have hL : (((W0 ++ [0, F]).filter (fun w => decide (w ∈ M))).reverse ++ []).toFinset = M := by
    ext w
    simp only [List.append_nil, List.mem_toFinset, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.1 (hM h), h⟩
  have hnd2 : (((W0 ++ [0, F]).filter (fun w => decide (w ∈ M))).reverse ++ []).Nodup := by
    rw [List.append_nil, List.nodup_reverse]
    exact hnd.filter _
  have hgo := go_true (by rw [← hK]; exact hF) hFKK hok B _ hnd2 (by rw [hL]; exact ht)
  have h2 := subAll_filter _ (fun w => decide (w ∈ M)) _ _ hs
  rw [hgo] at h2
  cases h2

theorem eval_bit (K F t : ℕ) (hF : F + 1 = 2 ^ K) (ht : t < K) (nt : Bool) (gs : List Gate)
    (hg : ∀ g ∈ gs, GOK nt g) (W0 : List ℕ) (o : ℕ) :
    Circuit.eval ⟨gs, o⟩ (W0.map fun v => v.testBit t) = ((sim F gs W0).getD o 0).testBit t := by
  have hFt : F.testBit t = true := by
    have e : F = 2 ^ K - 1 := by omega
    rw [e, Nat.testBit_two_pow_sub_one]; simpa using ht
  have haon : ∀ g ∈ gs, AON g.op := fun g h => by
    rcases (hg g h).1 with e | e | ⟨_, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  simp only [Circuit.eval, Circuit.wires]
  rw [wires_sim F t hFt gs W0 haon, getD_bit]

theorem out_mem (K F : ℕ) (hF : F + 1 = 2 ^ K) (gs : List Gate) (W0 : List ℕ) (hW : ∀ v ∈ W0, v < 2 ^ K)
    (o T : ℕ) (hT0 : T ≠ 0) (hTlt : T < 2 ^ K)
    (h : ∀ t < K, ((sim F gs W0).getD o 0).testBit t = T.testBit t) : T ∈ sim F gs W0 := by
  have hlt : ∀ v ∈ sim F gs W0, v < 2 ^ K := sim_lt F K (by omega) gs W0 hW
  have hb : (sim F gs W0).getD o 0 < 2 ^ K := by
    rw [List.getD_eq_getElem?_getD]
    cases hi : (sim F gs W0)[o]? with
    | none => exact Nat.two_pow_pos K
    | some y => exact hlt y (List.mem_of_getElem? hi)
  have e : (sim F gs W0).getD o 0 = T := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < K
    · exact h i hi
    · have hK : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hK), Nat.testBit_lt_two_pow (lt_of_lt_of_le hTlt hK)]
  rw [List.getD_eq_getElem?_getD] at e
  cases hi : (sim F gs W0)[o]? with
  | none =>
    rw [hi] at e
    exact absurd (show (0 : ℕ) = T from e).symm hT0
  | some y =>
    rw [hi] at e
    have e2 : y = T := e
    rw [← e2]
    exact List.mem_of_getElem? hi

theorem pt_cover (n m : ℕ) (P : ℕ → Prop)
    (h : ∀ (u : Fin n) (v : Fin m), m * u.val + v.val < n * m → P (m * u.val + v.val)) : ∀ t < n * m, P t := by
  intro t ht
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at ht
    · exact h0
  have hu : t / m < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have e : m * (t / m) + t % m = t := Nat.div_add_mod t m
  have h1 : m * (t / m) + t % m < n * m → P (m * (t / m) + t % m) := h ⟨t / m, hu⟩ ⟨t % m, Nat.mod_lt _ hm⟩
  rw [e] at h1
  exact h1 ht

def FW : ℕ := 2 ^ 115 - 1
def FQ : ℕ := 2 ^ 50 - 1
def W0 : List ℕ := [0x42108421084200000007ffff801f, 0x8421084210840003fff801f001e2, 0x318c6318c6318007c1f003e000e44, 0x5294a5294a5280f83e007c0003488, 0x6f7bdef7bdef7f000000000006910]
def T0 : ℕ := 0x1ffffffffffffd2ef
def B0 : ℕ := 0x3ffffffffffff
def TG : List (ℕ × ℕ) := [(T0, B0)]
def PQ (t : ℕ) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13, 4, 8, 10, 11, 13] : List ℕ).getD t 0
def IJ : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]
def PU (t : Fin 115) : Fin 5 := ⟨(IJ.getD (PQ t.val) (0, 0)).1 % 5, Nat.mod_lt _ (by decide)⟩
def PV (t : Fin 115) : Fin 5 := ⟨(IJ.getD (PQ t.val) (0, 0)).2 % 5, Nat.mod_lt _ (by decide)⟩

def searchBranch (chosen : List ℕ) : Bool :=
  subAll (fun L => !go true 15 50 FQ FW TG (TG.map Prod.fst) 6 L)
    (W0.drop 3 ++ [0, FW]) chosen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch0 : searchBranch [] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch1 : searchBranch [W0.getD 2 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch2 : searchBranch [W0.getD 1 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch3 : searchBranch [W0.getD 2 0, W0.getD 1 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch4 : searchBranch [W0.getD 0 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch5 : searchBranch [W0.getD 2 0, W0.getD 0 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch6 : searchBranch [W0.getD 1 0, W0.getD 0 0] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem searchBranch7 : searchBranch [W0.getD 2 0, W0.getD 1 0, W0.getD 0 0] = true := by decide +kernel

theorem search : subAll (fun L => !go true 15 50 FQ FW TG (TG.map Prod.fst) 6 L) (W0 ++ [0, FW]) [] = true := by
  change (((searchBranch [] && searchBranch [W0.getD 2 0]) &&
      (searchBranch [W0.getD 1 0] && searchBranch [W0.getD 2 0, W0.getD 1 0])) &&
    ((searchBranch [W0.getD 0 0] && searchBranch [W0.getD 2 0, W0.getD 0 0]) &&
      (searchBranch [W0.getD 1 0, W0.getD 0 0] &&
        searchBranch [W0.getD 2 0, W0.getD 1 0, W0.getD 0 0]))) = true
  rw [searchBranch0, searchBranch1, searchBranch2, searchBranch3,
    searchBranch4, searchBranch5, searchBranch6, searchBranch7]
  rfl

set_option maxRecDepth 100000 in
theorem inputs_ok : ∀ t : Fin 115, W0.map (fun w => w.testBit t.val) = (List.ofFn fun k : Fin 5 => decide (k = PU t ∨ k = PV t)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem target_ok : ∀ t : Fin 115, (17043919 : ℕ).testBit (5 * min (PU t).val (PV t).val + max (PU t).val (PV t).val) = T0.testBit t.val := by decide +kernel

end PEqualNP.Outside.L_meta_61132.K

theorem PEqualNP.Outside.L_meta_61132 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (17043919 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, PEqualNP.Outside.L_meta_61132.K.GOK true g := fun g h => by
    obtain ⟨h1, h2⟩ := hm g h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact ⟨h1.elim Or.inl (fun e => e.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr ⟨rfl, e⟩))), h2⟩
  apply PEqualNP.Outside.L_meta_61132.K.refute 115 15 50 PEqualNP.Outside.L_meta_61132.K.FQ PEqualNP.Outside.L_meta_61132.K.FW 6 true PEqualNP.Outside.L_meta_61132.K.TG PEqualNP.Outside.L_meta_61132.K.W0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) PEqualNP.Outside.L_meta_61132.K.search C.gates hg hs
  intro t ht
  simp only [PEqualNP.Outside.L_meta_61132.K.TG, List.map_cons, List.map_nil, List.mem_singleton] at ht
  subst ht
  apply PEqualNP.Outside.L_meta_61132.K.out_mem 115 PEqualNP.Outside.L_meta_61132.K.FW (by decide +kernel) C.gates PEqualNP.Outside.L_meta_61132.K.W0 (by decide +kernel) C.output PEqualNP.Outside.L_meta_61132.K.T0 (by decide +kernel) (by decide +kernel)
  intro t ht
  have e := PEqualNP.Outside.L_meta_61132.K.eval_bit 115 PEqualNP.Outside.L_meta_61132.K.FW t (by decide +kernel) ht true C.gates hg PEqualNP.Outside.L_meta_61132.K.W0 C.output
  have h := hr (PEqualNP.Outside.L_meta_61132.K.PU ⟨t, ht⟩) (PEqualNP.Outside.L_meta_61132.K.PV ⟨t, ht⟩)
  rw [← PEqualNP.Outside.L_meta_61132.K.inputs_ok ⟨t, ht⟩] at h
  exact e.symm.trans (h.trans (PEqualNP.Outside.L_meta_61132.K.target_ok ⟨t, ht⟩))
