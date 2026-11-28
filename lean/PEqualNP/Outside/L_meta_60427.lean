import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60427_aux

open PEqualNP.CircuitLowerBounds

/-! Exhaustive search over sets of wire vectors on the 6 input words, as in
lean/PEqualNP/Outside/L_meta_50561.lean (willakone, PR 55258). Changes by Juschkin Labs: the one-gate step reads the
pairs of the present vectors (a list); the search is split into small kernel runs; and the search `okO` visits each
set of vectors in one order only (a vector smaller than the last one only if it needs the last one), which loses
nothing by the exchange theorem `okO_path`. Constants of this row: 5 ordered inputs, masks 20, 36, 54, at most
7 gates, at most 2 NOTs. -/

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

theorem bit_self (k : ℕ) : (1 <<< k).testBit k = true := by
  rw [Nat.one_shiftLeft]; exact Nat.testBit_two_pow_self

theorem bit_ins (S v x : ℕ) : (S ||| 1 <<< v).testBit x = (S.testBit x || decide (v = x)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem foldl_bit {α : Type} (g : ℕ → α → ℕ) (i : ℕ)
    (hm : ∀ acc x, acc.testBit i = true → (g acc x).testBit i = true) :
    ∀ (l : List α) (acc : ℕ), acc.testBit i = true → (l.foldl g acc).testBit i = true := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih => intro acc h; exact ih _ (hm acc x h)

theorem foldl_hit {α : Type} (g : ℕ → α → ℕ) (i : ℕ)
    (hm : ∀ acc x, acc.testBit i = true → (g acc x).testBit i = true)
    (x : α) (hx : ∀ acc, (g acc x).testBit i = true) :
    ∀ (l : List α) (acc : ℕ), x ∈ l → (l.foldl g acc).testBit i = true := by
  intro l
  induction l with
  | nil => intro acc h; cases h
  | cons y l ih =>
    intro acc h
    rcases List.mem_cons.1 h with rfl | h
    · exact foldl_bit g i hm l _ (hx acc)
    · exact ih _ h

/-- The change against L_meta_50561: the vectors one AND or OR gate can make are read off the list `L` of the
present vectors (at most the inputs, the constants and one per gate), not off all `2 ^ T` candidates twice. -/
def cbIn (F : ℕ) (L : List ℕ) (a : ℕ) (acc : ℕ) : ℕ :=
  L.foldl (fun acc b => acc ||| (1 <<< (a &&& (b &&& F))) ||| (1 <<< (a ||| (b ||| 0)))) acc

def cb (F : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc a => cbIn F L a acc) 0

/-- the vectors one NOT gate can make -/
def cn (F : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc a => acc ||| (1 <<< (a ^^^ F))) 0

theorem cbIn_mono (F : ℕ) (L : List ℕ) (a i : ℕ) (acc : ℕ) (h : acc.testBit i = true) :
    (cbIn F L a acc).testBit i = true := by
  apply foldl_bit _ i _ _ _ h
  intro acc b hacc
  simp [Nat.testBit_or, hacc]

theorem cb_and (F : ℕ) (L : List ℕ) (a b : ℕ) (ha : a ∈ L) (hb : b ∈ L) :
    (cb F L).testBit (a &&& (b &&& F)) = true := by
  apply foldl_hit _ _ _ a _ _ _ ha
  · intro acc x hacc; exact cbIn_mono F L x _ acc hacc
  · intro acc
    apply foldl_hit _ _ _ b _ _ _ hb
    · intro acc x hacc; simp only [Nat.testBit_or, hacc, Bool.true_or]
    · intro acc; simp only [Nat.testBit_or, bit_self, Bool.or_true, Bool.true_or]

theorem cb_or (F : ℕ) (L : List ℕ) (a b : ℕ) (ha : a ∈ L) (hb : b ∈ L) :
    (cb F L).testBit (a ||| (b ||| 0)) = true := by
  apply foldl_hit _ _ _ a _ _ _ ha
  · intro acc x hacc; exact cbIn_mono F L x _ acc hacc
  · intro acc
    apply foldl_hit _ _ _ b _ _ _ hb
    · intro acc x hacc; simp only [Nat.testBit_or, hacc, Bool.true_or]
    · intro acc; simp only [Nat.testBit_or, bit_self, Bool.or_true]

theorem cn_not (F : ℕ) (L : List ℕ) (a : ℕ) (ha : a ∈ L) : (cn F L).testBit (a ^^^ F) = true := by
  apply foldl_hit _ _ _ a _ _ _ ha
  · intro acc x hacc; simp [Nat.testBit_or, hacc]
  · intro acc; simp [Nat.testBit_or, bit_self]

def tgs (A B C S : ℕ) : Bool := S.testBit A && S.testBit B && S.testBit C

def miss (A B C S : ℕ) : ℕ :=
  (bif S.testBit A then 0 else 1) + (bif S.testBit B then 0 else 1) + (bif S.testBit C then 0 else 1)

/-- can the three targets all be present after at most `g` more gates, at most `n` of them NOTs?
`S`: the present vectors as a bit mask, `L`: the same vectors as a list. -/
def ok (F A B C : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, S, _ => tgs A B C S
  | g + 1, n, S, L => tgs A B C S || (Nat.ble (miss A B C S) (g + 1) &&
      (List.range (F + 1)).any (fun v => !S.testBit v &&
        (((cb F L).testBit v && ok F A B C g n (S ||| 1 <<< v) (v :: L)) ||
         (!Nat.beq n 0 && ((cn F L).testBit v && ok F A B C g (n - 1) (S ||| 1 <<< v) (v :: L))))))

theorem ok_tgs (F A B C g n S : ℕ) (L : List ℕ) (h : tgs A B C S = true) : ok F A B C g n S L = true := by
  cases g <;> simp [ok, h]

theorem tgs_miss (A B C S : ℕ) (h : tgs A B C S = true) : miss A B C S = 0 := by
  simp only [tgs, Bool.and_eq_true] at h
  simp [miss, h.1.1, h.1.2, h.2]

theorem ok_miss (F A B C g n S : ℕ) (L : List ℕ) (h : ok F A B C g n S L = true) : miss A B C S ≤ g := by
  cases g with
  | zero => simp only [ok] at h; rw [tgs_miss A B C S h]
  | succ g =>
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [tgs_miss A B C S h]; omega
    · exact Nat.le_of_ble_eq_true h.1

theorem miss_ins (A B C S v : ℕ) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    miss A B C S ≤ miss A B C (S ||| 1 <<< v) + 1 := by
  simp only [miss, bit_ins]
  by_cases h1 : v = A
  · subst h1
    have e2 : decide (v = B) = false := by simpa using hAB
    have e3 : decide (v = C) = false := by simpa using hAC
    simp only [e2, e3, Bool.or_false, decide_true, Bool.or_true, cond_true]
    cases S.testBit v <;> simp <;> omega
  · by_cases h2 : v = B
    · subst h2
      have e1 : decide (v = A) = false := by simpa using h1
      have e3 : decide (v = C) = false := by simpa using hBC
      simp only [e1, e3, Bool.or_false, decide_true, Bool.or_true, cond_true]
      cases S.testBit v <;> simp <;> omega
    · have e1 : decide (v = A) = false := by simpa using h1
      have e2 : decide (v = B) = false := by simpa using h2
      simp only [e1, e2, Bool.or_false]
      cases S.testBit A <;> cases S.testBit B <;> cases S.testBit C <;> cases decide (v = C) <;> simp

/-- the number of NOT gates of a gate list, as `PEqualNP.NotBracket.notCount` counts them -/
abbrev ncnt (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

theorem ncnt_cons (g : Gate) (gs : List Gate) : ncnt gs ≤ ncnt (g :: gs) ∧ (g.op = GateOp.not → ncnt gs + 1 ≤ ncnt (g :: gs)) := by
  simp only [ncnt, PEqualNP.NotBracket.notCount, List.filter_cons]
  by_cases h : g.op = GateOp.not <;> simp [h]

theorem core (F T A B C : ℕ) (hF : F + 1 = 2 ^ T) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∀ (gs : List Gate) (w : List ℕ) (S g n : ℕ) (L : List ℕ),
      (∀ x ∈ gs, AON x.op ∧ x.inputs.length ≤ 2) →
      (∀ v ∈ w, v < 2 ^ T ∧ S.testBit v = true) → S.testBit 0 = true → S.testBit F = true →
      (∀ x, S.testBit x = true → x ∈ L) →
      gs.length ≤ g → ncnt gs ≤ n →
      A ∈ sim F gs w → B ∈ sim F gs w → C ∈ sim F gs w → ok F A B C g n S L = true := by
  have hFlt : F < 2 ^ T := by omega
  intro gs
  induction gs with
  | nil =>
    intro w S g n L _ hw _ _ _ _ _ hA hB hC
    apply ok_tgs
    simp only [sim, List.foldl_nil] at hA hB hC
    simp [tgs, (hw A hA).2, (hw B hB).2, (hw C hC).2]
  | cons x gs ih =>
    intro w S g n L hgs hw h0 hFS hSL hlen hn hA hB hC
    obtain ⟨hop, hin⟩ := hgs x (List.mem_cons_self ..)
    have hgs' : ∀ y ∈ gs, AON y.op ∧ y.inputs.length ≤ 2 := fun y hy => hgs y (List.mem_cons_of_mem _ hy)
    have hop_mem : ∀ i, w.getD i 0 < 2 ^ T ∧ S.testBit (w.getD i 0) = true := by
      intro i
      rw [List.getD_eq_getElem?_getD]
      cases hi : w[i]? with
      | none => exact ⟨Nat.two_pow_pos T, h0⟩
      | some v => exact hw v (List.mem_of_getElem? hi)
    set l := x.inputs.map fun i => w.getD i 0 with hl
    have hl_mem : ∀ v ∈ l, v < 2 ^ T ∧ S.testBit v = true := by
      intro v hv
      simp only [hl, List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact hop_mem i
    set v := vop F x.op l with hv
    have hvlt : v < 2 ^ T := vop_lt F T hFlt x.op l (fun u hu => (hl_mem u hu).1)
    have hsim : sim F (x :: gs) w = sim F gs (w ++ [v]) := by simp [sim, step, hv, hl]
    rw [hsim] at hA hB hC
    have hnc := ncnt_cons x gs
    have hlen' : gs.length + 1 ≤ g := by simpa using hlen
    by_cases hSv : S.testBit v = true
    · refine ih (w ++ [v]) S g n L hgs' ?_ h0 hFS hSL (by omega) (by omega) hA hB hC
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact hw u hu
      · simp only [List.mem_singleton] at hu; subst hu; exact ⟨hvlt, hSv⟩
    · have hSv' : S.testBit v = false := by simpa using hSv
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hw' : ∀ u ∈ w ++ [v], u < 2 ^ T ∧ (S ||| 1 <<< v).testBit u = true := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact ⟨(hw u hu).1, by rw [bit_ins]; simp [(hw u hu).2]⟩
        · simp only [List.mem_singleton] at hu; subst hu; exact ⟨hvlt, by rw [bit_ins]; simp⟩
      have h0' : (S ||| 1 <<< v).testBit 0 = true := by rw [bit_ins]; simp [h0]
      have hF' : (S ||| 1 <<< v).testBit F = true := by rw [bit_ins]; simp [hFS]
      have hSL' : ∀ y, (S ||| 1 <<< v).testBit y = true → y ∈ v :: L := by
        intro y hy
        rw [bit_ins] at hy
        rcases Bool.or_eq_true_iff.1 hy with hy | hy
        · exact List.mem_cons_of_mem _ (hSL y hy)
        · have : v = y := by simpa using hy
          subst this; exact List.mem_cons_self ..
      have hvF : v ≤ F := by omega
      have hmissS : ∀ n', ok F A B C g' n' (S ||| 1 <<< v) (v :: L) = true →
          Nat.ble (miss A B C S) (g' + 1) = true := by
        intro n' hok
        apply Nat.ble_eq_true_of_le
        have := ok_miss F A B C g' n' _ _ hok
        have := miss_ins A B C S v hAB hAC hBC
        omega
      have hFF : F &&& F = F := Nat.and_self F
      have h0L : (0 : ℕ) ∈ L := hSL 0 h0
      have hFL : F ∈ L := hSL F hFS
      rcases hop with hx | hx | hx
      · have hok := ih (w ++ [v]) (S ||| 1 <<< v) g' n (v :: L) hgs' hw' h0' hF' hSL' (by omega) (by omega) hA hB hC
        have hcb : (cb F L).testBit v = true := by
          have e : v = l.foldr (fun a r => a &&& r) F := by rw [hv, hx]; rfl
          have hll : l.length ≤ 2 := by simpa [hl] using hin
          match l, hl_mem, e, hll with
          | [], _, e, _ => rw [e]; simpa [hFF] using cb_and F L F F hFL hFL
          | [a], hm, e, _ =>
            rw [e]
            have := cb_and F L a F (hSL a (hm a (by simp)).2) hFL
            simpa [hFF] using this
          | [a, b], hm, e, _ =>
            rw [e]
            exact cb_and F L a b (hSL a (hm a (by simp)).2) (hSL b (hm b (by simp)).2)
          | _ :: _ :: _ :: _, _, _, hll => simp at hll
        simp only [ok, Bool.or_eq_true, Bool.and_eq_true]
        right
        refine ⟨hmissS n hok, ?_⟩
        rw [List.any_eq_true]
        exact ⟨v, List.mem_range.2 (by omega), by simp [hSv', hcb, hok]⟩
      · have hok := ih (w ++ [v]) (S ||| 1 <<< v) g' n (v :: L) hgs' hw' h0' hF' hSL' (by omega) (by omega) hA hB hC
        have hcb : (cb F L).testBit v = true := by
          have e : v = l.foldr (fun a r => a ||| r) 0 := by rw [hv, hx]; rfl
          have hll : l.length ≤ 2 := by simpa [hl] using hin
          match l, hl_mem, e, hll with
          | [], _, e, _ => rw [e]; simpa using cb_or F L 0 0 h0L h0L
          | [a], hm, e, _ =>
            rw [e]
            have := cb_or F L a 0 (hSL a (hm a (by simp)).2) h0L
            simpa using this
          | [a, b], hm, e, _ =>
            rw [e]
            exact cb_or F L a b (hSL a (hm a (by simp)).2) (hSL b (hm b (by simp)).2)
          | _ :: _ :: _ :: _, _, _, hll => simp at hll
        simp only [ok, Bool.or_eq_true, Bool.and_eq_true]
        right
        refine ⟨hmissS n hok, ?_⟩
        rw [List.any_eq_true]
        exact ⟨v, List.mem_range.2 (by omega), by simp [hSv', hcb, hok]⟩
      · have hn1 : 1 ≤ n := by have := hnc.2 hx; omega
        have hok := ih (w ++ [v]) (S ||| 1 <<< v) g' (n - 1) (v :: L) hgs' hw' h0' hF' hSL' (by omega)
          (by have := hnc.2 hx; omega) hA hB hC
        have hcn : (cn F L).testBit v = true := by
          have e : v = l.headD 0 ^^^ F := by rw [hv, hx]; rfl
          rw [e]
          cases hl2 : l with
          | nil => simpa using cn_not F L 0 h0L
          | cons a l' =>
            have hm := hl_mem a (by rw [hl2]; simp)
            simpa using cn_not F L a (hSL a hm.2)
        have hnb : Nat.beq n 0 = false := by
          cases n with
          | zero => omega
          | succ k => rfl
        simp only [ok, Bool.or_eq_true, Bool.and_eq_true]
        right
        refine ⟨hmissS (n - 1) hok, ?_⟩
        rw [List.any_eq_true]
        exact ⟨v, List.mem_range.2 (by omega), by simp [hSv', hcn, hok, hnb]⟩

/-- One node of the search, split (Juschkin Labs): the node fails when its targets are not all present and every
new vector it may add fails one gate lower. Lets the exhaustion be checked as many small kernel runs. -/
theorem node_false (F A B C g n S : ℕ) (L : List ℕ) (ht : tgs A B C S = false)
    (hb : ∀ v < F + 1, S.testBit v = false →
      ((cb F L).testBit v = true → ok F A B C g n (S ||| 1 <<< v) (v :: L) = false) ∧
      (n ≠ 0 → (cn F L).testBit v = true → ok F A B C g (n - 1) (S ||| 1 <<< v) (v :: L) = false)) :
    ok F A B C (g + 1) n S L = false := by
  have hany : (List.range (F + 1)).any (fun v => !S.testBit v &&
        (((cb F L).testBit v && ok F A B C g n (S ||| 1 <<< v) (v :: L)) ||
         (!Nat.beq n 0 && ((cn F L).testBit v && ok F A B C g (n - 1) (S ||| 1 <<< v) (v :: L))))) = false := by
    rw [List.any_eq_false]
    intro v hv h
    have hv' := List.mem_range.1 hv
    cases hs : S.testBit v
    · obtain ⟨h1, h2⟩ := hb v hv' hs
      simp only [hs, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hc, ho⟩ | ⟨hn, hc, ho⟩
      · rw [h1 hc] at ho; exact Bool.false_ne_true ho
      · have hn0 : n ≠ 0 := by intro e; subst e; simp at hn
        rw [h2 hn0 hc] at ho; exact Bool.false_ne_true ho
    · simp [hs] at h
  simp only [ok, ht, hany, Bool.false_or, Bool.and_false]


/-! Ordered search (Juschkin Labs). The same exhaustion as `ok`, but a new vector `v` of a kind (AND/OR, or NOT)
is tried only when `v` is larger than the vector `u` added last, or when one gate of that kind could not make `v`
before `u` was added (`pb`, `pn`: what one AND/OR resp. NOT gate could make then). Nothing is lost: on any way to
the targets the smallest vector that can be made now can be moved to the front (`valid_pull`), so every way can
be put into this order (`okO_path`). A way is a list of (vector, kind), kind `true` = NOT. -/

def okO (F A B C : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, S, _, _, _, _ => tgs A B C S
  | g + 1, n, S, L, u, pb, pn => tgs A B C S || (Nat.ble (miss A B C S) (g + 1) &&
      (List.range (F + 1)).any (fun v => !S.testBit v &&
        (((cb F L).testBit v && (decide (u < v) || !pb.testBit v) &&
            okO F A B C g n (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L)) ||
         (!Nat.beq n 0 && ((cn F L).testBit v && (decide (u < v) || !pn.testBit v) &&
            okO F A B C g (n - 1) (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L))))))

theorem okO_tgs (F A B C g n S : ℕ) (L : List ℕ) (u pb pn : ℕ) (h : tgs A B C S = true) :
    okO F A B C g n S L u pb pn = true := by
  cases g <;> simp [okO, h]

theorem okO_miss (F A B C g n S : ℕ) (L : List ℕ) (u pb pn : ℕ) (h : okO F A B C g n S L u pb pn = true) :
    miss A B C S ≤ g := by
  cases g with
  | zero => simp only [okO] at h; rw [tgs_miss A B C S h]
  | succ g =>
    simp only [okO, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [tgs_miss A B C S h]; omega
    · exact Nat.le_of_ble_eq_true h.1

theorem foldl_inv {α : Type} (f : ℕ → α → ℕ) (P : α → Prop) (x : ℕ)
    (hf : ∀ acc a, (f acc a).testBit x = true → acc.testBit x = true ∨ P a) :
    ∀ (l : List α) (acc : ℕ), (l.foldl f acc).testBit x = true → acc.testBit x = true ∨ ∃ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons y l ih =>
    intro acc h
    rcases ih _ h with h1 | ⟨a, ha, hp⟩
    · rcases hf acc y h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨y, List.mem_cons_self .., h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hp⟩

theorem bit_one (k x : ℕ) (h : (1 <<< k).testBit x = true) : k = x := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  exact of_decide_eq_true h

theorem cb_inv (F : ℕ) (L : List ℕ) (v : ℕ) (h : (cb F L).testBit v = true) :
    ∃ a ∈ L, ∃ b ∈ L, v = a &&& (b &&& F) ∨ v = a ||| (b ||| 0) := by
  have hin : ∀ a acc, (cbIn F L a acc).testBit v = true → acc.testBit v = true ∨
      ∃ b ∈ L, v = a &&& (b &&& F) ∨ v = a ||| (b ||| 0) := by
    intro a acc h'
    unfold cbIn at h'
    refine foldl_inv _ (fun b => v = a &&& (b &&& F) ∨ v = a ||| (b ||| 0)) v ?_ L acc h'
    intro acc' b hb
    simp only [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl (bit_one _ _ hb).symm)
    · exact Or.inr (Or.inr (bit_one _ _ hb).symm)
  unfold cb at h
  rcases foldl_inv (fun acc a => cbIn F L a acc)
      (fun a => ∃ b ∈ L, v = a &&& (b &&& F) ∨ v = a ||| (b ||| 0)) v
      (fun acc a h' => hin a acc h') L 0 h with h0 | ⟨a, ha, b, hb, e⟩
  · simp at h0
  · exact ⟨a, ha, b, hb, e⟩

theorem cn_inv (F : ℕ) (L : List ℕ) (v : ℕ) (h : (cn F L).testBit v = true) : ∃ a ∈ L, v = a ^^^ F := by
  unfold cn at h
  rcases foldl_inv (fun acc a => acc ||| (1 <<< (a ^^^ F))) (fun a => v = a ^^^ F) v
      (fun acc a h' => by
        simp only [Nat.testBit_or, Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr (bit_one _ _ h').symm) L 0 h with h0 | ⟨a, ha, e⟩
  · simp at h0
  · exact ⟨a, ha, e⟩

/-- the vectors one gate of kind `k` (`true`: NOT) can make from the present vectors `L` -/
def ext (F : ℕ) (L : List ℕ) (k : Bool) : ℕ := bif k then cn F L else cb F L

theorem ext_mono (F : ℕ) (L L' : List ℕ) (hs : ∀ x ∈ L, x ∈ L') (k : Bool) (v : ℕ)
    (h : (ext F L k).testBit v = true) : (ext F L' k).testBit v = true := by
  cases k
  · change (cb F L).testBit v = true at h
    change (cb F L').testBit v = true
    obtain ⟨a, ha, b, hb, e | e⟩ := cb_inv F L v h
    · rw [e]; exact cb_and F L' a b (hs a ha) (hs b hb)
    · rw [e]; exact cb_or F L' a b (hs a ha) (hs b hb)
  · change (cn F L).testBit v = true at h
    change (cn F L').testBit v = true
    obtain ⟨a, ha, e⟩ := cn_inv F L v h
    rw [e]; exact cn_not F L' a (hs a ha)

/-- a way from the present vectors (`S` as a mask, `L` as a list): each step adds a new vector that one gate of
its kind can make -/
def Valid (F : ℕ) : ℕ → List ℕ → List (ℕ × Bool) → Prop
  | _, _, [] => True
  | S, L, p :: π => S.testBit p.1 = false ∧ (ext F L p.2).testBit p.1 = true ∧
      Valid F (S ||| 1 <<< p.1) (p.1 :: L) π

/-- the NOT steps of a way -/
def nots : List (ℕ × Bool) → ℕ
  | [] => 0
  | p :: π => (bif p.2 then 1 else 0) + nots π

/-- the present vectors after a way -/
def run : ℕ → List (ℕ × Bool) → ℕ
  | S, [] => S
  | S, p :: π => run (S ||| 1 <<< p.1) π

theorem valid_notin (F : ℕ) : ∀ (π : List (ℕ × Bool)) (S : ℕ) (L : List ℕ), Valid F S L π →
    ∀ p ∈ π, S.testBit p.1 = false := by
  intro π
  induction π with
  | nil => intro S L _ p hp; cases hp
  | cons q π ih =>
    intro S L h p hp
    simp only [Valid] at h
    obtain ⟨h1, _, h3⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · have := ih _ _ h3 p hp
      rw [bit_ins] at this
      simp only [Bool.or_eq_false_iff] at this
      exact this.1

theorem valid_mono (F : ℕ) : ∀ (π : List (ℕ × Bool)) (S : ℕ) (L L' : List ℕ), (∀ x ∈ L, x ∈ L') →
    Valid F S L π → Valid F S L' π := by
  intro π
  induction π with
  | nil => intro _ _ _ _ _; simp [Valid]
  | cons p π ih =>
    intro S L L' hs h
    simp only [Valid] at h ⊢
    refine ⟨h.1, ext_mono F L L' hs p.2 p.1 h.2.1, ih _ _ _ ?_ h.2.2⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hs x hx)

theorem or_swap (S a b : ℕ) : (S ||| a) ||| b = (S ||| b) ||| a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  cases S.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

/-- the exchange: a step that one gate can make already now moves to the front -/
theorem valid_pull (F : ℕ) (w : ℕ) (k : Bool) : ∀ (π1 π2 : List (ℕ × Bool)) (S : ℕ) (L : List ℕ),
    Valid F S L (π1 ++ (w, k) :: π2) → (ext F L k).testBit w = true →
    Valid F (S ||| 1 <<< w) (w :: L) (π1 ++ π2) := by
  intro π1
  induction π1 with
  | nil =>
    intro π2 S L h _
    simp only [List.nil_append, Valid] at h ⊢
    exact h.2.2
  | cons p ρ ih =>
    intro π2 S L h hw
    simp only [List.cons_append, Valid] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hw' : (ext F (p.1 :: L) k).testBit w = true :=
      ext_mono F L _ (fun x hx => List.mem_cons_of_mem _ hx) k w hw
    have hrec := ih π2 _ _ h3 hw'
    have hwn : (S ||| 1 <<< p.1).testBit w = false :=
      valid_notin F _ _ _ h3 (w, k) (List.mem_append.2 (Or.inr (List.mem_cons_self ..)))
    have hne : p.1 ≠ w := by
      intro e
      rw [bit_ins] at hwn
      simp [e] at hwn
    refine ⟨?_, ext_mono F L _ (fun x hx => List.mem_cons_of_mem _ hx) p.2 p.1 h2, ?_⟩
    · rw [bit_ins]
      simp [h1, Ne.symm hne]
    · rw [or_swap] at hrec
      refine valid_mono F _ _ _ _ ?_ hrec
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)

theorem run_bit : ∀ (π : List (ℕ × Bool)) (S x : ℕ),
    (run S π).testBit x = true ↔ (S.testBit x = true ∨ ∃ p ∈ π, p.1 = x) := by
  intro π
  induction π with
  | nil => intro S x; simp [run]
  | cons q π ih =>
    intro S x
    simp only [run]
    rw [ih, bit_ins]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨p, hp, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, Or.inl rfl, h⟩
      · exact Or.inr ⟨p, Or.inr hp, e⟩
    · rintro (h | ⟨p, hp | hp, e⟩)
      · exact Or.inl (Or.inl h)
      · subst hp; exact Or.inl (Or.inr e)
      · exact Or.inr ⟨p, hp, e⟩

theorem run_pull (w : ℕ) (k : Bool) (π1 π2 : List (ℕ × Bool)) (S : ℕ) :
    run S (π1 ++ (w, k) :: π2) = run (S ||| 1 <<< w) (π1 ++ π2) := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.2
  rw [run_bit, run_bit, bit_ins]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro (h | ⟨p, hp | hp | hp, e⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨p, Or.inl hp, e⟩
    · subst hp; exact Or.inl (Or.inr e)
    · exact Or.inr ⟨p, Or.inr hp, e⟩
  · rintro ((h | h) | ⟨p, hp | hp, e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(w, k), Or.inr (Or.inl rfl), h⟩
    · exact Or.inr ⟨p, Or.inl hp, e⟩
    · exact Or.inr ⟨p, Or.inr (Or.inr hp), e⟩

theorem nots_pull (w : ℕ) (k : Bool) (π2 : List (ℕ × Bool)) : ∀ π1 : List (ℕ × Bool),
    nots (π1 ++ (w, k) :: π2) = nots (π1 ++ π2) + (bif k then 1 else 0) := by
  intro π1
  induction π1 with
  | nil => simp only [List.nil_append, nots]; omega
  | cons p ρ ih => simp only [List.cons_append, nots, ih]; omega

/-- `ok` true gives a way -/
theorem ok_path (F A B C : ℕ) : ∀ (g n S : ℕ) (L : List ℕ), ok F A B C g n S L = true →
    ∃ π, Valid F S L π ∧ π.length ≤ g ∧ nots π ≤ n ∧ tgs A B C (run S π) = true ∧ ∀ p ∈ π, p.1 < F + 1 := by
  intro g
  induction g with
  | zero =>
    intro n S L h
    simp only [ok] at h
    exact ⟨[], by simp [Valid], by simp, by simp [nots], by simpa only [run] using h, by simp⟩
  | succ g ih =>
    intro n S L h
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · exact ⟨[], by simp [Valid], by simp, by simp [nots], by simpa only [run] using h, by simp⟩
    · rw [List.any_eq_true] at h
      obtain ⟨v, hvr, hv⟩ := h
      have hvF : v < F + 1 := List.mem_range.1 hvr
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
      obtain ⟨hs, hv⟩ := hv
      rcases hv with ⟨hc, ho⟩ | ⟨hn, hc, ho⟩
      · obtain ⟨π, h1, h2, h3, h4, h5⟩ := ih n _ _ ho
        refine ⟨(v, false) :: π, ?_, ?_, ?_, h4, ?_⟩
        · simp only [Valid]; exact ⟨hs, hc, h1⟩
        · simp only [List.length_cons]; omega
        · simp only [nots, Bool.cond_false]; omega
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hvF
          · exact h5 p hp
      · obtain ⟨π, h1, h2, h3, h4, h5⟩ := ih (n - 1) _ _ ho
        have hn0 : n ≠ 0 := by intro e; subst e; simp at hn
        refine ⟨(v, true) :: π, ?_, ?_, ?_, h4, ?_⟩
        · simp only [Valid]; exact ⟨hs, hc, h1⟩
        · simp only [List.length_cons]; omega
        · simp only [nots, Bool.cond_true]; omega
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hvF
          · exact h5 p hp

theorem ex_min (P : ℕ → Prop) (h : ∃ w, P w) : ∃ w, P w ∧ ∀ x, P x → w ≤ x := by
  refine Classical.byContradiction fun hne => ?_
  have key : ∀ n m, m ≤ n → ¬ P m := by
    intro n
    induction n with
    | zero =>
      intro m hm hp
      have e : m = 0 := by omega
      subst e
      exact hne ⟨0, hp, fun x _ => Nat.zero_le x⟩
    | succ n ih =>
      intro m hm hp
      by_cases hlt : m ≤ n
      · exact ih m hlt hp
      · have e : m = n + 1 := by omega
        subst e
        refine hne ⟨n + 1, hp, fun x hx => ?_⟩
        by_cases hx' : x ≤ n
        · exact absurd hx (ih x hx')
        · omega
  obtain ⟨w, hw⟩ := h
  exact key w w (Nat.le_refl w) hw

/-- every way to the targets, in order, is found by `okO` -/
theorem okO_path (F A B C : ℕ) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∀ (g n S : ℕ) (L : List ℕ) (u pb pn : ℕ) (π : List (ℕ × Bool)),
      Valid F S L π → π.length ≤ g → nots π ≤ n → tgs A B C (run S π) = true →
      (∀ p ∈ π, (bif p.2 then pn else pb).testBit p.1 = true → u < p.1) →
      (∀ p ∈ π, p.1 < F + 1) →
      okO F A B C g n S L u pb pn = true := by
  intro g
  induction g with
  | zero =>
    intro n S L u pb pn π _ hl _ ht _ _
    cases π with
    | nil => simp only [okO]; simpa only [run] using ht
    | cons p ρ => simp at hl
  | succ g ih =>
    intro n S L u pb pn π hv hl hn ht hord hF
    by_cases hS : tgs A B C S = true
    · exact okO_tgs F A B C _ _ _ _ _ _ _ hS
    have hex : ∃ w, ∃ k, (w, k) ∈ π ∧ (ext F L k).testBit w = true := by
      cases π with
      | nil => exact absurd (by simpa only [run] using ht) hS
      | cons p ρ =>
        simp only [Valid] at hv
        exact ⟨p.1, p.2, List.mem_cons_self .., hv.2.1⟩
    obtain ⟨w, ⟨k, hwk, hwb⟩, hmin⟩ := ex_min (fun w => ∃ k, (w, k) ∈ π ∧ (ext F L k).testBit w = true) hex
    obtain ⟨π1, π2, hsplit⟩ := List.append_of_mem hwk
    subst hsplit
    have hmem : ∀ p ∈ π1 ++ π2, p ∈ π1 ++ (w, k) :: π2 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact List.mem_append.2 (Or.inl hp)
      · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hp))
    have hwmem : (w, k) ∈ π1 ++ (w, k) :: π2 := List.mem_append.2 (Or.inr (List.mem_cons_self ..))
    have hv' := valid_pull F w k π1 π2 S L hv hwb
    have hwS : S.testBit w = false := valid_notin F _ S L hv (w, k) hwmem
    have hlen : (π1 ++ π2).length ≤ g := by
      simp only [List.length_append, List.length_cons] at hl ⊢; omega
    have hnots := nots_pull w k π2 π1
    have ht' : tgs A B C (run (S ||| 1 <<< w) (π1 ++ π2)) = true := by rw [← run_pull]; exact ht
    have hord' : ∀ p ∈ π1 ++ π2, (bif p.2 then cn F L else cb F L).testBit p.1 = true → w < p.1 := by
      intro p hp hb
      have hle := hmin p.1 ⟨p.2, hmem p hp, hb⟩
      have hne' : p.1 ≠ w := by
        intro e
        have := valid_notin F _ _ _ hv' p hp
        rw [bit_ins, e] at this
        simp at this
      omega
    have hF' : ∀ p ∈ π1 ++ π2, p.1 < F + 1 := fun p hp => hF p (hmem p hp)
    have hwF : w < F + 1 := hF (w, k) hwmem
    have hmissS : ∀ n', okO F A B C g n' (S ||| 1 <<< w) (w :: L) w (cb F L) (cn F L) = true →
        Nat.ble (miss A B C S) (g + 1) = true := by
      intro n' hok
      apply Nat.ble_eq_true_of_le
      have := okO_miss F A B C _ _ _ _ _ _ _ hok
      have := miss_ins A B C S w hAB hAC hBC
      omega
    cases k
    · have hrec := ih n (S ||| 1 <<< w) (w :: L) w (cb F L) (cn F L) (π1 ++ π2) hv' hlen
        (by simp only [Bool.cond_false] at hnots; omega) ht' hord' hF'
      have hcb : (cb F L).testBit w = true := hwb
      have hal : (decide (u < w) || !pb.testBit w) = true := by
        cases hb : pb.testBit w
        · simp
        · have := hord (w, false) hwmem hb
          simp [this]
      simp only [okO, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨hmissS n hrec, ?_⟩
      rw [List.any_eq_true]
      refine ⟨w, List.mem_range.2 hwF, ?_⟩
      simp only [hwS, hcb, hal, hrec, Bool.not_false, Bool.true_and, Bool.true_or]
    · have hn1 : 1 ≤ n := by simp only [Bool.cond_true] at hnots; omega
      have hrec := ih (n - 1) (S ||| 1 <<< w) (w :: L) w (cb F L) (cn F L) (π1 ++ π2) hv' hlen
        (by simp only [Bool.cond_true] at hnots; omega) ht' hord' hF'
      have hcn : (cn F L).testBit w = true := hwb
      have hal : (decide (u < w) || !pn.testBit w) = true := by
        cases hb : pn.testBit w
        · simp
        · have := hord (w, true) hwmem hb
          simp [this]
      have hnb : Nat.beq n 0 = false := by
        cases n with
        | zero => omega
        | succ k => rfl
      simp only [okO, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨hmissS (n - 1) hrec, ?_⟩
      rw [List.any_eq_true]
      refine ⟨w, List.mem_range.2 hwF, ?_⟩
      simp only [hwS, hcn, hal, hrec, hnb, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true]

/-- one node of the ordered search, split as `node_false` -/
theorem node_falseO (F A B C g n S : ℕ) (L : List ℕ) (u pb pn : ℕ) (ht : tgs A B C S = false)
    (hb : ∀ v < F + 1, S.testBit v = false →
      ((cb F L).testBit v = true → (decide (u < v) || !pb.testBit v) = true →
          okO F A B C g n (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L) = false) ∧
      (n ≠ 0 → (cn F L).testBit v = true → (decide (u < v) || !pn.testBit v) = true →
          okO F A B C g (n - 1) (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L) = false)) :
    okO F A B C (g + 1) n S L u pb pn = false := by
  have hany : (List.range (F + 1)).any (fun v => !S.testBit v &&
        (((cb F L).testBit v && (decide (u < v) || !pb.testBit v) &&
            okO F A B C g n (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L)) ||
         (!Nat.beq n 0 && ((cn F L).testBit v && (decide (u < v) || !pn.testBit v) &&
            okO F A B C g (n - 1) (S ||| 1 <<< v) (v :: L) v (cb F L) (cn F L))))) = false := by
    rw [List.any_eq_false]
    intro v hv h
    have hv' := List.mem_range.1 hv
    cases hs : S.testBit v
    · obtain ⟨h1, h2⟩ := hb v hv' hs
      simp only [hs, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨hc, ha⟩, ho⟩ | ⟨hn, ⟨hc, ha⟩, ho⟩
      · rw [h1 hc (by rw [Bool.or_eq_true]; exact ha)] at ho; exact Bool.false_ne_true ho
      · have hn0 : n ≠ 0 := by intro e; subst e; simp at hn
        rw [h2 hn0 hc (by rw [Bool.or_eq_true]; exact ha)] at ho; exact Bool.false_ne_true ho
    · simp [hs] at h
  simp only [okO, ht, hany, Bool.false_or, Bool.and_false]


theorem ins_bits : ∀ t : Fin 6, (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    = ([62, 60, 56, 48, 32, 0, 63] : List ℕ).map (fun v => v.testBit t.val) := by decide

theorem eq_bits : ∀ u a : Fin 64, (∀ t : Fin 6, u.val.testBit t.val = a.val.testBit t.val) → u = a := by
  intro u a h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · exact h ⟨i, hi⟩
  · have h6 : (2 : ℕ) ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hu : u.val < 2 ^ i := lt_of_lt_of_le (show u.val < 2 ^ 6 by simpa using u.isLt) h6
    have ha : a.val < 2 ^ i := lt_of_lt_of_le (show a.val < 2 ^ 6 by simpa using a.isLt) h6
    rw [Nat.testBit_lt_two_pow hu, Nat.testBit_lt_two_pow ha]

/-- the present vectors at the start, as a bit mask (written as a sum: join.txt refuses numerals over 20 digits) -/
def S0 : ℕ := 2 ^ 63 + 2 ^ 62 + 2 ^ 60 + 2 ^ 56 + 2 ^ 48 + 2 ^ 32 + 2 ^ 0

theorem init_sl : ∀ x, (S0 : ℕ).testBit x = true → x ∈ ([62, 60, 56, 48, 32, 0, 63] : List ℕ) := by
  intro x hx
  by_cases h : x < 64
  · have key : ∀ y < 64, (S0 : ℕ).testBit y = true → y ∈ ([62, 60, 56, 48, 32, 0, 63] : List ℕ) := by decide +kernel
    exact key x h hx
  · exfalso
    have hlt : (S0 : ℕ) < 2 ^ x :=
      lt_of_lt_of_le (by decide : (S0 : ℕ) < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hx
    exact absurd hx (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o3 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 3) [3, 1, 62, 60, 56, 48, 32, 0, 63] 3 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o4 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 7) [7, 1, 62, 60, 56, 48, 32, 0, 63] 7 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o5 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 15) [15, 1, 62, 60, 56, 48, 32, 0, 63] 15 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o6 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 31) [31, 1, 62, 60, 56, 48, 32, 0, 63] 31 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o7 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 33) [33, 1, 62, 60, 56, 48, 32, 0, 63] 33 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o8 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 49) [49, 1, 62, 60, 56, 48, 32, 0, 63] 49 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o9 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 57) [57, 1, 62, 60, 56, 48, 32, 0, 63] 57 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o10 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 1) ||| 1 <<< 61) [61, 1, 62, 60, 56, 48, 32, 0, 63] 61 (cb 63 [1, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [1, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o2_r : ∀ v < 63 + 1, v ∈ ([3, 7, 15, 31, 33, 49, 57, 61] : List ℕ) ∨ (((S0 ||| 1 <<< 1)).testBit v = true ∨
    ((((cb 63 [1, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (1 < v) || !((cb 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false) ∧
     ((2 - 1) = 0 ∨ ((cn 63 [1, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (1 < v) || !((cn 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false))) := by
  decide +kernel

theorem o2 : okO 63 20 36 54 6 (2 - 1) (S0 ||| 1 <<< 1) [1, 62, 60, 56, 48, 32, 0, 63] 1 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) = false := by
  apply node_falseO 63 20 36 54 5 (2 - 1) (S0 ||| 1 <<< 1) [1, 62, 60, 56, 48, 32, 0, 63] 1 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) (by decide +kernel)
  intro v hv hs
  rcases o2_r v hv with hk | hr
  ·
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o3⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o4⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o5⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o6⟩
    · exact ⟨fun _ _ => o7, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o8, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o9, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o10, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
  · rcases hr with hs' | ⟨hcb, hcn⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · refine ⟨fun h ha => ?_, fun hn h ha => ?_⟩
      · rcases hcb with e | e
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)
      · rcases hcn with e | e | e
        · exact absurd e hn
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o12 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 2) [2, 3, 62, 60, 56, 48, 32, 0, 63] 2 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o13 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 7) [7, 3, 62, 60, 56, 48, 32, 0, 63] 7 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o14 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 15) [15, 3, 62, 60, 56, 48, 32, 0, 63] 15 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o15 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 31) [31, 3, 62, 60, 56, 48, 32, 0, 63] 31 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o16 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 35) [35, 3, 62, 60, 56, 48, 32, 0, 63] 35 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o17 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 51) [51, 3, 62, 60, 56, 48, 32, 0, 63] 51 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o18 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 3) ||| 1 <<< 59) [59, 3, 62, 60, 56, 48, 32, 0, 63] 59 (cb 63 [3, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [3, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o11_r : ∀ v < 63 + 1, v ∈ ([2, 7, 15, 31, 35, 51, 59] : List ℕ) ∨ (((S0 ||| 1 <<< 3)).testBit v = true ∨
    ((((cb 63 [3, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (3 < v) || !((cb 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false) ∧
     ((2 - 1) = 0 ∨ ((cn 63 [3, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (3 < v) || !((cn 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false))) := by
  decide +kernel

theorem o11 : okO 63 20 36 54 6 (2 - 1) (S0 ||| 1 <<< 3) [3, 62, 60, 56, 48, 32, 0, 63] 3 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) = false := by
  apply node_falseO 63 20 36 54 5 (2 - 1) (S0 ||| 1 <<< 3) [3, 62, 60, 56, 48, 32, 0, 63] 3 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) (by decide +kernel)
  intro v hv hs
  rcases o11_r v hv with hk | hr
  ·
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ _ => o12, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o13⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o14⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o15⟩
    · exact ⟨fun _ _ => o16, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o17, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o18, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
  · rcases hr with hs' | ⟨hcb, hcn⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · refine ⟨fun h ha => ?_, fun hn h ha => ?_⟩
      · rcases hcb with e | e
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)
      · rcases hcn with e | e | e
        · exact absurd e hn
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o21 : okO 63 20 36 54 4 (2 - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 6) [6, 4, 7, 62, 60, 56, 48, 32, 0, 63] 6 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o22 : okO 63 20 36 54 4 ((2 - 1) - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 15) [15, 4, 7, 62, 60, 56, 48, 32, 0, 63] 15 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o23 : okO 63 20 36 54 4 ((2 - 1) - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 31) [31, 4, 7, 62, 60, 56, 48, 32, 0, 63] 31 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o24 : okO 63 20 36 54 4 (2 - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 36) [36, 4, 7, 62, 60, 56, 48, 32, 0, 63] 36 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o25 : okO 63 20 36 54 4 (2 - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 39) [39, 4, 7, 62, 60, 56, 48, 32, 0, 63] 39 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o26 : okO 63 20 36 54 4 (2 - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 52) [52, 4, 7, 62, 60, 56, 48, 32, 0, 63] 52 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o27 : okO 63 20 36 54 4 (2 - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 55) [55, 4, 7, 62, 60, 56, 48, 32, 0, 63] 55 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o28 : okO 63 20 36 54 4 ((2 - 1) - 1) (((S0 ||| 1 <<< 7) ||| 1 <<< 4) ||| 1 <<< 59) [59, 4, 7, 62, 60, 56, 48, 32, 0, 63] 59 (cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o20_r : ∀ v < 63 + 1, v ∈ ([6, 15, 31, 36, 39, 52, 55, 59] : List ℕ) ∨ ((((S0 ||| 1 <<< 7) ||| 1 <<< 4)).testBit v = true ∨
    ((((cb 63 [4, 7, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (4 < v) || !((cb 63 [7, 62, 60, 56, 48, 32, 0, 63])).testBit v) = false) ∧
     ((2 - 1) = 0 ∨ ((cn 63 [4, 7, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (4 < v) || !((cn 63 [7, 62, 60, 56, 48, 32, 0, 63])).testBit v) = false))) := by
  decide +kernel

theorem o20 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 4) [4, 7, 62, 60, 56, 48, 32, 0, 63] 4 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by
  apply node_falseO 63 20 36 54 4 (2 - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 4) [4, 7, 62, 60, 56, 48, 32, 0, 63] 4 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) (by decide +kernel)
  intro v hv hs
  rcases o20_r v hv with hk | hr
  ·
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ _ => o21, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o22⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o23⟩
    · exact ⟨fun _ _ => o24, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o25, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o26, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o27, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o28⟩
  · rcases hr with hs' | ⟨hcb, hcn⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · refine ⟨fun h ha => ?_, fun hn h ha => ?_⟩
      · rcases hcb with e | e
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)
      · rcases hcn with e | e | e
        · exact absurd e hn
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o29 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 6) [6, 7, 62, 60, 56, 48, 32, 0, 63] 6 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o30 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 15) [15, 7, 62, 60, 56, 48, 32, 0, 63] 15 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o31 : okO 63 20 36 54 5 ((2 - 1) - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 31) [31, 7, 62, 60, 56, 48, 32, 0, 63] 31 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o32 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 39) [39, 7, 62, 60, 56, 48, 32, 0, 63] 39 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o33 : okO 63 20 36 54 5 (2 - 1) ((S0 ||| 1 <<< 7) ||| 1 <<< 55) [55, 7, 62, 60, 56, 48, 32, 0, 63] 55 (cb 63 [7, 62, 60, 56, 48, 32, 0, 63]) (cn 63 [7, 62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o19_r : ∀ v < 63 + 1, v ∈ ([4, 6, 15, 31, 39, 55] : List ℕ) ∨ (((S0 ||| 1 <<< 7)).testBit v = true ∨
    ((((cb 63 [7, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (7 < v) || !((cb 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false) ∧
     ((2 - 1) = 0 ∨ ((cn 63 [7, 62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (7 < v) || !((cn 63 [62, 60, 56, 48, 32, 0, 63])).testBit v) = false))) := by
  decide +kernel

theorem o19 : okO 63 20 36 54 6 (2 - 1) (S0 ||| 1 <<< 7) [7, 62, 60, 56, 48, 32, 0, 63] 7 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) = false := by
  apply node_falseO 63 20 36 54 5 (2 - 1) (S0 ||| 1 <<< 7) [7, 62, 60, 56, 48, 32, 0, 63] 7 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) (by decide +kernel)
  intro v hv hs
  rcases o19_r v hv with hk | hr
  ·
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ _ => o20, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o29, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o30⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o31⟩
    · exact ⟨fun _ _ => o32, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
    · exact ⟨fun _ _ => o33, fun hn h ha => absurd (And.intro hn (And.intro h ha)) (by decide +kernel)⟩
  · rcases hr with hs' | ⟨hcb, hcn⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · refine ⟨fun h ha => ?_, fun hn h ha => ?_⟩
      · rcases hcb with e | e
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)
      · rcases hcn with e | e | e
        · exact absurd e hn
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o34 : okO 63 20 36 54 6 (2 - 1) (S0 ||| 1 <<< 15) [15, 62, 60, 56, 48, 32, 0, 63] 15 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o35 : okO 63 20 36 54 6 (2 - 1) (S0 ||| 1 <<< 31) [31, 62, 60, 56, 48, 32, 0, 63] 31 (cb 63 [62, 60, 56, 48, 32, 0, 63]) (cn 63 [62, 60, 56, 48, 32, 0, 63]) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem o1_r : ∀ v < 63 + 1, v ∈ ([1, 3, 7, 15, 31] : List ℕ) ∨ ((S0).testBit v = true ∨
    ((((cb 63 [62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (0 < v) || !(0).testBit v) = false) ∧
     (2 = 0 ∨ ((cn 63 [62, 60, 56, 48, 32, 0, 63])).testBit v = false ∨ (decide (0 < v) || !(0).testBit v) = false))) := by
  decide +kernel

theorem o1 : okO 63 20 36 54 7 2 S0 [62, 60, 56, 48, 32, 0, 63] 0 0 0 = false := by
  apply node_falseO 63 20 36 54 6 2 S0 [62, 60, 56, 48, 32, 0, 63] 0 0 0 (by decide +kernel)
  intro v hv hs
  rcases o1_r v hv with hk | hr
  ·
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o2⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o11⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o19⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o34⟩
    · exact ⟨fun h ha => absurd (And.intro h ha) (by decide +kernel), fun _ _ _ => o35⟩
  · rcases hr with hs' | ⟨hcb, hcn⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · refine ⟨fun h ha => ?_, fun hn h ha => ?_⟩
      · rcases hcb with e | e
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)
      · rcases hcn with e | e | e
        · exact absurd e hn
        · exact absurd (e.symm.trans h) (by decide)
        · exact absurd (e.symm.trans ha) (by decide)

theorem searchO : okO 63 20 36 54 7 2 S0 [62, 60, 56, 48, 32, 0, 63] 0 0 0 = false := o1

end PEqualNP.Outside.L_meta_60427_aux

theorem PEqualNP.Outside.L_meta_60427 : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (20 : Nat).testBit t.val ∧
    w.getD q.val false = (36 : Nat).testBit t.val ∧
    w.getD r.val false = (54 : Nat).testBit t.val) := by
  rintro ⟨D, p, q, r, hfan, -, hnc, hsz, hall⟩
  have hgs : ∀ x ∈ D.gates, PEqualNP.Outside.L_meta_60427_aux.AON x.op ∧ x.inputs.length ≤ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfan x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact ⟨h1, h2⟩
  have hw : ∀ t : Fin 6, D.wires ((List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true])
      = (PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63]).map (fun v => v.testBit t.val) := by
    intro t
    rw [PEqualNP.Outside.L_meta_60427_aux.ins_bits t]
    exact PEqualNP.Outside.L_meta_60427_aux.wires_sim 63 t.val (by revert t; decide) D.gates _ (fun g hg => (hgs g hg).1)
  have hlen : (PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63]).length = 7 + D.size := by
    rw [PEqualNP.Outside.L_meta_60427_aux.sim_length]; rfl
  have hbd : ∀ v ∈ PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63], v < 2 ^ 6 :=
    PEqualNP.Outside.L_meta_60427_aux.sim_lt 63 6 (by decide) D.gates _ (by decide)
  have tap : ∀ (k : Fin (7 + D.size)) (a : ℕ), a < 64 →
      (∀ t : Fin 6, (D.wires ((List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true])).getD k.val false = a.testBit t.val) →
      a ∈ PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63] := by
    intro k a ha h
    have hk : k.val < (PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63]).length := by rw [hlen]; exact k.isLt
    have hu := List.getElem_mem hk
    have hul : (PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63])[k.val] < 64 := by simpa using hbd _ hu
    have e := PEqualNP.Outside.L_meta_60427_aux.eq_bits ⟨_, hul⟩ ⟨a, ha⟩ (by
      intro t
      have h1 := h t
      rw [hw t, PEqualNP.Outside.L_meta_60427_aux.getD_bit, List.getD_eq_getElem _ _ hk] at h1
      exact h1)
    have e2 : (PEqualNP.Outside.L_meta_60427_aux.sim 63 D.gates [62, 60, 56, 48, 32, 0, 63])[k.val] = a := congrArg Fin.val e
    rw [← e2]; exact hu
  have hA := tap p 20 (by decide) (fun t => (hall t).1)
  have hB := tap q 36 (by decide) (fun t => (hall t).2.1)
  have hC := tap r 54 (by decide) (fun t => (hall t).2.2)
  have hok := PEqualNP.Outside.L_meta_60427_aux.core 63 6 20 36 54 (by decide) (by decide) (by decide) (by decide)
    D.gates [62, 60, 56, 48, 32, 0, 63] PEqualNP.Outside.L_meta_60427_aux.S0 7 2 [62, 60, 56, 48, 32, 0, 63] hgs (by decide) (by decide) (by decide) PEqualNP.Outside.L_meta_60427_aux.init_sl hsz hnc hA hB hC
  obtain ⟨π, hv, hl, hn, ht, hF⟩ := PEqualNP.Outside.L_meta_60427_aux.ok_path 63 20 36 54 7 2 PEqualNP.Outside.L_meta_60427_aux.S0 [62, 60, 56, 48, 32, 0, 63] hok
  have hO := PEqualNP.Outside.L_meta_60427_aux.okO_path 63 20 36 54 (by decide) (by decide) (by decide) 7 2 PEqualNP.Outside.L_meta_60427_aux.S0 [62, 60, 56, 48, 32, 0, 63] 0 0 0 π
    hv hl hn ht (fun p _ h => by rcases p with ⟨a, k⟩; cases k <;> simp at h) hF
  rw [PEqualNP.Outside.L_meta_60427_aux.searchO] at hO
  exact absurd hO (by decide)
