import Mathlib

open Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_61521

def lits {α : Type} : BoolExpr α → List α
  | .literal x => [x]
  | .const _ => []
  | .not x => lits x
  | .gate _ l r => lits l ++ lits r
  | .ite c l r => (lits c ++ lits l) ++ lits r

def pos {α : Type} : BoolExpr α → Prop
  | .literal _ => True
  | .gate g l r => (g = .and ∨ g = .or) ∧ pos l ∧ pos r
  | _ => False

def liftExpr {α β : Type} (f : α → β) : BoolExpr α → BoolExpr β
  | .literal x => .literal (f x)
  | .const b => .const b
  | .not x => .not (liftExpr f x)
  | .gate g l r => .gate g (liftExpr f l) (liftExpr f r)
  | .ite c l r => .ite (liftExpr f c) (liftExpr f l) (liftExpr f r)

lemma eval_liftExpr {α β : Type} (f : α → β) (v : β → Bool) (e : BoolExpr α) :
    (liftExpr f e).eval v = e.eval (fun x => v (f x)) := by
  induction e <;> simp_all [liftExpr]

lemma lits_liftExpr {α β : Type} (f : α → β) (e : BoolExpr α) :
    lits (liftExpr f e) = (lits e).map f := by
  induction e <;> simp_all [liftExpr, lits]

lemma pos_liftExpr {α β : Type} (f : α → β) (e : BoolExpr α) :
    pos (liftExpr f e) ↔ pos e := by
  induction e <;> simp_all [liftExpr, pos]

lemma eval_congr_lits {α : Type} (a b : α → Bool) (e : BoolExpr α)
    (h : ∀ x ∈ lits e, a x = b x) : e.eval a = e.eval b := by
  induction e with
  | literal x => exact h x (by simp [lits])
  | const _ => rfl
  | not x ih => simp [ih (by simpa [lits] using h)]
  | gate g l r il ir =>
    have hl : ∀ x ∈ lits l, a x = b x := fun x hx => h x (by simp [lits, hx])
    have hr : ∀ x ∈ lits r, a x = b x := fun x hx => h x (by simp [lits, hx])
    simp [il hl, ir hr]
  | ite c l r ic il ir =>
    have hc : ∀ x ∈ lits c, a x = b x := fun x hx => h x (by simp [lits, hx])
    have hl : ∀ x ∈ lits l, a x = b x := fun x hx => h x (by simp [lits, hx])
    have hr : ∀ x ∈ lits r, a x = b x := fun x hx => h x (by simp [lits, hx])
    simp [ic hc, il hl, ir hr]

lemma mono_gate (g : Gate) (hg : g = .and ∨ g = .or) (a b c d : Bool)
    (ha : a ≤ b) (hc : c ≤ d) : g.eval a c ≤ g.eval b d := by
  rcases hg with rfl | rfl <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Gate.eval]

lemma eval_mono_lits {α : Type} (a b : α → Bool) (e : BoolExpr α) (hp : pos e)
    (h : ∀ x ∈ lits e, a x ≤ b x) : e.eval a ≤ e.eval b := by
  induction e with
  | literal x => exact h x (by simp [lits])
  | const _ => contradiction
  | not _ _ => contradiction
  | ite _ _ _ _ _ _ => contradiction
  | gate g l r il ir =>
    obtain ⟨hg, hl, hr⟩ := hp
    exact mono_gate g hg _ _ _ _ (il hl (fun x hx => h x (by simp [lits, hx])))
      (ir hr (fun x hx => h x (by simp [lits, hx])))

abbrev Tag := Bool × Set (Fin 5)

noncomputable def stripVal (p : Fin 5 × Fin 5) (x : Tag) : Bool := by
  classical
  exact if x.1 then decide (p.1 ∈ x.2) else decide (p.2 ∈ x.2)

def target (p : Fin 5 × Fin 5) : Bool :=
  (32089251 : Nat).testBit (5 * p.1.val + p.2.val)

def along (axis : Bool) (i j : Fin 5) : Fin 5 × Fin 5 :=
  if axis then (i, j) else (j, i)

def selected (axis : Bool) (i : Fin 4) : Fin 5 :=
  if !axis && (i.val == 0) then 0 else ⟨i.val + 1, by omega⟩

lemma separates (axis : Bool) (i j : Fin 4) (h : i ≠ j) :
    ∃ k : Fin 5, target (along axis (selected axis i) k) = true ∧
      target (along axis (selected axis j) k) = false :=
  (show ∀ (a : Bool) (s t : Fin 4), s ≠ t →
      ∃ k : Fin 5, target (along a (selected a s) k) = true ∧
        target (along a (selected a t) k) = false by decide +kernel) axis i j h

abbrev Code := Bool × Bool × Bool

def below (a b : Code) : Prop := a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

def chainId : Code → Fin 3
  | (false, true, false) => 1
  | (true, true, false) => 1
  | (true, false, _) => 2
  | _ => 0

lemma chain_comparable (a b : Code) (h : chainId a = chainId b) : below a b ∨ below b a := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [chainId, below]

lemma repeat_index (a b c d : Fin 3) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  omega

lemma comparability4 (a b c d : Code) :
    below a b ∨ below b a ∨ below a c ∨ below c a ∨ below a d ∨ below d a ∨
    below b c ∨ below c b ∨ below b d ∨ below d b ∨ below c d ∨ below d c := by
  rcases repeat_index (chainId a) (chainId b) (chainId c) (chainId d) with h | h | h | h | h | h
  · have := chain_comparable a b h; tauto
  · have := chain_comparable a c h; tauto
  · have := chain_comparable a d h; tauto
  · have := chain_comparable b c h; tauto
  · have := chain_comparable b d h; tauto
  · have := chain_comparable c d h; tauto

noncomputable def encode3 (axis : Bool) (L : List Tag) (i : Fin 5) : Code :=
  (stripVal (along axis i 0) (L.getD 0 (axis, ∅)),
   stripVal (along axis i 0) (L.getD 1 (axis, ∅)),
   stripVal (along axis i 0) (L.getD 2 (axis, ∅)))

lemma encode3_spec (axis : Bool) (L : List Tag) (hL : L.length ≤ 3) (i j : Fin 5)
    (h : below (encode3 axis L i) (encode3 axis L j)) (x : Tag) (hx : x ∈ L) :
    stripVal (along axis i 0) x ≤ stripVal (along axis j 0) x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have h0 : L.getD k (axis, ∅) = L[k] := List.getD_eq_getElem L (axis, ∅) hk
  rw [← h0]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

lemma replace_other (axis : Bool) (x : Tag) (hx : x.1 = axis) (i j k : Fin 5) :
    stripVal (along axis i j) x = stripVal (along axis i k) x := by
  obtain ⟨b, S⟩ := x
  change b = axis at hx
  subst b
  cases axis <;> rfl

lemma same_other (axis : Bool) (x : Tag) (hx : x.1 ≠ axis) (i j k : Fin 5) :
    stripVal (along axis i k) x = stripVal (along axis j k) x := by
  obtain ⟨b, S⟩ := x
  change b ≠ axis at hx
  cases b <;> cases axis <;> first | contradiction | rfl

lemma axis_lower (L : List Tag) (e : BoolExpr Tag) (hp : pos e)
    (cover : ∀ x ∈ lits e, x ∈ L) (he : ∀ p, e.eval (stripVal p) = target p)
    (axis : Bool) : 4 ≤ (L.filter (fun x => x.1 == axis)).length := by
  by_contra hn
  let K := L.filter (fun x => x.1 == axis)
  have hK : K.length ≤ 3 := by change ¬ 4 ≤ K.length at hn; omega
  let code (i : Fin 4) := encode3 axis K (selected axis i)
  have noPair (i j : Fin 4) (hij : i ≠ j) : ¬ below (code i) (code j) := by
    intro hc
    obtain ⟨k, hk, hl⟩ := separates axis i j hij
    have hle := eval_mono_lits (stripVal (along axis (selected axis i) k))
      (stripVal (along axis (selected axis j) k)) e hp (by
        intro x hx
        by_cases ha : x.1 = axis
        · rw [replace_other axis x ha _ k 0, replace_other axis x ha _ k 0]
          exact encode3_spec axis K hK _ _ hc x (by simp [K, cover x hx, ha])
        · rw [same_other axis x ha])
    rw [he, he, hk, hl] at hle
    exact (by decide : ¬ true ≤ false) hle
  have h := comparability4 (code 0) (code 1) (code 2) (code 3)
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact noPair 0 1 (by decide) h
  · exact noPair 1 0 (by decide) h
  · exact noPair 0 2 (by decide) h
  · exact noPair 2 0 (by decide) h
  · exact noPair 0 3 (by decide) h
  · exact noPair 3 0 (by decide) h
  · exact noPair 1 2 (by decide) h
  · exact noPair 2 1 (by decide) h
  · exact noPair 1 3 (by decide) h
  · exact noPair 3 1 (by decide) h
  · exact noPair 2 3 (by decide) h
  · exact noPair 3 2 (by decide) h

lemma filter_axis_true (L : List Tag) : L.filter (fun x => x.1 == true) = L.filter (fun x => x.1) := by
  simp

lemma filter_axis_false (L : List Tag) : L.filter (fun x => x.1 == false) = L.filter (fun x => !x.1) := by
  simp

lemma filter_axes (L : List Tag) :
    (L.filter (fun x => x.1 == true)).length + (L.filter (fun x => x.1 == false)).length = L.length := by
  rw [filter_axis_true, filter_axis_false]
  induction L with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, S⟩ := x
    cases b <;> simp <;> omega


abbrev Pt := Fin 5 × Fin 5
abbrev SG := Set Pt × Set Pt × Bool

def start : Set (Set Pt) :=
  {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}

private def stepResult (g : SG) : Set Pt :=
  if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set (Set Pt)) (g : SG) : Set (Set Pt) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = stepResult g}

noncomputable def memPoint (p : Pt) (s : Set Pt) : Bool :=
  @decide (p ∈ s) (Classical.propDecidable _)

lemma memPoint_true (p : Pt) (s : Set Pt) : memPoint p s = true ↔ p ∈ s := by
  simp [memPoint]

private def stepOp (g : SG) : Gate := if g.2.2 then .and else .or

private theorem stepOp_pos (g : SG) : stepOp g = .and ∨ stepOp g = .or := by
  rcases g with ⟨a, b, v⟩
  cases v <;> simp [stepOp]

private theorem stepOp_eval (p : Pt) (g : SG) :
    (stepOp g).eval (memPoint p g.1) (memPoint p g.2.1) = memPoint p (stepResult g) := by
  rcases g with ⟨a, b, v⟩
  apply Bool.eq_iff_iff.mpr
  cases v
  · change (memPoint p a || memPoint p b) = true ↔ memPoint p (a ∪ b) = true
    simp only [Bool.or_eq_true, memPoint_true, Set.mem_union]
  · change (memPoint p a && memPoint p b) = true ↔ memPoint p (a ∩ b) = true
    simp only [Bool.and_eq_true, memPoint_true, Set.mem_inter_iff]

section Substitution

variable {α : Type} [DecidableEq α]

private def replaceLeaves (x a b y : α) : List α := if y = x then [a, b] else [y]

private def replaceExpr (x a b : α) (op : Gate) : BoolExpr α → BoolExpr α
  | .literal y => if y = x then .gate op (.literal a) (.literal b) else .literal y
  | .gate g l r => .gate g (replaceExpr x a b op l) (replaceExpr x a b op r)
  | e => e

private theorem replaceExpr_spec (x a b : α) (op : Gate) (hop : op = .and ∨ op = .or)
    (e : BoolExpr α) (he : pos e) :
    pos (replaceExpr x a b op e) ∧
      lits (replaceExpr x a b op e) = (lits e).flatMap (replaceLeaves x a b) ∧
      (∀ v : α → Bool, op.eval (v a) (v b) = v x →
        (replaceExpr x a b op e).eval v = e.eval v) := by
  induction e with
  | literal y =>
    by_cases hy : y = x
    · subst y
      refine ⟨?_, ?_, ?_⟩
      · simpa [replaceExpr, pos] using hop
      · simp [replaceExpr, replaceLeaves, lits]
      · intro v hv
        simpa [replaceExpr] using hv
    · simp [replaceExpr, replaceLeaves, pos, lits, hy]
  | gate g l r il ir =>
    rcases (show (g = .and ∨ g = .or) ∧ pos l ∧ pos r from he) with ⟨hg, hl, hr⟩
    rcases il hl with ⟨hpl, hll, hel⟩
    rcases ir hr with ⟨hpr, hlr, her⟩
    refine ⟨⟨hg, hpl, hpr⟩, ?_, ?_⟩
    · simp only [replaceExpr, lits, hll, hlr, List.flatMap_append]
    · intro v hv
      simp only [replaceExpr, BoolExpr.eval_gate, hel v hv, her v hv]
  | const _ => exact False.elim he
  | not _ _ => exact False.elim he
  | ite _ _ _ _ _ _ => exact False.elim he

private theorem replaceLeaves_card {x a b : α} {xs : List α} (hx : x ∈ xs) :
    (xs.flatMap (replaceLeaves x a b)).toFinset.card ≤ xs.toFinset.card + 1 := by
  have hsub : (xs.flatMap (replaceLeaves x a b)).toFinset ⊆
      insert a (insert b (xs.toFinset.erase x)) := by
    intro z hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    by_cases h : y = x
    · have hz' : z = a ∨ z = b := by simpa [replaceLeaves, h] using hz
      rcases hz' with rfl | rfl <;> simp
    · have hz' : z = y := by simpa [replaceLeaves, h] using hz
      subst z
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨h, List.mem_toFinset.mpr hy⟩))
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_insert_le a (insert b (xs.toFinset.erase x))
  have h₃ := Finset.card_insert_le b (xs.toFinset.erase x)
  have h₄ := Finset.card_erase_add_one (List.mem_toFinset.mpr hx)
  omega

private theorem replaceLeaves_length {x a b : α} {xs : List α} (hn : xs.Nodup) :
    (xs.flatMap (replaceLeaves x a b)).length = xs.length + (if x ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hn
    by_cases heq : y = x
    · subst y
      simp [replaceLeaves, ih hys, hy]
    · simp [replaceLeaves, ih hys, heq, Ne.symm heq]; omega

end Substitution

section Generation

open scoped Classical

-- Run the sequence backwards on an arbitrary positive expression over the active sets.
private theorem reconstructAux (gs : List SG) (e : BoolExpr (Set Pt))
    (he : pos e) (hm : ∀ s ∈ lits e, s ∈ gs.foldl step start) :
    ∃ f : BoolExpr (Set Pt), pos f ∧ (∀ s ∈ lits f, s ∈ start) ∧
      (∀ p, f.eval (memPoint p) = e.eval (memPoint p)) ∧
      (lits f).toFinset.card ≤ (lits e).toFinset.card + gs.length ∧
      ((lits f).toFinset.card = (lits e).toFinset.card + gs.length →
        (lits e).Nodup → (lits f).Nodup) := by
  induction gs using List.reverseRecOn generalizing e with
  | nil =>
    exact ⟨e, he, hm, fun _ => rfl, by simp, fun _ hn => hn⟩
  | append_singleton gs g ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hm
    let A := gs.foldl step start
    have active {s : Set Pt} (hs : s ∈ step A g) :
        s ∈ A ∨ g.1 ∈ A ∧ g.2.1 ∈ A ∧ s = stepResult g := hs
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases hgo : g.1 ∈ A ∧ g.2.1 ∈ A ∧ stepResult g ∈ lits e
    · obtain ⟨ha, hb, hx⟩ := hgo
      let e' := replaceExpr (stepResult g) g.1 g.2.1 (stepOp g) e
      obtain ⟨hp, hlits, heval⟩ :=
        replaceExpr_spec (stepResult g) g.1 g.2.1 (stepOp g) (stepOp_pos g) e he
      change lits e' = _ at hlits
      have hm' : ∀ s ∈ lits e', s ∈ A := by
        intro s hs
        rw [hlits] at hs
        obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
        by_cases h : y = stepResult g
        · have hs' : s = g.1 ∨ s = g.2.1 := by simpa [replaceLeaves, h] using hs
          rcases hs' with hs' | hs'
          · simpa only [hs'] using ha
          · simpa only [hs'] using hb
        · have hs' : s = y := by simpa [replaceLeaves, h] using hs
          subst s
          rcases active (hm y hy) with hy' | ⟨_, _, hy'⟩
          · exact hy'
          · exact (h hy').elim
      have hcard : (lits e').toFinset.card ≤ (lits e).toFinset.card + 1 := by
        rw [hlits]
        exact replaceLeaves_card hx
      obtain ⟨f, hfp, hfm, hfe, hfc, hfn⟩ := ih e' hp hm'
      refine ⟨f, hfp, hfm, fun p => (hfe p).trans (heval _ (stepOp_eval p g)), by omega, ?_⟩
      intro hmax hn
      apply hfn (by omega)
      have hcardeq : (lits e').toFinset.card = (lits e).toFinset.card + 1 := by omega
      have hlen : (lits e').length = (lits e).length + 1 := by
        rw [hlits, replaceLeaves_length hn, ite_eq_left hx]
      apply Multiset.coe_nodup.mp
      apply Multiset.toFinset_card_eq_card_iff_nodup.mp
      change (lits e').toFinset.card = (lits e').length
      rw [hlen, ← List.toFinset_card_of_nodup hn]
      exact hcardeq
    · have hm' : ∀ s ∈ lits e, s ∈ A := by
        intro s hs
        rcases active (hm s hs) with hs' | ⟨ha, hb, heq⟩
        · exact hs'
        · exact (hgo ⟨ha, hb, heq ▸ hs⟩).elim
      obtain ⟨f, hfp, hfm, hfe, hfc, _⟩ := ih e he hm'
      exact ⟨f, hfp, hfm, hfe, by omega, fun hmax => (show False by omega).elim⟩

theorem reconstruct (gs : List SG) (t : Set Pt) (ht : t ∈ gs.foldl step start) :
    ∃ e : BoolExpr (Set Pt), pos e ∧ (∀ s ∈ lits e, s ∈ start) ∧
      (∀ p, e.eval (memPoint p) = memPoint p t) ∧
      (lits e).toFinset.card ≤ 1 + gs.length ∧
      ((lits e).toFinset.card = 1 + gs.length → (lits e).Nodup) := by
  have hm : ∀ s ∈ lits (BoolExpr.literal t), s ∈ gs.foldl step start := by
    intro s hs
    have heq : s = t := by simpa [lits] using hs
    simpa only [heq] using ht
  obtain ⟨e, hp, hm', he, hc, hn⟩ := reconstructAux gs (BoolExpr.literal t) (by trivial) hm
  have hno : (lits (BoolExpr.literal t)).Nodup := by simp [lits]
  have hone : (lits (BoolExpr.literal t)).toFinset.card = 1 :=
    List.toFinset_card_of_nodup hno
  exact ⟨e, hp, hm', he, by simpa only [hone] using hc,
    fun h => hn (by simpa only [hone] using h) hno⟩

end Generation

private abbrev FFPoint := Fin 5 × Fin 5

private def ffPos : List FFPoint :=
  [(0,0), (0,1), (1,0), (1,2), (2,0), (2,3), (3,0), (3,1), (3,4),
   (4,1), (4,2), (4,3), (4,4)]

private def ffNeg : List FFPoint :=
  [(0,2), (0,3), (0,4), (1,1), (1,3), (1,4), (2,1), (2,2), (2,4),
   (3,2), (3,3), (4,0)]

private theorem ffPos_target : ∀ p ∈ ffPos, target p = true := by decide +kernel
private theorem ffNeg_target : ∀ p ∈ ffNeg, target p = false := by decide +kernel

private def ffKeep (left : Bool) (m : BitVec 4) : BitVec 4 :=
  if left then m else ~~~m

private def ffProj (a b m : BitVec 4) : BitVec 4 := (a &&& ~~~b) &&& m

private def ffSep (R C : Fin 5 → BitVec 4) (mR mC : BitVec 4)
    (left : Bool) (p q : FFPoint) : Bool :=
  !((ffProj (R p.1) (R q.1) (ffKeep left mR) == 0) &&
    (ffProj (C p.2) (C q.2) (ffKeep left mC) == 0))

private def ffPick (meet : Bool) (L : FFPoint → Bool) (p q : FFPoint) : Bool :=
  if meet then !L q else L p

private def ffCheck (R C : Fin 5 → BitVec 4) (mR mC : BitVec 4)
    (meet : Bool) (L : FFPoint → Bool) : Bool :=
  ffPos.all fun p => ffNeg.all fun q => ffSep R C mR mC (ffPick meet L p q) p q

private def ffNeed (row : Bool) (i j : Fin 5) : Bool :=
  (i != j) && !(if row then (i == 0 && j == 3) else (i == 4 && j == 1))

private theorem ffNeed_witness : ∀ (row : Bool) (i j : Fin 5), ffNeed row i j = true →
    ∃ k : Fin 5, along row i k ∈ ffPos ∧ along row j k ∈ ffNeg := by
  intro row i j hn
  cases row <;> fin_cases i <;> fin_cases j <;>
    first | decide +kernel | exact ((by decide : ¬ ffNeed _ _ _ = true) hn).elim

private theorem ffPair_fromCheck (R C : Fin 5 → BitVec 4) (mR mC : BitVec 4)
    (meet : Bool) (L : FFPoint → Bool) (h : ffCheck R C mR mC meet L = true)
    (row : Bool) (i j : Fin 5) (hn : ffNeed row i j = true) :
    (if row then R i else C i) &&& ~~~(if row then R j else C j) ≠ 0 := by
  obtain ⟨k, hp, hq⟩ := ffNeed_witness row i j hn
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ hp) _ hq
  intro hz
  cases row
  · change C i &&& ~~~C j = 0 at hz
    change ffSep R C mR mC (ffPick meet L (k, i) (k, j)) (k, i) (k, j) = true at hh
    simp [ffSep, ffProj, hz] at hh
  · change R i &&& ~~~R j = 0 at hz
    change ffSep R C mR mC (ffPick meet L (i, k) (j, k)) (i, k) (j, k) = true at hh
    simp [ffSep, ffProj, hz] at hh

private def ffPack (f : Nat → Bool) : BitVec 4 :=
  BitVec.ofBoolListLE [f 0, f 1, f 2, f 3]

private theorem ffPack_bit (f : Nat → Bool) {k : Nat} (hk : k < 4) :
    (ffPack f).getLsbD k = f k := by
  rw [ffPack, BitVec.getLsbD_ofBoolListLE]
  interval_cases k <;> rfl

private def ffAxis (b : Bool) (e : BoolExpr Tag) : List Tag :=
  (lits e).filter (fun x => x.1 == b)

private noncomputable def ffCode (xs : List Tag) (i : Fin 5) : BitVec 4 :=
  ffPack fun k => stripVal (i, i) ((xs[k]?).getD (false, ∅))

private def ffMask (xs : List Tag) : BitVec 4 :=
  ffPack fun k => decide (k < xs.length)

private theorem ffCode_at {xs : List Tag} {x : Tag} {k : Nat} (hk : k < 4)
    (hx : xs[k]? = some x) (p : FFPoint) :
    (ffCode xs (if x.1 then p.1 else p.2)).getLsbD k = stripVal p x := by
  rw [ffCode, ffPack_bit _ hk, hx]
  apply Bool.eq_iff_iff.mpr
  cases h : x.1 <;> simp [stripVal, h]

private theorem ffMask_left {xs : List Tag} (h : 0 < xs.length) : ffMask xs ≠ 0 := by
  intro hz
  have hh := congrArg (fun z : BitVec 4 => z.getLsbD 0) hz
  change (ffPack fun k => decide (k < xs.length)).getLsbD 0 = false at hh
  rw [ffPack_bit _ (by decide : (0 : Nat) < 4)] at hh
  simp [h] at hh

private theorem ffMask_right {xs ys : List Tag} (h : 0 < ys.length)
    (ht : (xs ++ ys).length = 4) : ~~~ffMask xs ≠ 0 := by
  have hk : xs.length < 4 := by simp only [List.length_append] at ht; omega
  exact (show ∀ n : Fin 4, ~~~ffPack (fun k => decide (k < n.val)) ≠ 0 by
    decide +kernel) ⟨xs.length, hk⟩

private theorem ffIdx {xs ys : List Tag} {x : Tag} (left : Bool)
    (ht : (xs ++ ys).length = 4) (hx : x ∈ (if left then xs else ys)) :
    ∃ k : Nat, k < 4 ∧ (xs ++ ys)[k]? = some x ∧
      (ffKeep left (ffMask xs)).getLsbD k = true := by
  have ht' : xs.length + ys.length = 4 := by simpa using ht
  cases left with
  | false =>
    change x ∈ ys at hx
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
    have hl : xs.length + k < 4 := by omega
    refine ⟨xs.length + k, hl, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hk, he]
    · have hn : ¬ xs.length + k < xs.length := by omega
      change (~~~ffMask xs).getLsbD (xs.length + k) = true
      rw [BitVec.getLsbD_not]
      change (decide (xs.length + k < 4) && !(ffPack _).getLsbD _) = true
      rw [ffPack_bit _ hl]
      simp [hl, hn]
  | true =>
    change x ∈ xs at hx
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
    have hl : k < 4 := by omega
    refine ⟨k, hl, ?_, ?_⟩
    · rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk, he]
    · simp [ffKeep, ffMask, ffPack_bit _ hl, hk]

private theorem ffProj_mono {a b m : BitVec 4} {k : Nat} (hk : k < 4)
    (hm : m.getLsbD k = true) (h : ffProj a b m = 0) :
    a.getLsbD k ≤ b.getLsbD k := by
  have hh := congrArg (fun z : BitVec 4 => z.getLsbD k) h
  simp [ffProj, hk] at hh
  cases ha : a.getLsbD k <;> cases hb : b.getLsbD k <;> simp_all

private theorem ffChild_mono (l r : BoolExpr Tag) (left : Bool) (p q : FFPoint)
    (hp : pos (if left then l else r))
    (hR : (ffAxis true l ++ ffAxis true r).length = 4)
    (hC : (ffAxis false l ++ ffAxis false r).length = 4)
    (hr : ffProj (ffCode (ffAxis true l ++ ffAxis true r) p.1)
      (ffCode (ffAxis true l ++ ffAxis true r) q.1) (ffKeep left (ffMask (ffAxis true l))) = 0)
    (hc : ffProj (ffCode (ffAxis false l ++ ffAxis false r) p.2)
      (ffCode (ffAxis false l ++ ffAxis false r) q.2) (ffKeep left (ffMask (ffAxis false l))) = 0) :
    (if left then l else r).eval (stripVal p) ≤ (if left then l else r).eval (stripVal q) := by
  apply eval_mono_lits _ _ _ hp
  intro x hx
  let xs := ffAxis x.1 l
  let ys := ffAxis x.1 r
  have hx' : x ∈ (if left then xs else ys) := by
    cases left <;> simpa [xs, ys, ffAxis] using hx
  have hlen : (xs ++ ys).length = 4 := by
    cases hs : x.1
    · simpa [xs, ys, hs] using hC
    · simpa [xs, ys, hs] using hR
  obtain ⟨k, hk, hi, hm⟩ := ffIdx left hlen hx'
  have hproj : ffProj (ffCode (xs ++ ys) (if x.1 then p.1 else p.2))
      (ffCode (xs ++ ys) (if x.1 then q.1 else q.2)) (ffKeep left (ffMask xs)) = 0 := by
    cases hs : x.1
    · simpa [xs, ys, hs] using hc
    · simpa [xs, ys, hs] using hr
  have hh := ffProj_mono hk hm hproj
  simpa only [ffCode_at hk hi p, ffCode_at hk hi q] using hh

private theorem ffLits_nonempty {e : BoolExpr Tag} (hp : pos e) : 0 < (lits e).length := by
  induction e with
  | literal _ => simp [lits]
  | const _ => contradiction
  | not _ _ => contradiction
  | ite _ _ _ _ _ _ => contradiction
  | gate _ _ _ hl _ =>
    have hh := hl hp.2.1
    simp only [lits, List.length_append]
    omega

private theorem ffAxis_nonempty {e : BoolExpr Tag} (hp : pos e) :
    0 < (ffAxis true e).length ∨ 0 < (ffAxis false e).length := by
  have hh := ffLits_nonempty hp
  have hs := filter_axes (lits e)
  change (ffAxis true e).length + (ffAxis false e).length = (lits e).length at hs
  omega

private theorem ffPick_sound (meet a b c d : Bool)
    (hp : (if meet then a && b else a || b) = true)
    (hn : (if meet then c && d else c || d) = false) :
    (if (if meet then !c else a) then a else b) = true ∧
    (if (if meet then !c else a) then c else d) = false := by
  cases meet <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- On a comparison in one row or in one column, only one axis can separate
-- the samples. For each axis, three cells distinguish its possible summaries.
private def ffCoord (row : Bool) (p : FFPoint) : Fin 5 :=
  if row then p.1 else p.2

private def ffMain (meet : Bool) : List FFPoint := if meet then ffNeg else ffPos
private def ffOpp (meet : Bool) : List FFPoint := if meet then ffPos else ffNeg

private def ffChoice (meet : Bool) (L : FFPoint → Bool) (p : FFPoint) : Bool :=
  if meet then !L p else L p

private def ffOppIndices (row meet : Bool) (k : Fin 5) : List (Fin 5) :=
  if meet then
    if row then ![[0,1,2,3], [0,3,4], [1,4], [2,4], [3,4]] k
    else ![[0,1], [0,2], [0,3], [0,1,4], [1,2,3,4]] k
  else
    if row then ![[4], [1,2], [0,2,3], [0,1,3], [0,1,2]] k
    else ![[2,3,4], [1,3,4], [1,2,4], [2,3], [0]] k

private theorem ffOppIndices_spec : ∀ (row meet : Bool) (k i : Fin 5),
    i ∈ ffOppIndices row meet k → along row i k ∈ ffOpp meet := by
  intro row meet k
  cases row <;> cases meet <;> fin_cases k <;> decide +kernel

private def ffSlot (row meet : Bool) (A : Fin 5 → BitVec 4) (m : BitVec 4)
    (s : Bool) (p : FFPoint) : Bool :=
  (ffOppIndices row meet (ffCoord (!row) p)).all fun i =>
      (if meet then ffProj (A i) (A (ffCoord row p)) (ffKeep s m)
       else ffProj (A (ffCoord row p)) (A i) (ffKeep s m)) != 0

private theorem ffSlot_fromCheck (R C : Fin 5 → BitVec 4) (mR mC : BitVec 4)
    (meet : Bool) (L : FFPoint → Bool) (h : ffCheck R C mR mC meet L = true)
    (row : Bool) (p : FFPoint) (hp : p ∈ ffMain meet) :
    ffSlot row meet (if row then R else C) (if row then mR else mC)
      (ffChoice meet L p) p = true := by
  unfold ffSlot
  rw [List.all_eq_true]
  intro i hi
  let q := along row i (ffCoord (!row) p)
  have hq : q ∈ ffOpp meet := ffOppIndices_spec row meet _ i hi
  cases meet <;> cases row
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
    simpa [ffCoord, ffPick, ffSep, ffChoice, ffProj, q, along, bne] using hh
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
    simpa [ffCoord, ffPick, ffSep, ffChoice, ffProj, q, along, bne] using hh
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp h q hq) p hp
    simpa [ffCoord, ffPick, ffSep, ffChoice, ffProj, q, along, bne] using hh
  · have hh := List.all_eq_true.mp (List.all_eq_true.mp h q hq) p hp
    simpa [ffCoord, ffPick, ffSep, ffChoice, ffProj, q, along, bne] using hh

private def ffS0 (meet : Bool) : FFPoint := if meet then (0,4) else (0,0)
private def ffS1 (meet : Bool) : FFPoint := if meet then (0,2) else (0,1)
private def ffS2 (meet : Bool) : FFPoint := if meet then (1,1) else (1,2)

private def ffProbes (row meet : Bool) : List FFPoint :=
  if meet then
    if row then [(1,3), (2,1), (2,2), (4,0)]
    else [(4,0), (2,2), (1,3), (3,3)]
  else
    if row then [(2,3), (3,4), (4,1), (4,2)]
    else [(1,0), (2,3)]

private theorem ffProbes_main : ∀ row meet p, p ∈ ffProbes row meet → p ∈ ffMain meet := by
  intro row meet
  cases row <;> cases meet <;> decide +kernel

private theorem ffS0_main : ∀ meet, ffS0 meet ∈ ffMain meet := by decide +kernel
private theorem ffS1_main : ∀ meet, ffS1 meet ∈ ffMain meet := by decide +kernel
private theorem ffS2_main : ∀ meet, ffS2 meet ∈ ffMain meet := by decide +kernel

private def ffAdmit (row meet : Bool) (A : Fin 5 → BitVec 4) (m : BitVec 4) : Bool :=
  (ffProbes row meet).all fun p => ffSlot row meet A m true p || ffSlot row meet A m false p

private abbrev ffPair (row : Bool) (i j : Fin 5) (a b : Fin 16) : Prop :=
  (ffNeed row i j = true → BitVec.ofFin a &&& ~~~BitVec.ofFin b ≠ (0 : BitVec 4)) ∧
  (ffNeed row j i = true → BitVec.ofFin b &&& ~~~BitVec.ofFin a ≠ (0 : BitVec 4))

private def ffTuple (a b c d e : Fin 16) (i : Fin 5) : BitVec 4 :=
  ![BitVec.ofFin a, BitVec.ofFin b, BitVec.ofFin c, BitVec.ofFin d, BitVec.ofFin e] i

private def ffLow (k : Fin 5) : BitVec 4 := ffPack fun j => decide (j < k.val)

private def ffSummary (row meet : Bool) (k : Fin 5) (x y z : Bool) : Bool :=
  if k == 0 then !x && !y && !z
  else if k == 4 then x && y && z
  else if row != meet then (x == y) && (x != z)
  else (x == z) && (x != y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 3000 in
private theorem ffEnumerate :
    ∀ row meet (a b : Fin 16), ffPair row 0 1 a b →
    ∀ c : Fin 16, (ffPair row 0 2 a c ∧ ffPair row 1 2 b c) →
    ∀ d : Fin 16, (ffPair row 0 3 a d ∧ ffPair row 1 3 b d ∧ ffPair row 2 3 c d) →
    ∀ e : Fin 16, (ffPair row 0 4 a e ∧ ffPair row 1 4 b e ∧ ffPair row 2 4 c e ∧
      ffPair row 3 4 d e) →
    ∀ k : Fin 5, let A := ffTuple a b c d e; let m := ffLow k
      ffAdmit row meet A m = true →
      ∀ x y z : Bool, ffSlot row meet A m x (ffS0 meet) = true →
        ffSlot row meet A m y (ffS1 meet) = true →
        ffSlot row meet A m z (ffS2 meet) = true → ffSummary row meet k x y z = true := by
  intro row meet a
  cases row <;> cases meet <;> fin_cases a <;> decide +kernel

private theorem ffSummaries_incompatible :
    ∀ meet kR kC x y z,
    (ffLow kR ≠ 0 ∨ ffLow kC ≠ 0) → (~~~ffLow kR ≠ 0 ∨ ~~~ffLow kC ≠ 0) →
    ffSummary true meet kR x y z = true → ffSummary false meet kC x y z = true → False := by
  intro meet kR kC
  cases meet <;> fin_cases kR <;> fin_cases kC <;> decide +kernel

private theorem ffAxisSummary (R C : Fin 5 → BitVec 4) (kR kC : Fin 5)
    (meet : Bool) (L : FFPoint → Bool) (h : ffCheck R C (ffLow kR) (ffLow kC) meet L = true)
    (row : Bool) : ffSummary row meet (if row then kR else kC)
      (ffChoice meet L (ffS0 meet)) (ffChoice meet L (ffS1 meet)) (ffChoice meet L (ffS2 meet)) = true := by
  let A := if row then R else C
  let k := if row then kR else kC
  have hk : ffLow k = (if row then ffLow kR else ffLow kC) := by cases row <;> rfl
  have hp (i j : Fin 5) : ffPair row i j (A i).toFin (A j).toFin := by
    unfold ffPair
    constructor <;> intro hn
    · have hh := ffPair_fromCheck R C (ffLow kR) (ffLow kC) meet L h row i j hn
      cases row <;> simpa [A] using hh
    · have hh := ffPair_fromCheck R C (ffLow kR) (ffLow kC) meet L h row j i hn
      cases row <;> simpa [A] using hh
  have hA : ffTuple (A 0).toFin (A 1).toFin (A 2).toFin (A 3).toFin (A 4).toFin = A := by
    funext i
    fin_cases i <;> simp [ffTuple]
  have hh := ffEnumerate row meet _ _ (hp 0 1) _ ⟨hp 0 2, hp 1 2⟩
    _ ⟨hp 0 3, hp 1 3, hp 2 3⟩ _ ⟨hp 0 4, hp 1 4, hp 2 4, hp 3 4⟩ k
  dsimp only at hh
  rw [hA] at hh
  have hs (p : FFPoint) (hm : p ∈ ffMain meet) : ffSlot row meet A (ffLow k) (ffChoice meet L p) p = true := by
    rw [hk]
    exact ffSlot_fromCheck R C (ffLow kR) (ffLow kC) meet L h row p hm
  have ha : ffAdmit row meet A (ffLow k) = true := by
    unfold ffAdmit
    rw [List.all_eq_true]
    intro p hm
    have hh' := hs p (ffProbes_main row meet p hm)
    cases hb : ffChoice meet L p
    · exact Bool.or_eq_true_iff.mpr (Or.inr (hb ▸ hh'))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (hb ▸ hh'))
  exact hh ha _ _ _ (hs _ (ffS0_main meet)) (hs _ (ffS1_main meet)) (hs _ (ffS2_main meet))

private theorem ffChecked (R C : Fin 5 → BitVec 4) (kR kC : Fin 5)
    (meet : Bool) (L : FFPoint → Bool)
    (hl : ffLow kR ≠ 0 ∨ ffLow kC ≠ 0) (hr : ~~~ffLow kR ≠ 0 ∨ ~~~ffLow kC ≠ 0)
    (h : ffCheck R C (ffLow kR) (ffLow kC) meet L = true) : False :=
  ffSummaries_incompatible meet kR kC _ _ _ hl hr
    (ffAxisSummary R C kR kC meet L h true) (ffAxisSummary R C kR kC meet L h false)

private theorem ffGate (meet : Bool) (l r : BoolExpr Tag) (hl : pos l) (hr : pos r)
    (hR : (ffAxis true l ++ ffAxis true r).length = 4)
    (hC : (ffAxis false l ++ ffAxis false r).length = 4)
    (h : ∀ p, (if meet then l.eval (stripVal p) && r.eval (stripVal p)
      else l.eval (stripVal p) || r.eval (stripVal p)) = target p) : False := by
  let R := ffCode (ffAxis true l ++ ffAxis true r)
  let C := ffCode (ffAxis false l ++ ffAxis false r)
  let mR := ffMask (ffAxis true l)
  let mC := ffMask (ffAxis false l)
  let L := fun p => l.eval (stripVal p)
  have hleft : mR ≠ 0 ∨ mC ≠ 0 := (ffAxis_nonempty hl).imp ffMask_left ffMask_left
  have hright : ~~~mR ≠ 0 ∨ ~~~mC ≠ 0 :=
    (ffAxis_nonempty hr).imp (fun hn => ffMask_right hn hR) (fun hn => ffMask_right hn hC)
  let kR : Fin 5 := ⟨(ffAxis true l).length, by simp only [List.length_append] at hR; omega⟩
  let kC : Fin 5 := ⟨(ffAxis false l).length, by simp only [List.length_append] at hC; omega⟩
  apply ffChecked R C kR kC meet L hleft hright
  simp only [ffCheck, List.all_eq_true]
  intro p hp q hq
  let left := ffPick meet L p q
  have hpc : target p = true := ffPos_target p hp
  have hqc : target q = false := ffNeg_target q hq
  obtain ⟨hp', hq'⟩ := ffPick_sound meet _ _ _ _ ((h p).trans hpc) ((h q).trans hqc)
  change ffSep R C mR mC left p q = true
  cases hs : ffSep R C mR mC left p q with
  | true => rfl
  | false =>
    have hs' : ((ffProj (R p.1) (R q.1) (ffKeep left mR) == 0) &&
        (ffProj (C p.2) (C q.2) (ffKeep left mC) == 0)) = true := by
      simpa only [ffSep, Bool.not_eq_false'] using hs
    obtain ⟨hsR, hsC⟩ := Bool.and_eq_true_iff.mp hs'
    have hpchild : pos (if left then l else r) := by cases left <;> simp [hl, hr]
    have hmono := ffChild_mono l r left p q hpchild hR hC (beq_iff_eq.mp hsR) (beq_iff_eq.mp hsC)
    have hpl : (if left then l.eval (stripVal p) else r.eval (stripVal p)) = true := hp'
    have hql : (if left then l.eval (stripVal q) else r.eval (stripVal q)) = false := hq'
    exfalso
    by_cases hside : left = true
    · rw [ite_eq_left hside] at hpl hql hmono
      rw [hpl, hql] at hmono
      exact (by decide : ¬ true ≤ false) hmono
    · rw [ite_eq_right hside] at hpl hql hmono
      rw [hpl, hql] at hmono
      exact (by decide : ¬ true ≤ false) hmono

theorem no_formula (e : BoolExpr Tag) (hp : pos e)
    (hrow : ((lits e).filter (fun x => x.1)).length = 4)
    (hcol : ((lits e).filter (fun x => !x.1)).length = 4)
    (h : ∀ p, e.eval (stripVal p) = target p) : False := by
  cases e with
  | literal x => cases hx : x.1 <;> simp [lits, hx] at hrow
  | const _ => exact hp
  | not _ => exact hp
  | ite _ _ _ => exact hp
  | gate g l r =>
    obtain ⟨hg, hl, hr⟩ := hp
    have hR : (ffAxis true l ++ ffAxis true r).length = 4 := by
      simpa only [ffAxis, lits, List.filter_append, filter_axis_true] using hrow
    have hC : (ffAxis false l ++ ffAxis false r).length = 4 := by
      simpa only [ffAxis, lits, List.filter_append, filter_axis_false] using hcol
    rcases hg with rfl | rfl
    · exact ffGate true l r hl hr hR hC h
    · exact ffGate false l r hl hr hR hC h

def tagSet (x : Tag) : Set Pt := {p | if x.1 then p.1 ∈ x.2 else p.2 ∈ x.2}

lemma exists_tag (s : Set Pt) (hs : s ∈ start) : ∃ x : Tag, s = tagSet x := by
  change (∃ a : Set (Fin 5), s = {p : Pt | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), s = {p : Pt | p.2 ∈ a}) at hs
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := hs
  · exact ⟨(true, a), by simpa [tagSet] using ha⟩
  · exact ⟨(false, a), by simpa [tagSet] using ha⟩

noncomputable def tagOf (s : Set Pt) : Tag := by
  classical
  exact if h : ∃ x : Tag, s = tagSet x then Classical.choose h else (true, ∅)

lemma tagOf_spec (s : Set Pt) (hs : s ∈ start) : s = tagSet (tagOf s) := by
  classical
  unfold tagOf
  rw [dite_eq_left (exists_tag s hs)]
  exact Classical.choose_spec (exists_tag s hs)

lemma stripVal_eq_memPoint (x : Tag) (p : Pt) : stripVal p x = memPoint p (tagSet x) := by
  classical
  obtain ⟨b, a⟩ := x
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [stripVal, tagSet, memPoint_true]

lemma generation_impossible (gs : List SG) (hs : gs.length ≤ 7)
    (ht : {p : Pt | target p = true} ∈ gs.foldl step start) : False := by
  classical
  obtain ⟨e, hp, hv, he, hbound, heq⟩ := reconstruct gs _ ht
  let f := liftExpr tagOf e
  have hpos : pos f := (pos_liftExpr _ _).mpr hp
  have hval (p : Pt) : f.eval (stripVal p) = target p := by
    change (liftExpr tagOf e).eval _ = _
    rw [eval_liftExpr, eval_congr_lits _ (memPoint p) e ?_, he]
    · apply Bool.eq_iff_iff.mpr
      simp only [memPoint_true, Set.mem_ofPred_eq]
    · intro x hx
      rw [stripVal_eq_memPoint, ← tagOf_spec x (hv x hx)]
  let L := (lits e).toFinset.toList.map tagOf
  have hL : L.length = (lits e).toFinset.card := by simp [L, Finset.length_toList]
  have hcover : ∀ x ∈ lits f, x ∈ L := by
    intro x hx
    change x ∈ lits (liftExpr tagOf e) at hx
    rw [lits_liftExpr] at hx
    obtain ⟨s, hse, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (List.mem_toFinset.mpr hse), rfl⟩
  have hrow := axis_lower L f hpos hcover hval true
  have hcol := axis_lower L f hpos hcover hval false
  have hadd := filter_axes L
  have hcard : (lits e).toFinset.card = 1 + gs.length := by omega
  have hnodup := heq hcard
  have hflen : (lits f).length = 8 := by
    change (lits (liftExpr tagOf e)).length = 8
    rw [lits_liftExpr, List.length_map, ← List.toFinset_card_of_nodup hnodup]
    omega
  have hfr := axis_lower (lits f) f hpos (fun _ h => h) hval true
  have hfc := axis_lower (lits f) f hpos (fun _ h => h) hval false
  have hfs := filter_axes (lits f)
  have hr : ((lits f).filter (fun x => x.1)).length = 4 := by
    rw [← filter_axis_true]; omega
  have hc : ((lits f).filter (fun x => !x.1)).length = 4 := by
    rw [← filter_axis_false]; omega
  exact no_formula f hpos hr hc hval

end PEqualNP.Outside.L_meta_61521


theorem PEqualNP.Outside.L_meta_61521 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 7 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 32089251 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hsize, hgen⟩
  exact PEqualNP.Outside.L_meta_61521.generation_impossible gs hsize hgen
