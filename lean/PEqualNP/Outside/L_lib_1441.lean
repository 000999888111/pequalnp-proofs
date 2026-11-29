import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1441_aux

open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket (notCount)

noncomputable def conj {α : Type*} (f g : α → Bool) : α → Bool := fun d => f d && g d
noncomputable def disj {α : Type*} (f g : α → Bool) : α → Bool := fun d => f d || g d
noncomputable def inv {α : Type*} (f : α → Bool) : α → Bool := fun d => !(f d)

def WVal {α : Type*} (x : α → List Bool) (gs : List Gate) (p : Nat) : α → Bool :=
  fun d => ((Circuit.mk gs 0).wires (x d)).getD p false

noncomputable def Built {α : Type*} (x : α → List Bool) (N p b : Nat) (S : Set (α → Bool)) : Prop :=
  (∀ d, (x d).length = N) ∧ ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧ ReadsBack N ⟨gs,0⟩ ∧
    gs.length - notCount ⟨gs,0⟩ ≤ p ∧ notCount ⟨gs,0⟩ ≤ b ∧
    ∀ f ∈ S, ∃ i < N+gs.length, WVal x gs i = f

private theorem wirelen (gs : List Gate) (u : List Bool) :
    ((Circuit.mk gs 0).wires u).length = u.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simpa [Circuit.wires, List.foldl_append, Nat.add_assoc] using congrArg Nat.succ ih

private theorem old {α : Type*} (x : α → List Bool) {N : Nat} (hlen : ∀ d, (x d).length=N)
    (gs : List Gate) (g : Gate) {i} (hi : i < N+gs.length) :
    WVal x (gs++[g]) i = WVal x gs i := by
  funext d
  have len := wirelen gs (x d)
  rw [hlen] at len
  simp only [WVal, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (((Circuit.mk gs 0).wires (x d)) ++ [_]).getD i false = _
  exact List.getD_append _ _ _ _ (by omega)

private theorem fresh {α : Type*} (x : α → List Bool) {N : Nat} (hlen : ∀ d, (x d).length=N)
    (gs : List Gate) (g : Gate) (d : α) :
    WVal x (gs++[g]) (N+gs.length) d = g.op.eval (g.inputs.map fun i => WVal x gs i d) := by
  have len := wirelen gs (x d)
  rw [hlen] at len
  simp only [WVal, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (((Circuit.mk gs 0).wires (x d)) ++ [_]).getD (N+gs.length) false = _
  rw [← len, List.getD_append_right _ _ _ _ (le_refl _)]
  simp

private theorem extendBack {N : Nat} (gs : List Gate) (g : Gate) (h : ReadsBack N ⟨gs,0⟩)
    (ok : ∀ i ∈ g.inputs, i < N+gs.length) : ReadsBack N ⟨gs++[g],0⟩ := by
  intro j hj p hp
  simp only [List.length_append,List.length_singleton] at hj
  by_cases hj' : j < gs.length
  · apply h j hj' p
    simpa only [gateAt,List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j = gs.length := by omega
    apply ok
    simpa [gateAt,List.getD_append_right _ _ _ _ (le_refl _)] using hp

section Compiler
variable {α : Type*} {x : α → List Bool} {N p b : Nat} {S : Set (α → Bool)}

theorem Built.start (hlen : ∀ d, (x d).length = N) :
    Built x N 0 0 {f | ∃ i < N, f = fun d => (x d).getD i false} := by
  refine ⟨hlen, [], by simp [FanInTwo], by simp [ReadsBack], by simp, by simp [notCount], ?_⟩
  rintro f ⟨i, hi, rfl⟩
  exact ⟨i, by simpa using hi, rfl⟩

theorem Built.relax {P B : Nat} {T : Set (α → Bool)} (H : Built x N p b S)
    (hp : p ≤ P) (hb : b ≤ B) (hst : T ⊆ S) : Built x N P B T := by
  obtain ⟨hlen, gs, fan, back, pc, nc, sig⟩ := H
  exact ⟨hlen, gs, fan, back, pc.trans hp, nc.trans hb, fun u hu => sig u (hst hu)⟩

private theorem Built.push (H : Built x N p b S) (op : GateOp) (arity : Nat)
    (allowed : op = .and ∨ op = .or ∨ op = .not) (ha : arity ≤ 2)
    (fs : List (α → Bool)) (hfs : fs.length = arity) (hf : ∀ f ∈ fs, f ∈ S) :
    Built x N (p + if op = .not then 0 else 1) (b + if op = .not then 1 else 0)
      (insert (fun d => op.eval (fs.map fun f => f d)) S) := by
  obtain ⟨hlen, gs, fan, back, pc, nc, sig⟩ := H
  have choose (f : α → Bool) (h : f ∈ fs) := sig f (hf f h)
  let is := fs.attach.map (fun f => (choose f.val f.property).choose)
  let g : Gate := ⟨op, is⟩
  have hcount : notCount ⟨gs++[g],0⟩ = notCount ⟨gs,0⟩ + (if op = .not then 1 else 0) := by
    by_cases h : op = .not <;> simp [notCount, List.filter_append, g, h]
  have hnc : notCount ⟨gs,0⟩ ≤ gs.length := List.length_filter_le _ _
  refine ⟨hlen, gs++[g], ?_, ?_, ?_, by rw [hcount]; exact Nat.add_le_add_right nc _, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact fan j hj
    · obtain rfl := List.mem_singleton.mp hj
      exact ⟨allowed, by simpa [g, is, hfs] using ha⟩
  · apply extendBack _ _ back
    intro i hi
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hi
    exact (choose f.val f.property).choose_spec.1
  · rw [hcount]
    simp only [List.length_append, List.length_singleton]
    split <;> omega
  · intro f hm
    rcases Set.mem_insert_iff.mp hm with rfl | hm
    · refine ⟨N+gs.length, by simp, ?_⟩
      funext d
      rw [fresh _ hlen]
      congr 1
      change is.map (fun i => WVal x gs i d) = _
      simp only [is, List.map_map]
      calc
        _ = fs.attach.map (fun f => f.val d) := by
          apply List.map_congr_left
          intro f _
          exact congrFun (choose f.val f.property).choose_spec.2 d
        _ = _ := List.attach_map_val (f := fun f : α → Bool => f d)
    · obtain ⟨i, hi, he⟩ := sig f hm
      exact ⟨i, by simp; omega, (old x hlen gs g hi).trans he⟩

theorem Built.andGate {f g : α → Bool} (H : Built x N p b S) (hf : f ∈ S) (hg : g ∈ S) :
    Built x N (p+1) b (insert (conj f g) S) := by
  change Built x N (p+1) b (insert (fun d => f d && g d) S)
  simpa [GateOp.eval] using H.push .and 2 (Or.inl rfl) (by decide) [f,g] rfl (by simp [hf,hg])

theorem Built.orGate {f g : α → Bool} (H : Built x N p b S) (hf : f ∈ S) (hg : g ∈ S) :
    Built x N (p+1) b (insert (disj f g) S) := by
  change Built x N (p+1) b (insert (fun d => f d || g d) S)
  simpa [GateOp.eval] using H.push .or 2 (Or.inr (Or.inl rfl)) (by decide) [f,g] rfl (by simp [hf,hg])

theorem Built.notGate {f : α → Bool} (H : Built x N p b S) (hf : f ∈ S) :
    Built x N p (b+1) (insert (inv f) S) := by
  change Built x N p (b+1) (insert (fun d => !f d) S)
  simpa [GateOp.eval] using H.push .not 1 (Or.inr (Or.inr rfl)) (by decide) [f] rfl (by simpa)

theorem boolOfIff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q := by
  cases hP : decide P <;> cases hQ : decide Q <;> simp_all

noncomputable def Grow (x : α → List Bool) (N p b : Nat) (S : Set (α → Bool))
    (c : Nat) (f : α → Bool) := ∃ T, Built x N (p+c) b T ∧ S ⊆ T ∧ f ∈ T

theorem batch {ι : Type*} (s : Finset ι) (F : ι → α → Bool) (c : Nat) (H : Built x N p b S)
    (make : ∀ {P T}, Built x N P b T → S ⊆ T → ∀ a ∈ s, Grow x N P b T c (F a)) :
    ∃ T, Built x N (p+s.card*c) b T ∧ S⊆T ∧ ∀ a∈s, F a∈T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simp⟩
  | @insert a s fr ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T,by simpa [Finset.card_insert_of_notMem fr,Nat.add_mul,Nat.add_assoc] using hT,sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type*} (s : Finset ι) (F : ι → α → Bool) (H : Built x N p b S)
    (unit : (fun _ => true)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x N p b S s.card (fun j => decide (∀ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type*} (s : Finset ι) (F : ι → α → Bool) (H : Built x N p b S)
    (unit : (fun _ => false)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x N p b S s.card (fun j => decide (∃ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]

end Compiler

private abbrev Allowed (g : Gate) : Prop :=
  g.op = .and ∨ g.op = .or ∨ g.op = .not
private def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def bitOrder (x y : List Bool) : Prop :=
  x.length = y.length ∧ ∀ i, x.getD i false ≤ y.getD i false

private theorem bool_order (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem bool_digit (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private theorem digit_order {a b : Bool} (ab : a ≤ b) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all [bool_order]

private theorem digit_inj {a b : Bool} (eq : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem order_append {x y : List Bool} (ordered : bitOrder x y) {a b : Bool} (ab : a ≤ b) :
    bitOrder (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [ordered.1], ?_⟩
  intro i
  rcases lt_trichotomy i x.length with lt | eq | gt
  · have ly : i < y.length := ordered.1 ▸ lt
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt,
      List.getElem?_append_left ly] using ordered.2 i
  · subst i
    simpa [List.getD_eq_getElem?_getD, ordered.1] using ab
  · have noneX : (x ++ [a]).length ≤ i := by simp; omega
    have noneY : (y ++ [b]).length ≤ i := by simp [← ordered.1]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none noneX, List.getElem?_eq_none noneY]

private def incoming (g : Gate) (w : List Bool) : List Bool :=
  g.inputs.map (fun i => w.getD i false)

private def outputBit (g : Gate) (w : List Bool) : Bool := g.op.eval (incoming g w)

private def firstBit (g : Gate) (w : List Bool) : Bool := (incoming g w).headD false

private theorem first_order (g : Gate) {x y : List Bool} (ordered : bitOrder x y) :
    firstBit g x ≤ firstBit g y := by
  unfold firstBit incoming
  cases g.inputs with
  | nil => simp
  | cons i _ => exact ordered.2 i

private theorem and_order {g : Gate} (op : g.op = .and) {x y : List Bool} (ordered : bitOrder x y) :
    outputBit g x ≤ outputBit g y := by
  apply (bool_order _ _).mpr
  intro on
  simp only [outputBit, op, GateOp.eval, List.all_eq_true] at on ⊢
  intro v hm
  obtain ⟨i, here, rfl⟩ := List.mem_map.mp hm
  exact (bool_order _ _).mp (ordered.2 i) (on _ (List.mem_map.mpr ⟨i, here, rfl⟩))

private theorem or_order {g : Gate} (op : g.op = .or) {x y : List Bool} (ordered : bitOrder x y) :
    outputBit g x ≤ outputBit g y := by
  apply (bool_order _ _).mpr
  intro on
  simp only [outputBit, op, GateOp.eval, List.any_eq_true] at on ⊢
  obtain ⟨v, hm, active⟩ := on
  obtain ⟨i, here, rfl⟩ := List.mem_map.mp hm
  exact ⟨_, List.mem_map.mpr ⟨i, here, rfl⟩, (bool_order _ _).mp (ordered.2 i) active⟩

private def inverting (g : Gate) : Bool :=
  match g.op with | .not => true | _ => false

private def advance (s : List Bool × ℕ) (g : Gate) : List Bool × ℕ :=
  (s.1 ++ [outputBit g s.1], if inverting g then 2 * s.2 + (firstBit g s.1).toNat else s.2)

private def consistent (s t : List Bool × ℕ) : Prop :=
  s.2 ≤ t.2 ∧ (s.2 = t.2 → bitOrder s.1 t.1)

private theorem advance_consistent {s t : List Bool × ℕ} {g : Gate} (allowed : Allowed g)
    (before : consistent s t) : consistent (advance s g) (advance t g) := by
  by_cases strict : s.2 < t.2
  · have increase : (advance s g).2 < (advance t g).2 := by
      by_cases neg : inverting g = true
      · simp only [advance, neg, ite_true]
        have bit := bool_digit (firstBit g s.1)
        omega
      · simpa [advance, neg] using strict
    exact ⟨increase.le, fun eq => (increase.ne eq).elim⟩
  have eq : s.2 = t.2 := Nat.le_antisymm before.1 (Nat.le_of_not_gt strict)
  have ordered := before.2 eq
  rcases allowed with op | op | op
  · simp only [consistent, advance, inverting, op, Bool.false_eq_true, ite_false]
    exact ⟨before.1, fun _ => order_append ordered (and_order op ordered)⟩
  · simp only [consistent, advance, inverting, op, Bool.false_eq_true, ite_false]
    exact ⟨before.1, fun _ => order_append ordered (or_order op ordered)⟩
  · simp only [consistent, advance, inverting, op, ite_true]
    have order := digit_order (first_order g ordered)
    refine ⟨by omega, ?_⟩
    intro next
    have sameDigit : (firstBit g s.1).toNat = (firstBit g t.1).toNat := by omega
    have sameBit := digit_inj sameDigit
    apply order_append ordered
    simp only [outputBit, op, GateOp.eval]
    change (!firstBit g s.1) ≤ (!firstBit g t.1)
    rw [sameBit]

private def negCount (gs : List Gate) : ℕ := (gs.filter inverting).length

private theorem negCount_spec (C : Circuit) : negCount C.gates = notCount C := by
  classical
  unfold negCount notCount
  congr 2
  funext g
  cases h : g.op <;> simp [inverting, h]

private theorem run_consistent (gs : List Gate) (allowed : ∀ g ∈ gs, Allowed g)
    {s t : List Bool × ℕ} (before : consistent s t) :
    consistent (gs.foldl advance s) (gs.foldl advance t) := by
  induction gs generalizing s t with
  | nil => exact before
  | cons g rest ih =>
    exact ih (fun k hm => allowed k (List.mem_cons_of_mem _ hm))
      (advance_consistent (allowed g (List.mem_cons_self ..)) before)

private theorem run_bounded (gs : List Gate) (s : List Bool × ℕ) (d : ℕ) (bound : s.2 < 2 ^ d) :
    (gs.foldl advance s).2 < 2 ^ (d + negCount gs) := by
  induction gs generalizing s d with
  | nil => simpa [negCount] using bound
  | cons g rest ih =>
    by_cases neg : inverting g = true
    · have raises : (advance s g).2 < 2 ^ (d + 1) := by
        simp only [advance, neg, ite_true, Nat.pow_succ]
        have digit := bool_digit (firstBit g s.1)
        omega
      have next := ih (advance s g) (d + 1) raises
      simpa [negCount, neg, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next
    · have same : (advance s g).2 < 2 ^ d := by simpa [advance, neg] using bound
      simpa [negCount, neg] using ih (advance s g) d same

private theorem run_wires (gs : List Gate) (s : List Bool × ℕ) :
    (gs.foldl advance s).1 = gs.foldl gateStep s.1 := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih => exact ih (advance s g)

private def grade (C : Circuit) (x : List Bool) : ℕ := (C.gates.foldl advance (x, 0)).2

private theorem grade_bound (C : Circuit) (x : List Bool) : grade C x < 2 ^ (notCount C) := by
  simpa [grade, negCount_spec] using run_bounded C.gates (x, 0) 0 (by change 0 < (1 : ℕ); decide)
private theorem grade_order {C : Circuit} (basis : FanInTwo C) {x y : List Bool} (xy : bitOrder x y) :
    grade C x ≤ grade C y ∧ (grade C x = grade C y → ∀ i, (C.wires x).getD i false ≤ (C.wires y).getD i false) := by
  have allowed (g) (mem : g ∈ C.gates) : Allowed g := by
    simpa [Allowed] using (basis g mem).1
  have initial : consistent (x, 0) (y, 0) := ⟨le_rfl, fun _ => xy⟩
  have result := run_consistent C.gates allowed initial
  refine ⟨result.1, ?_⟩
  intro eq
  have order := (result.2 eq).2
  rw [run_wires, run_wires] at order
  exact order

noncomputable def bits {r : Nat} (X : Finset (Fin r)) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun j : Fin r => decide (j ∈ X))
private theorem bits_getD {r : Nat} (Y : Finset (Fin r)) (j : Fin r) :
    (bits Y).getD j.val false = decide (j ∈ Y) := by
  simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some]
  first | rfl | exact Bool.eq_iff_iff.mpr (by simp)

private theorem bits_order {r : Nat} {Y T : Finset (Fin r)} (h : Y ⊆ T) :
    bitOrder (bits Y ++ [false,true]) (bits T ++ [false,true]) := by
  refine ⟨by simp [bits], fun q => ?_⟩
  by_cases hq : q < r
  · rw [List.getD_append _ _ _ _ (by simpa [bits] using hq),
      List.getD_append _ _ _ _ (by simpa [bits] using hq)]
    change (bits Y).getD (⟨q,hq⟩ : Fin r).val false ≤ (bits T).getD (⟨q,hq⟩ : Fin r).val false
    rw [bits_getD, bits_getD, bool_order]
    simpa using (fun hm : (⟨q,hq⟩ : Fin r) ∈ Y => h hm)
  · rw [List.getD_append_right _ _ _ _ (by simpa [bits] using Nat.le_of_not_gt hq),
      List.getD_append_right _ _ _ _ (by simpa [bits] using Nat.le_of_not_gt hq)]
    simp [bits]

namespace RankDecoder

private theorem one {α : Type*} {x : α → List Bool} {N p nb b : Nat}
    {S : Set (α → Bool)} {R : α → Nat} (H : Built x N p nb S)
    (ht : (fun _ => true) ∈ S) (hR : ∀ d, R d < 1) :
    ∃ T, Built x N (p + 16 * (1 + 1)^2) (nb + b) T ∧ S ⊆ T ∧
      ∀ i : Nat, i < 1 → (fun d => decide (R d = i)) ∈ T := by
  refine ⟨S, H.relax (by omega) (by omega) (fun _ h => h), fun _ h => h, ?_⟩
  intro i hi
  have eq : (fun d => decide (R d = i)) = (fun _ => true) := by
    funext d
    have : R d = i := by have := hR d; omega
    simp [this]
  rw [eq]
  exact ht

theorem decode {α : Type*} {x : α → List Bool} {N p nb b K : Nat}
    {S : Set (α → Bool)} {R : α → Nat} (H : Built x N p nb S)
    (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hR : ∀ d, R d < K) (hK : 0 < K) (hpow : K ≤ 2^b)
    (threshold : ∀ i : Nat, i < K → (fun d => decide (i ≤ R d)) ∈ S) :
    ∃ T, Built x N (p + 16 * (K + 1)^2) (nb + b) T ∧ S ⊆ T ∧
      ∀ i : Nat, i < K → (fun d => decide (R d = i)) ∈ T := by
  classical
  induction b generalizing p nb K S R with
  | zero =>
    have : K = 1 := by simp at hpow; omega
    subst K
    exact one H ht hR
  | succ b ih =>
    by_cases small : K = 1
    · subst K
      exact one H ht hR
    let h := (K + 1) / 2
    have hh : 0 < h := by dsimp [h]; omega
    have hlt : h < K := by dsimp [h]; omega
    have hsplit : K ≤ 2 * h := by dsimp [h]; omega
    have hhpow : h ≤ 2^b := by rw [pow_succ] at hpow; dsimp [h]; omega
    let U : Nat → α → Bool := fun i d => decide (i ≤ R d)
    let Q : α → Nat := fun d => if R d < h then R d else R d - h
    have qbound (d : α) : Q d < h := by
      have hd := hR d
      dsimp [Q]
      split <;> omega
    have uget (i : Nat) : U i ∈ S := by
      by_cases hi : i < K
      · exact threshold i hi
      · have eq : U i = (fun _ => false) := by
          funext d
          have hn : ¬ i ≤ R d := by have := hR d; omega
          simp [U, hn]
        rw [eq]
        exact hf
    let S₀ := insert (inv (U h)) S
    have H₀ : Built x N p (nb + 1) S₀ := H.notGate (uget h)
    have s₀ : S ⊆ S₀ := Set.subset_insert _ _
    have lower₀ : inv (U h) ∈ S₀ := Set.mem_insert _ _
    have foldStep {P : Nat} {V : Set (α → Bool)} (HV : Built x N P (nb + 1) V)
        (sV : S₀ ⊆ V) (i : Nat) (_ : i ∈ Finset.range h) :
        Grow x N P (nb + 1) V 2 (fun d => decide (i ≤ Q d)) := by
      let g := disj (inv (U h)) (U (h + i))
      have Hg : Built x N (P + 1) (nb + 1) (insert g V) :=
        HV.orGate (sV lower₀) (sV (s₀ (uget (h + i))))
      have vsub : V ⊆ insert g V := Set.subset_insert _ _
      have Hf := Hg.andGate (vsub (sV (s₀ (uget i)))) (Set.mem_insert g V)
      have f_eq : conj (U i) g = (fun d => decide (i ≤ Q d)) := by
        funext d
        by_cases hd : R d < h
        · have hn : ¬ h ≤ R d := by omega
          simp [conj, g, disj, inv, U, Q, hd, hn]
        · have hu : h ≤ R d := by omega
          have ieq : (h + i ≤ R d) ↔ (i ≤ R d - h) := by omega
          by_cases hi : i ≤ R d
          · simp [conj, g, disj, inv, U, Q, hd, hu, hi, ieq]
          · have hnot : ¬ i ≤ R d - h := by omega
            simp [conj, U, Q, hd, hi, hnot]
      refine ⟨_, Hf, vsub.trans (Set.subset_insert _ _), ?_⟩
      rw [← f_eq]
      exact Set.mem_insert _ _
    obtain ⟨A, HA, sA, getA⟩ := batch (Finset.range h)
      (fun i d => decide (i ≤ Q d)) 2 H₀ foldStep
    obtain ⟨C, HC, sC, getC⟩ := ih HA (sA (s₀ ht)) (sA (s₀ hf)) qbound hh hhpow
      (fun i hi => getA i (Finset.mem_range.mpr hi))
    have exactStep {P : Nat} {V : Set (α → Bool)}
        (HV : Built x N P (nb + 1 + b) V) (sV : C ⊆ V)
        (i : Nat) (hi : i ∈ Finset.range K) :
        Grow x N P (nb + 1 + b) V 1 (fun d => decide (R d = i)) := by
      have hiK := Finset.mem_range.mp hi
      let j := if i < h then i else i - h
      let flag := if i < h then inv (U h) else U h
      have hj : j < h := by dsimp [j]; split <;> omega
      have hflag : flag ∈ V := by
        by_cases il : i < h
        · simpa only [flag, if_pos il] using sV (sC (sA lower₀))
        · simpa only [flag, if_neg il] using sV (sC (sA (s₀ (uget h))))
      have HM := HV.andGate (sV (getC j hj)) hflag
      have eq : conj (fun d => decide (Q d = j)) flag = (fun d => decide (R d = i)) := by
        funext d
        by_cases il : i < h <;> by_cases dl : R d < h
        · have dn : ¬ h ≤ R d := by omega
          simp [conj, flag, inv, U, Q, j, il, dl, dn]
        · have du : h ≤ R d := by omega
          have ne : R d ≠ i := by omega
          simp [conj, flag, inv, U, il, du, ne]
        · have dn : ¬ h ≤ R d := by omega
          have ne : R d ≠ i := by omega
          simp [conj, flag, U, il, dn, ne]
        · have du : h ≤ R d := by omega
          have eq' : (R d - h = i - h) ↔ R d = i := by omega
          simp [conj, flag, U, Q, j, il, dl, du, eq']
      refine ⟨_, HM, Set.subset_insert _ _, ?_⟩
      rw [← eq]
      exact Set.mem_insert _ _
    obtain ⟨T, HT, sT, getT⟩ := batch (Finset.range K)
      (fun i d => decide (R d = i)) 1 HC exactStep
    refine ⟨T, HT.relax ?_ (by omega) (fun _ m => m),
      s₀.trans (sA.trans (sC.trans sT)), fun i hi => getT i (Finset.mem_range.mpr hi)⟩
    simp only [Finset.card_range, Nat.mul_one]
    have hs : (h + 1)^2 ≤ K^2 := by
      have le : h + 1 ≤ K := by omega
      simpa only [pow_two] using Nat.mul_le_mul le le
    nlinarith

end RankDecoder

private theorem already {α : Type*} {x : α → List Bool} {N p b : Nat} {S : Set (α → Bool)}
    (H : Built x N p b S) {f : α → Bool} (hf : f ∈ S) (cost : Nat) : Grow x N p b S cost f :=
  ⟨S, H.relax (by omega) le_rfl (by intro g hg; exact hg), (by intro g hg; exact hg), hf⟩

private theorem appendAnd {α : Type*} {x : α → List Bool} {N p b : Nat} {S : Set (α → Bool)}
    (H : Built x N p b S) {f g : α → Bool} (hf : f ∈ S) (hg : g ∈ S) :
    Grow x N p b S 1 (conj f g) :=
  ⟨_, H.andGate hf hg, Set.subset_insert _ _, Set.mem_insert _ _⟩

private theorem appendOr {α : Type*} {x : α → List Bool} {N p b : Nat} {S : Set (α → Bool)}
    (H : Built x N p b S) {f g : α → Bool} (hf : f ∈ S) (hg : g ∈ S) :
    Grow x N p b S 1 (disj f g) :=
  ⟨_, H.orGate hf hg, Set.subset_insert _ _, Set.mem_insert _ _⟩

private theorem flatten_ofFn_length {α : Type} {k m : ℕ} (f : Fin k → List α)
    (hlen : ∀ i : Fin k, (f i).length = m) :
    (List.ofFn f).flatten.length = k * m := by
  rw [List.length_flatten, List.map_ofFn]
  have hconst : (List.length ∘ f) = fun _ => m := funext hlen
  rw [hconst, List.ofFn_const, List.sum_replicate, smul_eq_mul]

private theorem flatten_ofFn_getElem {α : Type} {k m : ℕ} (f : Fin k → List α)
    (hlen : ∀ i : Fin k, (f i).length = m) (i : Fin k) (r : ℕ) (hr : r < m) :
    ((List.ofFn f).flatten)[i.val * m + r]'(by
      rw [flatten_ofFn_length f hlen]
      have : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at this; omega) =
    (f i)[r]'(by rw [hlen i]; exact hr) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem_append_left (by rw [hlen 0]; exact hr)]
    | succ i' =>
      simp only [List.ofFn_succ, List.flatten_cons, Fin.val_succ, Nat.add_mul, Nat.one_mul]
      have h1 : m ≤ i'.val * m + m + r := by omega
      rw [List.getElem_append_right (by rw [hlen 0]; exact h1)]
      have heq : i'.val * m + m + r - (f 0).length = i'.val * m + r := by rw [hlen 0]; omega
      simp only [heq]
      exact ih (fun j => f j.succ) (fun j => hlen j.succ) i'

private def InputSet {α : Type*} (x : α → List Bool) (N : Nat) : Set (α → Bool) :=
  {f | ∃ i < N, f = fun d => (x d).getD i false}

private theorem input_mem {α : Type*} {x : α → List Bool} {N i : Nat} {f : α → Bool}
    (hi : i < N) (eq : ∀ d, (x d).getD i false = f d) : f ∈ InputSet x N :=
  ⟨i,hi,(funext eq).symm⟩
private theorem val_or_const {α : Type*} {S : Set (α → Bool)}
    (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S) (v : Bool) : (fun _ => v) ∈ S := by
  cases v <;> assumption

private theorem suffix_const {α : Type*} {w : α → List Bool} {n : Nat} (L : ∀ d, (w d).length = n) :
    (fun _ => false) ∈ InputSet (fun d => w d ++ [false,true]) (n+2) ∧
    (fun _ => true) ∈ InputSet (fun d => w d ++ [false,true]) (n+2) := by
  constructor
  · apply input_mem (i := n) (by omega)
    intro d; simp [List.getD_append_right _ _ _ _ (show (w d).length ≤ n by rw [L]),L]
  · apply input_mem (i := n+1) (by omega)
    intro d; simp [List.getD_append_right _ _ _ _ (show (w d).length ≤ n+1 by rw [L]; omega),L]

def Valid (n : Nat) (D : Circuit) : Prop :=
  FanInTwo D ∧ ReadsBack (n+2) D ∧ D.output < n+2+D.size

inductive St {k t : Nat} (req : Finset (Fin k) → Fin t → Bool → Prop) :
    Finset (Fin k) → Nat → Option (Fin t) → Prop
  | zero (W : Finset (Fin k)) : St req W 0 none
  | up {Y W : Finset (Fin k)} {L : Nat} {o : Option (Fin t)} : St req Y L o → Y ⊆ W → St req W L o
  | here {W : Finset (Fin k)} {L : Nat} {j : Fin t} :
      St req W L none → req W j true → St req W L (some j)
  | fall {W : Finset (Fin k)} {L : Nat} {j : Fin t} :
      St req W L (some j) → req W j false → St req W (L+1) none

section Sem
variable {k t : Nat} {req : Finset (Fin k) → Fin t → Bool → Prop}

theorem St.bound (φ : Finset (Fin k) → Nat) (o : Fin t → Finset (Fin k) → Bool)
    (mono : ∀ Y W, Y ⊆ W → φ Y ≤ φ W)
    (same : ∀ Y W j, Y ⊆ W → φ Y = φ W → o j Y = true → o j W = true)
    (sound : ∀ W j v, req W j v → o j W = v) {W : Finset (Fin k)} {L : Nat} {oo : Option (Fin t)}
    (h : St req W L oo) : L ≤ φ W ∧ ∀ j, oo = some j → L < φ W ∨ o j W = true := by
  induction h with
  | zero W => exact ⟨Nat.zero_le _, fun j h => by cases h⟩
  | @up Y W L o' _ sub ih =>
    obtain ⟨h1,h2⟩ := ih
    refine ⟨h1.trans (mono _ _ sub), fun j hj => ?_⟩
    rcases h2 j hj with lt | on
    · exact Or.inl (lt_of_lt_of_le lt (mono _ _ sub))
    · rcases (mono _ _ sub).lt_or_eq with lt | eq
      · exact Or.inl (lt_of_le_of_lt h1 lt)
      · exact Or.inr (same _ _ _ sub eq on)
  | @here W L j _ hr ih =>
    exact ⟨ih.1, fun j' hj => by cases hj; exact Or.inr (sound _ _ _ hr)⟩
  | @fall W L j _ hr ih =>
    rcases ih.2 j rfl with lt | on
    · exact ⟨lt, fun j' hj => by cases hj⟩
    · rw [sound _ _ _ hr] at on; cases on

theorem St.lower {W : Finset (Fin k)} {L : Nat} {oo : Option (Fin t)} (h : St req W L oo) :
    ∀ L' ≤ L, St req W L' none := by
  induction h with
  | zero W =>
    intro L' hL
    obtain rfl : L' = 0 := by omega
    exact St.zero W
  | @up Y W L o' _ sub ih => exact fun L' hL => St.up (ih L' hL) sub
  | @here W L j _ _ ih => exact ih
  | @fall W L j hp hr ih =>
    intro L' hL
    by_cases e : L' = L+1
    · subst e; exact St.fall hp hr
    · exact ih L' (by omega)

def Base (req : Finset (Fin k) → Fin t → Bool → Prop) (W : Finset (Fin k)) (L : Nat) :
    Option (Fin t) → Prop
  | none => L = 0 ∨ ∃ L' j, L = L'+1 ∧ St req W L' (some j) ∧ req W j false
  | some j => St req W L none ∧ req W j true

theorem St.step {W : Finset (Fin k)} {L : Nat} {oo : Option (Fin t)} (h : St req W L oo) :
    (∃ l ∈ W, St req (W.erase l) L oo) ∨ Base req W L oo := by
  induction h with
  | zero W => exact Or.inr (show (0:Nat) = 0 ∨ _ from Or.inl rfl)
  | @up Y W L o' h sub ih =>
    by_cases e : Y = W
    · subst e; exact ih
    · obtain ⟨l, hlW, hlY⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne sub e)
      refine Or.inl ⟨l, hlW, St.up h (fun z hz => Finset.mem_erase.mpr ⟨?_, sub hz⟩)⟩
      rintro rfl; exact hlY hz
  | @here W L j h hr _ => exact Or.inr (show St req W L none ∧ req W j true from ⟨h, hr⟩)
  | @fall W L j h hr _ =>
    exact Or.inr (show L+1 = 0 ∨ ∃ L' j', L+1 = L'+1 ∧ St req W L' (some j') ∧ req W j' false from
      Or.inr ⟨L, j, rfl, h, hr⟩)

theorem lev_succ {W : Finset (Fin k)} {L : Nat} :
    St req W (L+1) none ↔
      (∃ l ∈ W, St req (W.erase l) (L+1) none) ∨ ∃ j, St req W L (some j) ∧ req W j false := by
  constructor
  · intro h
    rcases h.step with h | h
    · exact Or.inl h
    · rcases (show L+1 = 0 ∨ ∃ L' j, L+1 = L'+1 ∧ St req W L' (some j) ∧ req W j false from h) with
        h | ⟨L', j, e, h1, h2⟩
      · omega
      · obtain rfl : L' = L := by omega
        exact Or.inr ⟨j, h1, h2⟩
  · rintro (⟨l, _, h⟩ | ⟨j, h1, h2⟩)
    · exact St.up h (Finset.erase_subset _ _)
    · exact St.fall h1 h2

theorem pend_iff {W : Finset (Fin k)} {L : Nat} {j : Fin t} :
    St req W L (some j) ↔
      (∃ l ∈ W, St req (W.erase l) L (some j)) ∨ (St req W L none ∧ req W j true) := by
  constructor
  · intro h
    rcases h.step with h | h
    · exact Or.inl h
    · exact Or.inr (show St req W L none ∧ req W j true from h)
  · rintro (⟨l, _, h⟩ | ⟨h1, h2⟩)
    · exact St.up h (Finset.erase_subset _ _)
    · exact St.here h1 h2

noncomputable def rk (K : Nat) (Pr : Nat → Prop) : Nat := ((Finset.range K).filter Pr).sup id

theorem rk_lt {K : Nat} {Pr : Nat → Prop} (hK : 0 < K) : rk K Pr < K := by
  have h : rk K Pr ≤ K-1 := Finset.sup_le (fun i hi => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    dsimp; omega)
  omega

theorem le_rk {K i : Nat} {Q : Finset (Fin k)} (hi : i < K) :
    i ≤ rk K (fun L => St req Q L none) ↔ St req Q i none := by
  constructor
  · intro h
    by_cases iz : i = 0
    · subst iz; exact St.zero Q
    obtain ⟨L, hL, le⟩ := (Finset.le_sup_iff (show (⊥ : Nat) < i by
      change 0 < i; omega)).mp h
    exact St.lower (Finset.mem_filter.mp hL).2 i le
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)

theorem rk_correct {K : Nat} {Q : Finset (Fin k)} (hK : 0 < K) (ok : ¬ ∃ W, St req W K none)
    {j : Fin t} {v : Bool} (hr : req Q j v) :
    (St req Q (rk K (fun L => St req Q L none)) (some j) ↔ v = true) := by
  obtain ⟨R, hR⟩ : ∃ R, R = rk K (fun L => St req Q L none) := ⟨_, rfl⟩
  rw [← hR]
  have lt : R < K := hR ▸ rk_lt hK
  have le : ∀ i < K, (i ≤ R ↔ St req Q i none) := fun i hi => hR ▸ le_rk hi
  have base := (le R lt).mp le_rfl
  cases v
  · simp only [Bool.false_eq_true, iff_false]
    intro hp
    have nx := St.fall hp hr
    by_cases top : R + 1 = K
    · exact ok ⟨Q, top ▸ nx⟩
    · have := (le (R+1) (by omega)).mpr nx
      omega
  · simp only [iff_true]
    exact St.here base hr

end Sem

section Stages
variable {α : Type*} {x : α → List Bool} {N : Nat}

theorem batchP {p b : Nat} {S : Set (α → Bool)} {ι : Type*} (s : Finset ι)
    (Q : ι → Set (α → Bool) → Prop) (mono : ∀ a U V, U ⊆ V → Q a U → Q a V) (c : Nat)
    (H : Built x N p b S)
    (make : ∀ {P T}, Built x N P b T → S ⊆ T → ∀ a ∈ s, ∃ U, Built x N (P+c) b U ∧ T ⊆ U ∧ Q a U) :
    ∃ T, Built x N (p+s.card*c) b T ∧ S ⊆ T ∧ ∀ a ∈ s, Q a T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simpa using H, Set.Subset.rfl, by simp⟩
  | @insert a s fr ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T, by simpa [Finset.card_insert_of_notMem fr, Nat.add_mul, Nat.add_assoc] using hT,
      sub.trans ut, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hh
    · exact hit
    · exact mono _ _ _ ut (allU _ hh)

theorem Grow.weaken {p b c c' : Nat} {S : Set (α → Bool)} {f : α → Bool}
    (g : Grow x N p b S c f) (h : c ≤ c') : Grow x N p b S c' f := by
  obtain ⟨T, hT, s, m⟩ := g
  exact ⟨T, hT.relax (by omega) le_rfl (fun _ h => h), s, m⟩

theorem Grow.congr {p b c : Nat} {S : Set (α → Bool)} {f g : α → Bool}
    (G : Grow x N p b S c f) (h : ∀ d, f d = g d) : Grow x N p b S c g := by
  obtain ⟨T, hT, s, m⟩ := G
  exact ⟨T, hT, s, (funext h) ▸ m⟩

theorem mem_of_eq {f g : α → Bool} {T : Set (α → Bool)} (m : f ∈ T) (h : ∀ d, f d = g d) : g ∈ T :=
  (funext h) ▸ m

theorem card_words (k : Nat) : (Finset.univ : Finset (Finset (Fin k))).card = 2^k := by
  simp [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

theorem card_le_k {k : Nat} (W : Finset (Fin k)) : W.card ≤ k := by
  simpa using W.card_le_univ

def Rq {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool) (d : α) :
    Finset (Fin k) → Fin t → Bool → Prop := fun W j v => ρ W j v d = true

noncomputable def levF {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (W : Finset (Fin k)) (L : Nat) : α → Bool := fun d => decide (St (Rq ρ d) W L none)

noncomputable def pendF {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (W : Finset (Fin k)) (L : Nat) (j : Fin t) : α → Bool :=
  fun d => decide (St (Rq ρ d) W L (some j))

theorem lev_zero {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool) (W : Finset (Fin k)) :
    levF ρ W 0 = fun _ => true := by
  funext d; exact decide_eq_true (St.zero W)

theorem pend_eq {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool) (W : Finset (Fin k))
    (L : Nat) (j : Fin t) :
    pendF ρ W L j = disj (fun d => decide (∃ l ∈ W, pendF ρ (W.erase l) L j d = true))
      (conj (levF ρ W L) (ρ W j true)) := by
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [disj, conj, pendF, levF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact pend_iff

theorem lev_eq {k t : Nat} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool) (W : Finset (Fin k))
    (L : Nat) :
    levF ρ W (L+1) = disj (fun d => decide (∃ l ∈ W, levF ρ (W.erase l) (L+1) d = true))
      (fun d => decide (∃ j ∈ (Finset.univ : Finset (Fin t)),
        conj (pendF ρ W L j) (ρ W j false) d = true)) := by
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [disj, conj, pendF, levF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_univ, true_and]
  exact lev_succ

def wcost (k t : Nat) : Nat := (k+4)*t+k+1

theorem word_build {k t K p b : Nat} {S : Set (α → Bool)} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (H : Built x N p b S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hρ : ∀ W j v, ρ W j v ∈ S) (W : Finset (Fin k))
    (pre : ∀ l ∈ W, ∀ L ≤ K, levF ρ (W.erase l) L ∈ S ∧ ∀ j, pendF ρ (W.erase l) L j ∈ S) :
    ∀ L ≤ K, ∃ T, Built x N (p + (L+1)*wcost k t) b T ∧ S ⊆ T ∧
      ∀ L' ≤ L, levF ρ W L' ∈ T ∧ ∀ j, pendF ρ W L' j ∈ T := by
  have hW := card_le_k W
  have pends : ∀ {P V} L, L ≤ K → Built x N P b V → S ⊆ V → levF ρ W L ∈ V →
      ∃ U, Built x N (P + t*(k+2)) b U ∧ V ⊆ U ∧ ∀ j, pendF ρ W L j ∈ U := by
    intro P V L hL HV sV lv
    obtain ⟨U, hU, sU, gU⟩ := batch (Finset.univ : Finset (Fin t)) (fun j => pendF ρ W L j) (k+2) HV
      (fun {P' T} HT sT j _ => by
        obtain ⟨T1, h1, s1, m1⟩ := anyFold W (fun l => pendF ρ (W.erase l) L j) HT (sT (sV hf))
          (fun l hl => sT (sV ((pre l hl L hL).2 j)))
        obtain ⟨T2, h2, s2, m2⟩ := appendAnd h1 (s1 (sT lv)) (s1 (sT (sV (hρ W j true))))
        obtain ⟨T3, h3, s3, m3⟩ := appendOr h2 (s2 m1) m2
        refine ⟨T3, h3.relax (by omega) le_rfl (fun _ h => h), s1.trans (s2.trans s3), ?_⟩
        exact mem_of_eq m3 (fun d => by
          apply Bool.eq_iff_iff.mpr
          simp only [disj, conj, pendF, levF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact pend_iff.symm))
    refine ⟨U, hU.relax (by simp) le_rfl (fun _ h => h), sU, fun j => gU j (Finset.mem_univ _)⟩
  intro L
  induction L with
  | zero =>
    intro _
    obtain ⟨U, hU, sU, gU⟩ := pends 0 (Nat.zero_le _) H Set.Subset.rfl (by rw [lev_zero]; exact ht)
    refine ⟨U, hU.relax (by simp only [wcost]; nlinarith) le_rfl (fun _ h => h), sU, fun L' hL' => ?_⟩
    obtain rfl : L' = 0 := by omega
    exact ⟨sU (by rw [lev_zero]; exact ht), gU⟩
  | succ L ih =>
    intro hL
    obtain ⟨T, hT, sT, gT⟩ := ih (by omega)
    obtain ⟨T1, h1, s1, g1⟩ := batch (Finset.univ : Finset (Fin t))
      (fun j => conj (pendF ρ W L j) (ρ W j false)) 1 hT
      (fun {P' V} HV sV j _ => appendAnd HV (sV ((gT L le_rfl).2 j)) (sV (sT (hρ W j false))))
    obtain ⟨T2, h2, s2, m2⟩ := anyFold (Finset.univ : Finset (Fin t))
      (fun j => conj (pendF ρ W L j) (ρ W j false)) h1 (s1 (sT hf)) g1
    obtain ⟨T3, h3, s3, m3⟩ := anyFold W (fun l => levF ρ (W.erase l) (L+1)) h2 (s2 (s1 (sT hf)))
      (fun l hl => s2 (s1 (sT (pre l hl (L+1) hL).1)))
    obtain ⟨T4, h4, s4, m4⟩ := appendOr h3 m3 (s3 m2)
    have lv : levF ρ W (L+1) ∈ T4 := mem_of_eq m4 (fun d => by
      apply Bool.eq_iff_iff.mpr
      simp only [disj, conj, pendF, levF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_univ, true_and]
      exact lev_succ.symm)
    obtain ⟨U, hU, sU, gU⟩ := pends (L+1) hL h4 (sT.trans (s1.trans (s2.trans (s3.trans s4)))) lv
    refine ⟨U, hU.relax ?_ le_rfl (fun _ h => h),
      sT.trans (s1.trans (s2.trans (s3.trans (s4.trans sU)))), ?_⟩
    · simp only [Finset.card_univ, Fintype.card_fin, Nat.mul_one, wcost]
      nlinarith
    · intro L' hL'
      by_cases e : L' = L+1
      · subst e; exact ⟨sU lv, gU⟩
      · have q := gT L' (by omega)
        have sub := s1.trans (s2.trans (s3.trans (s4.trans sU)))
        exact ⟨sub q.1, fun j => sub (q.2 j)⟩

theorem dp_build {k t K p b : Nat} {S : Set (α → Bool)} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (H : Built x N p b S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hρ : ∀ W j v, ρ W j v ∈ S) :
    ∃ T, Built x N (p + 2^k*((K+1)*wcost k t)) b T ∧ S ⊆ T ∧
      ∀ W, ∀ L ≤ K, levF ρ W L ∈ T ∧ ∀ j, pendF ρ W L j ∈ T := by
  have lvl : ∀ c, ∃ T, Built x N (p + (Finset.univ.filter (fun W : Finset (Fin k) => W.card < c)).card *
      ((K+1)*wcost k t)) b T ∧ S ⊆ T ∧
      ∀ W : Finset (Fin k), W.card < c → ∀ L ≤ K, levF ρ W L ∈ T ∧ ∀ j, pendF ρ W L j ∈ T := by
    intro c
    induction c with
    | zero => exact ⟨S, by simpa using H, Set.Subset.rfl, fun W h => absurd h (Nat.not_lt_zero _)⟩
    | succ c ih =>
      obtain ⟨T, hT, sT, gT⟩ := ih
      have sub : Finset.univ.filter (fun W : Finset (Fin k) => W.card < c) ⊆
          Finset.univ.filter (fun W : Finset (Fin k) => W.card < c+1) := by
        intro W h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        omega
      obtain ⟨U, hU, sU, gU⟩ := batchP (Finset.univ.filter (fun W : Finset (Fin k) => W.card < c+1) \
          Finset.univ.filter (fun W : Finset (Fin k) => W.card < c))
        (fun W U => ∀ L ≤ K, levF ρ W L ∈ U ∧ ∀ j, pendF ρ W L j ∈ U)
        (fun a U V h q L hL => ⟨h (q L hL).1, fun j => h ((q L hL).2 j)⟩) ((K+1)*wcost k t) hT
        (fun {P V} HV sV W hW => by
          have hc : W.card = c := by
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hW
            omega
          obtain ⟨U, hU, sU, gU⟩ := word_build (K := K) ρ HV (sV (sT ht)) (sV (sT hf))
            (fun W j v => sV (sT (hρ W j v))) W
            (fun l hl L hL => by
              have hlt : (W.erase l).card < c := by
                rw [Finset.card_erase_of_mem hl]
                have := Finset.card_pos.mpr ⟨l, hl⟩
                omega
              exact ⟨sV ((gT _ hlt L hL).1), fun j => sV ((gT _ hlt L hL).2 j)⟩) K le_rfl
          exact ⟨U, hU, sU, fun L hL => gU L hL⟩)
      refine ⟨U, hU.relax ?_ le_rfl (fun _ h => h), sT.trans sU, fun W hW L hL => ?_⟩
      · have := Finset.card_sdiff_add_card_eq_card sub
        rw [← this]; nlinarith
      · by_cases h0 : W.card < c
        · exact ⟨sU (gT W h0 L hL).1, fun j => sU ((gT W h0 L hL).2 j)⟩
        · exact gU W (by
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega) L hL
  obtain ⟨T, hT, sT, gT⟩ := lvl (k+1)
  have cnt : (Finset.univ.filter (fun W : Finset (Fin k) => W.card < k+1)).card ≤ 2^k :=
    (Finset.card_filter_le _ _).trans (card_words k).le
  refine ⟨T, hT.relax (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) _) le_rfl (fun _ h => h), sT,
    fun W L hL => gT W (by have := card_le_k W; omega) L hL⟩

end Stages

section Query
variable {α : Type*} {x : α → List Bool} {N : Nat}

abbrev Wide {m k : Nat} (Pos Neg : Fin m → Finset (Fin k)) (a f : Fin m → Nat) (i : Fin m)
    (Y : Finset (Fin k)) : Prop :=
  (Pos i \ Y).card ≤ a i ∧ (Neg i ∩ Y).card ≤ f i

abbrev ReqE {m k t : Nat} (Pos Neg : Fin m → Finset (Fin k)) (a f : Fin m → Nat)
    (E : Fin m → Fin t → Bool → Bool) : Finset (Fin k) → Fin t → Bool → Prop :=
  fun W j v => ∃ i, Wide Pos Neg a f i W ∧ E i j v = true

noncomputable def rhoF {m k t : Nat} (Pos Neg : Fin m → Finset (Fin k)) (a f : Fin m → Nat)
    (Eof : α → Fin m → Fin t → Bool → Bool) (W : Finset (Fin k)) (j : Fin t) (v : Bool) : α → Bool :=
  fun d => decide (ReqE Pos Neg a f (Eof d) W j v)

theorem rq_rho {m k t : Nat} (Pos Neg : Fin m → Finset (Fin k)) (a f : Fin m → Nat)
    (Eof : α → Fin m → Fin t → Bool → Bool) (d : α) :
    Rq (rhoF Pos Neg a f Eof) d = ReqE Pos Neg a f (Eof d) := by
  funext W j v
  simp [Rq, rhoF]

theorem rho_build {m k t p b : Nat} {S : Set (α → Bool)} (Pos Neg : Fin m → Finset (Fin k))
    (a f : Fin m → Nat) (Eof : α → Fin m → Fin t → Bool → Bool)
    (H : Built x N p b S) (hf : (fun _ => false) ∈ S) (hE : ∀ i j v, (fun d => Eof d i j v) ∈ S) :
    ∃ T, Built x N (p + 2^k*(t*2)*m) b T ∧ S ⊆ T ∧ ∀ W j v, rhoF Pos Neg a f Eof W j v ∈ T := by
  obtain ⟨T, hT, sT, gT⟩ := batch (Finset.univ : Finset (Finset (Fin k) × Fin t × Bool))
    (fun q => rhoF Pos Neg a f Eof q.1 q.2.1 q.2.2) m H
    (fun {P V} HV sV q _ => by
      have g := anyFold (Finset.univ.filter (fun i => Wide Pos Neg a f i q.1))
        (fun i d => Eof d i q.2.1 q.2.2) HV (sV hf) (fun i _ => sV (hE _ _ _))
      have g' := g.congr (g := rhoF Pos Neg a f Eof q.1 q.2.1 q.2.2) (fun d => by
        apply Bool.eq_iff_iff.mpr; simp [rhoF, ReqE])
      exact g'.weaken ((Finset.card_filter_le _ _).trans (by simp)))
  refine ⟨T, hT.relax (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
    Fintype.card_fin, Nat.mul_assoc]) le_rfl (fun _ h => h), sT, fun W j v => gT (W,j,v) (Finset.mem_univ _)⟩

theorem fail_build {k t K p b : Nat} {S : Set (α → Bool)} (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (H : Built x N p b S) (hf : (fun _ => false) ∈ S) (hl : ∀ W, levF ρ W K ∈ S) :
    Grow x N p b S (2^k) (fun d => decide (∃ W, St (Rq ρ d) W K none)) := by
  have g := anyFold (Finset.univ : Finset (Finset (Fin k))) (fun W => levF ρ W K) H hf (fun W _ => hl W)
  rw [card_words] at g
  exact g.congr (fun d => by apply Bool.eq_iff_iff.mpr; simp [levF])

noncomputable def outF {k t : Nat} (K : Nat) (ρ : Finset (Fin k) → Fin t → Bool → α → Bool)
    (Q : α → Finset (Fin k)) (j : Fin t) : α → Bool :=
  fun d => decide (St (Rq ρ d) (Q d) (rk K (fun L => St (Rq ρ d) (Q d) L none)) (some j))

def qcost (k t K : Nat) : Nat := 2^k*k + K*(2*2^k) + (K*t)*(2*2^k) + 16*(K+1)^2 + t*(2*K)

theorem query_build {k t K p nb b : Nat} {S : Set (α → Bool)}
    (ρ : Finset (Fin k) → Fin t → Bool → α → Bool) (Q : α → Finset (Fin k))
    (H : Built x N p nb S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hq : ∀ l, (fun d => decide (l ∈ Q d)) ∈ S)
    (hall : ∀ W, ∀ L ≤ K, levF ρ W L ∈ S ∧ ∀ j, pendF ρ W L j ∈ S)
    (hK : 0 < K) (hpow : K ≤ 2^b) :
    ∃ T, Built x N (p + qcost k t K) (nb + b) T ∧ S ⊆ T ∧ ∀ j, outF K ρ Q j ∈ T := by

  let dom : Finset (Fin k) → α → Bool := fun W d => decide (W ⊆ Q d)
  obtain ⟨T1, h1, s1, g1⟩ := batch (Finset.univ : Finset (Finset (Fin k))) dom k H
    (fun {P V} HV sV W _ => by
      have g := allFold W (fun l => fun d => decide (l ∈ Q d)) HV (sV ht) (fun l _ => sV (hq l))
      have g' := g.congr (g := dom W) (fun d => by
        apply Bool.eq_iff_iff.mpr; simp [dom, Finset.subset_iff])
      exact g'.weaken (card_le_k W))

  have lift : ∀ (F : Finset (Fin k) → α → Bool) (G : α → Bool),
      (∀ d, G d = true ↔ ∃ W, F W d = true ∧ W ⊆ Q d) →
      ∀ {P V}, Built x N P nb V → T1 ⊆ V → (∀ W, F W ∈ V) → Grow x N P nb V (2*2^k) G := by
    intro F G hG P V HV sV hF
    obtain ⟨U, hU, sU, gU⟩ := batch (Finset.univ : Finset (Finset (Fin k)))
      (fun W => conj (F W) (dom W)) 1 HV
      (fun {P' V'} HV' sV' W _ => appendAnd HV' (sV' (hF W)) (sV' (sV (g1 W (Finset.mem_univ _)))))
    obtain ⟨U2, hU2, sU2, gU2⟩ := anyFold (Finset.univ : Finset (Finset (Fin k)))
      (fun W => conj (F W) (dom W)) hU (sU (sV (s1 hf))) gU
    refine ⟨U2, hU2.relax (by rw [card_words]; omega) le_rfl (fun _ h => h), sU.trans sU2, ?_⟩
    refine mem_of_eq gU2 (fun d => ?_)
    apply Bool.eq_iff_iff.mpr
    rw [hG d]
    simp [conj, dom]
  have lev_up : ∀ (d : α) L, St (Rq ρ d) (Q d) L none ↔ ∃ W, St (Rq ρ d) W L none ∧ W ⊆ Q d :=
    fun d L => ⟨fun h => ⟨Q d, h, le_rfl⟩, fun ⟨W, h, s⟩ => St.up h s⟩
  have pend_up : ∀ (d : α) L j, St (Rq ρ d) (Q d) L (some j) ↔
      ∃ W, St (Rq ρ d) W L (some j) ∧ W ⊆ Q d :=
    fun d L j => ⟨fun h => ⟨Q d, h, le_rfl⟩, fun ⟨W, h, s⟩ => St.up h s⟩
  let qL : Nat → α → Bool := fun L d => decide (St (Rq ρ d) (Q d) L none)
  let qP : Nat × Fin t → α → Bool := fun q d => decide (St (Rq ρ d) (Q d) q.1 (some q.2))
  obtain ⟨T2, h2, s2, g2⟩ := batch (Finset.range K) qL (2*2^k) h1
    (fun {P V} HV sV L hL => lift (fun W => levF ρ W L) (qL L)
      (fun d => by simp only [qL, levF, decide_eq_true_eq]; exact lev_up d L) HV sV
      (fun W => sV (s1 (hall W L (by have := Finset.mem_range.mp hL; omega)).1)))
  obtain ⟨T3, h3, s3, g3⟩ := batch (Finset.range K ×ˢ (Finset.univ : Finset (Fin t))) qP (2*2^k) h2
    (fun {P V} HV sV q hq' => lift (fun W => pendF ρ W q.1 q.2) (qP q)
      (fun d => by simp only [qP, pendF, decide_eq_true_eq]; exact pend_up d q.1 q.2) HV (s2.trans sV)
      (fun W => sV (s2 (s1 ((hall W q.1 (by
        have := Finset.mem_range.mp (Finset.mem_product.mp hq').1; omega)).2 q.2)))))
  let R : α → Nat := fun d => rk K (fun L => St (Rq ρ d) (Q d) L none)
  obtain ⟨T4, h4, s4, g4⟩ := RankDecoder.decode (R := R) h3 (s3 (s2 (s1 ht))) (s3 (s2 (s1 hf)))
    (fun d => rk_lt hK) hK hpow (fun i hi => by
      have e : (fun d => decide (i ≤ R d)) = qL i := by
        funext d
        exact Bool.eq_iff_iff.mpr (by simp only [qL, R, decide_eq_true_eq]; exact le_rk hi)
      rw [e]; exact s3 (g2 i (Finset.mem_range.mpr hi)))
  obtain ⟨T5, h5, s5, g5⟩ := batch (Finset.univ : Finset (Fin t)) (outF K ρ Q) (2*K) h4
    (fun {P V} HV sV j _ => by
      obtain ⟨U, hU, sU, gU⟩ := batch (Finset.range K)
        (fun L => conj (fun d => decide (R d = L)) (qP (L, j))) 1 HV
        (fun {P' V'} HV' sV' L hL => appendAnd HV' (sV' (sV (g4 L (Finset.mem_range.mp hL))))
          (sV' (sV (s4 (g3 (L, j) (Finset.mem_product.mpr ⟨hL, Finset.mem_univ _⟩))))))
      obtain ⟨U2, hU2, sU2, gU2⟩ := anyFold (Finset.range K)
        (fun L => conj (fun d => decide (R d = L)) (qP (L, j))) hU
        (sU (sV (s4 (s3 (s2 (s1 hf)))))) gU
      refine ⟨U2, hU2.relax (by simp only [Finset.card_range]; omega) le_rfl (fun _ h => h),
        sU.trans sU2, ?_⟩
      refine mem_of_eq gU2 (fun d => ?_)
      apply Bool.eq_iff_iff.mpr
      simp only [outF, conj, qP, decide_eq_true_eq, Bool.and_eq_true, Finset.mem_range]
      constructor
      · rintro ⟨L, _, e, h⟩; rw [← e] at h; exact h
      · intro h; exact ⟨R d, rk_lt hK, rfl, h⟩)
  refine ⟨T5, h5.relax ?_ le_rfl (fun _ h => h), s1.trans (s2.trans (s3.trans (s4.trans s5))),
    fun j => g5 j (Finset.mem_univ _)⟩
  simp only [Finset.card_range, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Fintype.card_finset, qcost]
  omega

end Query

section Codes
variable {m r k : Nat}

noncomputable def enc (A : Fin m → Finset (Fin r)) (Pos : Fin m → Finset (Fin k))
    (X : Finset (Fin r)) : Finset (Fin k) :=
  Finset.univ.filter (fun l => ∃ i, l ∈ Pos i ∧ A i ⊆ X)

noncomputable def dec (A : Fin m → Finset (Fin r)) (Pos : Fin m → Finset (Fin k)) (a : Fin m → Nat)
    (Y : Finset (Fin k)) : Finset (Fin r) :=
  Finset.univ.filter (fun z => ∃ i, z ∈ A i ∧ (Pos i \ Y).card ≤ a i)

abbrev Cover (A B : Fin m → Finset (Fin r)) (a f : Fin m → Nat) (Pos Neg : Fin m → Finset (Fin k)) :
    Prop :=
  ∀ i j, (A i ⊆ B j → Disjoint (Pos i) (Neg j)) ∧ (¬ A i ⊆ B j → a i+f j < ((Pos i) ∩ (Neg j)).card)

theorem enc_wide {A B : Fin m → Finset (Fin r)} {a f : Fin m → Nat} {Pos Neg : Fin m → Finset (Fin k)}
    (cov : Cover A B a f Pos Neg) {i : Fin m} {X : Finset (Fin r)} (lo : A i ⊆ X) (hi : X ⊆ B i) :
    Wide Pos Neg a f i (enc A Pos X) := by
  have hp : Pos i \ enc A Pos X = ∅ := by
    ext l; simp [enc]; intro h; exact ⟨i, h, lo⟩
  have hn : Neg i ∩ enc A Pos X = ∅ := by
    ext l
    simp only [enc, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and, not_exists]
    intro hl i' hp' ha
    exact Finset.disjoint_left.mp ((cov i' i).1 (ha.trans hi)) hp' hl
  exact ⟨by rw [hp]; simp, by rw [hn]; simp⟩

theorem dec_box {A B : Fin m → Finset (Fin r)} {a f : Fin m → Nat} {Pos Neg : Fin m → Finset (Fin k)}
    (cov : Cover A B a f Pos Neg) {i : Fin m} {Y : Finset (Fin k)} (w : Wide Pos Neg a f i Y) :
    A i ⊆ dec A Pos a Y ∧ dec A Pos a Y ⊆ B i := by
  constructor
  · intro z hz; simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hz, w.1⟩
  · intro z hz
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨i', hz, lost⟩ := hz
    by_cases h : A i' ⊆ B i
    · exact h hz
    · exfalso
      have big := (cov i' i).2 h
      have sub : Pos i' ∩ Neg i ⊆ (Pos i' \ Y) ∪ (Neg i ∩ Y) := by
        intro l hl
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hl
        by_cases hy : l ∈ Y
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hy⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hy⟩)
      have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have := w.2
      omega

theorem dec_mono {A : Fin m → Finset (Fin r)} {Pos : Fin m → Finset (Fin k)} {a : Fin m → Nat}
    {Y W : Finset (Fin k)} (s : Y ⊆ W) : dec A Pos a Y ⊆ dec A Pos a W := by
  intro z hz
  simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  obtain ⟨i, hz, lost⟩ := hz
  exact ⟨i, hz, (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) s)).trans lost⟩

end Codes

section Engine
variable {α : Type*} {x : α → List Bool} {N : Nat}

theorem enc_build {m r k p b : Nat} {S : Set (α → Bool)} (A : Fin m → Finset (Fin r))
    (Pos : Fin m → Finset (Fin k)) (Xof : α → Finset (Fin r))
    (H : Built x N p b S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hX : ∀ z, (fun d => decide (z ∈ Xof d)) ∈ S) :
    ∃ T, Built x N (p + m*r + k*m) b T ∧ S ⊆ T ∧
      ∀ l, (fun d => decide (l ∈ enc A Pos (Xof d))) ∈ T := by
  let box : Fin m → α → Bool := fun i d => decide (A i ⊆ Xof d)
  obtain ⟨T1, h1, s1, g1⟩ := batch (Finset.univ : Finset (Fin m)) box r H
    (fun {P V} HV sV i _ => by
      have g := allFold (A i) (fun z => fun d => decide (z ∈ Xof d)) HV (sV ht) (fun z _ => sV (hX z))
      have g' := g.congr (g := box i) (fun d => by
        apply Bool.eq_iff_iff.mpr; simp [box, Finset.subset_iff])
      exact g'.weaken (card_le_k (A i)))
  obtain ⟨T2, h2, s2, g2⟩ := batch (Finset.univ : Finset (Fin k))
    (fun l => fun d => decide (l ∈ enc A Pos (Xof d))) m h1
    (fun {P V} HV sV l _ => by
      have g := anyFold (Finset.univ.filter (fun i => l ∈ Pos i)) box HV (sV (s1 hf))
        (fun i _ => sV (g1 i (Finset.mem_univ _)))
      have g' := g.congr (g := fun d => decide (l ∈ enc A Pos (Xof d))) (fun d => by
        apply Bool.eq_iff_iff.mpr; simp [box, enc])
      exact g'.weaken ((Finset.card_filter_le _ _).trans (by simp)))
  refine ⟨T2, h2.relax (by simp only [Finset.card_univ, Fintype.card_fin]; omega) le_rfl (fun _ h => h),
    s1.trans s2, fun l => g2 l (Finset.mem_univ _)⟩

def scost (m k t K : Nat) : Nat := 2^k*(t*2)*m + 2^k*((K+1)*wcost k t) + 2^k

theorem stage_one {m k t K p b : Nat} {S : Set (α → Bool)} (Pos Neg : Fin m → Finset (Fin k))
    (a f : Fin m → Nat) (Eof : α → Fin m → Fin t → Bool → Bool)
    (H : Built x N p b S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hE : ∀ i j v, (fun d => Eof d i j v) ∈ S) :
    ∃ T, Built x N (p + scost m k t K) b T ∧ S ⊆ T ∧
      (fun d => decide (∃ W, St (ReqE Pos Neg a f (Eof d)) W K none)) ∈ T ∧
      ∀ W, ∀ L ≤ K, levF (rhoF Pos Neg a f Eof) W L ∈ T ∧ ∀ j, pendF (rhoF Pos Neg a f Eof) W L j ∈ T := by
  obtain ⟨T1, h1, s1, g1⟩ := rho_build Pos Neg a f Eof H hf hE
  obtain ⟨T2, h2, s2, g2⟩ := dp_build (K := K) (rhoF Pos Neg a f Eof) h1 (s1 ht) (s1 hf) g1
  obtain ⟨T3, h3, s3, g3⟩ := fail_build (rhoF Pos Neg a f Eof) h2 (s2 (s1 hf)) (fun W => (g2 W K le_rfl).1)
  refine ⟨T3, h3.relax (by simp only [scost]; omega) le_rfl (fun _ h => h), s1.trans (s2.trans s3), ?_,
    fun W L hL => ⟨s3 (g2 W L hL).1, fun j => s3 ((g2 W L hL).2 j)⟩⟩
  have e : (fun d => decide (∃ W, St (Rq (rhoF Pos Neg a f Eof) d) W K none)) =
      (fun d => decide (∃ W, St (ReqE Pos Neg a f (Eof d)) W K none)) := by
    funext d; rw [rq_rho]
  rw [← e]; exact g3

theorem out_ok {m k t K : Nat} (Pos Neg : Fin m → Finset (Fin k)) (a f : Fin m → Nat)
    (Eof : α → Fin m → Fin t → Bool → Bool) (Q : α → Finset (Fin k)) (hK : 0 < K) (d : α)
    (ok : ¬ ∃ W, St (ReqE Pos Neg a f (Eof d)) W K none) {j : Fin t} {v : Bool}
    (hr : ReqE Pos Neg a f (Eof d) (Q d) j v) : outF K (rhoF Pos Neg a f Eof) Q j d = v := by
  unfold outF
  rw [rq_rho]
  have := rk_correct hK ok hr
  cases v <;> simp_all

theorem engine {m k t b p : Nat} {S : Set (α → Bool)} (Pos Neg : Fin m → Finset (Fin k))
    (a f : Fin m → Nat) (Eof : α → Fin m → Fin t → Bool → Bool) (Q : α → Finset (Fin k))
    (H : Built x N p 0 S) (ht : (fun _ => true) ∈ S) (hf : (fun _ => false) ∈ S)
    (hE : ∀ i j v, (fun d => Eof d i j v) ∈ S) (hq : ∀ l, (fun d => decide (l ∈ Q d)) ∈ S) :
    ∃ T, Built x N (p + scost m k t (min (2^b) (k+1)) + qcost k t (min (2^b) (k+1))) b T ∧
      (fun d => decide (∃ W, St (ReqE Pos Neg a f (Eof d)) W (min (2^b) (k+1)) none)) ∈ T ∧
      ∀ j, outF (min (2^b) (k+1)) (rhoF Pos Neg a f Eof) Q j ∈ T := by
  obtain ⟨T1, h1, s1, g1, l1⟩ := stage_one (K := min (2^b) (k+1)) Pos Neg a f Eof H ht hf hE
  obtain ⟨T2, h2, s2, g2⟩ := query_build (b := b) (rhoF Pos Neg a f Eof) Q h1 (s1 ht) (s1 hf)
    (fun l => s1 (hq l)) l1 (by have := Nat.one_le_two_pow (n := b); omega) (min_le_left _ _)
  exact ⟨T2, h2.relax le_rfl (by omega) (fun _ h => h), s2 g1, g2⟩

end Engine

section Main

abbrev Ev (m t : Nat) := Fin m → Fin t → Bool → Bool

def rawL {m t : Nat} (E : Ev m t) : List Bool :=
  (List.ofFn (fun i => (List.ofFn (fun j => [E i j false, E i j true])).flatten)).flatten

theorem rawL_length {m t : Nat} (E : Ev m t) : (rawL E).length = 2*m*t := by
  unfold rawL
  rw [flatten_ofFn_length _ (m := t*2) (fun i => flatten_ofFn_length _ (fun j => rfl))]
  ring

theorem rawL_get {m t : Nat} (E : Ev m t) (i : Fin m) (j : Fin t) (v : Bool) :
    (rawL E).getD (i.val*(t*2) + (j.val*2 + v.toNat)) false = E i j v := by
  have hv : v.toNat < 2 := by cases v <;> decide
  have hj : j.val*2 + v.toNat < t*2 := by have := j.isLt; omega
  have lb : i.val*(t*2) + (j.val*2+v.toNat) < (rawL E).length := by
    rw [rawL_length]
    have := Nat.mul_le_mul_right (t*2) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    have e : 2*m*t = m*(t*2) := by ring
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lb, Option.getD_some]
  have s1 := flatten_ofFn_getElem (fun i => (List.ofFn (fun j => [E i j false, E i j true])).flatten)
    (fun i => flatten_ofFn_length _ (fun j => rfl)) i _ hj
  have s2 := flatten_ofFn_getElem (fun j => [E i j false, E i j true]) (fun j => rfl) j _ hv
  unfold rawL
  exact s1.trans (s2.trans (by cases v <;> rfl))

theorem raw_in {m t M : Nat} {β : Type*} (Eof : β → Ev m t) (tl : β → List Bool)
    (hM : 2*m*t ≤ M) (i : Fin m) (j : Fin t) (v : Bool) :
    (fun d => Eof d i j v) ∈ InputSet (fun d => rawL (Eof d) ++ tl d) M := by
  have hv : v.toNat < 2 := by cases v <;> decide
  have lb : i.val*(t*2) + (j.val*2+v.toNat) < 2*m*t := by
    have := Nat.mul_le_mul_right (t*2) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    have e : 2*m*t = m*(t*2) := by ring
    have := j.isLt
    omega
  apply input_mem (i := i.val*(t*2) + (j.val*2+v.toNat)) (by omega)
  intro d
  show (rawL (Eof d) ++ tl d).getD _ false = Eof d i j v
  rw [List.getD_append _ _ _ _ (by rw [rawL_length]; exact lb)]
  exact rawL_get _ i j v

theorem tail_in {n r : Nat} {β : Type*} (w : β → List Bool) (Xof : β → Finset (Fin r))
    (hw : ∀ d, (w d).length = n) :
    (∀ z, (fun d => decide (z ∈ Xof d)) ∈ InputSet (fun d => w d ++ (bits (Xof d) ++ [false,true])) (n+r+2)) ∧
    (fun _ => false) ∈ InputSet (fun d => w d ++ (bits (Xof d) ++ [false,true])) (n+r+2) ∧
    (fun _ => true) ∈ InputSet (fun d => w d ++ (bits (Xof d) ++ [false,true])) (n+r+2) := by
  have bl : ∀ d, (bits (Xof d)).length = r := fun d => by simp [bits]
  refine ⟨fun z => ?_, ?_, ?_⟩
  · apply input_mem (i := n + z.val) (by omega)
    intro d
    show (w d ++ (bits (Xof d) ++ [false,true])).getD _ false = _
    rw [List.getD_append_right _ _ _ _ (by rw [hw]; omega), hw, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [bl]; exact z.isLt)]
    exact bits_getD _ _
  · apply input_mem (i := n + r) (by omega)
    intro d
    show (w d ++ (bits (Xof d) ++ [false,true])).getD _ false = _
    rw [List.getD_append_right _ _ _ _ (by rw [hw]; omega), hw, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by rw [bl]), bl]
    simp
  · apply input_mem (i := n + r + 1) (by omega)
    intro d
    show (w d ++ (bits (Xof d) ++ [false,true])).getD _ false = _
    rw [List.getD_append_right _ _ _ _ (by rw [hw]; omega), hw,
      show n + r + 1 - n = r + 1 by omega,
      List.getD_append_right _ _ _ _ (by rw [bl]; omega), bl]
    simp

theorem extract {β ι : Type*} {x : β → List Bool} {n p b : Nat} {S : Set (β → Bool)}
    {o : β → Bool} (tap : ι → β → Bool) (H : Built x (n+2) p b S)
    (ho : o ∈ S) (ht : ∀ j, tap j ∈ S) :
    ∃ (D : Circuit) (out : ι → Nat), Valid n D ∧ (∀ j, out j < n+2+D.size) ∧
      notCount D ≤ b ∧ D.size - notCount D ≤ p ∧
      (∀ d, D.eval (x d) = o d) ∧ ∀ d j, (D.wires (x d)).getD (out j) false = tap j d := by
  obtain ⟨_,gs,fan,back,pc,nc,sigs⟩ := H
  obtain ⟨o',ho',eo⟩ := sigs _ ho
  choose out hout eout using (fun j => sigs (tap j) (ht j))
  exact ⟨⟨gs,o'⟩,out,⟨fan,back,ho'⟩,hout,nc,pc,congrFun eo,fun d j => congrFun (eout j) d⟩

abbrev Fits {m r t : Nat} (A B : Fin m → Finset (Fin r)) (b : Nat) (E : Ev m t) : Prop :=
  ∃ (C : Circuit) (o : Fin t → Nat), Valid r C ∧ notCount C ≤ b ∧ (∀ j, o j < r+2+C.size) ∧
    ∀ i X, A i ⊆ X → X ⊆ B i → ∀ j v, E i j v = true →
      (C.wires (bits X ++ [false,true])).getD (o j) false = v

theorem fits_ok {m r k t b : Nat} {A B : Fin m → Finset (Fin r)} {a f : Fin m → Nat}
    {Pos Neg : Fin m → Finset (Fin k)} (cov : Cover A B a f Pos Neg) (E : Ev m t)
    (h : Fits A B b E) : ¬ ∃ W, St (ReqE Pos Neg a f E) W (min (2^b) (k+1)) none := by
  rintro ⟨W, hW⟩
  obtain ⟨C, o, valid, nb, _, taps⟩ := h
  let inp : Finset (Fin k) → List Bool := fun Y => bits (dec A Pos a Y) ++ [false,true]
  let oj : Fin t → Finset (Fin k) → Bool := fun j Y => (C.wires (inp Y)).getD (o j) false
  have sound : ∀ W j v, ReqE Pos Neg a f E W j v → oj j W = v := by
    rintro W j v ⟨i, w, e⟩
    obtain ⟨lo, hi⟩ := dec_box cov w
    exact taps i _ lo hi j v e
  have g := St.bound (fun Y => grade C (inp Y)) oj
    (fun Y W s => (grade_order valid.1 (bits_order (dec_mono s))).1)
    (fun Y W j s e on => by
      have := (grade_order valid.1 (bits_order (dec_mono (A := A) (Pos := Pos) (a := a) s))).2 e (o j)
      exact (bool_order _ _).mp this on)
    sound hW
  have c := St.bound (fun Y => Y.card) oj
    (fun Y W s => Finset.card_le_card s)
    (fun Y W j s e on => by
      have : Y = W := Finset.eq_of_subset_of_card_le s (le_of_eq e.symm)
      subst this; exact on)
    sound hW
  have gb := (grade_bound C (inp W)).trans_le (Nat.pow_le_pow_right (by decide) nb)
  have := card_le_k W
  have g1 : min (2^b) (k+1) ≤ grade C (inp W) := g.1
  have c1 : min (2^b) (k+1) ≤ W.card := c.1
  omega

end Main

section Final

theorem cost_le (m r k t K : Nat) (hK : K ≤ k+1) :
    m*r + k*m + scost m k t K + qcost k t K ≤ 64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k) := by
  have mono : scost m k t K + qcost k t K ≤ scost m k t (k+1) + qcost k t (k+1) := by
    simp only [scost, qcost]
    gcongr
  have hs : 1 ≤ 2^k := Nat.one_le_two_pow
  obtain ⟨sp, hsp⟩ : ∃ sp, 2^k = sp+1 := ⟨2^k-1, by omega⟩
  have base : m*r + k*m + (scost m k t (k+1) + qcost k t (k+1)) ≤
      64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k) := by
    simp only [scost, qcost, wcost]
    rw [hsp]
    refine Nat.le.intro (k := 63*k^2*sp*t + 63*k^2*sp + 63*k^2*t + 47*k^2 + 63*k*m + 120*k*sp*t + 122*k*sp + 118*k*t + 122*k + 63*m*r + 62*m*sp*t + 64*m*sp + 62*m*t + 128*m + 64*r + 118*sp*t + 123*sp + 116*t + 123) ?_
    ring
  omega

theorem main (m r k t b : Nat) (A B : Fin m → Finset (Fin r)) (a f : Fin m → Nat)
    (Pos Neg : Fin m → Finset (Fin k)) (cov : Cover A B a f Pos Neg) :
    ∃ (S C D : Circuit) (g h : Fin t → Nat),
    Valid (2*m*t) S ∧ notCount S=0 ∧ S.size ≤ 64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k) ∧
    Valid (2*m*t+r) C ∧ notCount C ≤ b ∧
      C.size-notCount C ≤ 64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k) ∧
    Valid (2*m*t+k) D ∧ notCount D ≤ b ∧
      D.size-notCount D ≤ 64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k) ∧
    (∀ j, g j<2*m*t+r+2+C.size ∧ h j<2*m*t+k+2+D.size) ∧ ∀ E : Ev m t,
      (S.eval (rawL E ++ [false,true])=false ↔ Fits A B b E) ∧
      (∀ X : Finset (Fin r), C.eval (rawL E ++ (bits X ++ [false,true]))=S.eval (rawL E ++ [false,true])) ∧
      (∀ Y : Finset (Fin k), D.eval (rawL E ++ (bits Y ++ [false,true]))=S.eval (rawL E ++ [false,true])) ∧
      (Fits A B b E → ∀ i X, A i ⊆ X → X ⊆ B i → ∀ j v, E i j v=true →
        (C.wires (rawL E ++ (bits X ++ [false,true]))).getD (g j) false=v) ∧
      (Fits A B b E → ∀ i Y, Wide Pos Neg a f i Y → ∀ j v, E i j v=true →
        (D.wires (rawL E ++ (bits Y ++ [false,true]))).getD (h j) false=v) := by
  have hK : 0 < min (2^b) (k+1) := by have := Nat.one_le_two_pow (n := b); omega
  have hKk : min (2^b) (k+1) ≤ k+1 := min_le_right _ _
  have cl := cost_le m r k t _ hKk
  let Fail : Ev m t → Prop := fun E => ∃ W, St (ReqE Pos Neg a f E) W (min (2^b) (k+1)) none

  have lenS : ∀ E : Ev m t, (rawL E ++ [false,true]).length = 2*m*t+2 := fun E =>
    by simp only [List.length_append, rawL_length, bits, List.length_ofFn, List.length_cons, List.length_nil] <;> omega
  obtain ⟨cS, cSt⟩ := suffix_const (w := fun E : Ev m t => rawL E) rawL_length
  obtain ⟨TS, hTS, -, fS, -⟩ := stage_one (K := min (2^b) (k+1)) Pos Neg a f (fun E : Ev m t => E)
    (Built.start (x := fun E : Ev m t => rawL E ++ [false,true]) lenS) cSt cS
    (fun i j v => raw_in (fun E : Ev m t => E) (fun _ => [false,true]) (by omega) i j v)
  obtain ⟨S, -, vS, -, nS, pS, eS, -⟩ := extract (ι := Fin 0) (fun j => Fin.elim0 j) hTS fS
    (fun j => Fin.elim0 j)

  have lenC : ∀ d : Ev m t × Finset (Fin r), (rawL d.1 ++ (bits d.2 ++ [false,true])).length = 2*m*t+r+2 :=
    fun d => by simp only [List.length_append, rawL_length, bits, List.length_ofFn, List.length_cons, List.length_nil] <;> omega
  obtain ⟨xC, fC, tC⟩ := tail_in (fun d : Ev m t × Finset (Fin r) => rawL d.1) (fun d => d.2)
    (fun d => rawL_length d.1)
  obtain ⟨TC1, hTC1, sTC1, gTC1⟩ := enc_build A Pos (fun d : Ev m t × Finset (Fin r) => d.2)
    (Built.start lenC) tC fC xC
  obtain ⟨TC, hTC, fTC, oTC⟩ := engine (b := b) Pos Neg a f (fun d : Ev m t × Finset (Fin r) => d.1)
    (fun d => enc A Pos d.2) hTC1 (sTC1 tC) (sTC1 fC)
    (fun i j v => sTC1 (raw_in (fun d : Ev m t × Finset (Fin r) => d.1)
      (fun d => bits d.2 ++ [false,true]) (by omega) i j v)) gTC1
  obtain ⟨C, g, vC, gC, nC, pC, eC, wC⟩ := extract _ (show Built _ (2*m*t+r+2) _ _ _ from hTC) fTC oTC

  have lenD : ∀ d : Ev m t × Finset (Fin k), (rawL d.1 ++ (bits d.2 ++ [false,true])).length = 2*m*t+k+2 :=
    fun d => by simp only [List.length_append, rawL_length, bits, List.length_ofFn, List.length_cons, List.length_nil] <;> omega
  obtain ⟨xD, fD, tD⟩ := tail_in (fun d : Ev m t × Finset (Fin k) => rawL d.1) (fun d => d.2)
    (fun d => rawL_length d.1)
  obtain ⟨TD, hTD, fTD, oTD⟩ := engine (b := b) Pos Neg a f (fun d : Ev m t × Finset (Fin k) => d.1)
    (fun d => d.2) (Built.start lenD) tD fD
    (fun i j v => raw_in (fun d : Ev m t × Finset (Fin k) => d.1)
      (fun d => bits d.2 ++ [false,true]) (by omega) i j v) xD
  obtain ⟨D, h, vD, gD, nD, pD, eD, wD⟩ := extract _ (show Built _ (2*m*t+k+2) _ _ _ from hTD) fTD oTD

  have witness : ∀ E : Ev m t, ¬ Fail E → Fits A B b E := by
    intro E ok
    have lenW : ∀ X : Finset (Fin r), ([] ++ (bits X ++ [false,true])).length = 0+r+2 :=
      fun X => by simp only [List.nil_append, List.length_append, bits, List.length_ofFn, List.length_cons, List.length_nil] <;> omega
    obtain ⟨xW, fW, tW⟩ := tail_in (n := 0) (fun _ : Finset (Fin r) => ([] : List Bool)) (fun X => X)
      (fun _ => rfl)
    obtain ⟨TW1, hTW1, sTW1, gTW1⟩ := enc_build A Pos (fun X : Finset (Fin r) => X)
      (Built.start lenW) tW fW xW
    obtain ⟨TW, hTW, fTW, oTW⟩ := engine (b := b) Pos Neg a f (fun _ : Finset (Fin r) => E)
      (fun X => enc A Pos X) hTW1 (sTW1 tW) (sTW1 fW)
      (fun i j v => sTW1 (val_or_const tW fW (E i j v))) gTW1
    obtain ⟨W, o, vW, gW, nW, -, -, wW⟩ := extract _ (show Built _ (0+r+2) _ _ _ from hTW) fTW oTW
    refine ⟨W, o, by simpa using vW, nW, fun j => by simpa using gW j, ?_⟩
    intro i X lo hi j v e
    have := wW X j
    simp only [List.nil_append] at this
    rw [this]
    exact out_ok Pos Neg a f (fun _ => E) (fun X => enc A Pos X) hK X ok
      ⟨i, enc_wide cov lo hi, e⟩
  refine ⟨S, C, D, g, h, vS, ?_, ?_, vC, nC, ?_, vD, nD, ?_, fun j => ⟨gC j, gD j⟩, fun E => ?_⟩
  · omega
  · omega
  · omega
  · omega
  · have sE : S.eval (rawL E ++ [false,true]) =
        decide (∃ W, St (ReqE Pos Neg a f E) W (min (2^b) (k+1)) none) := eS E
    have cE : ∀ X : Finset (Fin r), C.eval (rawL E ++ (bits X ++ [false,true])) =
        decide (∃ W, St (ReqE Pos Neg a f E) W (min (2^b) (k+1)) none) := fun X => eC (E, X)
    have dE : ∀ Y : Finset (Fin k), D.eval (rawL E ++ (bits Y ++ [false,true])) =
        decide (∃ W, St (ReqE Pos Neg a f E) W (min (2^b) (k+1)) none) := fun Y => eD (E, Y)
    refine ⟨?_, fun X => by rw [cE X, sE], fun Y => by rw [dE Y, sE], ?_, ?_⟩
    · rw [sE]
      constructor
      · intro hf; exact witness E (by simpa [Fail] using hf)
      · intro hfit; simpa [Fail] using fits_ok cov E hfit
    · intro hfit i X lo hi j v e
      refine (wC (E, X) j).trans ?_
      exact out_ok Pos Neg a f (fun d : Ev m t × Finset (Fin r) => d.1) (fun d => enc A Pos d.2) hK (E, X)
        (fits_ok cov E hfit) ⟨i, enc_wide cov lo hi, e⟩
    · intro hfit i Y w j v e
      refine (wD (E, Y) j).trans ?_
      exact out_ok Pos Neg a f (fun d : Ev m t × Finset (Fin k) => d.1) (fun d => d.2) hK (E, Y)
        (fits_ok cov E hfit) ⟨i, w, e⟩

end Final

end PEqualNP.Outside.L_lib_1441_aux

theorem PEqualNP.Outside.L_lib_1441 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let bits := fun {r : Nat} (X : Finset (Fin r)) => List.ofFn (fun j : Fin r => decide (j ∈ X)) ++ [false,true]
let valid := fun (r : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (r+2) D ∧ D.output < r+2+D.size
let cover := fun {m r k : Nat} (A B : Fin m → Finset (Fin r)) (a f : Fin m → Nat) (P N : Fin m → Finset (Fin k)) =>
  ∀ i j, (A i ⊆ B j → Disjoint (P i) (N j)) ∧ (¬ A i ⊆ B j → a i+f j < ((P i) ∩ (N j)).card)
∀ (m r k t b : Nat) (A B : Fin m → Finset (Fin r)) (a f : Fin m → Nat) (P N : Fin m → Finset (Fin k)),
  (∀ i, A i ⊆ B i) → cover A B a f P N →
  let size := 64*((m+1)*(r+k+1)+(t+1)*(m+1+(k+1)^2)*2^k)
  let n := 2*m*t
  let fits := fun (E : Fin m → Fin t → Bool → Bool) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin t → Nat), valid r C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ (∀ j, o j<r+2+C.size) ∧
      ∀ i X, A i ⊆ X → X ⊆ B i → ∀ j v, E i j v=true → (C.wires (bits X)).getD (o j) false=v
  let wide := fun (i : Fin m) (Y : Finset (Fin k)) => (P i \ Y).card ≤ a i ∧ ((N i) ∩ Y).card ≤ f i
  ∃ (S C D : PEqualNP.CircuitLowerBounds.Circuit) (g h : Fin t → Nat),
    valid n S ∧ PEqualNP.NotBracket.notCount S=0 ∧ S.size ≤ size ∧
    valid (n+r) C ∧ PEqualNP.NotBracket.notCount C ≤ b ∧ C.size-PEqualNP.NotBracket.notCount C ≤ size ∧
    valid (n+k) D ∧ PEqualNP.NotBracket.notCount D ≤ b ∧ D.size-PEqualNP.NotBracket.notCount D ≤ size ∧
    (∀ j, g j<n+r+2+C.size ∧ h j<n+k+2+D.size) ∧ ∀ E : Fin m → Fin t → Bool → Bool,
      let raw := (List.ofFn (fun i => (List.ofFn (fun j => [E i j false,E i j true])).flatten)).flatten
      (S.eval (raw ++ [false,true])=false ↔ fits E) ∧
      (∀ X : Finset (Fin r), C.eval (raw ++ bits X)=S.eval (raw ++ [false,true])) ∧ (∀ Y : Finset (Fin k), D.eval (raw ++ bits Y)=S.eval (raw ++ [false,true])) ∧
      (fits E → ∀ i X, A i ⊆ X → X ⊆ B i → ∀ j v, E i j v=true → (C.wires (raw ++ bits X)).getD (g j) false=v) ∧
      (fits E → ∀ i Y, wide i Y → ∀ j v, E i j v=true → (D.wires (raw ++ bits Y)).getD (h j) false=v) := by
  dsimp only
  intro m r k t b A B a f P N _ hcov
  have eqFin (n : Nat) : (fun i j : Fin n => Classical.propDecidable (i = j)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [eqFin k] at hcov ⊢
  exact PEqualNP.Outside.L_lib_1441_aux.main m r k t b A B a f P N hcov
