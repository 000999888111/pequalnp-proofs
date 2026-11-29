import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71160

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

inductive PExpr where
  | var (w : Nat)
  | lit (b : Bool)
  | both (a b : PExpr)
  | either (a b : PExpr)
  | neg (a : PExpr)
  deriving DecidableEq

def support : PExpr → Finset Nat
  | .var w => {w}
  | .lit _ => ∅
  | .both a b | .either a b => support a ∪ support b
  | .neg a => support a

def ev : PExpr → Finset Nat → Bool
  | .var w, x => decide (w ∈ x)
  | .lit b, _ => b
  | .both a b, x => ev a x && ev b x
  | .either a b, x => ev a x || ev b x
  | .neg a, x => !ev a x

def replace : PExpr → Nat → PExpr → PExpr
  | .var w, k, r => if w = k then r else .var w
  | .lit b, _, _ => .lit b
  | .both a b, k, r => .both (replace a k r) (replace b k r)
  | .either a b, k, r => .either (replace a k r) (replace b k r)
  | .neg a, k, r => .neg (replace a k r)

def pos : PExpr → Prop
  | .var _ | .lit _ => True
  | .both a b | .either a b => pos a ∧ pos b
  | .neg _ => False

def linear : PExpr → Prop
  | .var _ | .lit _ => True
  | .both a b | .either a b => linear a ∧ linear b ∧ Disjoint (support a) (support b)
  | .neg a => linear a

def nots : PExpr → Nat
  | .var _ | .lit _ => 0
  | .both a b | .either a b => nots a + nots b
  | .neg a => nots a + 1

def wireExpr (n w : Nat) : PExpr := if w < n then .var w else .lit false

def gateExpr (n : Nat) (g : Gate) : PExpr :=
  match g.op, g.inputs with
  | .and, [] => .lit true
  | .or, [] => .lit false
  | .and, [a] | .or, [a] => wireExpr n a
  | .and, a :: b :: _ => .both (wireExpr n a) (wireExpr n b)
  | .or, a :: b :: _ => .either (wireExpr n a) (wireExpr n b)
  | .not, [] => .lit true
  | .not, a :: _ => .neg (wireExpr n a)
  | _, _ => .lit false

def unroll (n : Nat) : List Gate → PExpr → PExpr
  | [], e => e
  | g :: gs, e => replace (unroll (n+1) gs e) n (gateExpr n g)

def outputExpr (n : Nat) (C : Circuit) : PExpr :=
  unroll n C.gates (wireExpr (n + C.size) C.output)

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def evalWith : PExpr → (Nat → Bool) → Bool
  | .var w, f => f w
  | .lit b, _ => b
  | .both a b, f => evalWith a f && evalWith b f
  | .either a b, f => evalWith a f || evalWith b f
  | .neg a, f => !evalWith a f

theorem ev_eq_evalWith (e : PExpr) (x : Finset Nat) :
    ev e x = evalWith e (fun w => decide (w ∈ x)) := by
  induction e <;> simp_all [ev, evalWith]

theorem evalWith_replace (e : PExpr) (k : Nat) (r : PExpr) (f : Nat → Bool) :
    evalWith (replace e k r) f =
      evalWith e (fun w => if w = k then evalWith r f else f w) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, evalWith, h]
  | _ => simp_all [replace, evalWith]

theorem bridge_getD_ge (xs : List Bool) (w : Nat) (h : xs.length ≤ w) :
    xs.getD w false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem evalWith_wireExpr (xs : List Bool) (w : Nat) :
    evalWith (wireExpr xs.length w) (fun t => xs.getD t false) = xs.getD w false := by
  by_cases h : w < xs.length
  · simp [wireExpr, evalWith, h]
  · simp [wireExpr, evalWith, h]

def bridgeStep (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map (fun t => xs.getD t false))]

theorem evalWith_gateExpr (xs : List Bool) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hsize : g.inputs.length ≤ 2) :
    evalWith (gateExpr xs.length g) (fun t => xs.getD t false) =
      g.op.eval (g.inputs.map (fun t => xs.getD t false)) := by
  rcases g with ⟨o, ins⟩
  change o = .and ∨ o = .or ∨ o = .not at hop
  change ins.length ≤ 2 at hsize
  rcases ins with _ | ⟨a, ins⟩
  · rcases hop with rfl | rfl | rfl <;> rfl
  rcases ins with _ | ⟨b, tail⟩
  · rcases hop with rfl | rfl | rfl <;>
      simp only [gateExpr, evalWith, evalWith_wireExpr, GateOp.eval, List.map_cons, List.map_nil] <;> simp
  have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hsize; omega)
  subst tail
  rcases hop with rfl | rfl | rfl <;>
    simp only [gateExpr, evalWith, evalWith_wireExpr, GateOp.eval, List.map_cons, List.map_nil] <;> simp

theorem bridge_snoc (xs : List Bool) (b : Bool) (w : Nat) :
    (xs ++ [b]).getD w false = if w = xs.length then b else xs.getD w false := by
  by_cases he : w = xs.length
  · subst w
    simp [List.getD_eq_getElem?_getD]
  · simp only [he, ↓reduceIte]
    by_cases h : w < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [bridge_getD_ge (xs ++ [b]) w (by simp; omega), bridge_getD_ge xs w (by omega)]

theorem evalWith_unroll (gs : List Gate) (xs : List Bool) (e : PExpr)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    evalWith (unroll xs.length gs e) (fun t => xs.getD t false) =
      evalWith e (fun t => (gs.foldl bridgeStep xs).getD t false) := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    have hg0 := hg g (by simp)
    have hrest : ∀ a ∈ gs, (a.op = .and ∨ a.op = .or ∨ a.op = .not) ∧ a.inputs.length ≤ 2 :=
      fun a ha => hg a (by simp [ha])
    have hlen : (bridgeStep xs g).length = xs.length + 1 := by simp [bridgeStep]
    have hfun : (fun w => if w = xs.length then evalWith (gateExpr xs.length g)
                    (fun t => xs.getD t false) else xs.getD w false) =
                (fun w => (bridgeStep xs g).getD w false) := by
      funext w
      rw [evalWith_gateExpr xs g hg0.1 hg0.2, bridgeStep, bridge_snoc]
    simp only [unroll, evalWith_replace, hfun, List.foldl_cons]
    rw [← hlen]
    exact ih (bridgeStep xs g) hrest

theorem bridge_fold_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl bridgeStep xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp [ih, bridgeStep, Nat.add_comm, Nat.add_left_comm]

theorem bridge_oneEach_lookup {n m : Nat} (i : Fin n) (j : Fin m) (w : Nat) :
    (oneEach i j).getD w false = true ↔ w = i.val ∨ w = n + j.val := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

theorem outputExpr_oneEach {n m : Nat} (C : Circuit) (hC : FanInTwo C) (i : Fin n) (j : Fin m) :
    ev (outputExpr (n+m) C) {i.val, n+j.val} = C.eval (oneEach i j) := by
  let xs := oneEach i j
  have hlen : xs.length = n+m := by simp [xs, oneEach]
  have hfun : (fun w : Nat => decide (w ∈ ({i.val,n+j.val} : Finset Nat))) =
              (fun w : Nat => xs.getD w false) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    change _ ↔ (oneEach i j).getD w false = true
    rw [bridge_oneEach_lookup i j w]
    simp
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hm
    obtain ⟨ho, hs⟩ := hC g hm
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho, hs⟩
  rw [ev_eq_evalWith, hfun, outputExpr, ← hlen, evalWith_unroll C.gates xs _ hg]
  change evalWith (wireExpr (xs.length + C.gates.length) C.output) _ = _
  rw [← bridge_fold_len C.gates xs, evalWith_wireExpr]
  rfl

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160

def atPair {n m : Nat} (i : Fin n) (j : Fin m) : Finset Nat := {i.val, n+j.val}

def supported (S : Finset Nat) (f : Finset Nat → Bool) : Prop :=
  ∀ x y, x ∩ S = y ∩ S → f x = f y

theorem omitted_eq {w t : Nat} (s : Finset Nat) (hw : w ∉ s) :
    ({w,t} : Finset Nat) ∩ s = {t} ∩ s := by
  ext i
  by_cases he : i = w <;> simp_all

theorem row_agreement {n m : Nat} {A : Fin n → Fin m → Bool} {S : Finset Nat}
    {f : Finset Nat → Bool} (hs : supported S f) (hf : ∀ i j, f (atPair i j) = A i j)
    (i k : Fin n) (h : i.val ∉ S) (hk : k.val ∉ S) (j : Fin m) :
    A i j = A k j := by
  rw [← hf, ← hf]
  apply hs
  exact (omitted_eq S h).trans (omitted_eq S hk).symm

theorem col_agreement {n m : Nat} {A : Fin n → Fin m → Bool} {S : Finset Nat}
    {f : Finset Nat → Bool} (hs : supported S f) (hf : ∀ i j, f (atPair i j) = A i j)
    (j k : Fin m) (h : n+j.val ∉ S) (hk : n+k.val ∉ S) (i : Fin n) :
    A i j = A i k := by
  rw [← hf, ← hf]
  apply hs
  simpa only [atPair, Finset.pair_comm i.val] using
    (omitted_eq (t := i.val) S h).trans (omitted_eq S hk).symm

theorem image_le_one_more {α β : Type} [DecidableEq α] [DecidableEq β] (I U : Finset α)
    (p : α → β) (h : ∀ i ∈ I, i ∉ U → ∀ k ∈ I, k ∉ U → p i = p k) :
    (I.image p).card ≤ U.card+1 := by
  classical
  by_cases hall : I ⊆ U
  · exact le_trans Finset.card_image_le (by have := Finset.card_le_card hall; omega)
  · obtain ⟨k,hk,hku⟩ := Finset.not_subset.mp hall
    have sub : I.image p ⊆ insert (p k) (U.image p) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      by_cases hu : i ∈ U
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · exact Finset.mem_insert.mpr (Or.inl (h i hi hu k hk hku))
    have a := Finset.card_le_card sub
    have b := Finset.card_insert_le (p k) (U.image p)
    have c : (U.image p).card ≤ U.card := Finset.card_image_le
    omega

theorem profile_count {n m : Nat} (A : Fin n → Fin m → Bool) (I : Finset (Fin n))
    (J : Finset (Fin m)) (S : Finset Nat) (f : Finset Nat → Bool) (hs : supported S f)
    (hf : ∀ i j, f (atPair i j) = A i j) :
    let R := I.filter fun i => i.val ∈ S
    let T := J.filter fun j => n+j.val ∈ S
    let rp := fun i => J.filter (fun j => A i j = true)
    let cp := fun j => I.filter (fun i => A i j = true)
    R.card + T.card ≤ S.card ∧
      (I.image rp).card ≤ R.card+1 ∧ (J.image cp).card ≤ T.card+1 := by
  classical
  dsimp only
  let R := I.filter fun i => i.val ∈ S
  let T := J.filter fun j => n+j.val ∈ S
  let R' := R.image fun i => i.val
  let T' := T.image fun j => n+j.val
  have hr : R'.card = R.card := Finset.card_image_of_injective _ Fin.val_injective
  have ht : T'.card = T.card := Finset.card_image_of_injective _ (by
    intro a b hab
    apply Fin.ext
    exact Nat.add_left_cancel hab)
  have hd : Disjoint R' T' := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,ei⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,ej⟩ := Finset.mem_image.mp hy
    have := i.isLt
    omega
  have hu : R' ∪ T' ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hj).2
  refine ⟨?_,?_,?_⟩
  · have h := Finset.card_le_card hu
    rwa [Finset.card_union_of_disjoint hd, hr, ht] at h
  · apply image_le_one_more
    intro i hi hui k hk huk
    have ni : i.val ∉ S := fun h => hui (Finset.mem_filter.mpr ⟨hi,h⟩)
    have nk : k.val ∉ S := fun h => huk (Finset.mem_filter.mpr ⟨hk,h⟩)
    ext j
    simp only [Finset.mem_filter, row_agreement hs hf i k ni nk j]
  · apply image_le_one_more
    intro j hj huj k hk huk
    have nj : n+j.val ∉ S := fun h => huj (Finset.mem_filter.mpr ⟨hj,h⟩)
    have nk : n+k.val ∉ S := fun h => huk (Finset.mem_filter.mpr ⟨hk,h⟩)
    ext i
    simp only [Finset.mem_filter, col_agreement hs hf j k nj nk i]

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160

def increasing (f : Finset Nat → Bool) : Prop :=
  ∀ x y, x ⊆ y → f x = true → f y = true

end PEqualNP.Outside.L_meta_71160
namespace PEqualNP.Outside.L_meta_71160

theorem expr_agree (e : PExpr) (x y : Finset Nat)
    (h : ∀ w ∈ support e, w ∈ x ↔ w ∈ y) : ev e x = ev e y := by
  induction e with
  | var w => simpa [ev] using (propext (h w (by simp [support])))
  | lit => rfl
  | both a b ia ib =>
    simp only [ev, ia (fun w hw => h w (Finset.mem_union_left _ hw)),
      ib (fun w hw => h w (Finset.mem_union_right _ hw))]
  | either a b ia ib =>
    simp only [ev, ia (fun w hw => h w (Finset.mem_union_left _ hw)),
      ib (fun w hw => h w (Finset.mem_union_right _ hw))]
  | neg a ia => simp only [ev, ia h]

theorem expr_supported (e : PExpr) : supported (support e) (ev e) := by
  intro x y hx
  apply expr_agree
  intro w hw
  have hiff : w ∈ x ∩ support e ↔ w ∈ y ∩ support e := by rw [hx]
  simpa [hw] using hiff

theorem expr_pos_mono (e : PExpr) (h : pos e) : increasing (ev e) := by
  induction e with
  | var w =>
    intro x y hsub hx
    simp only [ev, decide_eq_true_eq] at hx ⊢
    exact hsub hx
  | lit =>
    intro x y _ hx
    exact hx
  | both a b ia ib =>
    intro x y hsub hx
    simp only [ev, Bool.and_eq_true] at hx ⊢
    exact ⟨ia h.1 x y hsub hx.1, ib h.2 x y hsub hx.2⟩
  | either a b ia ib =>
    intro x y hsub hx
    simp only [ev, Bool.or_eq_true] at hx ⊢
    exact hx.imp (ia h.1 x y hsub) (ib h.2 x y hsub)
  | neg => exact h.elim

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160

open PEqualNP.CircuitLowerBounds

private theorem cone_distribute {p a b c d z : Prop} :
    (((p ∧ a) ∨ (c ∧ z)) ∨ ((p ∧ b) ∨ (d ∧ z))) ↔
    ((p ∧ (a ∨ b)) ∨ ((c ∨ d) ∧ z)) := by tauto

theorem cone_mem_replace (e r : PExpr) (k i : Nat) :
    i ∈ support (replace e k r) ↔
      (i ≠ k ∧ i ∈ support e) ∨ (k ∈ support e ∧ i ∈ support r) := by
  induction e with
  | var w =>
    by_cases h : w = k
    · subst w; simp [replace, support]
    · simp [replace, support, h, Ne.symm h]; rintro rfl; exact h
  | lit b => simp [replace, support]
  | neg e he => simpa [replace, support] using he
  | both a b ha hb =>
    simp only [replace, support, Finset.mem_union, ha, hb]; exact cone_distribute
  | either a b ha hb =>
    simp only [replace, support, Finset.mem_union, ha, hb]; exact cone_distribute

theorem cone_replace_miss (e r : PExpr) (k : Nat) (h : k ∉ support e) :
    replace e k r = e := by
  induction e with
  | var w => have hn : w ≠ k := by simpa [support, eq_comm] using h
             simp [replace, hn]
  | lit b => rfl
  | neg e ih => simp [replace, ih h]
  | both a b ha hb =>
    have hh := Finset.notMem_union.mp h
    simp [replace, ha hh.1, hb hh.2]
  | either a b ha hb =>
    have hh := Finset.notMem_union.mp h
    simp [replace, ha hh.1, hb hh.2]

theorem cone_support_hit {e r : PExpr} {k : Nat} (h : k ∈ support e) :
    support (replace e k r) = (support e).erase k ∪ support r := by
  ext i
  simp [cone_mem_replace, Finset.mem_erase, h]

theorem cone_pos_replace {e r : PExpr} {k : Nat} (he : pos e) (hr : pos r) :
    pos (replace e k r) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, pos, hr]
  | lit b => simp [replace, pos]
  | neg _ _ => exact False.elim he
  | both a b ha hb => exact ⟨ha he.1, hb he.2⟩
  | either a b ha hb => exact ⟨ha he.1, hb he.2⟩

theorem cone_zero_nots {e : PExpr} (he : pos e) : nots e = 0 := by
  induction e with
  | var w => rfl
  | lit b => rfl
  | neg e _ => exact False.elim he
  | both a b ha hb => simp [nots, ha he.1, hb he.2]
  | either a b ha hb => simp [nots, ha he.1, hb he.2]

private theorem cone_pair_disjoint {a b r : PExpr} {k : Nat}
    (hab : Disjoint (support a) (support b))
    (hd : Disjoint ((support a ∪ support b).erase k) (support r)) :
    Disjoint (support (replace a k r)) (support (replace b k r)) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  rw [cone_mem_replace] at ha hb
  have H := Finset.disjoint_left.mp hab
  have D := Finset.disjoint_left.mp hd
  rcases ha with ⟨iak, ia⟩ | ⟨ka, ir⟩ <;> rcases hb with ⟨ibk, ib⟩ | ⟨kb, ir'⟩
  · exact H ia ib
  · exact D (Finset.mem_erase.mpr ⟨iak, Finset.mem_union_left _ ia⟩) ir'
  · exact D (Finset.mem_erase.mpr ⟨ibk, Finset.mem_union_right _ ib⟩) ir
  · exact H ka kb

theorem cone_linear_replace {e r : PExpr} {k : Nat} (he : linear e) (hr : linear r)
    (hd : Disjoint ((support e).erase k) (support r)) : linear (replace e k r) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, linear, hr]
  | lit b => trivial
  | neg a ha => exact ha he hd
  | both a b ha hb | either a b ha hb =>
    obtain ⟨la,lb,d⟩ := he
    exact ⟨ha la (hd.mono_left (Finset.erase_subset_erase _ Finset.subset_union_left)),
      hb lb (hd.mono_left (Finset.erase_subset_erase _ Finset.subset_union_right)),
      cone_pair_disjoint d hd⟩

theorem cone_nots_replace {e r : PExpr} {k : Nat} (he : linear e) :
    nots (replace e k r) = nots e + (if k ∈ support e then nots r else 0) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, Ne.symm, support, nots]
  | lit b => simp [replace, support, nots]
  | neg a ha =>
    by_cases h : k ∈ support a <;> simp [replace, nots, support, ha he, h, Nat.add_right_comm]
  | both a b ha hb | either a b ha hb =>
    obtain ⟨la,lb,d⟩ := he
    have hh := Finset.disjoint_left.mp d
    simp only [replace, nots, support, Finset.mem_union, ha la, hb lb]
    by_cases h1 : k ∈ support a <;> by_cases h2 : k ∈ support b <;> simp_all <;> omega

structure ConeBudget (e : PExpr) (s : Nat) : Prop where
  cap : (support e).card ≤ s+1
  full : (support e).card = s+1 → pos e ∧ linear e
  tight : (support e).card = s → pos e ∨ (linear e ∧ nots e = 1)

structure ConeGateShape (r : PExpr) : Prop where
  cap : (support r).card ≤ 2
  full : (support r).card = 2 → pos r ∧ linear r
  neg : ¬ pos r → (support r).card ≤ 1 ∧ linear r ∧ nots r = 1

theorem cone_budget_step {e r : PExpr} {k s : Nat}
    (he : ConeBudget e s) (hr : ConeGateShape r) : ConeBudget (replace e k r) (s+1) := by
  by_cases hk : k ∈ support e
  · have hs := cone_support_hit (r := r) hk
    have hcard : ((support e).erase k).card + 1 = (support e).card :=
      Finset.card_erase_add_one hk
    have hu := Finset.card_union_le ((support e).erase k) (support r)
    have hCap := he.cap
    have rCap := hr.cap
    have dis : (support (replace e k r)).card = ((support e).erase k).card + (support r).card →
        Disjoint ((support e).erase k) (support r) := by
      rw [hs]; exact Finset.card_union_eq_card_add_card.mp
    refine ⟨?_, ?_, ?_⟩
    · rw [hs]; omega
    · intro h
      have h' := h; rw [hs] at h'
      have eqe : (support e).card=s+1 := by omega
      have eqr : (support r).card=2 := by omega
      obtain ⟨pe,le⟩ := he.full eqe
      obtain ⟨pr,lr⟩ := hr.full eqr
      exact ⟨cone_pos_replace pe pr, cone_linear_replace le lr (dis (by omega))⟩
    · intro h
      have h' := h; rw [hs] at h'
      by_cases eqe : (support e).card = s+1
      · obtain ⟨pe,le⟩ := he.full eqe
        by_cases pr : pos r
        · exact Or.inl (cone_pos_replace pe pr)
        · obtain ⟨cr,lr,nr⟩ := hr.neg pr
          exact Or.inr ⟨cone_linear_replace le lr (dis (by omega)), by
            rw [cone_nots_replace le, ite_eq_left hk, cone_zero_nots pe, nr]⟩
      · have es : (support e).card=s := by omega
        obtain ⟨pr,lr⟩ := hr.full (by omega)
        rcases he.tight es with pe | ⟨le,ne⟩
        · exact Or.inl (cone_pos_replace pe pr)
        · exact Or.inr ⟨cone_linear_replace le lr (dis (by omega)), by
            rw [cone_nots_replace le, ite_eq_left hk, ne, cone_zero_nots pr]⟩
  · rw [cone_replace_miss e r k hk]
    have hc := he.cap
    exact ⟨by omega, by omega, fun h => Or.inl (he.full h).1⟩

private def ConeAtom (e : PExpr) : Prop := (support e).card ≤ 1 ∧ pos e ∧ linear e

private theorem cone_lit_atom (b : Bool) : ConeAtom (.lit b) := by
  simp [ConeAtom, support, pos, linear]

private theorem cone_wire_atom (n i : Nat) : ConeAtom (wireExpr n i) := by
  by_cases h : i < n <;> simp [ConeAtom, wireExpr, h, support, pos, linear]

private theorem cone_atom_shape {e : PExpr} (h : ConeAtom e) : ConeGateShape e :=
  ⟨by have := h.1; omega, fun _ => h.2, fun bad => False.elim (bad h.2.1)⟩

private theorem cone_neg_shape {e : PExpr} (h : ConeAtom e) : ConeGateShape (.neg e) := by
  have hc := h.1
  refine ⟨by change (support e).card ≤ 2; omega, ?_, ?_⟩
  · intro hbad; change (support e).card = 2 at hbad; omega
  · intro _; exact ⟨hc, h.2.2, by simp [nots, cone_zero_nots h.2.1]⟩

private theorem cone_atoms_union {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    (support a ∪ support b).card ≤ 2 ∧
    ((support a ∪ support b).card = 2 → Disjoint (support a) (support b)) := by
  have h := Finset.card_union_le (support a) (support b)
  have a' := ha.1
  have b' := hb.1
  exact ⟨by omega, fun eq => Finset.card_union_eq_card_add_card.mp (by omega)⟩

private theorem cone_both_shape {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    ConeGateShape (.both a b) :=
  ⟨(cone_atoms_union ha hb).1,
    fun eq => ⟨⟨ha.2.1,hb.2.1⟩, ha.2.2, hb.2.2, (cone_atoms_union ha hb).2 eq⟩,
    fun bad => False.elim (bad ⟨ha.2.1,hb.2.1⟩)⟩

private theorem cone_either_shape {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    ConeGateShape (.either a b) :=
  ⟨(cone_atoms_union ha hb).1,
    fun eq => ⟨⟨ha.2.1,hb.2.1⟩, ha.2.2, hb.2.2, (cone_atoms_union ha hb).2 eq⟩,
    fun bad => False.elim (bad ⟨ha.2.1,hb.2.1⟩)⟩

private theorem cone_gate_shape (n : Nat) (g : Gate) : ConeGateShape (gateExpr n g) := by
  rcases g with ⟨op, xs⟩
  cases op <;> rcases xs with _ | ⟨a, _ | ⟨b,t⟩⟩ <;>
    first
    | exact cone_atom_shape (cone_lit_atom _)
    | exact cone_atom_shape (cone_wire_atom _ _)
    | exact cone_neg_shape (cone_wire_atom _ _)
    | exact cone_both_shape (cone_wire_atom _ _) (cone_wire_atom _ _)
    | exact cone_either_shape (cone_wire_atom _ _) (cone_wire_atom _ _)

private theorem cone_unroll_budget (n : Nat) (gs : List Gate) (e : PExpr) (t : Nat)
    (he : ConeBudget e t) : ConeBudget (unroll n gs e) (t + gs.length) := by
  induction gs generalizing n with
  | nil => simpa [unroll] using he
  | cons g gs ih =>
    have hh := cone_budget_step (k := n) (ih (n+1)) (cone_gate_shape n g)
    simpa [unroll, Nat.add_assoc] using hh

theorem cone_output_budget (n : Nat) (C : Circuit) : ConeBudget (outputExpr n C) C.size := by
  let e := wireExpr (n+C.size) C.output
  have h : ConeAtom e := cone_wire_atom _ _
  have he : ConeBudget e 0 := ⟨h.1, fun _ => h.2, fun _ => Or.inl h.2.1⟩
  simpa [outputExpr, e, Circuit.size] using cone_unroll_budget n C.gates e 0 he

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160
private theorem path_omit_pair (e : PExpr) {x y : Nat} (hx : x ∉ support e) :
    ev e ({x,y} : Finset Nat) = ev e {y} :=
  expr_supported e _ _ (omitted_eq _ hx)

private theorem path_omit_single (e : PExpr) {x : Nat} (hx : x ∉ support e) :
    ev e ({x} : Finset Nat) = ev e ∅ := by
  apply expr_agree
  intro w hw
  have hne : w ≠ x := fun h => hx (h ▸ hw)
  simp [hne]

private theorem path_inside (e : PExpr) {x y : Nat}
    (sx : ev e ({x} : Finset Nat) = false) (sy : ev e ({y} : Finset Nat) = false)
    (p : ev e ({x,y} : Finset Nat) = true) : x ∈ support e ∧ y ∈ support e := by
  constructor
  · by_contra hx
    rw [path_omit_pair e hx, sy] at p
    contradiction
  · by_contra hy
    rw [Finset.pair_comm x y, path_omit_pair e hy, sx] at p
    contradiction

private theorem path_touches (e : PExpr) {x y : Nat} (z : ev e ∅ = false)
    (p : ev e ({x,y} : Finset Nat) = true) : x ∈ support e ∨ y ∈ support e := by
  by_cases hx : x ∈ support e
  · exact Or.inl hx
  · right
    by_contra hy
    rw [path_omit_pair e hx, path_omit_single e hy, z] at p
    contradiction

private theorem path_cross_partition
    {al bl cl dl ar br cr dr : Prop}
    (ac : (al ∧ cr) ∨ (ar ∧ cl))
    (bc : (bl ∧ cr) ∨ (br ∧ cl))
    (bd : (bl ∧ dr) ∨ (br ∧ dl))
    (da : ¬ (al ∧ ar)) (db : ¬ (bl ∧ br))
    (dc : ¬ (cl ∧ cr)) (dd : ¬ (dl ∧ dr)) :
    (¬cl ∧ ¬dl ∧ ¬br ∧ ¬ar) ∨ (¬cr ∧ ¬dr ∧ ¬bl ∧ ¬al) := by
  tauto

private theorem path_one_side
    {al bl cl dl ar br cr dr lac lbc lbd rac rbc rbd : Prop}
    (ac : (al ∧ cl ∧ lac) ∨ (ar ∧ cr ∧ rac))
    (bc : (bl ∧ cl ∧ lbc) ∨ (br ∧ cr ∧ rbc))
    (bd : (bl ∧ dl ∧ lbd) ∨ (br ∧ dr ∧ rbd))
    (db : ¬ (bl ∧ br)) (dc : ¬ (cl ∧ cr)) :
    (lac ∧ lbc ∧ lbd) ∨ (rac ∧ rbc ∧ rbd) := by
  tauto

set_option maxHeartbeats 1200000 in
theorem path_obstruction (e : PExpr) (hp : pos e) (hl : linear e)
    (sa : ev e ({2} : Finset Nat) = false) (sb : ev e ({3} : Finset Nat) = false)
    (sc : ev e ({6} : Finset Nat) = false) (sd : ev e ({7} : Finset Nat) = false)
    (pac : ev e ({2,6} : Finset Nat) = true) (pbc : ev e ({3,6} : Finset Nat) = true)
    (pbd : ev e ({3,7} : Finset Nat) = true) (nad : ev e ({2,7} : Finset Nat) = false) :
    False := by
  induction e with
  | var w =>
    have h : w = 2 ∨ w = 6 := by simpa [ev] using pac
    rcases h with rfl | rfl
    · simp [ev] at sa
    · simp [ev] at sc
  | lit v =>
    change v = false at sa
    change v = true at pac
    simp [sa] at pac
  | neg a ih => exact hp.elim
  | both l r il ir =>
    change pos l ∧ pos r at hp
    change linear l ∧ linear r ∧ Disjoint (support l) (support r) at hl
    by_cases zl : ev l ∅ = true
    · have h (x : Finset Nat) : ev l x = true :=
        expr_pos_mono l hp.1 _ _ (Finset.empty_subset _) zl
      exact ir hp.2 hl.2.1
        (by simpa only [ev, h, Bool.true_and] using sa)
        (by simpa only [ev, h, Bool.true_and] using sb)
        (by simpa only [ev, h, Bool.true_and] using sc)
        (by simpa only [ev, h, Bool.true_and] using sd)
        (by simpa only [ev, h, Bool.true_and] using pac)
        (by simpa only [ev, h, Bool.true_and] using pbc)
        (by simpa only [ev, h, Bool.true_and] using pbd)
        (by simpa only [ev, h, Bool.true_and] using nad)
    by_cases zr : ev r ∅ = true
    · have h (x : Finset Nat) : ev r x = true :=
        expr_pos_mono r hp.2 _ _ (Finset.empty_subset _) zr
      exact il hp.1 hl.1
        (by simpa only [ev, h, Bool.and_true] using sa)
        (by simpa only [ev, h, Bool.and_true] using sb)
        (by simpa only [ev, h, Bool.and_true] using sc)
        (by simpa only [ev, h, Bool.and_true] using sd)
        (by simpa only [ev, h, Bool.and_true] using pac)
        (by simpa only [ev, h, Bool.and_true] using pbc)
        (by simpa only [ev, h, Bool.and_true] using pbd)
        (by simpa only [ev, h, Bool.and_true] using nad)
    have zl' := Bool.eq_false_iff.mpr zl
    have zr' := Bool.eq_false_iff.mpr zr
    simp only [ev, Bool.and_eq_true] at pac pbc pbd
    have separate (x : Nat) : ¬ (x ∈ support l ∧ x ∈ support r) :=
      fun h => Finset.disjoint_left.mp hl.2.2 h.1 h.2
    have cross {x y : Nat}
        (p : ev l ({x,y} : Finset Nat) = true ∧ ev r ({x,y} : Finset Nat) = true) :
        (x ∈ support l ∧ y ∈ support r) ∨ (x ∈ support r ∧ y ∈ support l) := by
      have hL := path_touches l zl' p.1
      have hR := path_touches r zr' p.2
      have dx := separate x
      have dy := separate y
      tauto
    have ac := cross pac
    have bc := cross pbc
    have bd := cross pbd
    have da := separate 2
    have db := separate 3
    have dc := separate 6
    have dd := separate 7
    have halves :
        (6 ∉ support l ∧ 7 ∉ support l ∧ 3 ∉ support r ∧ 2 ∉ support r) ∨
        (6 ∉ support r ∧ 7 ∉ support r ∧ 3 ∉ support l ∧ 2 ∉ support l) :=
      path_cross_partition ac bc bd da db dc dd
    rcases halves with ⟨hc,hd,hb,ha⟩ | ⟨hc,hd,hb,ha⟩
    · have a : ev l ({2} : Finset Nat) = true := by
        simpa only [Finset.pair_comm 2 6, path_omit_pair l hc] using pac.1
      have d : ev r ({7} : Finset Nat) = true := by
        simpa only [path_omit_pair r hb] using pbd.2
      have nL : ev l ({2,7} : Finset Nat) = true := by
        rw [Finset.pair_comm 2 7, path_omit_pair l hd, a]
      have nR : ev r ({2,7} : Finset Nat) = true := by
        rw [path_omit_pair r ha, d]
      simp [ev, nL, nR] at nad
    · have a : ev r ({2} : Finset Nat) = true := by
        simpa only [Finset.pair_comm 2 6, path_omit_pair r hc] using pac.2
      have d : ev l ({7} : Finset Nat) = true := by
        simpa only [path_omit_pair l hb] using pbd.1
      have nL : ev l ({2,7} : Finset Nat) = true := by
        rw [path_omit_pair l ha, d]
      have nR : ev r ({2,7} : Finset Nat) = true := by
        rw [Finset.pair_comm 2 7, path_omit_pair r hd, a]
      simp [ev, nL, nR] at nad
  | either l r il ir =>
    change pos l ∧ pos r at hp
    change linear l ∧ linear r ∧ Disjoint (support l) (support r) at hl
    simp only [ev, Bool.or_eq_false_iff] at sa sb sc sd nad
    simp only [ev, Bool.or_eq_true] at pac pbc pbd
    have locate {x y : Nat}
        (sx : ev l ({x} : Finset Nat) = false ∧ ev r ({x} : Finset Nat) = false)
        (sy : ev l ({y} : Finset Nat) = false ∧ ev r ({y} : Finset Nat) = false)
        (p : ev l ({x,y} : Finset Nat) = true ∨ ev r ({x,y} : Finset Nat) = true) :
        (x ∈ support l ∧ y ∈ support l ∧ ev l ({x,y} : Finset Nat) = true) ∨
        (x ∈ support r ∧ y ∈ support r ∧ ev r ({x,y} : Finset Nat) = true) := by
      rcases p with p | p
      · obtain ⟨hx,hy⟩ := path_inside l sx.1 sy.1 p
        exact Or.inl ⟨hx,hy,p⟩
      · obtain ⟨hx,hy⟩ := path_inside r sx.2 sy.2 p
        exact Or.inr ⟨hx,hy,p⟩
    have ac := locate sa sc pac
    have bc := locate sb sc pbc
    have bd := locate sb sd pbd
    have separate (x : Nat) : ¬ (x ∈ support l ∧ x ∈ support r) :=
      fun h => Finset.disjoint_left.mp hl.2.2 h.1 h.2
    have db := separate 3
    have dc := separate 6
    have side :
        (ev l ({2,6} : Finset Nat) = true ∧ ev l {3,6} = true ∧ ev l {3,7} = true) ∨
        (ev r ({2,6} : Finset Nat) = true ∧ ev r {3,6} = true ∧ ev r {3,7} = true) :=
      path_one_side ac bc bd db dc
    rcases side with ⟨ac',bc',bd'⟩ | ⟨ac',bc',bd'⟩
    · exact il hp.1 hl.1 sa.1 sb.1 sc.1 sd.1 ac' bc' bd' nad.1
    · exact ir hp.2 hl.2.1 sa.2 sb.2 sc.2 sd.2 ac' bc' bd' nad.2

end PEqualNP.Outside.L_meta_71160

namespace PEqualNP.Outside.L_meta_71160
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private def table (i j : Fin 5) : Bool :=
  Nat.testBit 9669665 (5 * i.val + j.val)

private theorem rowProfileCount :
    ((Finset.univ : Finset (Fin 5)).image
      (fun i => Finset.univ.filter (fun j : Fin 5 => table i j = true))).card = 4 := by
  decide +kernel

private theorem colProfileCount :
    ((Finset.univ : Finset (Fin 5)).image
      (fun j => Finset.univ.filter (fun i : Fin 5 => table i j = true))).card = 5 := by
  decide +kernel

private theorem duplicateRows :
    ∀ i j : Fin 5, i ≠ j → (∀ k : Fin 5, table i k = table j k) →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  decide +kernel

private theorem leastColumn :
    ∀ j : Fin 5, (∀ i k : Fin 5, table i j = true → table i k = true) → j = 4 := by
  decide +kernel

private theorem ruleOut
    (path : ∀ e : PExpr, pos e → linear e →
      ev e ({2} : Finset Nat) = false → ev e ({3} : Finset Nat) = false →
      ev e ({6} : Finset Nat) = false → ev e ({7} : Finset Nat) = false →
      ev e ({2,6} : Finset Nat) = true → ev e ({3,6} : Finset Nat) = true →
      ev e ({3,7} : Finset Nat) = true → ev e ({2,7} : Finset Nat) = false → False)
    (C : Circuit) (hb : FanInTwo C) (hsize : C.size ≤ 6) (rep : Represents table C) :
    False := by
  let e := outputExpr 10 C
  let S := support e
  have he (i j : Fin 5) : ev e (atPair i j) = table i j :=
    (outputExpr_oneEach C hb i j).trans (rep i j)
  let U : Finset (Fin 5) := Finset.univ
  let R := U.filter fun i => i.val ∈ S
  let T := U.filter fun j => 5+j.val ∈ S
  have counts := profile_count table U U S (ev e) (expr_supported e) he
  change R.card + T.card ≤ S.card ∧
    (U.image (fun i => U.filter (fun j => table i j = true))).card ≤ R.card+1 ∧
    (U.image (fun j => U.filter (fun i => table i j = true))).card ≤ T.card+1 at counts
  have hr : (U.image (fun i => U.filter (fun j => table i j = true))).card = 4 :=
    rowProfileCount
  have ht : (U.image (fun j => U.filter (fun i => table i j = true))).card = 5 :=
    colProfileCount
  obtain ⟨sumCard, rowCard, colCard⟩ := counts
  have budget := cone_output_budget 10 C
  have cap : S.card ≤ C.size+1 := budget.cap
  have rcard : R.card = 3 := by omega
  have tcard : T.card = 4 := by omega
  obtain ⟨positive, once⟩ := budget.full (by change S.card = C.size+1; omega)
  let O := U \ R
  have ocard : O.card = 2 := by
    have hsub : R ⊆ U := Finset.filter_subset _ _
    change (U \ R).card = 2
    rw [Finset.card_sdiff_of_subset hsub, rcard]
    decide
  obtain ⟨i,j, hij, ho⟩ := Finset.card_eq_two.mp ocard
  have omitRow (k : Fin 5) (hk : k ∈ O) : k.val ∉ S := by
    simpa [O,R,U] using hk
  have hi := omitRow i (by rw [ho]; simp)
  have hj := omitRow j (by rw [ho]; simp)
  have h0 : (0 : Nat) ∉ S := by
    rcases duplicateRows i j hij (row_agreement (expr_supported e) he i j hi hj) with h | h
    · simpa [h.1] using hi
    · simpa [h.2] using hj
  let Q := U \ T
  have qcard : Q.card = 1 := by
    have hsub : T ⊆ U := Finset.filter_subset _ _
    change (U \ T).card = 1
    rw [Finset.card_sdiff_of_subset hsub, tcard]
    decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  have miss : 5+k.val ∉ S := by
    simpa [Q,T,U] using hk
  have omitCol (l : Fin 5) :
      ev e (atPair l k) = ev e ({l.val} : Finset Nat) := by
    apply expr_supported
    simpa only [atPair, Finset.pair_comm l.val] using omitted_eq (t := l.val) S miss
  have hbot : k = 4 := leastColumn k (by
    intro l m hl
    have start : ev e ({l.val} : Finset Nat) = true := (omitCol l).symm.trans ((he l k).trans hl)
    have hsub : ({l.val} : Finset Nat) ⊆ atPair l m := by simp [atPair]
    exact (he l m).symm.trans (expr_pos_mono e positive _ _ hsub start))
  have singletonRow (l : Fin 5) : ev e ({l.val} : Finset Nat) = table l 4 := by
    rw [← hbot]
    exact (omitCol l).symm.trans (he l k)
  have singletonCol (l : Fin 5) : ev e ({5+l.val} : Finset Nat) = table 0 l := by
    have omitted : ev e (atPair (0 : Fin 5) l) = ev e ({5+l.val} : Finset Nat) :=
      expr_supported e _ _ (omitted_eq S h0)
    exact omitted.symm.trans (he 0 l)
  apply path e positive once
  · exact (singletonRow 2).trans (by decide +kernel)
  · exact (singletonRow 3).trans (by decide +kernel)
  · exact (singletonCol 1).trans (by decide +kernel)
  · exact (singletonCol 2).trans (by decide +kernel)
  · exact (he 2 1).trans (by decide +kernel)
  · exact (he 3 1).trans (by decide +kernel)
  · exact (he 3 2).trans (by decide +kernel)
  · exact (he 2 2).trans (by decide +kernel)

end PEqualNP.Outside.L_meta_71160

open PEqualNP.Outside.L_meta_71160 in
theorem PEqualNP.Outside.L_meta_71160 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669665 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hb, _, hs, rep⟩
  exact ruleOut path_obstruction C hb hs rep
