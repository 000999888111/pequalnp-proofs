import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7512

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def reads (g : Gate) := match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def pred (n : ℕ) (g : Gate) (W : Finset ℕ) :=
  if n ∈ W then W.erase n ∪ (reads g).toFinset else W

def need : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _, [], W => W
  | n, g :: gs, W => pred n g (need (n+1) gs W)

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

def values (gs : List Gate) (x : List Bool) :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x

def respects (R : Bool → Bool → Prop) (g : Gate) :=
  ∀ u v : ℕ → Bool, (∀ k ∈ reads g, R (u k) (v k)) →
    R (g.op.eval (g.inputs.map u)) (g.op.eval (g.inputs.map v))

theorem transfer (R : Bool → Bool → Prop) (gs : List Gate) (W : Finset ℕ)
    (hr : ∀ g ∈ gs, respects R g) (x y : List Bool) (hn : y.length = x.length)
    (ha : ∀ k ∈ need x.length gs W, R (x.getD k false) (y.getD k false)) :
    ∀ k ∈ W, R ((values gs x).getD k false) ((values gs y).getD k false) := by
  induction gs generalizing x y with
  | nil => exact ha
  | cons g gs ih =>
    let xv := g.op.eval (g.inputs.map fun k => x.getD k false)
    let yv := g.op.eval (g.inputs.map fun k => y.getD k false)
    let U := need (x.length+1) gs W
    apply ih (fun p hp => hr p (List.mem_cons_of_mem _ hp)) (x ++ [xv]) (y ++ [yv]) (by simp [hn])
    simp only [List.length_append, List.length_singleton]
    intro j hj
    change j ∈ U at hj
    change ∀ k ∈ pred x.length g U, _ at ha
    by_cases hjn : j = x.length
    · subst j
      have hx : (x ++ [xv]).getD x.length false = xv := by simp
      have hy : (y ++ [yv]).getD x.length false = yv := by rw [← hn]; simp
      rw [hx, hy]
      apply hr g List.mem_cons_self _ _
      intro k hk
      exact ha k (by simp [pred, hj, hk])
    · rw [getD_snoc_ne _ _ _ _ hjn, getD_snoc_ne _ _ _ _ (by rwa [hn])]
      apply ha
      by_cases hh : x.length ∈ U <;> simp [pred, hh, hj, hjn]

theorem eqRespects (g : Gate) : respects Eq g := by
  intro u v h
  cases g with | mk op ins =>
    cases op <;> simp only [reads] at h
    all_goals first
      | exact congrArg _ (List.map_congr_left h)
      | cases ins with
        | nil => rfl
        | cons a l => simp only [List.map_cons, GateOp.eval, List.headD_cons]; rw [h a (by simp)]

theorem one_bit {n m : ℕ} (u : Fin n) (v : Fin m) (k : ℕ) :
    (oneEach u v).getD k false = decide (k = u.val ∨ k = n + v.val) := by
  unfold oneEach
  by_cases h : k < n
  · rw [List.getD_append _ _ _ _ (by simpa)]
    have hk : k ≠ n + v.val := by omega
    simp [h, hk, Fin.ext_iff]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have hk : k ≠ u.val := by omega
    by_cases hv : k - n < m
    · have iff : k - n = v.val ↔ k = n + v.val := by omega
      simp [hv, hk, Fin.ext_iff, iff]
    · have ne : k ≠ n + v.val := by omega
      simp [hv, hk, ne]

def pos {n : ℕ} (f : Fin n → Bool) := Finset.univ.filter (fun i => f i = true)

theorem has_both {n : ℕ} (f : Fin n → Bool) (hp : 0 < (pos f).card)
    (hl : (pos f).card < n) : ∀ z : Bool, ∃ i, f i = z := by
  intro z
  cases z
  · have h : 0 < (pos f)ᶜ.card := by simpa only [Finset.card_compl, Fintype.card_fin] using Nat.sub_pos_of_lt hl
    obtain ⟨i,hi⟩ := Finset.card_pos.mp h
    exact ⟨i, by simpa [pos] using hi⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

inductive Expr where
  | atom : ℕ → Expr
  | neg : Expr → Expr
  | join : Bool → Expr → Expr → Expr

def joinBool (kind a b : Bool) := if kind then a && b else a || b
def joinGate (kind : Bool) : GateOp := if kind then .and else .or

def Expr.size : Expr → ℕ
  | .atom _ => 0
  | .neg e => e.size+1
  | .join _ a b => a.size+b.size+1

def Expr.val (x : List Bool) : Expr → Bool
  | .atom i => x.getD i false
  | .neg e => !(e.val x)
  | .join kind a b => joinBool kind (a.val x) (b.val x)

def Expr.fits (n : ℕ) : Expr → Prop
  | .atom i => i < n
  | .neg e => e.fits n
  | .join _ a b => a.fits n ∧ b.fits n

def Expr.build (n : ℕ) : Expr → Circuit
  | .atom i => ⟨[],i⟩
  | .neg e =>
    let T := e.build n
    ⟨T.gates ++ [⟨.not,[T.output]⟩], n+e.size⟩
  | .join k a b =>
    let L := a.build n
    let R := b.build (n+a.size)
    ⟨L.gates ++ R.gates ++ [⟨joinGate k,[L.output,R.output]⟩],n+a.size+b.size⟩

theorem Expr.shape (e : Expr) (n : ℕ) : (e.build n).gates.length = e.size ∧
    FanInTwo (e.build n) := by
  induction e generalizing n with
  | atom i => simp [Expr.build,Expr.size,FanInTwo]
  | neg e ih =>
    obtain ⟨hl,hg⟩ := ih n
    refine ⟨by simp [Expr.build,Expr.size,hl], ?_⟩
    intro g h
    simp only [Expr.build, List.mem_append, List.mem_singleton] at h
    rcases h with h|rfl
    · exact hg _ h
    · simp
  | join k a b ihA ihB =>
    obtain ⟨hla,hga⟩ := ihA n
    obtain ⟨hlb,hgb⟩ := ihB (n+a.size)
    refine ⟨by simp [Expr.build,Expr.size,hla,hlb,Nat.add_assoc], ?_⟩
    intro g h
    simp only [Expr.build, List.mem_append, List.mem_singleton] at h
    rcases h with (h|h)|rfl
    · exact hga _ h
    · exact hgb _ h
    · cases k <;> simp [joinGate]

theorem Expr.fit_mono (e : Expr) {n m : ℕ} (h : e.fits n) (hm : n ≤ m) : e.fits m := by
  induction e with
  | atom i => exact lt_of_lt_of_le h hm
  | neg a ih => exact ih h
  | join k a b ha hb => exact ⟨ha h.1, hb h.2⟩

theorem Expr.val_agree (e : Expr) (x y : List Bool) (n : ℕ) (hf : e.fits n)
    (hh : ∀ i < n, x.getD i false = y.getD i false) : e.val x = e.val y := by
  induction e with
  | atom i => exact hh i hf
  | neg a ih => simp [Expr.val, ih hf]
  | join k a b ha hb => simp [Expr.val,ha hf.1,hb hf.2]

theorem Expr.out_bound (e : Expr) (n : ℕ) (h : e.fits n) :
    (e.build n).output < n + e.size := by
  cases e with
  | atom i => simpa [Expr.build,Expr.size,Expr.fits] using h
  | neg e => simp [Expr.build,Expr.size]
  | join k a b => simp [Expr.build,Expr.size]; omega

def steps (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x

theorem steps_length (x : List Bool) (gs : List Gate) :
    (steps x gs).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [steps]
  | cons g gs ih =>
    change (steps (x ++ [_]) gs).length = x.length+(g::gs).length
    rw [ih]
    simp
    omega

theorem steps_prefix (x : List Bool) (gs : List Gate) (i : ℕ) (h : i < x.length) :
    (steps x gs).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change (steps (x ++ [_]) gs).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ h]

theorem steps_append (x : List Bool) (p q : List Gate) :
    steps x (p++q) = steps (steps x p) q := List.foldl_append

theorem last_bool (x : List Bool) (v : Bool) : (x ++ [v]).getD x.length false = v := by simp

theorem Expr.correct (e : Expr) (x : List Bool) (hf : e.fits x.length) :
    (e.build x.length).eval x = e.val x := by
  induction e generalizing x with
  | atom i => rfl
  | neg e ih =>
    let c := e.build x.length
    let y := steps x c.gates
    have hl : y.length = x.length + e.size := by simp [y,c,steps_length,(e.shape x.length).1]
    have heval : y.getD c.output false = e.val x := ih x hf
    change (steps x (c.gates ++ [_])).getD (x.length + e.size) false = _
    rw [steps_append]
    change (y ++ [!(y.getD c.output false)]).getD (x.length+e.size) false = _
    rw [←hl]
    rw [last_bool,heval]
    rfl
  | join k a b ia ib =>
    let l := a.build x.length
    let y := steps x l.gates
    have hyl : y.length = x.length + a.size := by simp [y,l,steps_length,(a.shape x.length).1]
    let r := b.build y.length
    let z := steps y r.gates
    have hzl : z.length = x.length + a.size + b.size := by
      change (steps y (b.build y.length).gates).length = _
      rw [steps_length,(b.shape y.length).1,hyl]
    have hla : z.getD l.output false = a.val x := by
      calc z.getD l.output false = y.getD l.output false :=
             steps_prefix _ _ _ (by rw [hyl]; exact a.out_bound _ hf.1)
           _ = _ := ia x hf.1
    have hrb : z.getD r.output false = b.val x := by
      calc z.getD r.output false = b.val y :=
             ib y (b.fit_mono hf.2 (by rw [hyl]; omega))
           _ = _ := b.val_agree y x x.length hf.2 (steps_prefix x l.gates)
    change (steps x (l.gates ++ (b.build (x.length+a.size)).gates ++ [_])).getD
      (x.length+a.size+b.size) false = _
    rw [←hyl]
    change (steps x (l.gates ++ r.gates ++ [⟨joinGate k,[l.output,r.output]⟩])).getD _ false = _
    rw [steps_append,steps_append]
    change (z ++ [(joinGate k).eval [z.getD l.output false,z.getD r.output false]]).getD _ false = _
    rw [hyl, hzl.symm, last_bool, hla, hrb]
    cases k <;> simp [Expr.val,joinGate,joinBool,GateOp.eval]

def collect : ℕ → List ℕ → Expr
  | a, [] => .atom a
  | a, b::t => .join false (.atom a) (collect b t)

theorem collect_spec (a : ℕ) (l : List ℕ) :
    (collect a l).size = l.length ∧
    (∀ n, (∀ i ∈ a::l, i < n) → (collect a l).fits n) ∧
    ∀ w, (collect a l).val w = true ↔ ∃ i ∈ a::l, w.getD i false = true := by
  induction l generalizing a with
  | nil => simp [collect,Expr.size,Expr.val,Expr.fits]
  | cons b l ih =>
    obtain ⟨hs,hf,hv⟩ := ih b
    refine ⟨by simp [collect,Expr.size,hs], ?_, ?_⟩
    · intro n h
      exact ⟨h a List.mem_cons_self,hf _ (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩
    · intro w
      simp only [collect,Expr.val,joinBool,Bool.false_eq_true,ite_false,Bool.or_eq_true,hv]
      simp

theorem choose_wires {α : Type} [DecidableEq α] (T : Finset α) (wire : α → ℕ) (d : ℕ)
    (non : T.Nonempty) (bound : ∀ i, wire i < d) :
    ∃ e : Expr, e.size+1 = T.card ∧ e.fits d ∧
      ∀ w, e.val w = true ↔ ∃ i ∈ T, w.getD (wire i) false = true := by
  let l := T.toList.map wire
  have hlen : l.length = T.card := by simp [l]
  have mem (k : ℕ) : k ∈ l ↔ ∃ i ∈ T, wire i = k := by simp [l]
  cases hl : l with
  | nil =>
    rw [hl] at hlen
    have := Finset.card_pos.mpr non
    simp at hlen
    omega
  | cons a as =>
    obtain ⟨hs,hf,hv⟩ := collect_spec a as
    refine ⟨collect a as, ?_, ?_, ?_⟩
    · rw [hs, ←hlen, hl, List.length_cons]
    · apply hf
      intro k hk
      rw [←hl] at hk
      obtain ⟨j,_,rfl⟩ := (mem _).mp hk
      exact bound j
    · intro w
      rw [hv, ←hl]
      constructor
      · rintro ⟨k,hk,h⟩
        obtain ⟨j,hj,rfl⟩ := (mem _).mp hk
        exact ⟨j,hj,h⟩
      · rintro ⟨j,hj,h⟩
        exact ⟨_,(mem _).mpr ⟨j,hj,rfl⟩,h⟩

def side {n : ℕ} (f : Fin n → Bool) (b : Bool) := Finset.univ.filter (fun i => f i = b)

theorem side_count {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    (side f b).card = if b then (pos f).card else n - (pos f).card := by
  cases b
  · have he : side f false = (pos f)ᶜ := by ext i; simp [side,pos]
    rw [he, Finset.card_compl]; simp
  · rfl

theorem row_selector {n m : ℕ} (f : Fin n → Bool) (b : Bool) (hit : ∃ i, f i = b) :
    ∃ e : Expr, e.size+1 = (side f b).card ∧ e.fits (n+m) ∧
      ∀ u : Fin n, ∀ v : Fin m, e.val (oneEach u v) = decide (f u = b) := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨e,hs,hf,hv⟩ := choose_wires (side f b) Fin.val (n+m)
    ⟨i,by simp [side,hi]⟩ (fun t => by omega)
  refine ⟨e,hs,hf,?_⟩
  intro u v
  have iff : e.val (oneEach u v) = true ↔ f u = b := by
    rw [hv]
    constructor
    · rintro ⟨j,hj,hbit⟩
      simp only [one_bit, decide_eq_true_eq] at hbit
      have he : j = u := Fin.ext (by rcases hbit with h|h <;> omega)
      simpa [side,he] using hj
    · intro hu
      exact ⟨u,by simp [side,hu],by rw [one_bit]; simp⟩
  cases h : e.val (oneEach u v) <;> simp_all

theorem col_selector {n m : ℕ} (g : Fin m → Bool) (b : Bool) (hit : ∃ i, g i = b) :
    ∃ e : Expr, e.size+1 = (side g b).card ∧ e.fits (n+m) ∧
      ∀ u : Fin n, ∀ v : Fin m, e.val (oneEach u v) = decide (g v = b) := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨e,hs,hf,hv⟩ := choose_wires (side g b) (fun j => n+j.val) (n+m)
    ⟨i,by simp [side,hi]⟩ (fun t => by omega)
  refine ⟨e,hs,hf,?_⟩
  intro u v
  have iff : e.val (oneEach u v) = true ↔ g v = b := by
    rw [hv]
    constructor
    · rintro ⟨j,hj,hbit⟩
      simp only [one_bit, decide_eq_true_eq] at hbit
      have he : j = v := Fin.ext (by rcases hbit with h|h <;> omega)
      simpa [side,he] using hj
    · intro hu
      exact ⟨v,by simp [side,hu],by rw [one_bit]; simp⟩
  cases h : e.val (oneEach u v) <;> simp_all

def xorTail (xorMode : Bool) (n l r : ℕ) : List Gate :=
  [⟨.or,[l,r]⟩,⟨.and,[l,r]⟩,
   ⟨.not,[if xorMode then n+1 else n]⟩,
   ⟨joinGate xorMode,[if xorMode then n else n+1,n+2]⟩]

theorem xorTailOk (mode : Bool) (n l r : ℕ) (g : Gate) (h : g ∈ xorTail mode n l r) :
    g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  cases mode <;> simp [xorTail] at h <;> rcases h with rfl|rfl|rfl|rfl <;> simp [joinGate]

theorem xorTailVal (x : List Bool) (a b : ℕ) (ha : a < x.length) (hb : b < x.length)
    (mode : Bool) : (steps x (xorTail mode x.length a b)).getD (x.length+3) false =
      decide ((x.getD a false != x.getD b false) = mode) := by
  let l := x.getD a false
  let r := x.getD b false
  let y := x ++ [l || r]
  let z := y ++ [l && r]
  have ya : y.getD a false = l := List.getD_append _ _ _ _ ha
  have yb : y.getD b false = r := List.getD_append _ _ _ _ hb
  have yy : y.length = x.length+1 := by simp [y]
  have zz : z.length = x.length+2 := by simp [z,yy]
  have z0 : z.getD x.length false = (l || r) := by
    rw [show z.getD x.length false = y.getD x.length false from List.getD_append _ _ _ _ (by omega)]
    exact last_bool x _
  have z1 : z.getD (x.length+1) false = (l && r) := by
    rw [←yy]; exact last_bool y _
  have finish (d : Bool) (j : ℕ) (hj : j < z.length) (k : Bool) :
    let t := z ++ [d]
    (t ++ [joinBool k (t.getD j false) (t.getD (x.length+2) false)]).getD (x.length+3) false =
      joinBool k (z.getD j false) d := by
    intro t
    have tl : x.length+3 = t.length := by simp [t,zz]
    rw [tl,last_bool,List.getD_append z _ _ _ hj,←zz,last_bool]
  cases mode
  · change (steps x (xorTail false x.length a b)).getD _ false = _
    simp only [steps,xorTail,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,joinGate,
      Bool.false_eq_true,ite_false,GateOp.eval,List.any_cons,List.any_nil,List.all_cons,List.all_nil,
      List.headD_cons,id_eq,Bool.or_false,Bool.and_true]
    change ((y ++ [y.getD a false && y.getD b false]) ++ [_] ++ [_]).getD _ false = _
    rw [ya,yb]
    change ((z ++ [!(z.getD x.length false)]) ++ [_]).getD _ false = _
    calc
      _ = joinBool false (z.getD (x.length+1) false) (!(z.getD x.length false)) :=
        finish _ _ (by omega) false
      _ = _ := by
        rw [z0,z1]
        change joinBool false (l && r) (!(l || r)) = decide ((l != r) = false)
        cases l <;> cases r <;> decide
  · simp only [steps,xorTail,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,joinGate,
      ite_true,GateOp.eval,List.any_cons,List.any_nil,List.all_cons,List.all_nil,
      List.headD_cons,id_eq,Bool.or_false,Bool.and_true]
    change ((y ++ [y.getD a false && y.getD b false]) ++ [_] ++ [_]).getD _ false = _
    rw [ya,yb]
    change ((z ++ [!(z.getD (x.length+1) false)]) ++ [_]).getD _ false = _
    calc
      _ = joinBool true (z.getD x.length false) (!(z.getD (x.length+1) false)) :=
        finish _ _ (by omega) true
      _ = _ := by
        rw [z0,z1]
        change joinBool true (l || r) (!(l && r)) = decide ((l != r) = true)
        cases l <;> cases r <;> decide

theorem minimal_side {n : ℕ} (f : Fin n → Bool) :
    ∃ b : Bool, (side f b).card = min (pos f).card (n - (pos f).card) := by
  by_cases h : (pos f).card ≤ n - (pos f).card
  · exact ⟨true,by simp [side_count,min_eq_left h]⟩
  · exact ⟨false,by simp [side_count,min_eq_right (by omega : n-(pos f).card ≤ (pos f).card)]⟩

def combineXor (l r : Expr) (n : ℕ) (mode : Bool) : Circuit :=
  let c := l.build n
  let d := r.build (n+l.size)
  ⟨c.gates ++ d.gates ++ xorTail mode (n+l.size+r.size) c.output d.output,n+l.size+r.size+3⟩

theorem combineXor_spec (l r : Expr) (n : ℕ) (mode : Bool) (lf : l.fits n) (rf : r.fits n) :
    FanInTwo (combineXor l r n mode) ∧ (combineXor l r n mode).size = l.size+r.size+4 ∧
    ∀ x : List Bool, x.length = n →
      (combineXor l r n mode).eval x = decide ((l.val x != r.val x) = mode) := by
  obtain ⟨hlen,hfc⟩ := l.shape n
  obtain ⟨dlen,hfd⟩ := r.shape (n+l.size)
  refine ⟨?_,?_,?_⟩
  · intro g hg
    simp only [combineXor,List.mem_append] at hg
    rcases hg with (h|h)|h
    · exact hfc _ h
    · exact hfd _ h
    · exact xorTailOk _ _ _ _ g h
  · simp [combineXor,Circuit.size,hlen,dlen,xorTail,Nat.add_assoc]
  · intro x len
    let c := l.build n
    let d := r.build (n+l.size)
    let y := steps x c.gates
    let z := steps y d.gates
    have hy : y.length = n+l.size := by simp [y,c,steps_length,len,hlen]
    have hz : z.length = n+l.size+r.size := by simp [z,d,steps_length,hy,dlen]
    have hc : c.output < y.length := by rw [hy]; exact l.out_bound _ lf
    have hd : d.output < z.length := by rw [hz]; exact r.out_bound _ (r.fit_mono rf (by omega))
    have ha : z.getD c.output false = l.val x := by
      rw [show z.getD c.output false = y.getD c.output false from steps_prefix _ _ _ hc]
      have := l.correct x (len ▸ lf)
      change (l.build n).eval x = _
      simpa only [len] using this
    have hb : z.getD d.output false = r.val x := by
      have eq : r.val y = r.val x := r.val_agree y x n rf (fun i hi => steps_prefix _ _ _ (len ▸ hi))
      have fit : r.fits y.length := r.fit_mono rf (by omega)
      have val := r.correct y fit
      rw [hy] at val
      exact val.trans eq
    change (steps x (c.gates++d.gates++xorTail mode (n+l.size+r.size) _ _)).getD _ false = _
    rw [steps_append,steps_append]
    change (steps z (xorTail mode (n+l.size+r.size) c.output d.output)).getD
      (n+l.size+r.size+3) false = _
    rw [←hz,xorTailVal _ _ _ (by omega) hd,ha,hb]

theorem xor_upper {n m s : ℕ} {f : Fin n → Bool} {g : Fin m → Bool}
    (hf : 0 < (pos f).card) (hfn : (pos f).card < n)
    (hg : 0 < (pos g).card) (hgm : (pos g).card < m)
    (hs : min (pos f).card (n-(pos f).card) + min (pos g).card (m-(pos g).card) + 2 ≤ s) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents (fun u v => decide (f u ≠ g v)) C := by
  obtain ⟨b,hb⟩ := minimal_side f
  obtain ⟨d,hd⟩ := minimal_side g
  obtain ⟨l,ls,lf,lv⟩ := row_selector (m:=m) f b (has_both f hf hfn b)
  obtain ⟨r,rs,rf,rv⟩ := col_selector (n:=n) g d (has_both g hg hgm d)
  obtain ⟨fan,sz,val⟩ := combineXor_spec l r (n+m) (b==d) lf rf
  refine ⟨_,fan,by omega,?_⟩
  intro u v
  change (combineXor l r (n+m) (b==d)).eval (oneEach u v) = decide (f u ≠ g v)
  rw [val _ (by simp [oneEach]),lv,rv]
  cases b <;> cases d <;> cases f u <;> cases g v <;> decide

inductive Cell where
  | lit (b : Bool)
  | wire (n : ℕ)


def Cell.val (x : List Bool) : Cell → Bool
  | .lit b => b
  | .wire j => x.getD j false

def Cell.ok (n : ℕ) : Cell → Prop
  | .lit _ => True
  | .wire j => j < n

inductive Act where
  | reuse (c : Cell)
  | add (g : Gate)

def invert : Cell → Act
  | .lit a => .reuse (.lit (!a))
  | .wire j => .add ⟨.not,[j]⟩

def merge (k : Bool) : Cell → Cell → Act
  | .lit a, b => .reuse (if a = k then b else .lit a)
  | a, .lit b => .reuse (if b = k then a else .lit b)
  | .wire a, .wire b => .add ⟨joinGate k,[a,b]⟩

def combine (k : Bool) : List Cell → Act
  | [] => .reuse (.lit k)
  | [a] => .reuse a
  | a::b::_ => merge k a b

def reduceOp (g : Gate) (env : List Cell) : Act :=
  let args := g.inputs.map (fun j => env.getD j (.lit false))
  match g.op with
  | .not => invert (args.headD (.lit false))
  | .and => combine true args
  | .or => combine false args
  | _ => .reuse (.lit false)

def Act.val (x : List Bool) : Act → Bool
  | .reuse c => c.val x
  | .add g => g.op.eval (g.inputs.map fun j => x.getD j false)

def Act.ok (n : ℕ) : Act → Prop
  | .reuse c => c.ok n
  | .add g => g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2

theorem env_read (env : List Cell) (x : List Bool) (j : ℕ) :
    (env.map (Cell.val x)).getD j false = (env.getD j (.lit false)).val x := by
  by_cases h : j < env.length <;> simp [List.getD_eq_getElem?_getD, h, Cell.val]

theorem cell_ok_get (env : List Cell) (n : ℕ) (h : ∀ c ∈ env, Cell.ok n c) (j : ℕ) :
    (env.getD j (.lit false)).ok n := by
  by_cases hj : j < env.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

theorem combine_spec (k : Bool) (args : List Cell) (x : List Bool) (n : ℕ)
    (h : ∀ c ∈ args, Cell.ok n c) (hlen : args.length ≤ 2) :
    (combine k args).val x = (joinGate k).eval (args.map (Cell.val x)) ∧ (combine k args).ok n := by
  rcases args with _|⟨a, _ | ⟨b,t⟩⟩
  · cases k <;> simp [combine,Act.val,Act.ok,Cell.ok,Cell.val,joinGate,GateOp.eval]
  · have ha := h a List.mem_cons_self
    cases k <;> simp [combine,Act.val,Act.ok,ha,joinGate,GateOp.eval]
  · have ht : t = [] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at hlen; omega
    subst t
    have ha := h a List.mem_cons_self
    have hb := h b (by simp)
    cases a with
    | lit a =>
      cases a <;> cases k <;> simp [combine, merge,Act.val,Act.ok,Cell.val,Cell.ok,joinGate,GateOp.eval] <;> assumption
    | wire a =>
      cases b with
      | lit b =>
        cases b <;> cases k <;> simp [combine, merge,Act.val,Act.ok,Cell.val,Cell.ok,joinGate,GateOp.eval] at * <;> assumption
      | wire b =>
        cases k <;> simp [combine,merge,Act.val,Act.ok,Cell.val,joinGate,GateOp.eval]

theorem reduce_spec (g : Gate) (env : List Cell) (x : List Bool) (n : ℕ)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ c ∈ env, Cell.ok n c) :
    (reduceOp g env).val x = g.op.eval (g.inputs.map fun j => (env.getD j (.lit false)).val x) ∧
      (reduceOp g env).ok n := by
  let args := g.inputs.map fun j => env.getD j (.lit false)
  have hlen : args.length ≤ 2 := by simpa [args] using hg.2
  have hok : ∀ c ∈ args, c.ok n := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact cell_ok_get env n h j
  rcases hg.1 with hn | hn | hn
  · simpa [reduceOp,hn,args,joinGate,List.map_map,Function.comp_def] using
      combine_spec true args x n hok hlen
  · simpa [reduceOp,hn,args,joinGate,List.map_map,Function.comp_def] using
      combine_spec false args x n hok hlen
  · change g.op = .not at hn
    rw [reduceOp,hn]
    cases hs : g.inputs with
    | nil => simp [invert,Act.val,Act.ok,Cell.val,Cell.ok,GateOp.eval]
    | cons j js =>
      simp only [List.map_cons, List.headD_cons, GateOp.eval]
      cases he : env.getD j (.lit false) with
      | lit b => simp [invert,Act.val,Act.ok,Cell.val,Cell.ok]
      | wire i => simp [invert,Act.val,Act.ok,Cell.val,GateOp.eval]

theorem reduce_uses (g : Gate) (env : List Cell) (k : ℕ) (hk : k ∈ reads g)
    (he : env.getD k (.lit false) = .lit false) (h : g.inputs.length ≤ 2) :
    ∃ c, reduceOp g env = .reuse c := by
  rcases g with ⟨op,ins⟩
  rcases ins with _|⟨a,_|⟨b,t⟩⟩
  · cases op <;> simp [reads] at hk
  · cases op <;> simp [reads] at hk <;> subst a <;> simp [-List.getD_eq_getElem?_getD,reduceOp,he,combine,invert]
  · have ht : t = [] := by apply List.length_eq_zero_iff.mp; change t.length + 1 + 1 ≤ 2 at h; omega
    subst t
    cases op <;> simp [reads] at hk
    all_goals first
      | exact ⟨.lit false,rfl⟩
      | subst a; simp [-List.getD_eq_getElem?_getD,reduceOp,he,invert]
      | rcases hk with rfl|rfl <;> simp [-List.getD_eq_getElem?_getD,reduceOp,he,combine,merge];
          cases env.getD _ (.lit false) <;> exact ⟨_,rfl⟩

abbrev legal (g : Gate) := g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2

structure Pack where
  gates : List Gate
  env : List Cell

def initial (n k : ℕ) : Pack :=
  ⟨[],List.ofFn fun i : Fin n => if i.val = k then .lit false else .wire i.val⟩

def advance (n : ℕ) (p : Pack) (g : Gate) : Pack :=
  match reduceOp g p.env with
  | .reuse c => ⟨p.gates,p.env ++ [c]⟩
  | .add e => ⟨p.gates++[e],p.env++[.wire (n+p.gates.length)]⟩

structure Sound (n k : ℕ) (p : Pack) (input current : List Bool) : Prop where
  legalG : ∀ g ∈ p.gates, legal g
  safe : ∀ c ∈ p.env, c.ok (n+p.gates.length)
  inbounds : k < p.env.length
  fixed : p.env.getD k (.lit false) = .lit false
  interp : p.env.map (Cell.val (steps input p.gates)) = current

theorem initial_sound (n k : ℕ) (hk : k < n) (x : List Bool) (len : x.length = n)
    (zero : x.getD k false = false) : Sound n k (initial n k) x x := by
  refine ⟨by simp [initial], ?_, by simpa [initial], ?_, ?_⟩
  · intro c hc
    simp only [initial, List.mem_ofFn] at hc
    obtain ⟨i,rfl⟩ := hc
    split_ifs <;> simp [Cell.ok,initial]
  · simp [initial,hk]
  · apply List.ext_getElem
    · simp [initial,len]
    · intro j ha hb
      by_cases he : j = k
      · subst j
        rw [List.getD_eq_getElem _ _ hb] at zero
        simp [initial,steps,Cell.val,zero]
      · simp [initial,steps,he,Cell.val,hb]

theorem cell_prefix (x : List Bool) (v : Bool) (c : Cell) (h : c.ok x.length) :
    c.val (x++[v]) = c.val x := by
  cases c with
  | lit _ => rfl
  | wire j => exact List.getD_append _ _ _ _ h

theorem advance_sound (n k : ℕ) (p : Pack) (x w : List Bool) (g : Gate) (hg : legal g)
    (len : x.length = n) (hs : Sound n k p x w) :
    Sound n k (advance n p g) x (w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) := by
  let y := steps x p.gates
  have hy : y.length = n+p.gates.length := by simp [y,steps_length,len]
  have hv (j : ℕ) : w.getD j false = (p.env.getD j (.lit false)).val y := by
    rw [←hs.interp]
    exact env_read _ _ _
  obtain ⟨hev,hok⟩ := reduce_spec g p.env y (n+p.gates.length) hg hs.safe
  have he : (reduceOp g p.env).val y = g.op.eval (g.inputs.map fun j => w.getD j false) := by
    simpa only [hv] using hev
  have inb := hs.inbounds
  cases hact : reduceOp g p.env with
  | reuse c =>
    simp only [advance,hact]
    rw [hact] at hok he
    refine ⟨hs.legalG,?_,by simp; omega,?_,?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with hh|hh
      · exact hs.safe _ hh
      · simp only [List.mem_singleton] at hh; subst d; exact hok
    · rw [List.getD_append _ _ _ _ hs.inbounds]
      exact hs.fixed
    · change (p.env++[c]).map (Cell.val (steps x p.gates)) = _
      rw [List.map_append,List.map_singleton,hs.interp]
      exact congrArg (fun v => w++[v]) he
  | add e =>
    simp only [advance,hact]
    rw [hact] at hok he
    let b := e.op.eval (e.inputs.map fun j => y.getD j false)
    have b_eq : b = g.op.eval (g.inputs.map fun j => w.getD j false) := he
    have hy' : steps x (p.gates++[e]) = y++[b] := by rw [steps_append]; rfl
    have hi' := hs.inbounds
    refine ⟨?_,?_,by simp; omega,?_,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact hs.legalG _ hq
      · simp only [List.mem_singleton] at hq; subst q; exact hok
    · intro c hc
      have bound : n+(p.gates++[e]).length = n+p.gates.length+1 := by simp; omega
      rw [bound]
      rcases List.mem_append.mp hc with hc|hc
      · have h := hs.safe c hc
        cases c with
        | lit _ => trivial
        | wire i => exact Nat.lt_succ_of_lt h
      · simp only [List.mem_singleton] at hc; subst c; exact Nat.lt_succ_self _
    · rw [List.getD_append _ _ _ _ hs.inbounds]
      exact hs.fixed
    · change (p.env++[Cell.wire (n+p.gates.length)]).map (Cell.val (steps x (p.gates++[e]))) = _
      rw [hy',List.map_append,List.map_singleton]
      have keep : p.env.map (Cell.val (y++[b])) = p.env.map (Cell.val y) := by
        apply List.map_congr_left
        intro c hc
        apply cell_prefix
        rw [hy]
        exact hs.safe _ hc
      rw [keep,hs.interp]
      change w ++ [(y++[b]).getD (n+p.gates.length) false] = _
      rw [←hy,last_bool,b_eq]

def charge (k : ℕ) (g : Gate) := if k ∈ reads g then 0 else 1

theorem advance_cost (n k : ℕ) (p : Pack) (g : Gate) (h : legal g)
    (fixed : p.env.getD k (.lit false) = .lit false) :
    (advance n p g).gates.length ≤ p.gates.length + charge k g := by
  by_cases read : k ∈ reads g
  · obtain ⟨c,hh⟩ := reduce_uses g p.env k read fixed h.2
    simp [advance,hh,charge,read]
  · cases hh : reduceOp g p.env <;> simp [advance,hh,charge,read]

theorem drive_sound (n k : ℕ) (x : List Bool) (len : x.length = n) (gs : List Gate)
    (hgs : ∀ g ∈ gs, legal g) (p : Pack) (w : List Bool) (hs : Sound n k p x w) :
    Sound n k (gs.foldl (advance n) p) x (steps w gs) ∧
    (gs.foldl (advance n) p).gates.length ≤ p.gates.length + (gs.map (charge k)).sum := by
  induction gs generalizing p w with
  | nil => simp [steps,hs]
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have ho := advance_sound n k p x w g hg len hs
    obtain ⟨h1,h2⟩ := ih (fun e he => hgs _ (List.mem_cons_of_mem _ he)) _ _ ho
    refine ⟨h1,?_⟩
    have h3 := advance_cost n k p g hg hs.fixed
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega

theorem charge_loss (gs : List Gate) (k : ℕ) :
    (gs.map (charge k)).sum ≤ gs.length ∧
    ((∃ g ∈ gs, k ∈ reads g) → (gs.map (charge k)).sum < gs.length) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases h : k ∈ reads g <;> simp [charge,h] at * <;> grind

theorem delete_wire (n k : ℕ) (hk : k < n) (C : Circuit) (fan : FanInTwo C)
    (used : ∃ g ∈ C.gates, k ∈ reads g) :
    ∃ (gs : List Gate) (o : Cell), (∀ g ∈ gs, legal g) ∧ gs.length < C.size ∧
      ∀ x : List Bool, x.length = n → x.getD k false = false → o.val (steps x gs) = C.eval x := by
  let p := C.gates.foldl (advance n) (initial n k)
  have run (x : List Bool) (len : x.length = n) (h : x.getD k false = false) :=
    drive_sound n k x len C.gates fan _ x (initial_sound n k hk x len h)
  have seed := run (List.replicate n false) (by simp) (by simp)
  refine ⟨p.gates,p.env.getD C.output (.lit false),seed.1.legalG,?_,?_⟩
  · have hc : p.gates.length ≤ (C.gates.map (charge k)).sum := by
      simpa only [p,initial,List.length_nil,Nat.zero_add] using seed.2
    exact lt_of_le_of_lt hc ((charge_loss _ k).2 used)
  · intro x len h
    have hh := (run x len h).1.interp
    change p.env.map (Cell.val (steps x p.gates)) = C.wires x at hh
    rw [←env_read,hh]
    rfl

abbrev Pattern := Fin 6 → Bool
def neither : Pattern := fun _ => false
def every : Pattern := fun _ => true
def conj (a b : Pattern) : Pattern := fun i => a i && b i
def disj (a b : Pattern) : Pattern := fun i => a i || b i
def inv (a : Pattern) : Pattern := fun i => !(a i)

def choices (p : List Pattern) : List Pattern :=
  ([neither,every] ++ p ++ p.map inv ++
    p.flatMap (fun a => p.flatMap (fun b => [conj a b,disj a b]))).eraseDups

def origin : List Pattern :=
  [neither, ![true,true,false,false,false,false], ![false,false,true,true,false,false],
   ![false,false,false,false,true,true], ![true,false,true,false,true,false],
   ![false,true,false,true,false,true]]
def bad1 : Pattern := ![false,true,true,false,true,false]
def bad2 : Pattern := ![true,false,false,true,false,true]

def misses : ℕ → List Pattern → Bool
  | 0, p => decide (bad1 ∉ p ∧ bad2 ∉ p)
  | d+1, p => decide (bad1 ∉ p ∧ bad2 ∉ p) && (choices p).all (fun v => misses d (v::p))

abbrev Word := BitVec 6

def unpack (b : Word) : Pattern := fun i => b.getLsbD i.val

theorem unpack_injective : Function.Injective unpack := by
  intro x y h
  exact BitVec.eq_of_getLsbD_eq_iff.mpr (fun j hj => congrFun h ⟨j,hj⟩)

theorem unpack_not (x : Word) : unpack (~~~x) = inv (unpack x) := by
  funext i
  simp [unpack,inv,i.isLt]

theorem unpack_and (x y : Word) : unpack (x &&& y) = conj (unpack x) (unpack y) := by
  funext i
  simp [unpack,conj]

theorem unpack_or (x y : Word) : unpack (x ||| y) = disj (unpack x) (unpack y) := by
  funext i
  simp [unpack,disj]

def wordChoices (q : List Word) : List Word :=
  ([0,63] ++ q ++ q.map (fun x => ~~~x) ++
    q.flatMap (fun x => q.flatMap (fun y => [x &&& y,x ||| y]))).eraseDups

def covered (p : List Pattern) (q : List Word) :=
  ∀ a ∈ p, ∃ b ∈ q, unpack b = a

theorem cover_choices {p : List Pattern} {q : List Word} (h : covered p q) :
    covered (choices p) (wordChoices q) := by
  intro a ha
  simp only [choices,List.mem_eraseDups,List.mem_append] at ha
  simp only [wordChoices,List.mem_eraseDups,List.mem_append]
  rcases ha with (((h0|hold)|hneg)|hpair)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h0
    rcases h0 with rfl|rfl
    · exact ⟨0,by simp,by funext i; fin_cases i <;> rfl⟩
    · exact ⟨63,by simp,by funext i; fin_cases i <;> rfl⟩
  · obtain ⟨b,hb,eq⟩ := h _ hold
    exact ⟨b,Or.inl (Or.inl (Or.inr hb)),eq⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hneg
    obtain ⟨b,hb,rfl⟩ := h _ hv
    exact ⟨~~~b,Or.inl (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)),unpack_not b⟩
  · obtain ⟨x,hx,z⟩ := List.mem_flatMap.mp hpair
    obtain ⟨y,hy,z⟩ := List.mem_flatMap.mp z
    obtain ⟨b,hb,rfl⟩ := h _ hx
    obtain ⟨c,hc,rfl⟩ := h _ hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl
    · exact ⟨b &&& c,Or.inr (List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,by simp⟩⟩),unpack_and _ _⟩
    · exact ⟨b ||| c,Or.inr (List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,by simp⟩⟩),unpack_or _ _⟩

def wordMiss : ℕ → List Word → Bool
  | 0,q => decide (22 ∉ q ∧ 41 ∉ q)
  | d+1,q => decide (22 ∉ q ∧ 41 ∉ q) && (wordChoices q).all (fun x => wordMiss d (x::q))

def safeWord (b : Word) := decide (b ≠ 22 ∧ b ≠ 41)

def safeOne (q : List Word) := q.all (fun x => safeWord x && safeWord (~~~x) &&
  q.all (fun y => safeWord (x &&& y) && safeWord (x ||| y)))

theorem last_word_safe (q : List Word) (h : safeOne q = true) : wordMiss 1 q = true := by
  simp only [safeOne,List.all_eq_true,Bool.and_eq_true] at h
  have clean (x : Word) (hx : x ∈ q) := (h x hx).1.1
  have init : (22 : Word) ∉ q ∧ 41 ∉ q := by
    constructor <;> intro hn <;> have H := clean _ hn <;> simp [safeWord] at H
  simp only [wordMiss,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨init,?_⟩
  intro b hb
  have safe : safeWord b = true := by
    simp only [wordChoices,List.mem_eraseDups,List.mem_append] at hb
    rcases hb with (((hc|hx)|hn)|hp)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl <;> decide
    · exact clean b hx
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
      exact (h x hx).1.2
    · obtain ⟨x,hx,memInner⟩ := List.mem_flatMap.mp hp
      obtain ⟨y,hy,hp⟩ := List.mem_flatMap.mp memInner
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact ((h x hx).2 y hy).1
      · exact ((h x hx).2 y hy).2
  have good : b ≠ 22 ∧ b ≠ 41 := of_decide_eq_true safe
  exact ⟨fun hh => (List.mem_cons.mp hh).elim (fun v => good.1 v.symm) init.1,
    fun hh => (List.mem_cons.mp hh).elim (fun v => good.2 v.symm) init.2⟩

def last_two (q : List Word) := decide ((22 : Word) ∉ q ∧ 41 ∉ q) &&
  (wordChoices q).all (fun b => safeOne (b::q))

theorem two_sound (q : List Word) (h : last_two q = true) : wordMiss 2 q = true := by
  simp only [last_two,Bool.and_eq_true,List.all_eq_true] at h
  change (_ && (wordChoices q).all (fun b => wordMiss 1 (b::q))) = true
  simp only [Bool.and_eq_true,List.all_eq_true]
  exact ⟨h.1,fun b hb => last_word_safe _ (h.2 b hb)⟩

theorem protect_words {p : List Pattern} {q : List Word} (h : covered p q) (safe : (22 : Word) ∉ q ∧ 41 ∉ q) : bad1 ∉ p ∧ bad2 ∉ p := by
    have h1 : unpack 22 = bad1 := by funext i; fin_cases i <;> rfl
    have h2 : unpack 41 = bad2 := by funext i; fin_cases i <;> rfl
    constructor
    · intro ha
      obtain ⟨b,hb,hv⟩ := h _ ha
      exact safe.1 (unpack_injective (hv.trans h1.symm) ▸ hb)
    · intro ha
      obtain ⟨b,hb,hv⟩ := h _ ha
      exact safe.2 (unpack_injective (hv.trans h2.symm) ▸ hb)

theorem liftsMiss (d : ℕ) (p : List Pattern) (q : List Word) (h : covered p q)
    (hh : wordMiss d q = true) : misses d p = true := by
  induction d generalizing p q with
  | zero => simpa [misses] using protect_words h (by simpa [wordMiss] using hh)
  | succ d ih =>
    simp only [wordMiss,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
    simp only [misses,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨protect_words h hh.1,?_⟩
    intro v hv
    obtain ⟨b,hb,rfl⟩ := cover_choices h _ hv
    apply ih (unpack b :: p) (b :: q) _ (hh.2 _ hb)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨b,List.mem_cons_self,rfl⟩
    · obtain ⟨c,hc,he⟩ := h _ hx
      exact ⟨c,List.mem_cons_of_mem _ hc,he⟩

def wordOrigin : List Word := [0,3,12,48,21,42]

def firstWords : List Word := [0,63,3,12,48,21,42,60,51,15,1,23,2,43,4,29,8,46,16,53,32,58]

theorem first_words_list : wordChoices wordOrigin = firstWords := by decide +kernel

theorem branch_0 : wordMiss 2 (0::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_63 : wordMiss 2 (63::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_3 : wordMiss 2 (3::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_12 : wordMiss 2 (12::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_48 : wordMiss 2 (48::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_21 : wordMiss 2 (21::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_42 : wordMiss 2 (42::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_60 : wordMiss 2 (60::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_51 : wordMiss 2 (51::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_15 : wordMiss 2 (15::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_1 : wordMiss 2 (1::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_23 : wordMiss 2 (23::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_2 : wordMiss 2 (2::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_43 : wordMiss 2 (43::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_4 : wordMiss 2 (4::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_29 : wordMiss 2 (29::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_8 : wordMiss 2 (8::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_46 : wordMiss 2 (46::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_16 : wordMiss 2 (16::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_53 : wordMiss 2 (53::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_32 : wordMiss 2 (32::wordOrigin) = true := two_sound _ (by decide +kernel)
theorem branch_58 : wordMiss 2 (58::wordOrigin) = true := two_sound _ (by decide +kernel)

theorem checked_words : wordMiss 3 wordOrigin = true := by
  change (_ && (wordChoices wordOrigin).all (fun w => wordMiss 2 (w :: wordOrigin))) = true
  rw [first_words_list]
  simp only [firstWords,List.all_cons,List.all_nil,branch_0,branch_63,branch_3,branch_12,branch_48,branch_21,branch_42,branch_60,branch_51,branch_15,branch_1,branch_23,branch_2,branch_43,branch_4,branch_29,branch_8,branch_46,branch_16,branch_53,branch_32,branch_58,Bool.and_true]
  decide

theorem checked_base : misses 3 origin = true := by
  apply liftsMiss 3 origin wordOrigin _ checked_words
  intro a ha
  simp only [origin,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,by funext i; fin_cases i <;> rfl⟩
  · exact ⟨3,by decide,by funext i; fin_cases i <;> rfl⟩
  · exact ⟨12,by decide,by funext i; fin_cases i <;> rfl⟩
  · exact ⟨48,by decide,by funext i; fin_cases i <;> rfl⟩
  · exact ⟨21,by decide,by funext i; fin_cases i <;> rfl⟩
  · exact ⟨42,by decide,by funext i; fin_cases i <;> rfl⟩

def sample (w : Fin 6 → List Bool) (j : ℕ) : Pattern := fun t => (w t).getD j false

def nextFn (g : Gate) (w : Fin 6 → List Bool) : Pattern :=
  fun t => g.op.eval (g.inputs.map fun j => (w t).getD j false)

theorem gate_mem (g : Gate) (w : Fin 6 → List Bool) (pool : List Pattern)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (prior : ∀ j, sample w j ∈ pool) : nextFn g w ∈ choices pool := by
  let a := sample w
  have zero : neither ∈ choices pool := by simp [choices]
  have one : every ∈ choices pool := by simp [choices]
  have old (j : ℕ) : a j ∈ choices pool := by
    simp only [choices,List.mem_eraseDups,List.mem_append]
    exact Or.inl (Or.inl (Or.inr (prior j)))
  have neg (j : ℕ) : inv (a j) ∈ choices pool := by
    simp only [choices,List.mem_eraseDups,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨_,prior j,rfl⟩))
  have prod (j k : ℕ) :
      conj (a j) (a k) ∈ choices pool ∧ disj (a j) (a k) ∈ choices pool := by
    constructor <;>
      simp only [choices,List.mem_eraseDups,List.mem_append] <;>
      apply Or.inr <;>
      exact List.mem_flatMap.mpr ⟨_,prior j,List.mem_flatMap.mpr ⟨_,prior k,by simp [a]⟩⟩
  rcases g with ⟨op,ins⟩
  have hop : op = .and ∨ op = .or ∨ op = .not := legal.1
  have hl := legal.2
  rcases ins with _|⟨j,_|⟨k,t⟩⟩
  · rcases hop with rfl|rfl|rfl
    · exact one
    · exact zero
    · exact one
  · rcases hop with rfl|rfl|rfl
    · have hh : nextFn ⟨.and,[j]⟩ w = a j := by
        funext t
        simp [nextFn,GateOp.eval,a,sample]
      rw [hh]
      exact old j
    · have hh : nextFn ⟨.or,[j]⟩ w = a j := by
        funext t
        simp [nextFn,GateOp.eval,a,sample]
      rw [hh]
      exact old j
    · exact neg j
  · have ht : t = [] := by apply List.length_eq_zero_iff.mp; change t.length+1+1 ≤ 2 at hl; omega
    subst t
    rcases hop with rfl|rfl|rfl
    · have hh : nextFn ⟨.and,[j, k]⟩ w = conj (a j) (a k) := by
        funext t
        simp [nextFn,GateOp.eval,a,sample,conj]
      rw [hh]
      exact (prod j k).1
    · have hh : nextFn ⟨.or,[j, k]⟩ w = disj (a j) (a k) := by
        funext t
        simp [nextFn,GateOp.eval,a,sample,disj]
      rw [hh]
      exact (prod j k).2
    · exact neg j

theorem avoid (gs : List Gate) (d : ℕ) (hd : gs.length ≤ d) (pool : List Pattern)
    (hm : misses d pool = true) (w : Fin 6 → List Bool) (hln : ∀ t, (w t).length = (w 0).length)
    (hp : ∀ j, sample w j ∈ pool)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ j, let s := sample (fun t => values gs (w t)) j; s ≠ bad1 ∧ s ≠ bad2 := by
  induction gs generalizing d pool w with
  | nil =>
    have bad : bad1 ∉ pool ∧ bad2 ∉ pool := by
      cases d <;> simp [misses] at hm <;> tauto
    intro j s
    change sample w j ≠ bad1 ∧ sample w j ≠ bad2
    exact ⟨fun h => bad.1 (h ▸ hp j),fun h => bad.2 (h ▸ hp j)⟩
  | cons g gs ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      have good := gate_mem g w pool (hf _ List.mem_cons_self) hp
      simp only [misses,Bool.and_eq_true,List.all_eq_true] at hm
      let w' := fun t => w t ++ [nextFn g w t]
      have len' (t : Fin 6) : (w' t).length = (w' 0).length := by simp [w',hln t]
      have cover (j : ℕ) : sample w' j ∈ nextFn g w :: pool := by
        by_cases hj : j = (w 0).length
        · apply List.mem_cons.mpr
          left
          funext t
          change ((w t) ++ [_]).getD j false = _
          rw [hj, ←hln t]
          simp
        · apply List.mem_cons_of_mem
          have he : sample w' j = sample w j := by
            funext t
            apply getD_snoc_ne
            rwa [hln t]
          rw [he]; exact hp j
      exact ih d (by simpa using hd) (nextFn g w::pool) (hm.2 _ good) _ len' cover
        (fun p hp => hf _ (List.mem_cons_of_mem _ hp))

def three {α : Type} (a b c : α) : Fin 6 → α := ![a,a,b,b,c,c]
def two {α : Type} (a b : α) : Fin 6 → α := ![a,b,a,b,a,b]

def grid (x0 x1 x2 y0 y1 j : ℕ) : Pattern :=
  fun t => decide (j = three x0 x1 x2 t ∨ j = two y0 y1 t)

theorem grid_ok (x0 x1 x2 y0 y1 j : ℕ) (h : [x0,x1,x2,y0,y1].Nodup) :
    grid x0 x1 x2 y0 y1 j ∈ origin := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,not_or,and_true] at h
  by_cases h0 : j = x0
  · have eq : grid x0 x1 x2 y0 y1 j = ![true,true,false,false,false,false] := by
      funext t
      fin_cases t <;> simp [grid,three,two,h0] <;> omega
    rw [eq]
    simp [origin]
  by_cases h1 : j = x1
  · have eq : grid x0 x1 x2 y0 y1 j = ![false,false,true,true,false,false] := by
      funext t
      fin_cases t <;> simp [grid,three,two,h1] <;> omega
    rw [eq]
    simp [origin]
  by_cases h2 : j = x2
  · have eq : grid x0 x1 x2 y0 y1 j = ![false,false,false,false,true,true] := by
      funext t
      fin_cases t <;> simp [grid,three,two,h2] <;> omega
    rw [eq]
    simp [origin]
  by_cases h3 : j = y0
  · have eq : grid x0 x1 x2 y0 y1 j = ![true,false,true,false,true,false] := by
      funext t
      fin_cases t <;> simp [grid,three,two,h3] <;> omega
    rw [eq]
    simp [origin]
  by_cases h4 : j = y1
  · have eq : grid x0 x1 x2 y0 y1 j = ![false,true,false,true,false,true] := by
      funext t
      fin_cases t <;> simp [grid,three,two,h4] <;> omega
    rw [eq]
    simp [origin]
  have eq : grid x0 x1 x2 y0 y1 j = neither := by
    funext t
    fin_cases t <;> simp [grid,three,two,neither,h0,h1,h2,h3,h4]
  rw [eq]
  simp [origin]

theorem choose_three {N : ℕ} (R : Finset (Fin N)) (f : Fin N → Bool) (hR : 3 ≤ R.card)
    (hz : ∃ u ∈ R, f u = false) (ho : ∃ u ∈ R, f u = true) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f b = f c ∧ f a ≠ f b := by
  obtain ⟨a,ha,ha0⟩ := hz
  obtain ⟨b,hb,hb1⟩ := ho
  have ab : a ≠ b := by rintro rfl; simp_all
  have ex : ∃ c ∈ R, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have sub : R ⊆ {a,b} := by
      intro c hc
      by_cases h' : c = a
      · simp [h']
      · simp [h c hc h']
    have le := Finset.card_le_card sub
    simp [ab] at le
    omega
  obtain ⟨c,hc,ca,cb⟩ := ex
  cases hv : f c
  · exact ⟨b,hb,a,ha,c,hc,ab.symm,cb.symm,ca.symm,ha0.trans hv.symm,by simp [hb1,ha0]⟩
  · exact ⟨a,ha,b,hb,c,hc,ab,ca.symm,cb.symm,hb1.trans hv.symm,by simp [ha0,hb1]⟩

def label (a b c p q : Bool) : Pattern :=
  fun t => decide (three a b c t ≠ two p q t)

theorem label_bad (a b c p q : Bool) (bc : b = c) (ab : a ≠ b) (pq : p ≠ q) :
    label a b c p q = bad1 ∨ label a b c p q = bad2 := by
  subst c
  cases a <;> cases b <;> cases p <;> cases q <;> simp at * <;> decide

theorem low3 (C : Circuit) (fan : FanInTwo C) (hs : C.size ≤ 3)
    (w : Fin 6 → List Bool) (len : ∀ t, (w t).length = (w 0).length)
    (originates : ∀ k, sample w k ∈ origin) :
    (fun t => C.eval (w t)) ≠ bad1 ∧ (fun t => C.eval (w t)) ≠ bad2 :=
  avoid C.gates 3 hs origin checked_base w len originates fan C.output

def RepresentsOn {n m : ℕ} (C : Circuit) (f : Fin n → Bool) (g : Fin m → Bool)
    (R : Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  ∀ u ∈ R, ∀ v ∈ S, C.eval (oneEach u v) = decide (f u ≠ g v)

theorem xor_floor {n m : ℕ} (C : Circuit) (fan : FanInTwo C)
    (f : Fin n → Bool) (g : Fin m → Bool) (R : Finset (Fin n)) (S : Finset (Fin m))
    (rep : RepresentsOn C f g R S)
    (fr : ∀ q : Bool, ∃ u ∈ R, f u = q) (gc : ∀ q : Bool, ∃ v ∈ S, g v = q)
    (big : 3 ≤ R.card ∨ 3 ≤ S.card) : 4 ≤ C.size := by
  by_contra! hsize
  have size : C.size ≤ 3 := by omega
  rcases big with big | big
  · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,labels,distinct⟩ :=
      choose_three R f big (fr false) (fr true)
    obtain ⟨p,hp,hpv⟩ := gc false
    obtain ⟨q,hq,hqv⟩ := gc true
    have pq : p ≠ q := by rintro rfl; simp_all
    let w := fun t : Fin 6 => oneEach (three a b c t) (two p q t)
    have len (t : Fin 6) : (w t).length = (w 0).length := by simp [w,oneEach]
    have nd : [a.val,b.val,c.val,(n+p.val),(n+q.val)].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      have abv : a.val ≠ b.val := fun h => ab (Fin.ext h)
      have acv : a.val ≠ c.val := fun h => ac (Fin.ext h)
      have bcv : b.val ≠ c.val := fun h => bc (Fin.ext h)
      have pqv : p.val ≠ q.val := fun h => pq (Fin.ext h)
      repeat' constructor <;> omega
    have source (k : ℕ) : sample w k ∈ origin := by
      have eh : sample w k = grid a.val b.val c.val (n+p.val) (n+q.val) k := by
        funext t
        change (w t).getD k false = _
        dsimp only [w]
        rw [one_bit]
        fin_cases t <;> simp [grid,three,two] <;> rfl
      rw [eh]
      exact grid_ok _ _ _ _ _ _ nd
    have target : (fun t => C.eval (w t)) = label (f a) (f b) (f c) (g p) (g q) := by
      funext t
      dsimp only [w]
      rw [rep _ (by fin_cases t <;> assumption) _
        (by fin_cases t <;> assumption)]
      fin_cases t <;> simp [label,three,two] <;> rfl
    have avoidBad := low3 C fan size w len source
    rw [target] at avoidBad
    have bad := label_bad (f a) (f b) (f c) (g p) (g q) labels distinct (by simp [hpv,hqv])
    tauto
  · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,labels,distinct⟩ :=
      choose_three S g big (gc false) (gc true)
    obtain ⟨p,hp,hpv⟩ := fr false
    obtain ⟨q,hq,hqv⟩ := fr true
    have pq : p ≠ q := by rintro rfl; simp_all
    let w := fun t : Fin 6 => oneEach (two p q t) (three a b c t)
    have len (t : Fin 6) : (w t).length = (w 0).length := by simp [w,oneEach]
    have nd : [(n+a.val),(n+b.val),(n+c.val),p.val,q.val].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      have abv : a.val ≠ b.val := fun h => ab (Fin.ext h)
      have acv : a.val ≠ c.val := fun h => ac (Fin.ext h)
      have bcv : b.val ≠ c.val := fun h => bc (Fin.ext h)
      have pqv : p.val ≠ q.val := fun h => pq (Fin.ext h)
      repeat' constructor <;> omega
    have source (k : ℕ) : sample w k ∈ origin := by
      have eh : sample w k = grid (n+a.val) (n+b.val) (n+c.val) p.val q.val k := by
        funext t
        change (w t).getD k false = _
        dsimp only [w]
        rw [one_bit]
        fin_cases t <;> simp [grid,three,two,or_comm] <;> rfl
      rw [eh]
      exact grid_ok _ _ _ _ _ _ nd
    have target : (fun t => C.eval (w t)) = label (g a) (g b) (g c) (f p) (f q) := by
      funext t
      dsimp only [w]
      rw [rep _ (by fin_cases t <;> assumption) _
        (by fin_cases t <;> assumption)]
      fin_cases t <;> simp [label,three,two,ne_comm] <;> rfl
    have avoidBad := low3 C fan size w len source
    rw [target] at avoidBad
    have bad := label_bad (g a) (g b) (g c) (f p) (f q) labels distinct (by simp [hpv,hqv])
    tauto

def CorrectOn {n m : ℕ} (C : Circuit) (f : Fin n → Bool) (g : Fin m → Bool)
    (R : Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  ∀ u ∈ R, ∀ v ∈ S, C.eval (oneEach u v) = decide (f u ≠ g v)

theorem need_excludes (gs : List Gate) (k n : ℕ) (W : Finset ℕ)
    (hh : ∀ g ∈ gs, k ∉ reads g) (hx : k ∉ W) : k ∉ need n gs W := by
  induction gs generalizing n with
  | nil => exact hx
  | cons g gs ih =>
    have rest := ih (n+1) (fun p hp => hh _ (List.mem_cons_of_mem _ hp))
    have head := hh g List.mem_cons_self
    unfold need pred
    split_ifs with hn
    · simp [Finset.mem_erase,head,rest]
    · exact rest

theorem hit_wire (C : Circuit) (k j n : ℕ) (x y : List Bool) (lenx : x.length = n) (leny : y.length = n)
    (ne : C.eval x ≠ C.eval y) (ok : C.output ≠ k) (oj : C.output ≠ j)
    (same : ∀ t, t ≠ k → t ≠ j → x.getD t false = y.getD t false) :
    (∃ g ∈ C.gates, k ∈ reads g) ∨ (∃ g ∈ C.gates, j ∈ reads g) := by
  by_contra! H
  have killK := need_excludes C.gates k n {C.output} H.1 (by simpa using ok.symm)
  have killJ := need_excludes C.gates j n {C.output} H.2 (by simpa using oj.symm)
  apply ne
  apply transfer Eq C.gates {C.output} (fun p hp => eqRespects _) x y (by omega) _ _ (by simp)
  rw [lenx]
  intro t ht
  exact same t (fun he => killK (he ▸ ht)) (fun he => killJ (he ▸ ht))

theorem out_late {n m : ℕ} (C : Circuit) (f : Fin n → Bool) (g : Fin m → Bool)
    (R : Finset (Fin n)) (S : Finset (Fin m)) (rep : CorrectOn C f g R S)
    (fr : ∀ b : Bool, ∃ u ∈ R, f u = b) (gc : ∀ b : Bool, ∃ v ∈ S, g v = b) :
    n+m ≤ C.output := by
  by_contra! low
  obtain ⟨a,ha,fa⟩ := fr false
  obtain ⟨b,hb,fb⟩ := fr true
  obtain ⟨p,hp,gp⟩ := gc false
  obtain ⟨q,hq,gq⟩ := gc true
  have bit (u : Fin n) (v : Fin m) : C.eval (oneEach u v) =
      decide (C.output = u.val ∨ C.output = n+v.val) := by
    rw [←one_bit]
    exact steps_prefix _ _ _ (by simpa [oneEach] using low)
  by_cases left : C.output < n
  · have h0 := rep a ha p hp
    have h1 := rep a ha q hq
    rw [bit,fa,gp] at h0
    rw [bit,fa,gq] at h1
    have np : C.output ≠ n+p.val := by omega
    have nq : C.output ≠ n+q.val := by omega
    simp [np,nq] at h0 h1
    contradiction
  · have h0 := rep a ha p hp
    have h1 := rep b hb p hp
    rw [bit,fa,gp] at h0
    rw [bit,fb,gp] at h1
    have na : C.output ≠ a.val := by omega
    have nb : C.output ≠ b.val := by omega
    simp [na,nb] at h0 h1
    contradiction

theorem hit_row {n m : ℕ} (C : Circuit) (f : Fin n → Bool) (g : Fin m → Bool)
    (R : Finset (Fin n)) (S : Finset (Fin m)) (rep : CorrectOn C f g R S)
    (late : n+m ≤ C.output) (a b : Fin n) (ha : a ∈ R) (hb : b ∈ R) (dif : f a ≠ f b)
    (p : Fin m) (hp : p ∈ S) :
    (∃ e ∈ C.gates, a.val ∈ reads e) ∨ (∃ e ∈ C.gates, b.val ∈ reads e) := by
  apply hit_wire C _ _ (n+m) (oneEach a p) (oneEach b p) (by simp [oneEach]) (by simp [oneEach])
  · rw [rep a ha p hp,rep b hb p hp]
    cases h : f a <;> cases k : f b <;> cases g p <;> simp_all
  · omega
  · omega
  · intro t h1 h2
    rw [one_bit,one_bit]
    simp only [h1,h2,false_or]

theorem hit_col {n m : ℕ} (C : Circuit) (f : Fin n → Bool) (g : Fin m → Bool)
    (R : Finset (Fin n)) (S : Finset (Fin m)) (rep : CorrectOn C f g R S)
    (late : n+m ≤ C.output) (a b : Fin m) (ha : a ∈ S) (hb : b ∈ S) (dif : g a ≠ g b)
    (p : Fin n) (hp : p ∈ R) :
    (∃ e ∈ C.gates, n+a.val ∈ reads e) ∨ (∃ e ∈ C.gates, n+b.val ∈ reads e) := by
  apply hit_wire C _ _ (n+m) (oneEach p a) (oneEach p b) (by simp [oneEach]) (by simp [oneEach])
  · rw [rep p hp a ha,rep p hp b hb]
    cases h : g a <;> cases k : g b <;> cases f p <;> simp_all
  · omega
  · omega
  · intro t h1 h2
    rw [one_bit,one_bit]
    simp only [h1,h2,or_false]

def countB {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :=
  (R.filter (fun u => f u = b)).card
def mass {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) := min (countB R f true) (countB R f false)

theorem totals {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) :
    countB R f true + countB R f false = R.card := by
  have hx : R.filter (fun u => f u = false) = R.filter (fun u => ¬f u = true) := by ext u; simp
  unfold countB
  rw [hx,Finset.card_filter_add_card_filter_not]

theorem count_erase {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) (a : Fin n) (b : Bool) :
    countB R f b ≤ countB (R.erase a) f b + 1 := by
  unfold countB
  rw [Finset.filter_erase]
  have h := Finset.pred_card_le_card_erase (a:=a) (s:=R.filter (fun u => f u = b))
  omega

theorem heavier {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) (a : Fin n) (ha : a ∈ R)
    (hh : 2 ≤ mass R f) : 3 ≤ (R.erase a).card ∧ 1 ≤ mass (R.erase a) f ∧
      mass R f ≤ mass (R.erase a) f + 1 := by
  have ct := totals R f
  have a1 := count_erase R f a true
  have a0 := count_erase R f a false
  have er := Finset.card_erase_add_one ha
  unfold mass at *
  omega

theorem represented_colors {n : ℕ} (R : Finset (Fin n)) (f : Fin n → Bool) (hh : 1 ≤ mass R f) :
    ∀ b : Bool, ∃ u ∈ R, f u = b := by
  intro b
  have pos : 0 < countB R f b := by cases b <;> unfold mass at hh <;> omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
  exact ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩

theorem reduced_circuit {n m : ℕ} (C : Circuit) (fan : FanInTwo C)
    (f : Fin n → Bool) (g : Fin m → Bool) (R : Finset (Fin n)) (S : Finset (Fin m))
    (rep : CorrectOn C f g R S)
    (fr : 1 ≤ mass R f) (gc : 1 ≤ mass S g) (k : ℕ) (bound : k < n+m)
    (isZero : ∀ u ∈ R, ∀ v ∈ S, (oneEach u v).getD k false = false)
    (hit : ∃ p ∈ C.gates, k ∈ reads p) :
    ∃ C' : Circuit, FanInTwo C' ∧ C'.size < C.size ∧ CorrectOn C' f g R S := by
  obtain ⟨gs,o,fine,ltA,sim⟩ := delete_wire (n+m) k bound C fan hit
  have ev (u : Fin n) (hu : u ∈ R) (v : Fin m) (hv : v ∈ S) :
      o.val (steps (oneEach u v) gs) = decide (f u ≠ g v) :=
    (sim _ (by simp [oneEach]) (isZero _ hu _ hv)).trans (rep u hu v hv)
  cases o with
  | lit b =>
    obtain ⟨u,hu,fu⟩ := represented_colors R f fr false
    obtain ⟨v,hv,gv⟩ := represented_colors S g gc false
    obtain ⟨v',hv',gv'⟩ := represented_colors S g gc true
    have e0 := ev u hu v hv
    have e1 := ev u hu v' hv'
    simp [Cell.val,fu,gv] at e0
    simp [Cell.val,fu,gv'] at e1
    simp_all
  | wire j =>
    exact ⟨⟨gs,j⟩,fine,ltA,fun u hu v hv => ev u hu v hv⟩

theorem xor_induct {n m : ℕ} (f : Fin n → Bool) (g : Fin m → Bool) :
    ∀ d : ℕ, ∀ C : Circuit, C.size = d → FanInTwo C →
      ∀ (R : Finset (Fin n)) (S : Finset (Fin m)),
      CorrectOn C f g R S → 1 ≤ mass R f → 1 ≤ mass S g → (3 ≤ R.card ∨ 3 ≤ S.card) →
      mass R f + mass S g + 2 ≤ C.size := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro C hd fan R S rep hf hg big
    have fr := represented_colors R f hf
    have gc := represented_colors S g hg
    have late := out_late C f g R S rep fr gc
    by_cases hrow : 2 ≤ mass R f
    · obtain ⟨a,ha,hva⟩ := fr false
      obtain ⟨b,hb,hvb⟩ := fr true
      obtain ⟨p,hp,_⟩ := gc false
      have pick : ∃ r ∈ R, ∃ e ∈ C.gates, r.val ∈ reads e := by
        rcases hit_row C f g R S rep late a b ha hb (by simp [hva,hvb]) p hp with ha'|hb'
        · exact ⟨a,ha,ha'⟩
        · exact ⟨b,hb,hb'⟩
      obtain ⟨r,hr,hit⟩ := pick
      obtain ⟨bigNow,mpos,mloss⟩ := heavier R f r hr hrow
      have restricted : CorrectOn C f g (R.erase r) S :=
        fun u hu v hv => rep u (Finset.mem_erase.mp hu).2 v hv
      have zero (u : Fin n) (hu : u ∈ (R.erase r)) (v : Fin m) (hv : v ∈ S) :
          (oneEach u v).getD r.val false = false := by
        rw [one_bit]
        have ne0 : r.val ≠ u.val := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h.symm)
        have ne1 : r.val ≠ n+v.val := by omega
        simp only [ne0,ne1,or_false,decide_false]
      obtain ⟨C',fan',hlt,rep'⟩ :=
        reduced_circuit C fan f g (R.erase r) S restricted mpos hg r.val (by omega) zero hit
      have smaller := ih C'.size (by omega) C' rfl fan' (R.erase r) S rep' mpos hg (Or.inl bigNow)
      omega
    by_cases hcol : 2 ≤ mass S g
    · obtain ⟨a,ha,hva⟩ := gc false
      obtain ⟨b,hb,hvb⟩ := gc true
      obtain ⟨p,hp,_⟩ := fr false
      have pick : ∃ r ∈ S, ∃ e ∈ C.gates, n+r.val ∈ reads e := by
        rcases hit_col C f g R S rep late a b ha hb (by simp [hva,hvb]) p hp with ha'|hb'
        · exact ⟨a,ha,ha'⟩
        · exact ⟨b,hb,hb'⟩
      obtain ⟨r,hr,hit⟩ := pick
      obtain ⟨bigNow,mpos,mloss⟩ := heavier S g r hr hcol
      have restricted : CorrectOn C f g R (S.erase r) :=
        fun u hu v hv => rep u hu v (Finset.mem_erase.mp hv).2
      have zero (u : Fin n) (hu : u ∈ R) (v : Fin m) (hv : v ∈ (S.erase r)) :
          (oneEach u v).getD (n+r.val) false = false := by
        rw [one_bit]
        have neq := (Finset.mem_erase.mp hv).1
        have ne0 : n+r.val ≠ u.val := by omega
        have ne1 : n+r.val ≠ n+v.val := fun h => neq (Fin.ext (Nat.add_left_cancel h).symm)
        simp only [ne0,ne1,or_false,decide_false]
      obtain ⟨C',fan',hlt,rep'⟩ :=
        reduced_circuit C fan f g R (S.erase r) restricted hf mpos (n+r.val) (by omega) zero hit
      have smaller := ih C'.size (by omega) C' rfl fan' R (S.erase r) rep' hf mpos (Or.inr bigNow)
      omega
    have base := xor_floor C fan f g R S rep fr gc big
    omega

theorem all_mass {n : ℕ} (f : Fin n → Bool) :
    mass Finset.univ f = min (pos f).card (n-(pos f).card) := by
  change min (side f true).card (side f false).card = _
  rw [side_count,side_count]; rfl

theorem xor_lower {n m s : ℕ} {f : Fin n → Bool} {g : Fin m → Bool}
    (hf : 0 < (pos f).card) (hfn : (pos f).card < n)
    (hg : 0 < (pos g).card) (hgm : (pos g).card < m)
    (big : 3 ≤ n ∨ 3 ≤ m)
    (C : Circuit) (fan : FanInTwo C) (size : C.size ≤ s)
    (rep : Represents (fun u v => decide (f u ≠ g v)) C) :
    min (pos f).card (n-(pos f).card) + min (pos g).card (m-(pos g).card) + 2 ≤ s := by
  have h := xor_induct f g C.size C rfl fan Finset.univ Finset.univ (fun u _ v _ => rep u v)
    (by rw [all_mass]; omega) (by rw [all_mass]; omega) (by simpa using big)
  rw [all_mass,all_mass] at h
  omega

end PEqualNP.Outside.L_lib_7512

open PEqualNP.Outside.L_lib_7512 in
theorem PEqualNP.Outside.L_lib_7512 : (∀ (n m s : ℕ) (f : Fin n → Bool) (g : Fin m → Bool),
    let a := ((Finset.univ : Finset (Fin n)).filter (fun u => f u = true)).card
    let c := ((Finset.univ : Finset (Fin m)).filter (fun v => g v = true)).card
    0 < a → a < n → 0 < c → c < m →
    (3 ≤ n ∨ 3 ≤ m) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
      PEqualNP.Represents.Represents (fun u v => decide (f u ≠ g v)) C) ↔
      min a (n - a) + min c (m - c) + 2 ≤ s)) := by
  intro n m f g s a c hf hfn hg hgm big
  constructor
  · rintro ⟨C,fan,sz,rep⟩
    exact xor_lower hf hfn hg hgm big C fan sz rep
  · intro h
    exact xor_upper hf hfn hg hgm h
