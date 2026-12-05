import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7511

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents


def reads (g : Gate) := match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def cost : GateOp → ℕ
  | .not => 0
  | _ => 1

def budget (gs : List Gate) := (gs.map fun g => cost g.op).sum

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

theorem reads_length (g : Gate) (h : g.inputs.length ≤ 2) :
    (reads g).length ≤ cost g.op + 1 := by
  cases g with | mk op ins =>
    cases op <;> simp [reads, cost] at * <;> omega

theorem pred_card (n : ℕ) (g : Gate) (W : Finset ℕ) (h : g.inputs.length ≤ 2) :
    (pred n g W).card ≤ W.card + cost g.op := by
  by_cases hn : n ∈ W
  · unfold pred
    split_ifs
    have h1 := Finset.card_union_le (W.erase n) (reads g).toFinset
    rw [Finset.card_erase_of_mem hn] at h1
    have h2 := (reads g).toFinset_card_le
    have h3 := reads_length g h
    have h4 := Finset.card_pos.mpr ⟨n,hn⟩
    omega
  · simp [pred, hn]

theorem need_card (gs : List Gate) (hf : ∀ g ∈ gs, g.inputs.length ≤ 2) (W : Finset ℕ) (n : ℕ) :
    (need n gs W).card ≤ W.card + budget gs := by
  induction gs generalizing n with
  | nil => simp [need, budget]
  | cons g gs ih =>
    have ht := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (n+1)
    have hd := pred_card n g (need (n+1) gs W) (hf g List.mem_cons_self)
    simp only [need, budget, List.map_cons, List.sum_cons] at *
    omega

theorem budget_spec (gs : List Gate) : budget gs ≤ gs.length ∧
    (budget gs = gs.length → ∀ g ∈ gs, g.op ≠ .not) := by
  induction gs with
  | nil => simp [budget]
  | cons g gs ih =>
    obtain ⟨ih1,ih2⟩ := ih
    have one : cost g.op ≤ 1 := by cases g.op <;> simp [cost]
    have val : budget (g::gs) = cost g.op + budget gs := rfl
    rw [val, List.length_cons]
    refine ⟨by omega, ?_⟩
    intro h p hp
    rcases List.mem_cons.mp hp with rfl | ht
    · intro hn
      have : cost p.op = 0 := by rw [hn]; rfl
      omega
    · exact ih2 (by omega) p ht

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

def Up (x y : Bool) := x = true → y = true

theorem upRespects (g : Gate) (hop : g.op = .and ∨ g.op = .or) : respects Up g := by
  intro u v h
  cases g with | mk op ins =>
    rcases hop with rfl | rfl
    · simp only [reads] at h
      simpa [Up, GateOp.eval] using
        show (∀ a ∈ ins, u a = true) → ∀ a ∈ ins, v a = true from
          fun hh a ha => h a ha (hh a ha)
    · simp only [reads] at h
      simpa [Up, GateOp.eval] using
        show (∃ a ∈ ins, u a = true) → ∃ a ∈ ins, v a = true from
          fun ⟨a,ha,hu⟩ => ⟨a,ha,h a ha hu⟩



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

def inRows (n : ℕ) (S : Finset ℕ) := Finset.univ.filter (fun i : Fin n => i.val ∈ S)
def inCols (n m : ℕ) (S : Finset ℕ) := Finset.univ.filter (fun i : Fin m => n + i.val ∈ S)
def pos {n : ℕ} (f : Fin n → Bool) := Finset.univ.filter (fun i => f i = true)

theorem banks_card {n m : ℕ} (S : Finset ℕ) :
    (inRows n S).card + (inCols n m S).card ≤ S.card := by
  let row : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let col : Fin m ↪ ℕ := ⟨fun v => n + v.val, fun a b h => Fin.ext (Nat.add_left_cancel h)⟩
  have dis : Disjoint ((inRows n S).map row) ((inCols n m S).map col) := by
    rw [Finset.disjoint_left]
    intro k hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, _, e⟩ := Finset.mem_map.mp hy
    change n + v.val = u.val at e
    omega
  have sub : (inRows n S).map row ∪ (inCols n m S).map col ⊆ S := by
    intro k hk
    rcases Finset.mem_union.mp hk with hr | hc
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hr
      exact (Finset.mem_filter.mp hu).2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hc
      exact (Finset.mem_filter.mp hv).2
  simpa [Finset.card_union_of_disjoint dis] using Finset.card_le_card sub

theorem class_size {n : ℕ} (f : Fin n → Bool) (T : Finset (Fin n))
    (agree : ∀ a ∉ T, ∀ b ∉ T, f a = f b) :
    (pos f).card ≤ T.card ∨ n - (pos f).card ≤ T.card := by
  by_cases hp : pos f ⊆ T
  · exact Or.inl (Finset.card_le_card hp)
  · right
    obtain ⟨a,ha,hat⟩ := Finset.not_subset.mp hp
    have ht : (pos f)ᶜ ⊆ T := by
      intro b hb
      by_contra hbt
      have eq := agree a hat b hbt
      simp [pos, eq] at ha hb
      rw [ha] at hb
      contradiction
    simpa only [Finset.card_compl, Fintype.card_fin] using Finset.card_le_card ht

theorem has_both {n : ℕ} (f : Fin n → Bool) (hp : 0 < (pos f).card)
    (hl : (pos f).card < n) : ∀ z : Bool, ∃ i, f i = z := by
  intro z
  cases z
  · have h : 0 < (pos f)ᶜ.card := by simpa only [Finset.card_compl, Fintype.card_fin] using Nat.sub_pos_of_lt hl
    obtain ⟨i,hi⟩ := Finset.card_pos.mp h
    exact ⟨i, by simpa [pos] using hi⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩



def price (n m a c : ℕ) :=
  min (a+c-1) (min ((n-a)+(m-c)) (min (a+(m-c)) ((n-a)+c)))

theorem lower {n m s : ℕ} {f : Fin n → Bool} {g : Fin m → Bool} (op : Bool → Bool → Bool)
    (e : Bool) (rightId : ∀ a, op a e = a) (leftId : ∀ a, op e a = a)
    (hf : 0 < (pos f).card) (hfn : (pos f).card < n)
    (hg : 0 < (pos g).card) (hgm : (pos g).card < m)
    (C : Circuit) (fan : FanInTwo C) (hsize : C.size ≤ s)
    (rep : Represents (fun u v => op (f u) (g v)) C) : price n m (pos f).card (pos g).card ≤ s := by
  let S := need (n+m) C.gates {C.output}
  let U := inRows n S
  let V := inCols n m S
  have bnd : U.card + V.card ≤ 1 + budget C.gates := by
    calc
      U.card + V.card ≤ S.card := banks_card S
      _ ≤ 1 + budget C.gates := by
        simpa [S] using (need_card C.gates (fun p hp => (fan p hp).2) {C.output} (n+m))
  obtain ⟨u0,hu0⟩ := has_both f hf hfn e
  obtain ⟨v0,hv0⟩ := has_both g hg hgm e
  have circuit (R : Bool → Bool → Prop) (hr : ∀ p ∈ C.gates, respects R p)
        (u u' : Fin n) (v v' : Fin m)
        (h : ∀ k ∈ S, R ((oneEach u v).getD k false) ((oneEach u' v').getD k false)) :
        R (op (f u) (g v)) (op (f u') (g v')) := by
    have output (a : Fin n) (b : Fin m) : C.eval (oneEach a b) = op (f a) (g b) := rep a b
    rw [←output u v, ←output u' v']
    apply transfer R C.gates {C.output} hr (oneEach u v) (oneEach u' v') (by simp [oneEach]) _ _ (by simp)
    simpa [oneEach, S] using h
  obtain ⟨bound,full⟩ := budget_spec C.gates
  change C.gates.length ≤ s at hsize
  by_cases noLoss : budget C.gates = C.gates.length
  · have up : ∀ p ∈ C.gates, respects Up p := by
      intro p hp
      apply upRespects
      have hn := full noLoss p hp
      have ho := (fan p hp).1
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff, hn] using ho
    obtain ⟨uf,huf⟩ := has_both f hf hfn false
    obtain ⟨vf,hvf⟩ := has_both g hg hgm false
    have row : pos f ⊆ U := by
      intro a ha
      by_contra hn
      have han : a.val ∉ S := by simpa [U, inRows] using hn
      have hup := circuit Up up a uf v0 v0 (by
        intro j hj
        simp only [Up, one_bit, decide_eq_true_eq]
        rintro (rfl | h)
        · exact (han hj).elim
        · exact Or.inr h)
      have hat := (Finset.mem_filter.mp ha).2
      simp [Up, rightId, hv0, hat, huf] at hup
    have col : pos g ⊆ V := by
      intro a ha
      by_contra hn
      have han : n + a.val ∉ S := by simpa [V, inCols] using hn
      have hup := circuit Up up u0 u0 a vf (by
        intro j hj
        simp only [Up, one_bit, decide_eq_true_eq]
        rintro (h | rfl)
        · exact Or.inl h
        · exact (han hj).elim)
      have hat := (Finset.mem_filter.mp ha).2
      simp [Up, leftId, hu0, hat, hvf] at hup
    have := Finset.card_le_card row
    have := Finset.card_le_card col
    apply le_trans (min_le_left _ _)
    omega
  · have t : budget C.gates < C.gates.length := lt_of_le_of_ne bound noLoss
    have row := class_size f U (by
      intro a ha b hb
      have ha' : a.val ∉ S := by simpa [U,inRows] using ha
      have hb' : b.val ∉ S := by simpa [U,inRows] using hb
      have he := circuit Eq (fun p _ => eqRespects p) a b v0 v0 (by
        intro j hj
        simp only [one_bit, false_or, show j ≠ a.val from fun h => ha' (h ▸ hj),
          show j ≠ b.val from fun h => hb' (h ▸ hj)])
      simpa [hv0,rightId] using he)
    have col := class_size g V (by
      intro a ha b hb
      have ha' : n + a.val ∉ S := by simpa [V,inCols] using ha
      have hb' : n + b.val ∉ S := by simpa [V,inCols] using hb
      have he := circuit Eq (fun p _ => eqRespects p) u0 u0 a b (by
        intro j hj
        simp only [one_bit, or_false, show j ≠ n+a.val from fun h => ha' (h ▸ hj),
          show j ≠ n+b.val from fun h => hb' (h ▸ hj)])
      simpa [hu0,leftId] using he)
    unfold price
    omega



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



def pairExpr (kind : Bool) : Bool → Bool → Expr → Expr → Expr
  | true, true, l, r => .join kind l r
  | false, false, l, r => .neg (.join (!kind) l r)
  | true, false, l, r => .join kind l (.neg r)
  | false, true, l, r => .join kind (.neg l) r

theorem pair_fits (kind b d : Bool) (l r : Expr) (n : ℕ) (hl : l.fits n) (hr : r.fits n) :
    (pairExpr kind b d l r).fits n := by
  cases b <;> cases d <;> exact ⟨hl,hr⟩

theorem pair_eval (kind b d x y : Bool) (l r : Expr) (w : List Bool)
    (hl : l.val w = decide (x=b)) (hr : r.val w = decide (y=d)) :
    (pairExpr kind b d l r).val w = joinBool kind x y := by
  cases b <;> cases d <;> cases kind <;> cases x <;> cases y <;>
    simp [pairExpr,Expr.val,hl,hr,joinBool]

theorem pair_size (kind b d : Bool) (l r : Expr) :
    (pairExpr kind b d l r).size = l.size+r.size+(if b && d then 1 else 2) := by
  cases b <;> cases d <;> simp [pairExpr,Expr.size] <;> omega

theorem upper {n m s : ℕ} {f : Fin n → Bool} {g : Fin m → Bool} (kind : Bool)
    (hf : 0 < (pos f).card) (hfn : (pos f).card < n)
    (hg : 0 < (pos g).card) (hgm : (pos g).card < m)
    (hp : price n m (pos f).card (pos g).card ≤ s) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents (fun u v => joinBool kind (f u) (g v)) C := by
  have make (b d : Bool)
      (hcost : (side f b).card + (side g d).card - (if b && d then 1 else 0) ≤ s) :
      ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents (fun u v => joinBool kind (f u) (g v)) C := by
    obtain ⟨l,ls,lf,lv⟩ := row_selector (m:=m) f b (has_both f hf hfn b)
    obtain ⟨r,rs,rf,rv⟩ := col_selector (n:=n) g d (has_both g hg hgm d)
    let e := pairExpr kind b d l r
    obtain ⟨len,fan⟩ := e.shape (n+m)
    refine ⟨e.build (n+m),fan,?_,?_⟩
    · change (e.build (n+m)).gates.length ≤ s
      rw [len]
      change (pairExpr kind b d l r).size ≤ s
      rw [pair_size]
      cases b <;> cases d <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false,
        ite_true, Nat.sub_zero] at hcost ⊢ <;> omega
    · intro u v
      have length : (oneEach u v).length = n+m := by simp [oneEach]
      have fits : e.fits (oneEach u v).length := by
        rw [length]
        exact pair_fits kind b d l r _ lf rf
      have result := e.correct (oneEach u v) fits
      rw [length] at result
      exact result.trans (pair_eval kind b d _ _ l r _ (lv u v) (rv u v))
  let a := (pos f).card
  let c := (pos g).card
  have one : a+c-1 ≤ s ∨ (n-a)+(m-c) ≤ s ∨ a+(m-c) ≤ s ∨ (n-a)+c ≤ s := by
    change min (a+c-1) (min ((n-a)+(m-c)) (min (a+(m-c)) ((n-a)+c))) ≤ s at hp
    omega
  rcases one with h | h | h | h
  · apply make true true
    simpa [side_count,a,c] using h
  · apply make false false
    simpa [side_count,a,c] using h
  · apply make true false
    simpa [side_count,a,c] using h
  · apply make false true
    simpa [side_count,a,c] using h


end PEqualNP.Outside.L_lib_7511


open PEqualNP.Outside.L_lib_7511 in
theorem PEqualNP.Outside.L_lib_7511 : (∀ (n m s : ℕ) (f : Fin n → Bool) (g : Fin m → Bool),
    let a := ((Finset.univ : Finset (Fin n)).filter (fun u => f u = true)).card
    let c := ((Finset.univ : Finset (Fin m)).filter (fun v => g v = true)).card
    0 < a → a < n → 0 < c → c < m →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
      PEqualNP.Represents.Represents (fun u v => f u || g v) C) ↔
      min (a + c - 1) (min ((n - a) + (m - c)) (min (a + (m - c)) ((n - a) + c))) ≤ s)) := by
  intro n m s f g a c hf hfn hg hgm
  constructor
  · rintro ⟨C, fan, size, rep⟩
    exact lower (fun x y => x || y) false (by decide) (by decide) hf hfn hg hgm C fan size rep
  · intro h
    exact upper false hf hfn hg hgm h
