import PEqualNP.Defs
import Mathlib.Data.Int.Interval

namespace PEqualNP.Outside.L_lib_2569

namespace PNP2569

open Finset

abbrev Coloring := ℕ → ℕ → Fin 3
def step (a c : Fin 3) : ℤ := if (a.val+1) % 3=c.val then 1 else -1
def path (v : ℕ → Fin 3) (x n : ℕ) : ℤ :=
  ∑ i ∈ range n, step (v (x+i)) (v (x+i+1))
def east (f : Coloring) (x y w : ℕ) := path (fun i => f i y) x w
def north (f : Coloring) (x y h : ℕ) := path (f x) y h
def circ (f : Coloring) (x y w h : ℕ) :=
  east f x y w + north f (x+w) y h - east f x (y+h) w - north f x y h

theorem path_add (v : ℕ → Fin 3) (x a b : ℕ) :
    path v x (a+b)=path v x a+path v (x+a) b := by
  simp only [path,sum_range_add,Nat.add_assoc]

theorem splitX (f : Coloring) (x y a b h : ℕ) :
    circ f x y (a+b) h = circ f x y a h + circ f (x+a) y b h := by
  simp only [circ,east,path_add,Nat.add_assoc]
  ring

theorem splitY (f : Coloring) (x y w a b : ℕ) :
    circ f x y w (a+b) = circ f x y w a + circ f x (y+a) w b := by
  simp only [circ,north,path_add,Nat.add_assoc]
  ring

theorem tiledX (f : Coloring) (x y w h n : ℕ) :
    circ f x y (n*w) h=∑ i ∈ range n, circ f (x+i*w) y w h := by
  induction n with
  | zero => simp [circ,east,path]
  | succ n ih => rw [Nat.succ_mul,splitX,ih,sum_range_succ]

theorem tiledY (f : Coloring) (x y w h n : ℕ) :
    circ f x y w (n*h)=∑ i ∈ range n, circ f x (y+i*h) w h := by
  induction n with
  | zero => simp [circ,north,path]
  | succ n ih => rw [Nat.succ_mul,splitY,ih,sum_range_succ]

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

def Unit (a b : ℤ) := b-a=1 ∨ b-a=-1

theorem step_unit (a b : Fin 3) : Unit 0 (step a b) := by
  unfold step
  split <;> simp [Unit]

theorem step_mod (a b : Fin 3) (ne : a≠b) :
    ((a.val : ℤ)+step a b) % 3=b.val := by
  decide +revert

theorem path_one (f : ℕ→Fin 3) (x : ℕ) : path f x 1 = step (f x) (f (x+1)) := by
  simp [path]

theorem path_zero (f : ℕ→Fin 3) (x : ℕ) : path f x 0=0 := by simp [path]

theorem path_succ (f : ℕ→Fin 3) (x n : ℕ) :
    path f x (n+1)=path f x n+step (f (x+n)) (f (x+n+1)) := by
  rw [path_add,path_one]

theorem path_eq {f g : ℕ→Fin 3} {x n : ℕ} (eq : ∀ j ≤ n, f (x+j)=g (x+j)) :
    path f x n=path g x n := by
  unfold path
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [eq i lt.le, show x+i+1=x+(i+1) by omega, eq (i+1) (by omega)]

theorem path_bounds (f : ℕ→Fin 3) (x n : ℕ) :
    -(n:ℤ)≤path f x n ∧ path f x n≤n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path_succ]
    have bound := step_unit (f (x+n)) (f (x+n+1))
    rcases bound with k|k <;> omega

theorem path_parity (f : ℕ→Fin 3) (x n : ℕ) : (path f x n-(n:ℤ)) % 2=0 := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path_succ]
    have h := step_unit (f (x+n)) (f (x+n+1))
    rcases h with h|h <;> omega

theorem path_color (f : ℕ→Fin 3) (x n : ℕ) (good : ∀ i<n, f (x+i)≠f (x+i+1)) :
    ((f x).val+path f x n) % 3 = ((f (x+n)).val:ℤ) := by
  induction n with
  | zero =>
    have bound := (f x).isLt
    simp [path]
    omega
  | succ n ih =>
    have e := ih (fun i hi => good i (by omega))
    have k := step_mod (f (x+n)) (f (x+n+1)) (good n (by omega))
    rw [path_succ]
    simp only [← Nat.add_assoc]
    omega

def color (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat, by have h := Int.emod_lt_of_pos z (by decide : (0:ℤ)<3); omega⟩

theorem color_val (z : ℤ) : ((color z).val:ℤ)=z % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem color_eq (z : ℤ) (a : Fin 3) (h : z % 3=a.val) : color z=a := by
  apply Fin.ext
  exact_mod_cast (color_val z).trans h

theorem color_diff {a b : ℤ} (h : Unit a b) : color a≠color b := by
  intro e
  have v := congrArg (fun x : Fin 3 => (x.val:ℤ)) e
  rw [color_val,color_val] at v
  rcases h with h|h <;> omega

theorem color_step {a b : ℤ} (h : Unit a b) : step (color a) (color b)=b-a := by
  have av := color_val a
  have bv := color_val b
  unfold step
  by_cases up : ((color a).val+1) % 3=(color b).val
  · rw [ite_eq_left up]
    rcases h with h|h
    · exact h.symm
    · omega
  · rw [ite_eq_right up]
    rcases h with h|h
    · exfalso
      apply up
      omega
    · exact h.symm

theorem color_path {u : ℕ→ℤ} {x n : ℕ} (good : ∀ i < n, Unit (u (x+i)) (u (x+i+1))) :
    path (fun j => color (u j)) x n = u (x+n)-u x := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path_succ,ih (fun i hi => good i (by omega)), color_step (good n (by omega))]
    simp only [← Nat.add_assoc]
    omega

theorem circ_zero {f : Coloring} {x y w d : ℕ}
    (horiz : ∀ i < w, ∀ j ≤ d, f (x+i) (y+j)≠f (x+i+1) (y+j))
    (vert : ∀ i ≤ w, ∀ j < d, f (x+i) (y+j)≠f (x+i) (y+j+1)) :
    circ f x y w d=0 := by
  calc
    circ f x y w d = ∑ i ∈ range w, circ f (x+i) y 1 d := by simpa using tiledX f x y 1 d w
    _ = 0 := by
      apply sum_eq_zero
      intro i hi
      have iLt := mem_range.mp hi
      calc
        circ f (x+i) y 1 d = ∑ j ∈ range d, circ f (x+i) (y+j) 1 1 := by
          simpa using tiledY f (x+i) y 1 1 d
        _ = 0 := by
          apply sum_eq_zero
          intro j hj
          have jLt := mem_range.mp hj
          have hb := horiz i iLt j jLt.le
          have ht := horiz i iLt (j+1) (by omega)
          have vl := vert i iLt.le j jLt
          have vr := vert (i+1) (by omega) j jLt
          simpa [circ,east,north,path_one,Nat.add_assoc] using square _ _ _ _ hb vr ht vl

end PNP2569

namespace PNP2569

structure GridLine where
  n : ℕ
  mark : ℕ→ℕ
  start : mark 0=0
  rising : ∀ i<n, mark i < mark (i+1)

namespace GridLine

theorem mono (g : GridLine) {i j} (le : i≤ j) (limit : j≤ g.n) : g.mark i≤ g.mark j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases h : i=j+1
    · subst i; rfl
    · exact (ih (by omega) (by omega)).trans (g.rising j (by omega)).le

theorem strict (g : GridLine) {i j} (lt : i<j) (limit : j≤ g.n) : g.mark i<g.mark j :=
  (g.rising i (by omega)).trans_le (g.mono (by omega) limit)

abbrev width (g : GridLine) := g.mark g.n

theorem interval (g : GridLine) {x : ℕ} (hx : x<g.width) :
    ∃ i : Fin g.n, g.mark i.val≤ x ∧ x<g.mark (i.val+1) := by
  classical
  let P (k : ℕ) := k≤ g.n ∧ x<g.mark k
  have hP : ∃ k, P k := ⟨g.n,le_rfl,hx⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  have positive : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    have b := hk.2
    rw [e,g.start] at b
    omega
  let i : Fin g.n := ⟨k-1,by have := hk.1; omega⟩
  have e : i.val+1=k := by dsimp [i]; omega
  refine ⟨i,?_,e ▸ ?_⟩
  · by_contra! h
    exact Nat.find_min hP (show i.val<k by dsimp [i]; omega) ⟨by have := i.isLt; omega,h⟩
  · exact hk.2

theorem cut_outside (g : GridLine) {i k : ℕ} (hi : i<g.n) (hk : k≤ g.n) :
    ¬(g.mark i<g.mark k ∧ g.mark k<g.mark (i+1)) := by
  rintro ⟨a,b⟩
  by_cases e : k≤ i
  · exact (not_lt_of_ge (g.mono e hi.le)) a
  · exact (not_lt_of_ge (g.mono (by omega) hk)) b

theorem same_interval (g : GridLine) {i j : Fin g.n} {x : ℕ}
    (a : g.mark i.val≤ x) (b : x<g.mark (i.val+1))
    (c : g.mark j.val≤ x) (d : x<g.mark (j.val+1)) : i=j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := g.mono (show i.val+1≤ j.val by omega) j.isLt.le
    omega
  · exact h
  · have := g.mono (show j.val+1≤ i.val by omega) i.isLt.le
    omega

end GridLine

structure Cuts where
  axis : GridLine
  holes : Finset (Fin axis.n)
  wind : Fin axis.n→ℤ
  wide : ∀ i∈holes, 2≤ axis.mark (i.val+1)-axis.mark i.val

namespace Cuts

abbrev W (c : Cuts) := c.axis.width
abbrev beginAt (c : Cuts) (i : Fin c.axis.n) := c.axis.mark i.val
abbrev endAt (c : Cuts) (i : Fin c.axis.n) := c.axis.mark (i.val+1)

def Full (c : Cuts) (x : ℕ) := ∀ i∈c.holes, ¬(c.beginAt i<x ∧ x<c.endAt i)
def Left (c : Cuts) (x : ℕ) := ∀ i∈c.holes, x≤ c.beginAt i
def Right (c : Cuts) (x : ℕ) := ∀ i∈c.holes, c.endAt i≤ x

def windBefore (c : Cuts) (x : ℕ) : ℤ := ∑ i∈c.holes, if c.endAt i≤ x then c.wind i else 0

theorem full_cut (c : Cuts) {i : ℕ} (hi : i≤ c.axis.n) : c.Full (c.axis.mark i) :=
  fun j _ => c.axis.cut_outside j.isLt hi

theorem full_zero (c : Cuts) : c.Full 0 := by simpa [c.axis.start] using c.full_cut (show 0≤ c.axis.n by omega)
theorem full_last (c : Cuts) : c.Full c.W := c.full_cut le_rfl
theorem left_zero (c : Cuts) : c.Left 0 := by intro i _; omega
theorem right_last (c : Cuts) : c.Right c.W :=
  fun i _ => c.axis.mono (by have := i.isLt; omega) le_rfl

theorem prefix_left {c : Cuts} {x} (left : c.Left x) : c.windBefore x=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have lt := c.axis.rising i.val i.isLt
  have le := left i hi
  simp [show ¬ c.endAt i≤ x by dsimp [endAt,beginAt] at *; omega]

theorem prefix_right {c : Cuts} {x} (right : c.Right x) : c.windBefore x=∑ i∈c.holes, c.wind i := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [right i hi]

theorem left_last_empty {c : Cuts} (h : c.Left c.W) : c.holes=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (not_lt_of_ge (h i hi)) (c.axis.strict i.isLt le_rfl)

theorem right_zero_empty {c : Cuts} (h : c.Right 0) : c.holes=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have lt := c.axis.rising i.val i.isLt
  have le := h i hi
  dsimp [endAt] at le
  omega

theorem full_cell {c : Cuts} {i : Fin c.axis.n} (no : i∉c.holes)
    {x : ℕ} (lb : c.beginAt i≤ x) (ub : x≤ c.endAt i) : c.Full x := by
  intro j hj
  have ne : j≠i := fun e => no (e ▸ hj)
  rcases lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with h|h
  · have p := c.axis.mono (show j.val+1≤ i.val by omega) i.isLt.le
    exact fun a => (not_lt_of_ge (p.trans lb)) a.2
  · have p := c.axis.mono (show i.val+1≤ j.val by omega) j.isLt.le
    exact fun a => (not_lt_of_ge (ub.trans p)) a.1

theorem adj_start {c : Cuts} {x} (h : c.Full (x+1)) {i : Fin c.axis.n} (hi : i∈c.holes) :
    x≤ c.beginAt i ↔ x+1≤ c.beginAt i := by
  constructor
  · intro hx
    by_contra! no
    have width := c.wide i hi
    exact h i hi ⟨no,by dsimp [beginAt,endAt] at *; omega⟩
  · omega

theorem adj_end {c : Cuts} {x} (h : c.Full x) {i : Fin c.axis.n} (hi : i∈c.holes) :
    c.endAt i≤ x ↔ c.endAt i≤ x+1 := by
  constructor
  · omega
  · intro hx
    by_contra! no
    have width := c.wide i hi
    exact h i hi ⟨by dsimp [beginAt,endAt] at *; omega,no⟩

theorem adj_left {c : Cuts} {x} (h : c.Full (x+1)) : c.Left x ↔ c.Left (x+1) :=
  ⟨fun hx i hi => (adj_start h hi).mp (hx i hi),fun hx i hi => (adj_start h hi).mpr (hx i hi)⟩

theorem adj_right {c : Cuts} {x} (h : c.Full x) : c.Right x ↔ c.Right (x+1) :=
  ⟨fun hx i hi => (adj_end h hi).mp (hx i hi),fun hx i hi => (adj_end h hi).mpr (hx i hi)⟩

theorem adj_prefix {c : Cuts} {x} (h : c.Full x) : c.windBefore x=c.windBefore (x+1) := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases e : c.endAt i≤ x
  · simp [e, (adj_end h hi).mp e]
  · simp [e, mt (adj_end h hi).mpr e]

theorem prefix_in_cell {c : Cuts} {i : Fin c.axis.n} (no : i∉c.holes)
    {x : ℕ} (lb : c.beginAt i≤ x) (ub : x≤ c.endAt i) : c.windBefore x=c.windBefore (c.beginAt i) := by
  apply Finset.sum_congr rfl
  intro j hj
  have ne : j≠i := fun e => no (e ▸ hj)
  rcases lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with h|h
  · have a := c.axis.mono (show j.val+1≤ i.val by omega) i.isLt.le
    simp [show c.endAt j≤ c.beginAt i from a,show c.endAt j≤ x from a.trans lb]
  · have a := c.axis.mono (show i.val+1≤ j.val by omega) j.isLt.le
    have b := c.axis.rising j.val j.isLt
    have a' : c.endAt i<c.endAt j := a.trans_lt b
    simp [show ¬ c.endAt j≤ x from not_le.mpr (ub.trans_lt a'),
      show ¬ c.endAt j≤ c.beginAt i from not_le.mpr (lb.trans_lt (ub.trans_lt a'))]

theorem prefix_at_next (c : Cuts) (i : Fin c.axis.n) :
    c.windBefore (c.endAt i)-c.windBefore (c.beginAt i)=if i∈c.holes then c.wind i else 0 := by
  classical
  unfold windBefore
  rw [←Finset.sum_sub_distrib]
  calc
    _ = ∑ j∈c.holes, if j=i then c.wind i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rcases lt_trichotomy j.val i.val with lt|eq|gt
      · have h := c.axis.mono (show j.val+1≤ i.val by omega) i.isLt.le
        have h' := h.trans (c.axis.rising i.val i.isLt).le
        simp [show c.endAt j≤ c.beginAt i from h,show c.endAt j≤ c.endAt i from h',
          show j≠i from fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)]
      · have e := Fin.ext eq
        subst j
        simp [show ¬ c.endAt i≤ c.beginAt i from not_le.mpr (c.axis.rising i.val i.isLt)]
      · have h := c.axis.mono (show i.val+1≤ j.val by omega) j.isLt.le
        have k : c.endAt i<c.endAt j := h.trans_lt (c.axis.rising j.val j.isLt)
        have k' : c.beginAt i<c.endAt j := (c.axis.rising i.val i.isLt).trans k
        simp [not_le.mpr k,not_le.mpr k',
          show j≠i from fun e => (Nat.ne_of_gt gt) (congrArg Fin.val e)]
    _ = _ := by simp

end Cuts
end PNP2569

namespace PNP2569

theorem max_unit {a b a' b' : ℤ} (ha : Unit a a') (hb : Unit b b')
    (hab : a % 2=b % 2) (hab' : a' % 2=b' % 2) : Unit (max a b) (max a' b') := by
  unfold Unit at *
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega

theorem max_parity {a b : ℤ} (h : a % 2=b % 2) : max a b % 2 = a % 2 := by
  omega

noncomputable def maxWhen (p : Prop) (a b : ℤ) : ℤ := by
  classical
  exact if p then max a b else a

theorem maxWhen_eq (p : Prop) {a b : ℤ} (h : p → b≤ a) : maxWhen p a b=a := by
  classical
  by_cases e : p
  · simp [maxWhen,e,max_eq_left (h e)]
  · simp [maxWhen,e]

theorem maxWhen_eq_right {p : Prop} {a b : ℤ} (e : p) (h : a≤ b) : maxWhen p a b=b := by
  classical
  simp [maxWhen,e,max_eq_right h]

theorem maxWhen_parity (p : Prop) {a b : ℤ} (h : a % 2=b % 2) : maxWhen p a b % 2 = a % 2 := by
  classical
  by_cases e : p
  · simpa [maxWhen,e] using max_parity h
  · simp [maxWhen,e]

theorem maxWhen_unit (p : Prop) {a b a' b' : ℤ} (ha : Unit a a') (hb : Unit b b')
    (hab : a % 2=b % 2) (hab' : a' % 2=b' % 2) : Unit (maxWhen p a b) (maxWhen p a' b') := by
  classical
  by_cases e : p
  · simpa [maxWhen,e] using max_unit ha hb hab hab'
  · simpa [maxWhen,e] using ha

structure Band where
  W : ℕ
  d : ℕ
  bottom : ℕ → ℤ
  top : ℕ → ℤ
  left : ℕ → ℤ
  right : ℕ → ℤ
  leftRun : ℕ → Prop
  rightRun : ℕ → Prop

namespace Band

abbrev a (B : Band) (x y : ℕ) : ℤ := B.bottom x-y
abbrev b (B : Band) (x y : ℕ) : ℤ := B.top x-B.d+y
abbrev c (B : Band) (x y : ℕ) : ℤ := B.left y-x
abbrev e (B : Band) (x y : ℕ) : ℤ := B.right y-B.W+x

def phased (B : Band) (x y : ℕ) : Prop :=
  B.a x y % 2=B.b x y % 2 ∧ B.a x y % 2=B.c x y % 2 ∧ B.a x y % 2=B.e x y % 2

noncomputable def height (B : Band) (x y : ℕ) : ℤ :=
  maxWhen (B.rightRun x) (maxWhen (B.leftRun x) (max (B.a x y) (B.b x y)) (B.c x y)) (B.e x y)

private theorem combine {B : Band} {x y x' y' : ℕ}
    (left : B.leftRun x = B.leftRun x') (right : B.rightRun x = B.rightRun x')
    (a : Unit (B.a x y) (B.a x' y')) (b : Unit (B.b x y) (B.b x' y'))
    (c : Unit (B.c x y) (B.c x' y')) (e : Unit (B.e x y) (B.e x' y'))
    (phase : B.phased x y) (phase' : B.phased x' y') :
    Unit (B.height x y) (B.height x' y') := by
  unfold height
  rw [←left,←right]
  have base := max_unit a b phase.1 phase'.1
  have bp := max_parity phase.1
  have bp' := max_parity phase'.1
  have L := maxWhen_unit (B.leftRun x) base c (bp.trans phase.2.1) (bp'.trans phase'.2.1)
  have lp := maxWhen_parity (B.leftRun x) (bp.trans phase.2.1)
  have lp' := maxWhen_parity (B.leftRun x) (bp'.trans phase'.2.1)
  exact maxWhen_unit (B.rightRun x) L e (lp.trans (bp.trans phase.2.2)) (lp'.trans (bp'.trans phase'.2.2))

theorem height_east (B : Band) (x y : ℕ) (low : Unit (B.bottom x) (B.bottom (x+1)))
    (high : Unit (B.top x) (B.top (x+1)))
    (left : B.leftRun x ↔ B.leftRun (x+1)) (right : B.rightRun x ↔ B.rightRun (x+1))
    (p : B.phased x y) (q : B.phased (x+1) y) : Unit (B.height x y) (B.height (x+1) y) := by
  apply combine (propext left) (propext right) _ _ _ _ p q
  · unfold Unit at *; dsimp [a]
    rcases low with h|h <;> omega
  · unfold Unit at *; dsimp [b]
    rcases high with h|h <;> omega
  · dsimp [c]; exact Or.inr (by omega)
  · dsimp [e]; exact Or.inl (by omega)

theorem height_north (B : Band) (x y : ℕ) (left : Unit (B.left y) (B.left (y+1)))
    (right : Unit (B.right y) (B.right (y+1)))
    (p : B.phased x y) (q : B.phased x (y+1)) : Unit (B.height x y) (B.height x (y+1)) := by
  apply combine rfl rfl _ _ _ _ p q
  · dsimp [a]; exact Or.inr (by omega)
  · dsimp [b]; exact Or.inl (by omega)
  · unfold Unit at *; dsimp [c]
    rcases left with h|h <;> omega
  · unfold Unit at *; dsimp [e]
    rcases right with h|h <;> omega

theorem height_bottom (B : Band) (x : ℕ) (bt : B.top x-B.d≤ B.bottom x)
    (bl : B.leftRun x → B.left 0-x≤ B.bottom x) (br : B.rightRun x → B.right 0-B.W+x≤ B.bottom x) :
    B.height x 0=B.bottom x := by
  have base : max (B.a x 0) (B.b x 0)=B.bottom x := by
    change max (B.bottom x - (0:ℤ)) (B.top x-B.d+0)=B.bottom x
    rw [sub_zero,add_zero,max_eq_left bt]
  unfold height
  rw [base,maxWhen_eq (B.leftRun x) bl,maxWhen_eq (B.rightRun x) br]

theorem height_top (B : Band) (x : ℕ) (bt : B.bottom x-B.d≤ B.top x)
    (bl : B.leftRun x → B.left B.d-x≤ B.top x) (br : B.rightRun x → B.right B.d-B.W+x≤ B.top x) :
    B.height x B.d=B.top x := by
  have top_term : B.b x B.d = B.top x := by dsimp [b]; omega
  have base : max (B.a x B.d) (B.b x B.d)=B.top x := by
    rw [top_term]
    exact max_eq_right bt
  unfold height
  rw [base,maxWhen_eq (B.leftRun x) bl,maxWhen_eq (B.rightRun x) br]

theorem height_left (B : Band) (y : ℕ) (usesSide : B.leftRun 0)
    (bottom : B.bottom 0-y≤ B.left y) (top : B.top 0-B.d+y≤ B.left y)
    (right : B.rightRun 0 → B.right y-B.W≤ B.left y) :
    B.height 0 y=B.left y := by
  have base : max (B.a 0 y) (B.b 0 y)≤ B.c 0 y := by
    simp only [c,Nat.cast_zero,sub_zero]
    exact max_le bottom top
  unfold height
  rw [maxWhen_eq_right usesSide base]
  change maxWhen (B.rightRun 0) (B.left y-0) (B.right y-B.W+0)=B.left y
  simpa using maxWhen_eq (B.rightRun 0) right

theorem height_right (B : Band) (y : ℕ) (usesSide : B.rightRun B.W)
    (bottom : B.bottom B.W-y≤ B.right y) (top : B.top B.W-B.d+y≤ B.right y)
    (left : B.leftRun B.W → B.left y-B.W≤ B.right y) :
    B.height B.W y=B.right y := by
  have R : B.e B.W y=B.right y := by dsimp [e]; omega
  unfold height
  rw [R]
  apply maxWhen_eq_right usesSide
  classical
  by_cases h : B.leftRun B.W
  · rw [maxWhen,ite_eq_left h]
    exact max_le (max_le bottom top) (left h)
  · simpa [maxWhen,h] using max_le bottom top

end Band
end PNP2569

namespace PNP2569

structure BoxBoundary where
  bottom : ℕ → Fin 3
  top : ℕ → Fin 3
  left : ℕ → Fin 3
  right : ℕ → Fin 3

structure BoxBoundary.Well (B : BoxBoundary) (W d : ℕ) : Prop where
  bottomProper : ∀ x < W, B.bottom x≠B.bottom (x+1)
  topProper : ∀ x < W, B.top x≠B.top (x+1)
  leftProper : ∀ y < d, B.left y≠B.left (y+1)
  rightProper : ∀ y < d, B.right y≠B.right (y+1)
  bottomLeft : B.bottom 0=B.left 0
  bottomRight : B.bottom W=B.right 0
  topLeft : B.top 0=B.left d
  topRight : B.top W=B.right d

structure BoxColoring (c : Cuts) (d : ℕ) (B : BoxBoundary) (f : Coloring) : Prop where
  horizontal : ∀ x<c.W, ∀ y ≤ d, c.Full x → c.Full (x+1) → f x y≠f (x+1) y
  vertical : ∀ x ≤ c.W, ∀ y<d, c.Full x → f x y≠f x (y+1)
  rails : ∀ x ≤ c.W, f x 0=B.bottom x ∧ f x d=B.top x
  sides : ∀ y ≤ d, f 0 y=B.left y ∧ f c.W y=B.right y
  wound : ∀ i∈c.holes, circ f (c.beginAt i) 0 (c.endAt i-c.beginAt i) d=6*c.wind i

def BoxFit (c : Cuts) (d : ℕ) (B : BoxBoundary) := ∃ f, BoxColoring c d B f

end PNP2569

namespace PNP2569

def BoxBoundary.toBand (B : BoxBoundary) (c : Cuts) (d : ℕ) : Band where
  W := c.W
  d := d
  bottom x := (B.left 0).val+path B.bottom 0 x
  top x := (B.left 0).val+path B.left 0 d+6*c.windBefore x+path B.top 0 x
  left y := (B.left 0).val+path B.left 0 y
  right y := (B.left 0).val+path B.bottom 0 c.W+path B.right 0 y
  leftRun := c.Left
  rightRun := c.Right

structure GapCriterion (c : Cuts) (d : ℕ) (B : BoxBoundary) : Prop where
  gap : ∀ x ≤ c.W, c.Full x →
    (B.toBand c d).bottom x-d≤(B.toBand c d).top x ∧
    (B.toBand c d).top x-d≤(B.toBand c d).bottom x
  rightMeeting : (B.toBand c d).top c.W=(B.toBand c d).right d
  sideGap : c.holes=∅ → ∀ y ≤ d,
    (B.toBand c d).left y-c.W≤(B.toBand c d).right y ∧
    (B.toBand c d).right y-c.W≤(B.toBand c d).left y

def transported (f : Coloring) (d x : ℕ) : ℤ :=
  east f 0 0 x + north f x 0 d - east f 0 d x

theorem transport_sub (f : Coloring) (d x w : ℕ) :
    transported f d (x+w)-transported f d x=circ f x 0 w d := by
  simp only [transported,circ,east,path_add,Nat.zero_add]
  ring

theorem BoxColoring.rectSolid {c d B f} (fit : BoxColoring c d B f)
    {x w y : ℕ} (width : x+w≤ c.W) (height : y≤ d) (full : ∀ a≤ w, c.Full (x+a)) :
    circ f x 0 w y=0 := by
  apply circ_zero
  · intro i hi j hj
    simpa only [Nat.zero_add,Nat.add_assoc] using fit.horizontal (x+i) (by omega) j (by omega)
      (full i hi.le) (by simpa only [Nat.add_assoc] using full (i+1) (by omega))
  · intro i hi j hj
    simpa only [Nat.zero_add] using fit.vertical (x+i) (by omega) j (by omega) (full i hi)

private theorem transport_cut {c d B f} (fit : BoxColoring c d B f) (i : ℕ) (hi : i≤ c.axis.n) :
    transported f d (c.axis.mark i)=north f 0 0 d+6*c.windBefore (c.axis.mark i) := by
  induction i with
  | zero =>
    simp only [c.axis.start, transported, east, path_zero, zero_add, sub_zero,
      Cuts.prefix_left c.left_zero, mul_zero, add_zero]
  | succ i ih =>
    let k : Fin c.axis.n := ⟨i,by omega⟩
    have lt : c.beginAt k<c.endAt k := c.axis.rising i k.isLt
    let width := c.endAt k-c.beginAt k
    have sum : c.beginAt k+width=c.endAt k := by dsimp [width]; omega
    have ray : c.endAt k≤ c.W := c.axis.mono hi le_rfl
    have cc : circ f (c.beginAt k) 0 width d = 6*(if k∈c.holes then c.wind k else 0) := by
      by_cases hk : k∈c.holes
      · simpa only [hk,ite_true] using fit.wound k hk
      · rw [ite_eq_right hk,mul_zero]
        apply fit.rectSolid (by rw [sum]; exact ray) le_rfl
        intro a ha
        exact Cuts.full_cell hk (by omega) (by omega)
    have eq := transport_sub f d (c.beginAt k) width
    rw [sum,cc] at eq
    have occur := c.prefix_at_next k
    have prev : transported f d (c.beginAt k)=north f 0 0 d+6*c.windBefore (c.beginAt k) :=
      ih (by omega)
    change transported f d (c.endAt k)=north f 0 0 d+6*c.windBefore (c.endAt k)
    omega

private theorem transport_full {c d B f} (fit : BoxColoring c d B f)
    (x : ℕ) (hx : x≤ c.W) (full : c.Full x) :
    transported f d x = north f 0 0 d+6*c.windBefore x := by
  rcases lt_or_eq_of_le hx with xLt|rfl
  · obtain ⟨i,lb,ub⟩ := c.axis.interval xLt
    change c.beginAt i≤ x at lb
    change x<c.endAt i at ub
    have atCut := transport_cut fit i.val i.isLt.le
    change transported f d (c.beginAt i)=north f 0 0 d+6*c.windBefore (c.beginAt i) at atCut
    by_cases hole : i∈c.holes
    · have eq : c.beginAt i=x := by
        by_contra ne
        exact full i hole ⟨lt_of_le_of_ne lb ne,ub⟩
      rwa [eq] at atCut
    · have op := Cuts.prefix_in_cell hole lb ub.le
      have sum : c.beginAt i+(x-c.beginAt i)=x := by omega
      have circ0 : circ f (c.beginAt i) 0 (x-c.beginAt i) d=0 := by
        apply fit.rectSolid (by rw [sum]; exact hx) le_rfl
        intro a ha
        exact Cuts.full_cell hole (by omega) (by omega)
      have tr := transport_sub f d (c.beginAt i) (x-c.beginAt i)
      rw [sum,circ0] at tr
      omega
  · exact transport_cut fit c.axis.n le_rfl

private theorem BoxColoring.bottomPath {c d B f} (fit : BoxColoring c d B f)
    {x : ℕ} (hx : x≤ c.W) : east f 0 0 x=path B.bottom 0 x := by
  apply path_eq
  intro i hi
  simpa using (fit.rails i (hi.trans hx)).1

private theorem BoxColoring.topPath {c d B f} (fit : BoxColoring c d B f)
    {x : ℕ} (hx : x≤ c.W) : east f 0 d x=path B.top 0 x := by
  apply path_eq
  intro i hi
  simpa using (fit.rails i (hi.trans hx)).2

private theorem BoxColoring.leftPath {c d B f} (fit : BoxColoring c d B f)
    {y : ℕ} (hy : y≤ d) : north f 0 0 y=path B.left 0 y := by
  apply path_eq
  intro i hi
  simpa using (fit.sides i (hi.trans hy)).1

private theorem BoxColoring.rightPath {c d B f} (fit : BoxColoring c d B f)
    {y : ℕ} (hy : y≤ d) : north f c.W 0 y=path B.right 0 y := by
  apply path_eq
  intro i hi
  simpa using (fit.sides i (hi.trans hy)).2

theorem criterion_of_fit {c d B} (existsFit : BoxFit c d B) : GapCriterion c d B := by
  obtain ⟨f,fit⟩ := existsFit
  let V := B.toBand c d
  have vertical (x : ℕ) (hx : x≤ c.W) (full : c.Full x) :
      V.top x-V.bottom x=north f x 0 d := by
    have eq := transport_full fit x hx full
    unfold transported at eq
    rw [fit.bottomPath hx,fit.topPath hx,fit.leftPath le_rfl] at eq
    dsimp [V,BoxBoundary.toBand]
    omega
  constructor
  · intro x hx full
    have eq := vertical x hx full
    obtain ⟨low,high⟩ := path_bounds (f x) 0 d
    change -(d:ℤ)≤ north f x 0 d at low
    change north f x 0 d≤ d at high
    change V.bottom x-d≤ V.top x ∧ V.top x-d≤ V.bottom x
    omega
  · have eq := vertical c.W le_rfl c.full_last
    rw [fit.rightPath le_rfl] at eq
    change V.top c.W=V.right d
    have right : V.right d=V.bottom c.W+path B.right 0 d := rfl
    omega
  · intro none y hy
    have all (x : ℕ) : c.Full x := by simp [Cuts.Full,none]
    have solid := fit.rectSolid (x:=0) (w:=c.W) (y:=y) (by simp) hy (fun a _ => all _)
    simp only [circ,Nat.zero_add,fit.bottomPath le_rfl,fit.leftPath hy,fit.rightPath hy] at solid
    obtain ⟨low,high⟩ := path_bounds (fun x => f x y) 0 c.W
    change -(c.W:ℤ)≤ east f 0 y c.W at low
    change east f 0 y c.W≤ c.W at high
    dsimp [BoxBoundary.toBand]
    omega

end PNP2569

namespace PNP2569

private theorem riseUnit (f : ℕ→Fin 3) (a : ℤ) (x : ℕ) :
    Unit (a+path f 0 x) (a+path f 0 (x+1)) := by
  rw [path_succ]
  have h := step_unit (f (0+x)) (f (0+x+1))
  unfold Unit at *
  rcases h with h|h <;> omega

private theorem suffixBound (f : ℕ→Fin 3) {x W : ℕ} (hx : x≤ W) :
    path f 0 W-path f 0 x ≤ (W:ℤ)-x := by
  have e := path_add f 0 x (W-x)
  simp only [Nat.add_sub_of_le hx,Nat.zero_add] at e
  have bound := (path_bounds f x (W-x)).2
  omega

private theorem band_phase (B : BoxBoundary) (c : Cuts) (d x y : ℕ) :
    (B.toBand c d).phased x y := by
  have p := path_parity B.bottom 0 x
  have q := path_parity B.top 0 x
  have l := path_parity B.left 0 y
  have L := path_parity B.left 0 d
  have R := path_parity B.bottom 0 c.W
  have r := path_parity B.right 0 y
  simp only [Band.phased,Band.a,Band.b,Band.c,Band.e,BoxBoundary.toBand]
  omega

theorem fit_of_criterion {c d B} (hd : 0<d) (well : B.Well c.W d)
    (test : GapCriterion c d B) : BoxFit c d B := by
  classical
  let V := B.toBand c d
  have bz : V.bottom 0=V.left 0 := by simp [V,BoxBoundary.toBand,path_zero]
  have tz : V.top 0=V.left d := by simp [V,BoxBoundary.toBand,path_zero,Cuts.prefix_left c.left_zero]
  have bw : V.bottom c.W=V.right 0 := by simp [V,BoxBoundary.toBand,path_zero]
  have tw : V.top c.W=V.right d := test.rightMeeting
  have bottomPin (x : ℕ) (hx : x≤ c.W) (full : c.Full x) : V.height x 0=V.bottom x := by
    apply V.height_bottom x (test.gap x hx full).2
    · intro _
      have p := (path_bounds B.bottom 0 x).1
      simp only [V,BoxBoundary.toBand,path_zero] at *
      omega
    · intro _
      rw [←bw]
      have p := suffixBound B.bottom hx
      dsimp [V,BoxBoundary.toBand]
      omega
  have topPin (x : ℕ) (hx : x≤ c.W) (full : c.Full x) : V.height x d=V.top x := by
    apply V.height_top x (test.gap x hx full).1
    · intro L
      have mark := Cuts.prefix_left L
      have p := (path_bounds B.top 0 x).1
      dsimp [V,BoxBoundary.toBand]
      omega
    · intro R
      change V.right d-c.W+x ≤ V.top x
      rw [←tw]
      have eq := (Cuts.prefix_right R).trans (Cuts.prefix_right c.right_last).symm
      have p := suffixBound B.top hx
      dsimp [V,BoxBoundary.toBand]
      omega
  have leftPin (y : ℕ) (hy : y≤ d) : V.height 0 y=V.left y := by
    apply V.height_left y c.left_zero
    · rw [bz]
      have p := (path_bounds B.left 0 y).1
      simp only [V,BoxBoundary.toBand,path_zero]
      omega
    · rw [tz]
      have p := suffixBound B.left hy
      dsimp [V,BoxBoundary.toBand]
      omega
    · intro R
      exact (test.sideGap (Cuts.right_zero_empty R) y hy).2
  have rightPin (y : ℕ) (hy : y≤ d) : V.height c.W y=V.right y := by
    apply V.height_right y c.right_last
    · change V.bottom c.W-y ≤ V.right y
      rw [bw]
      have p := (path_bounds B.right 0 y).1
      simp only [V,BoxBoundary.toBand,path_zero]
      omega
    · change V.top c.W-d+y ≤ V.right y
      rw [tw]
      have p := suffixBound B.right hy
      dsimp [V,BoxBoundary.toBand]
      omega
    · intro L
      exact (test.sideGap (Cuts.left_last_empty L) y hy).1
  have bottomColor (x : ℕ) (hx : x≤ c.W) : color (V.bottom x)=B.bottom x := by
    apply color_eq
    have q := path_color B.bottom 0 x (fun i hi => by
      simpa only [Nat.zero_add] using well.bottomProper i (hi.trans_le hx))
    simpa only [V,BoxBoundary.toBand,←well.bottomLeft,Nat.zero_add] using q
  have leftColor (y : ℕ) (hy : y≤ d) : color (V.left y)=B.left y := by
    apply color_eq
    simpa only [V,BoxBoundary.toBand,Nat.zero_add] using path_color B.left 0 y (fun i hi => by
      simpa only [Nat.zero_add] using well.leftProper i (hi.trans_le hy))
  have topColor (x : ℕ) (hx : x≤ c.W) : color (V.top x)=B.top x := by
    apply color_eq
    have p := path_color B.left 0 d (fun i hi => by simpa only [Nat.zero_add] using well.leftProper i hi)
    have q := path_color B.top 0 x (fun i hi => by
      simpa only [Nat.zero_add] using well.topProper i (hi.trans_le hx))
    simp only [Nat.zero_add,←well.topLeft] at p
    simp only [Nat.zero_add] at q
    dsimp [V,BoxBoundary.toBand]
    omega
  have rightColor (y : ℕ) (hy : y≤ d) : color (V.right y)=B.right y := by
    apply color_eq
    have p := path_color B.bottom 0 c.W (fun i hi => by simpa only [Nat.zero_add] using well.bottomProper i hi)
    have q := path_color B.right 0 y (fun i hi => by
      simpa only [Nat.zero_add] using well.rightProper i (hi.trans_le hy))
    simp only [Nat.zero_add,well.bottomRight,well.bottomLeft] at p
    simp only [Nat.zero_add] at q
    dsimp [V,BoxBoundary.toBand]
    omega
  have eastUnit (x y : ℕ) (full : c.Full x) (next : c.Full (x+1)) :
      Unit (V.height x y) (V.height (x+1) y) := by
    apply V.height_east x y (riseUnit B.bottom _ x) ?_ (Cuts.adj_left next) (Cuts.adj_right full)
      (band_phase B c d x y) (band_phase B c d (x+1) y)
    dsimp [V,BoxBoundary.toBand]
    rw [←Cuts.adj_prefix full]
    exact riseUnit B.top _ x
  have northUnit (x y : ℕ) : Unit (V.height x y) (V.height x (y+1)) :=
    V.height_north x y (riseUnit B.left _ y) (riseUnit B.right _ y)
      (band_phase B c d x y) (band_phase B c d x (y+1))
  let f (x y : ℕ) : Fin 3 := if y=0 then B.bottom x else if y=d then B.top x else color (V.height x y)
  have rails (x : ℕ) (_ : x≤ c.W) : f x 0=B.bottom x ∧ f x d=B.top x := by
    simp [f,hd.ne']
  have fHeight (x : ℕ) (hx : x≤ c.W) (full : c.Full x) (y : ℕ) (_ : y≤ d) :
      f x y=color (V.height x y) := by
    by_cases e : y=0
    · rw [e,(rails x hx).1,bottomPin x hx full,bottomColor x hx]
    · by_cases q : y=d
      · rw [q,(rails x hx).2,topPin x hx full,topColor x hx]
      · simp [f,e,q]
  have verticalTotal (x : ℕ) (hx : x≤ c.W) (full : c.Full x) :
      north f x 0 d=V.top x-V.bottom x := by
    have mid : north f x 0 d=path (fun y => color (V.height x y)) 0 d := by
      apply path_eq
      intro i hi
      simpa only [Nat.zero_add] using fHeight x hx full i hi
    rw [mid,color_path (fun i _ => by simpa only [Nat.zero_add] using northUnit x i),
      Nat.zero_add,topPin x hx full,bottomPin x hx full]
  have transport (x : ℕ) (hx : x≤ c.W) (full : c.Full x) :
      transported f d x=path B.left 0 d+6*c.windBefore x := by
    have bottomEq : east f 0 0 x=path B.bottom 0 x := by
      apply path_eq
      intro i hi
      simpa only [Nat.zero_add] using (rails i (hi.trans hx)).1
    have topEq : east f 0 d x=path B.top 0 x := by
      apply path_eq
      intro i hi
      simpa only [Nat.zero_add] using (rails i (hi.trans hx)).2
    unfold transported
    rw [bottomEq,topEq,verticalTotal x hx full]
    dsimp [V,BoxBoundary.toBand]
    ring
  refine ⟨f,?_,?_,rails,?_,?_⟩
  · intro x hx y hy full next
    rw [fHeight x hx.le full y hy,fHeight (x+1) (by omega) next y hy]
    exact color_diff (eastUnit x y full next)
  · intro x hx y hy full
    rw [fHeight x hx full y hy.le,fHeight x hx full (y+1) (by omega)]
    exact color_diff (northUnit x y)
  · intro y hy
    refine ⟨?_,?_⟩
    · rw [fHeight 0 (Nat.zero_le _) c.full_zero y hy,leftPin y hy]
      exact leftColor y hy
    · rw [fHeight c.W le_rfl c.full_last y hy,rightPin y hy]
      exact rightColor y hy
  · intro i hi
    have first : c.beginAt i≤ c.W := c.axis.mono i.isLt.le le_rfl
    have last : c.endAt i≤ c.W := c.axis.mono (by have := i.isLt; omega) le_rfl
    have ordered : c.beginAt i≤ c.endAt i := (c.axis.rising i.val i.isLt).le
    have p := transport_sub f d (c.beginAt i) (c.endAt i-c.beginAt i)
    rw [Nat.add_sub_of_le ordered, transport _ first (c.full_cut i.isLt.le),
      transport _ last (c.full_cut (by have := i.isLt; omega))] at p
    have q := c.prefix_at_next i
    rw [ite_eq_left hi] at q
    omega

theorem boxFit_iff {c d B} (hd : 0<d) (well : B.Well c.W d) :
    BoxFit c d B ↔ GapCriterion c d B :=
  ⟨criterion_of_fit,fit_of_criterion hd well⟩

end PNP2569

namespace PNP2569

theorem criterion_between {c : Cuts} {d : ℕ} {A B C : BoxBoundary}
    (ca : GapCriterion c d A) (cb : GapCriterion c d B)
    (leftA : A.left=C.left) (leftB : B.left=C.left) (rightA : A.right=C.right)
    (atBottom : path A.bottom 0 c.W=path C.bottom 0 c.W)
    (atTop : path A.top 0 c.W=path C.top 0 c.W)
    (bottomLo : ∀ x ≤ c.W, path A.bottom 0 x≤ path C.bottom 0 x)
    (bottomHi : ∀ x ≤ c.W, path C.bottom 0 x≤ path B.bottom 0 x)
    (topLo : ∀ x ≤ c.W, path B.top 0 x≤ path C.top 0 x)
    (topHi : ∀ x ≤ c.W, path C.top 0 x≤ path A.top 0 x) :
    GapCriterion c d C := by
  constructor
  · intro x hx full
    have up := (ca.gap x hx full).2
    have down := (cb.gap x hx full).1
    have bl := bottomLo x hx
    have bh := bottomHi x hx
    have tl := topLo x hx
    have th := topHi x hx
    simp only [BoxBoundary.toBand,leftA] at up
    simp only [BoxBoundary.toBand,leftB] at down
    simp only [BoxBoundary.toBand]
    omega
  · simpa only [BoxBoundary.toBand,leftA,rightA,atBottom,atTop] using ca.rightMeeting
  · intro empty y hy
    simpa only [BoxBoundary.toBand,leftA,rightA,atBottom] using ca.sideGap empty y hy

end PNP2569

namespace PNP2569

abbrev Cell (X Y : GridLine) := Fin X.n × Fin Y.n

def GlobalGood (X Y : GridLine) (S : Finset (Cell X Y)) : Prop :=
  ∀ z ∈ S, 2 ≤ X.mark (z.1.val+1)-X.mark z.1.val ∧
    2 ≤ Y.mark (z.2.val+1)-Y.mark z.2.val

def GlobalMesh (X Y : GridLine) (S : Finset (Cell X Y)) (x y : ℕ) : Prop :=
  ∀ z ∈ S, ¬ (X.mark z.1.val < x ∧ x < X.mark (z.1.val+1) ∧
    Y.mark z.2.val < y ∧ y < Y.mark (z.2.val+1))

def GlobalLegal (X Y : GridLine) (S : Finset (Cell X Y)) (f : Coloring) : Prop :=
  ∀ x ≤ X.width, ∀ y ≤ Y.width, GlobalMesh X Y S x y →
    (x < X.width → GlobalMesh X Y S (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < Y.width → GlobalMesh X Y S x (y+1) → f x y ≠ f x (y+1))

def GlobalCurl (X Y : GridLine) (f : Coloring) (z : Cell X Y) : ℤ :=
  circ f (X.mark z.1.val) (Y.mark z.2.val)
    (X.mark (z.1.val+1)-X.mark z.1.val) (Y.mark (z.2.val+1)-Y.mark z.2.val)

def GlobalFill (X Y : GridLine) (S : Finset (Cell X Y)) (w : Cell X Y → ℤ)
    (L R : ℕ → Fin 3) (rail : Coloring) : Prop :=
  ∃ f : Coloring, GlobalLegal X Y S f ∧
    (∀ j ≤ Y.n, ∀ x ≤ X.width, f x (Y.mark j) = rail j x) ∧
    (∀ y ≤ Y.width, f 0 y = L y ∧ f X.width y = R y) ∧
    (∀ z ∈ S, GlobalCurl X Y f z = 6*w z)

def stripCuts (X Y : GridLine) (S : Finset (Cell X Y)) (w : Cell X Y → ℤ)
    (good : GlobalGood X Y S) (j : Fin Y.n) : Cuts where
  axis := X
  holes := Finset.univ.filter (fun i => (i,j) ∈ S)
  wind i := w (i,j)
  wide i hi := (good (i,j) (Finset.mem_filter.mp hi).2).1

abbrev stripHeight (Y : GridLine) (j : Fin Y.n) :=
  Y.mark (j.val+1)-Y.mark j.val

def stripBoundary (Y : GridLine) (L R : ℕ → Fin 3) (rail : Coloring) (j : Fin Y.n) :
    BoxBoundary where
  bottom := rail j.val
  top := rail (j.val+1)
  left t := L (Y.mark j.val+t)
  right t := R (Y.mark j.val+t)

theorem strip_top (Y : GridLine) (j : Fin Y.n) :
    Y.mark j.val + stripHeight Y j = Y.mark (j.val+1) := by
  have h := (Y.rising j.val j.isLt).le
  dsimp [stripHeight]
  omega

theorem strip_top_le (Y : GridLine) (j : Fin Y.n) : Y.mark (j.val+1) ≤ Y.width :=
  Y.mono (by have := j.isLt; omega) le_rfl

private theorem interval_last (Y : GridLine) (positive : 0 < Y.n) :
    ∃ j : Fin Y.n, j.val+1=Y.n := by
  exact ⟨⟨Y.n-1,by omega⟩,by dsimp; omega⟩

private theorem closed_interval (Y : GridLine) (positive : 0 < Y.n) {y : ℕ} (hy : y ≤ Y.width) :
    ∃ j : Fin Y.n, Y.mark j.val ≤ y ∧ y ≤ Y.mark (j.val+1) := by
  by_cases h : y < Y.width
  · obtain ⟨j,lo,hi⟩ := Y.interval h
    exact ⟨j,lo,hi.le⟩
  · obtain ⟨j,last⟩ := interval_last Y positive
    have endy : y = Y.mark (j.val+1) := by rw [last]; exact le_antisymm hy (le_of_not_gt h)
    exact ⟨j,endy ▸ (Y.rising j.val j.isLt).le,endy.le⟩

private theorem interval_overlap (Y : GridLine) {i j : Fin Y.n} {y : ℕ}
    (il : Y.mark i.val ≤ y) (ih : y ≤ Y.mark (i.val+1))
    (jl : Y.mark j.val ≤ y) (jh : y ≤ Y.mark (j.val+1)) :
    i = j ∨ (i.val+1 = j.val ∧ y = Y.mark (i.val+1)) ∨
      (j.val+1 = i.val ∧ y = Y.mark (j.val+1)) := by
  have earlier (a b : Fin Y.n) (lt : a.val < b.val)
      (ha : y ≤ Y.mark (a.val+1)) (hb : Y.mark b.val ≤ y) :
      a.val+1 = b.val ∧ y = Y.mark (a.val+1) := by
    have adjacent : a.val+1 = b.val := by
      by_contra he
      have hlt := Y.strict (show a.val+1<b.val by omega) b.isLt.le
      omega
    refine ⟨adjacent,le_antisymm ha ?_⟩
    rwa [adjacent]
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact Or.inr (Or.inl (earlier i j lt ih jl))
  · exact Or.inl (Fin.ext eq)
  · exact Or.inr (Or.inr (earlier j i gt jh il))

theorem mesh_on_rail (X Y : GridLine) (S : Finset (Cell X Y)) (x : ℕ)
    {j : ℕ} (hj : j ≤ Y.n) : GlobalMesh X Y S x (Y.mark j) := by
  rintro z _ ⟨_,_,a,b⟩
  exact Y.cut_outside z.2.isLt hj ⟨a,b⟩

private theorem mesh_inside {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    (good : GlobalGood X Y S) {j : Fin Y.n} {x y : ℕ}
    (lo : Y.mark j.val < y) (hi : y < Y.mark (j.val+1)) :
    GlobalMesh X Y S x y ↔ (stripCuts X Y S w good j).Full x := by
  constructor
  · intro mesh i hiHole hx
    exact mesh (i,j) (Finset.mem_filter.mp hiHole).2 ⟨hx.1,hx.2,lo,hi⟩
  · rintro full z hz ⟨lx,hx,ly,hy⟩
    have eq : z.2 = j := Y.same_interval ly.le hy lo.le hi
    have present : (z.1,j) ∈ S := by
      have ez : (z.1,j) = z := Prod.ext rfl eq.symm
      rwa [ez]
    exact full z.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,present⟩) ⟨lx,hx⟩

private theorem mesh_of_full {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    (good : GlobalGood X Y S) {j : Fin Y.n} {x y : ℕ}
    (lo : Y.mark j.val ≤ y) (hi : y ≤ Y.mark (j.val+1))
    (full : (stripCuts X Y S w good j).Full x) : GlobalMesh X Y S x y := by
  by_cases hl : Y.mark j.val = y
  · rw [←hl]
    exact mesh_on_rail X Y S x j.isLt.le
  by_cases hu : y = Y.mark (j.val+1)
  · rw [hu]
    exact mesh_on_rail X Y S x (by have := j.isLt; omega)
  exact (mesh_inside (w := w) good (lt_of_le_of_ne lo hl) (lt_of_le_of_ne hi hu)).mpr full

private theorem full_of_vertical_mesh {X Y : GridLine} {S : Finset (Cell X Y)}
    {w : Cell X Y → ℤ} (good : GlobalGood X Y S) {j : Fin Y.n} {x y : ℕ}
    (lo : Y.mark j.val ≤ y) (hi : y < Y.mark (j.val+1))
    (startMesh : GlobalMesh X Y S x y) (endMesh : GlobalMesh X Y S x (y+1)) :
    (stripCuts X Y S w good j).Full x := by
  by_cases a : Y.mark j.val < y
  · exact (mesh_inside good a hi).mp startMesh
  by_cases b : y+1 < Y.mark (j.val+1)
  · exact (mesh_inside good (by omega) b).mp endMesh
  intro i hole _
  have hw := (good (i,j) (Finset.mem_filter.mp hole).2).2
  change 2 ≤ Y.mark (j.val+1)-Y.mark j.val at hw
  omega

private theorem circ_shift (f : Coloring) (x a w d : ℕ) :
    circ (fun u t => f u (a+t)) x 0 w d = circ f x a w d := by
  simp [circ,east,north,path,Nat.add_assoc]

private theorem circ_rect_congr {f g : Coloring} {x a w d : ℕ}
    (agree : ∀ u ≤ w, ∀ v ≤ d, f (x+u) (a+v) = g (x+u) (a+v)) :
    circ f x a w d = circ g x a w d := by
  have bottom : east f x a w = east g x a w :=
    path_eq (fun i hi => by simpa using agree i hi 0 (Nat.zero_le _))
  have top : east f x (a+d) w = east g x (a+d) w :=
    path_eq (fun i hi => agree i hi d le_rfl)
  have left : north f x a d = north g x a d :=
    path_eq (fun i hi => by simpa using agree 0 (Nat.zero_le _) i hi)
  have right : north f (x+w) a d = north g (x+w) a d :=
    path_eq (fun i hi => agree w le_rfl i hi)
  unfold circ
  rw [bottom,top,left,right]

theorem global_to_strips {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    {L R : ℕ → Fin 3} {rail : Coloring} (good : GlobalGood X Y S)
    (fill : GlobalFill X Y S w L R rail) (j : Fin Y.n) :
    BoxFit (stripCuts X Y S w good j) (stripHeight Y j) (stripBoundary Y L R rail j) := by
  obtain ⟨f,legal,rails,sides,wound⟩ := fill
  let fj : Coloring := fun x t => f x (Y.mark j.val+t)
  have between (t : ℕ) (ht : t ≤ stripHeight Y j) :
      Y.mark j.val+t ≤ Y.mark (j.val+1) := by
    have htop := strip_top Y j
    omega
  refine ⟨fj,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x hx t ht full next
    have bound := between t ht
    have mx := mesh_of_full good (by omega) bound full
    have mn := mesh_of_full good (by omega) bound next
    exact (legal x hx.le _ (bound.trans (strip_top_le Y j)) mx).1 hx mn
  · intro x hx t ht full
    have bound := between t ht.le
    have next := between (t+1) (by omega)
    have mx := mesh_of_full good (by omega) bound full
    have mn := mesh_of_full good (by omega) next full
    have loc_lt : Y.mark j.val+t < Y.width := by
      have top := strip_top_le Y j
      omega
    have hh := (legal x hx _ (bound.trans (strip_top_le Y j)) mx).2 loc_lt
    simpa only [fj,Nat.add_assoc] using hh (by simpa only [Nat.add_assoc] using mn)
  · intro x hx
    constructor
    · simpa [fj,stripBoundary] using rails j.val j.isLt.le x hx
    · simpa [fj,stripBoundary,strip_top Y j] using rails (j.val+1) (by have := j.isLt; omega) x hx
  · intro t ht
    exact sides _ ((between t ht).trans (strip_top_le Y j))
  · intro i hi
    have wa := wound (i,j) (Finset.mem_filter.mp hi).2
    simpa only [fj,stripCuts,Cuts.beginAt,Cuts.endAt,GlobalCurl,circ_shift] using wa

private theorem overlap_colors {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    {L R : ℕ → Fin 3} {rail : Coloring} (good : GlobalGood X Y S)
    (fs : Fin Y.n → Coloring) (fits : ∀ j,
      BoxColoring (stripCuts X Y S w good j) (stripHeight Y j) (stripBoundary Y L R rail j) (fs j))
    {i j : Fin Y.n} {x y : ℕ} (hx : x ≤ X.width)
    (il : Y.mark i.val ≤ y) (ih : y ≤ Y.mark (i.val+1))
    (jl : Y.mark j.val ≤ y) (jh : y ≤ Y.mark (j.val+1)) :
    fs i x (y-Y.mark i.val) = fs j x (y-Y.mark j.val) := by
  have edge (a b : Fin Y.n) (ab : a.val+1=b.val) (hy : y=Y.mark (a.val+1)) :
      fs a x (y-Y.mark a.val) = fs b x (y-Y.mark b.val) := by
    have ha : y-Y.mark a.val = stripHeight Y a := by rw [hy]
    have hb : y-Y.mark b.val = 0 := by rw [hy,ab]; simp
    rw [ha,hb,((fits a).rails x hx).2,((fits b).rails x hx).1]
    simp [stripBoundary,ab]
  rcases interval_overlap Y il ih jl jh with h | ⟨adj,hy⟩ | ⟨adj,hy⟩
  · rw [h]
  · exact edge i j adj hy
  · exact (edge j i adj hy).symm

theorem strips_to_global {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    {L R : ℕ → Fin 3} {rail : Coloring} (positive : 0 < Y.n) (good : GlobalGood X Y S)
    (proper : ∀ j ≤ Y.n, ∀ x < X.width, rail j x ≠ rail j (x+1))
    (strips : ∀ j, BoxFit (stripCuts X Y S w good j) (stripHeight Y j) (stripBoundary Y L R rail j)) :
    GlobalFill X Y S w L R rail := by
  classical
  choose fs fits using strips
  let row (y : ℕ) (hy : y ≤ Y.width) := Classical.choose (closed_interval Y positive hy)
  have rowBds (y : ℕ) (hy : y ≤ Y.width) :
      Y.mark (row y hy).val ≤ y ∧ y ≤ Y.mark ((row y hy).val+1) :=
    Classical.choose_spec (closed_interval Y positive hy)
  let f : Coloring := fun x y =>
    if hy : y ≤ Y.width then fs (row y hy) x (y-Y.mark (row y hy).val) else 0
  have agree (j : Fin Y.n) (x y : ℕ) (hx : x ≤ X.width)
      (lo : Y.mark j.val ≤ y) (hi : y ≤ Y.mark (j.val+1)) :
      f x y = fs j x (y-Y.mark j.val) := by
    have hy : y ≤ Y.width := hi.trans (strip_top_le Y j)
    simp only [f,dite_eq_left hy]
    exact overlap_colors good fs fits hx (rowBds y hy).1 (rowBds y hy).2 lo hi
  have railAt (j : ℕ) (hj : j ≤ Y.n) (x : ℕ) (hx : x ≤ X.width) :
      f x (Y.mark j) = rail j x := by
    by_cases h : j < Y.n
    · let i : Fin Y.n := ⟨j,h⟩
      have he := agree i x (Y.mark i.val) hx le_rfl (Y.rising i.val i.isLt).le
      rw [Nat.sub_self,((fits i).rails x hx).1] at he
      exact he
    · have e : j = Y.n := by omega
      obtain ⟨i,hi⟩ := interval_last Y positive
      rw [e,←hi,agree i x _ hx (Y.rising i.val i.isLt).le le_rfl]
      exact ((fits i).rails x hx).2
  refine ⟨f,?_,railAt,?_,?_⟩
  · intro x hx y hy mesh
    constructor
    · intro hX nextMesh
      obtain ⟨j,lo,hi⟩ := closed_interval Y positive hy
      have hx' : x+1 ≤ X.width := by omega
      by_cases bot : Y.mark j.val = y
      · rw [←bot,railAt _ j.isLt.le x hx,railAt _ j.isLt.le (x+1) hx']
        exact proper _ j.isLt.le x hX
      by_cases top : y = Y.mark (j.val+1)
      · have hJ : j.val+1 ≤ Y.n := by have := j.isLt; omega
        rw [top,railAt _ hJ x hx,railAt _ hJ (x+1) hx']
        exact proper _ hJ x hX
      have interior := mesh_inside (w := w) good (x := x) (lt_of_le_of_ne lo bot) (lt_of_le_of_ne hi top)
      have t_le : y-Y.mark j.val ≤ stripHeight Y j := Nat.sub_le_sub_right hi _
      rw [agree j x y hx lo hi,agree j (x+1) y hx' lo hi]
      exact (fits j).horizontal x hX _ t_le (interior.mp mesh)
        ((mesh_inside (w := w) good (x := x+1)
          (lt_of_le_of_ne lo bot) (lt_of_le_of_ne hi top)).mp nextMesh)
    · intro hY nextMesh
      obtain ⟨j,lo,hi⟩ := Y.interval hY
      have full := full_of_vertical_mesh (w := w) good lo hi mesh nextMesh
      have t_lt : y-Y.mark j.val < stripHeight Y j := by dsimp [stripHeight]; omega
      have next : y+1 - Y.mark j.val = y-Y.mark j.val+1 := by omega
      rw [agree j x y hx lo hi.le,agree j x (y+1) hx (by omega) (by omega),next]
      exact (fits j).vertical x hx _ t_lt full
  · intro y hy
    obtain ⟨j,lo,hi⟩ := closed_interval Y positive hy
    have t_le : y-Y.mark j.val ≤ stripHeight Y j := Nat.sub_le_sub_right hi _
    rw [agree j 0 y (Nat.zero_le _) lo hi,agree j X.width y le_rfl lo hi]
    have meet := (fits j).sides _ t_le
    change fs j 0 (y-Y.mark j.val) = L (Y.mark j.val+(y-Y.mark j.val)) ∧
      fs j X.width (y-Y.mark j.val) = R (Y.mark j.val+(y-Y.mark j.val)) at meet
    rwa [Nat.add_sub_of_le lo] at meet
  · rintro ⟨i,j⟩ hole
    have rect : circ (fun x t => f x (Y.mark j.val+t)) (X.mark i.val) 0
        (stripHeight X i) (stripHeight Y j) =
        circ (fs j) (X.mark i.val) 0 (stripHeight X i) (stripHeight Y j) := by
      apply circ_rect_congr
      intro u hu v hv
      have hx : X.mark i.val+u ≤ X.width := by
        have he := strip_top X i
        have le := strip_top_le X i
        omega
      have hi : Y.mark j.val+v ≤ Y.mark (j.val+1) := by
        have he := strip_top Y j
        omega
      simpa [Nat.add_sub_cancel_left] using agree j _ _ hx (by omega) hi
    rw [circ_shift] at rect
    change circ f (X.mark i.val) (Y.mark j.val) (stripHeight X i) (stripHeight Y j) = _
    rw [rect]
    exact (fits j).wound i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hole⟩)

theorem global_fill_iff_strips {X Y : GridLine} {S : Finset (Cell X Y)} {w : Cell X Y → ℤ}
    {L R : ℕ → Fin 3} {rail : Coloring} (positive : 0 < Y.n) (good : GlobalGood X Y S)
    (proper : ∀ j ≤ Y.n, ∀ x < X.width, rail j x ≠ rail j (x+1)) :
    GlobalFill X Y S w L R rail ↔
      ∀ j, BoxFit (stripCuts X Y S w good j) (stripHeight Y j) (stripBoundary Y L R rail j) :=
  ⟨global_to_strips good, strips_to_global positive good proper⟩

theorem strip_boundary_well (X Y : GridLine) (L R : ℕ → Fin 3) (rail : Coloring)
    (edges : ∀ j ≤ Y.n, rail j 0 = L (Y.mark j) ∧ rail j X.width = R (Y.mark j))
    (proper : ∀ j ≤ Y.n, ∀ x < X.width, rail j x ≠ rail j (x+1))
    (sides : ∀ y < Y.width, L y ≠ L (y+1) ∧ R y ≠ R (y+1)) (j : Fin Y.n) :
    (stripBoundary Y L R rail j).Well X.width (stripHeight Y j) := by
  have hJ : j.val+1 ≤ Y.n := by have := j.isLt; omega
  have leftBound (y : ℕ) (hy : y < stripHeight Y j) : Y.mark j.val+y < Y.width := by
    have a := strip_top Y j
    have b := strip_top_le Y j
    omega
  refine ⟨proper _ j.isLt.le,proper _ hJ,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    simpa [stripBoundary,Nat.add_assoc] using (sides _ (leftBound y hy)).1
  · intro y hy
    simpa [stripBoundary,Nat.add_assoc] using (sides _ (leftBound y hy)).2
  · exact (edges _ j.isLt.le).1
  · exact (edges _ j.isLt.le).2
  · simpa [stripBoundary,strip_top Y j] using (edges _ hJ).1
  · simpa [stripBoundary,strip_top Y j] using (edges _ hJ).2

end PNP2569

namespace RailExtrema

def step (a b : Fin 3) : ℤ := if (a.val+1) % 3 = b.val then 1 else -1

def rise (f : ℕ → Fin 3) (x : ℕ) : ℤ :=
  ∑ i ∈ Finset.range x, step (f i) (f (i+1))

def Row (W : ℕ) (L R : Fin 3) (net : ℤ) (A : ℕ → ℤ → Fin 3 → Prop)
    (f : ℕ → Fin 3) : Prop :=
  f 0 = L ∧ f W = R ∧ rise f W = net ∧
    (∀ x < W, f x ≠ f (x+1)) ∧ ∀ x ≤ W, A x (rise f x) (f x)

theorem rise_succ (f : ℕ → Fin 3) (x : ℕ) :
    rise f (x+1) = rise f x + step (f x) (f (x+1)) := Finset.sum_range_succ _ _

theorem step_unit (a b : Fin 3) : step a b = 1 ∨ step a b = -1 := by
  unfold step
  split <;> simp

theorem color_step {a b : Fin 3} (ne : a ≠ b) :
    ((a.val : ℤ) + step a b) % 3 = b.val :=
  (by decide : ∀ a b : Fin 3, a ≠ b → ((a.val : ℤ) + step a b) % 3 = b.val) a b ne

theorem step_color {a b : Fin 3} {z : ℤ} (unit : z = 1 ∨ z = -1)
    (value : ((a.val : ℤ) + z) % 3 = b.val) : a ≠ b ∧ step a b = z := by
  rcases unit with rfl | rfl
  · exact (by decide : ∀ a b : Fin 3, ((a.val : ℤ) + 1) % 3 = b.val →
      a ≠ b ∧ step a b = 1) a b value
  · exact (by decide : ∀ a b : Fin 3, ((a.val : ℤ) + (-1)) % 3 = b.val →
      a ≠ b ∧ step a b = -1) a b value

theorem bound_parity (f : ℕ → Fin 3) (x : ℕ) :
    -(x:ℤ) ≤ rise f x ∧ rise f x ≤ x ∧ (rise f x - x) % 2 = 0 := by
  induction x with
  | zero => simp [rise]
  | succ x ih =>
    rw [rise_succ]
    obtain ⟨lo,hi,par⟩ := ih
    rcases step_unit (f x) (f (x+1)) with eq | eq <;> rw [eq] <;> omega

theorem color_rise (f : ℕ → Fin 3) {W : ℕ}
    (proper : ∀ x < W, f x ≠ f (x+1)) {x : ℕ} (bound : x ≤ W) :
    (((f 0).val : ℤ) + rise f x) % 3 = (f x).val := by
  induction x with
  | zero =>
    have p : ((f 0).val : ℤ) < 3 := by exact_mod_cast (f 0).isLt
    have q : 0 ≤ ((f 0).val : ℤ) := by positivity
    simpa [rise] using Int.emod_eq_of_lt q p
  | succ x ih =>
    have prev := ih (by omega)
    have next := color_step (proper x (by omega))
    rw [rise_succ]
    omega

private noncomputable def color (base : Fin 3) (height : ℤ) : Fin 3 :=
  ⟨(((base.val : ℤ) + height) % 3).toNat,by
    have a := Int.emod_lt_of_pos ((base.val : ℤ) + height) (by decide : (0:ℤ)<3)
    omega⟩

private theorem color_val (base : Fin 3) (height : ℤ) :
    ((color base height).val : ℤ) = ((base.val : ℤ) + height) % 3 := by
  unfold color
  dsimp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem color_eq {W : ℕ} {L R : Fin 3} {net : ℤ} {A : ℕ → ℤ → Fin 3 → Prop}
    {f : ℕ → Fin 3} (ok : Row W L R net A f) {x : ℕ} (bound : x ≤ W) :
    color L (rise f x) = f x := by
  apply Fin.ext
  have e := color_rise f ok.2.2.2.1 bound
  rw [ok.1,← color_val] at e
  exact_mod_cast e

private theorem realized {W : ℕ} {L R : Fin 3} {net : ℤ} {A : ℕ → ℤ → Fin 3 → Prop}
    (H : ℕ → ℤ) (attain : ∀ x ≤ W, ∃ f, Row W L R net A f ∧ H x = rise f x)
    (unit : ∀ x < W, H (x+1) - H x = 1 ∨ H (x+1) - H x = -1) :
    ∃ g, Row W L R net A g ∧ ∀ x ≤ W, rise g x = H x := by
  let g := fun x => color L (H x)
  have g_at (x : ℕ) (hx : x ≤ W) :
      ∃ f, Row W L R net A f ∧ H x = rise f x ∧ g x = f x := by
    obtain ⟨f,hf,h⟩ := attain x hx
    exact ⟨f,hf,h,by dsimp [g]; rw [h]; exact color_eq hf hx⟩
  have start : H 0 = 0 := by
    obtain ⟨f,_,h,_⟩ := g_at 0 (Nat.zero_le W)
    simpa [rise] using h
  have correct_step (x : ℕ) (hx : x < W) :
      g x ≠ g (x+1) ∧ step (g x) (g (x+1)) = H (x+1) - H x := by
    apply step_color (unit x hx)
    change (((color L (H x)).val : ℤ) + (H (x+1)-H x)) % 3 =
      (color L (H (x+1))).val
    rw [color_val,color_val]
    omega
  have correct_rise (x : ℕ) (hx : x ≤ W) : rise g x = H x := by
    induction x with
    | zero => simp [rise,start]
    | succ x ih =>
      rw [rise_succ,ih (by omega), (correct_step x (by omega)).2]
      omega
  obtain ⟨f,hf,_,ef⟩ := g_at 0 (Nat.zero_le W)
  obtain ⟨q,hq,eq,eqc⟩ := g_at W le_rfl
  refine ⟨g,⟨ef.trans hf.1,eqc.trans hq.2.1,?_ ,fun x hx => (correct_step x hx).1,?_⟩,
    correct_rise⟩
  · exact (correct_rise W le_rfl).trans (eq.trans hq.2.2.1)
  · intro x hx
    obtain ⟨p,hp,e,ep⟩ := g_at x hx
    rw [correct_rise x hx,e,ep]
    exact hp.2.2.2.2 x hx

theorem extrema {W : ℕ} {L R : Fin 3} {net : ℤ} {A : ℕ → ℤ → Fin 3 → Prop}
    (existsRow : ∃ f, Row W L R net A f) :
    ∃ lo hi, Row W L R net A lo ∧ Row W L R net A hi ∧
      ∀ f, Row W L R net A f → ∀ x ≤ W, rise lo x ≤ rise f x ∧ rise f x ≤ rise hi x := by
  classical
  let values (x : ℕ) : Finset ℤ :=
    (Finset.Icc (-(x : ℤ)) (x : ℤ)).filter (fun z => ∃ f, Row W L R net A f ∧ z = rise f x)
  have mem (f : ℕ → Fin 3) (ok : Row W L R net A f) (x : ℕ) : rise f x ∈ values x := by
    have q := bound_parity f x
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨q.1,q.2.1⟩,⟨f,ok,rfl⟩⟩
  have nonempty (x : ℕ) : (values x).Nonempty := by
    obtain ⟨f,hf⟩ := existsRow
    exact ⟨_,mem f hf x⟩
  let low := fun x => (values x).min' (nonempty x)
  let high := fun x => (values x).max' (nonempty x)
  have loAttain (x : ℕ) : ∃ f, Row W L R net A f ∧ low x = rise f x :=
    (Finset.mem_filter.mp (Finset.min'_mem (values x) (nonempty x))).2
  have hiAttain (x : ℕ) : ∃ f, Row W L R net A f ∧ high x = rise f x :=
    (Finset.mem_filter.mp (Finset.max'_mem (values x) (nonempty x))).2
  have loMin (x : ℕ) (f : ℕ → Fin 3) (hf : Row W L R net A f) : low x ≤ rise f x :=
    Finset.min'_le _ _ (mem f hf x)
  have hiMax (x : ℕ) (f : ℕ → Fin 3) (hf : Row W L R net A f) : rise f x ≤ high x :=
    Finset.le_max' _ _ (mem f hf x)
  have railStep (f : ℕ → Fin 3) (x : ℕ) : rise f (x+1) - rise f x = 1 ∨
      rise f (x+1) - rise f x = -1 := by
    rw [rise_succ,add_sub_cancel_left]
    exact step_unit _ _
  have lowStep (x : ℕ) : low (x+1) - low x = 1 ∨ low (x+1) - low x = -1 := by
    obtain ⟨f,hf,e⟩ := loAttain x
    obtain ⟨q,hq,fq⟩ := loAttain (x+1)
    have le1 := loMin (x+1) f hf
    have le2 := loMin x q hq
    have p1 := (bound_parity f x).2.2
    have p2 := (bound_parity q (x+1)).2.2
    have s1 := railStep f x
    have s2 := railStep q x
    omega
  have highStep (x : ℕ) : high (x+1) - high x = 1 ∨ high (x+1) - high x = -1 := by
    obtain ⟨f,hf,e⟩ := hiAttain x
    obtain ⟨q,hq,fq⟩ := hiAttain (x+1)
    have le1 := hiMax (x+1) f hf
    have le2 := hiMax x q hq
    have p1 := (bound_parity f x).2.2
    have p2 := (bound_parity q (x+1)).2.2
    have s1 := railStep f x
    have s2 := railStep q x
    omega
  obtain ⟨lo,loOk,loRise⟩ := realized low (fun x _ => loAttain x) (fun x _ => lowStep x)
  obtain ⟨hi,hiOk,hiRise⟩ := realized high (fun x _ => hiAttain x) (fun x _ => highStep x)
  exact ⟨lo,hi,loOk,hiOk,fun f ok x hx => ⟨(loRise x hx).le.trans (loMin x f ok),
    (hiMax x f ok).trans (hiRise x hx).symm.le⟩⟩

theorem allRows {W h : ℕ} (L R : ℕ → Fin 3) (net : ℕ → ℤ)
    (A : ℕ → ℕ → ℤ → Fin 3 → Prop)
    (existsRows : ∃ r : ℕ → ℕ → Fin 3, ∀ j ≤ h, Row W (L j) (R j) (net j) (A j) (r j)) :
    ∃ lo hi : ℕ → ℕ → Fin 3,
      (∀ j ≤ h, Row W (L j) (R j) (net j) (A j) (lo j)) ∧
      (∀ j ≤ h, Row W (L j) (R j) (net j) (A j) (hi j)) ∧
      (∀ r : ℕ → ℕ → Fin 3, (∀ j ≤ h, Row W (L j) (R j) (net j) (A j) (r j)) →
        ∀ j ≤ h, ∀ x ≤ W, rise (lo j) x ≤ rise (r j) x ∧ rise (r j) x ≤ rise (hi j) x) := by
  classical
  obtain ⟨r, hr⟩ := existsRows
  have pair (j : ℕ) (hj : j ≤ h) := extrema (Exists.intro (r j) (hr j hj))
  choose low high lowOk highOk per using pair
  refine ⟨fun j => if hj : j ≤ h then low j hj else r j,
    fun j => if hj : j ≤ h then high j hj else r j,?_ ,?_ ,?_⟩
  · intro j hj
    simpa [hj] using lowOk j hj
  · intro j hj
    simpa [hj] using highOk j hj
  · intro q hq j hj x hx
    simpa [hj] using per j hj (q j) (hq j hj) x hx

end RailExtrema

namespace PNP2569

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

end PNP2569

end PEqualNP.Outside.L_lib_2569

open PEqualNP.Outside.L_lib_2569

theorem PEqualNP.Outside.L_lib_2569 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m h : Nat, 0 < m → 0 < h → ∀ X Y : Nat → Nat,
  X 0 = 0 → Y 0 = 0 → (∀ i < m, X i < X (i+1)) → (∀ j < h, Y j < Y (j+1)) →
  let W := X m
  let H := Y h
  let cols := fun i => X (i+1) - X i
  let rows := fun j => Y (j+1) - Y j
  let I := Fin m × Fin h
  let good := fun (S : Finset I) => ∀ z ∈ S, 2 ≤ cols z.1.val ∧ 2 ≤ rows z.2.val
  let mesh := fun (S : Finset I) (x y : Nat) => ∀ z ∈ S,
    ¬(X z.1.val < x ∧ x < X (z.1.val+1) ∧ Y z.2.val < y ∧ y < Y (z.2.val+1))
  let C := Nat → Nat → Fin 3
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let east := fun (f : C) (x y len : Nat) => ∑ k ∈ Finset.range len, step (f (x+k) y) (f (x+k+1) y)
  let north := fun (f : C) (x y len : Nat) => ∑ k ∈ Finset.range len, step (f x (y+k)) (f x (y+k+1))
  let curl := fun (f : C) (z : I) =>
    east f (X z.1.val) (Y z.2.val) (cols z.1.val) + north f (X (z.1.val+1)) (Y z.2.val) (rows z.2.val) -
    east f (X z.1.val) (Y (z.2.val+1)) (cols z.1.val) - north f (X z.1.val) (Y z.2.val) (rows z.2.val)
  let legal := fun (S : Finset I) (f : C) => ∀ x ≤ W, ∀ y ≤ H, mesh S x y →
    (x < W → mesh S (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < H → mesh S x (y+1) → f x y ≠ f x (y+1))
  let T := Nat → Nat → Fin 3
  let rise := fun (r : T) (j x : Nat) => ∑ a ∈ Finset.range x, step (r j a) (r j (a+1))
  ∀ (S : Finset I) (w : I → Int) (L R : Nat → Fin 3) (net : Nat → Int)
    (A : Nat → Nat → Int → Fin 3 → Prop), good S →
    (∀ y < H, L y ≠ L (y+1) ∧ R y ≠ R (y+1)) →
    let permitted := fun (r : T) => ∀ j ≤ h, r j 0 = L (Y j) ∧ r j W = R (Y j) ∧
      rise r j W = net j ∧ (∀ x < W, r j x ≠ r j (x+1)) ∧
      ∀ x ≤ W, A j x (rise r j x) (r j x)
    let fill := fun (r : T) => ∃ f : C, legal S f ∧
      (∀ j ≤ h, ∀ x ≤ W, f x (Y j) = r j x) ∧
      (∀ y ≤ H, f 0 y = L y ∧ f W y = R y) ∧ (∀ z ∈ S, curl f z = 6*w z)
    let mix := fun (a b : T) (j x : Nat) => if j % 2 = 0 then a j x else b j x
    (∃ r : T, permitted r) → ∃ lo hi : T, permitted lo ∧ permitted hi ∧
      (∀ r : T, permitted r → ∀ j ≤ h, ∀ x ≤ W,
        rise lo j x ≤ rise r j x ∧ rise r j x ≤ rise hi j x) ∧
      ((∀ r : T, permitted r → fill r) ↔ (fill (mix lo hi) ∧ fill (mix hi lo)))) := by
  intro m h _hm hh X Y xzero yzero xInc yInc W H cols rows I good mesh C step east north curl legal T rise
    S w L R net A holes sideLegal permitted fill mix existsRows
  classical
  open PNP2569 PEqualNP.Outside.L_lib_2569 in
  exact by
    let gx : GridLine := ⟨m,X,xzero,xInc⟩
    let gy : GridLine := ⟨h,Y,yzero,yInc⟩
    have hg : GlobalGood gx gy S := holes
    have rise_eq (r : T) (j x : ℕ) : rise r j x = RailExtrema.rise (r j) x := by
      simp only [rise,step,RailExtrema.rise,RailExtrema.step,normalize_ite]
    have rise_path (a : ℕ → Fin 3) (x : ℕ) : path a 0 x = RailExtrema.rise a x := by
      simp only [path,PNP2569.step,RailExtrema.rise,RailExtrema.step,Nat.zero_add,normalize_ite]
    let RowPerm (r : T) :=
      ∀ j ≤ h, RailExtrema.Row W (L (Y j)) (R (Y j)) (net j) (A j) (r j)
    have row_eq (r : T) : permitted r ↔ RowPerm r := by
      simp only [permitted,RowPerm,RailExtrema.Row,rise_eq]
    have xadd (i : Fin m) : X i.val + (X (i.val+1)-X i.val)=X (i.val+1) :=
      Nat.add_sub_of_le (xInc i.val i.isLt).le
    have yadd (j : Fin h) : Y j.val + (Y (j.val+1)-Y j.val)=Y (j.val+1) :=
      Nat.add_sub_of_le (yInc j.val j.isLt).le
    have east_eq (f : C) (x y n : ℕ) : east f x y n = PNP2569.east f x y n := by
      simp only [east,PNP2569.east,path,step,PNP2569.step,normalize_ite]
    have north_eq (f : C) (x y n : ℕ) : north f x y n = PNP2569.north f x y n := by
      simp only [north,PNP2569.north,path,step,PNP2569.step,normalize_ite]
    have curl_eq (f : C) (z : I) : curl f z=GlobalCurl gx gy f z := by
      simp only [curl,GlobalCurl,circ,east_eq,north_eq,gx,gy,cols,rows,xadd,yadd]
    have fit_eq (r : T) : fill r ↔ GlobalFill gx gy S w L R r := by
      unfold fill GlobalFill
      apply exists_congr
      intro f
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      apply forall_congr'
      intro z
      exact imp_congr_right fun _ => iff_of_eq (congrArg (fun a : ℤ => a=6*w z) (curl_eq f z))
    have existsNorm : ∃ r, RowPerm r :=
      existsRows.imp (fun r ok => (row_eq r).mp ok)
    obtain ⟨lo,hi,lok,hok,extreme⟩ := RailExtrema.allRows (fun j => L (Y j)) (fun j => R (Y j)) net A existsNorm
    have even_mix (a b : T) (j : ℕ) (ev : j % 2=0) : mix a b j=a j := by
      funext x
      simp [mix,ev]
    have odd_mix (a b : T) (j : ℕ) (od : j % 2≠0) : mix a b j=b j := by
      funext x
      simp [mix,od]
    have mixOk (a b : T) (ao : RowPerm a) (bo : RowPerm b) : permitted (mix a b) := by
      apply (row_eq _).mpr
      intro j hj
      by_cases ev : j % 2=0
      · rw [even_mix a b j ev]; exact ao j hj
      · rw [odd_mix a b j ev]; exact bo j hj
    refine ⟨lo,hi,(row_eq lo).mpr lok,(row_eq hi).mpr hok,?_,?_⟩
    · intro r ok j hj x hx
      simpa only [rise_eq] using extreme r ((row_eq r).mp ok) j hj x hx
    constructor
    · intro all
      exact ⟨all _ (mixOk lo hi lok hok),all _ (mixOk hi lo hok lok)⟩
    · rintro ⟨fit01,fit10⟩ r ok
      let rr := (row_eq r).mp ok
      have proper (j : ℕ) (hj : j≤ h) := (rr j hj).2.2.2.1
      have edges (j : ℕ) (hj : j≤ h) : r j 0=L (Y j) ∧ r j W=R (Y j) :=
        ⟨(rr j hj).1,(rr j hj).2.1⟩
      apply (fit_eq r).mpr
      apply strips_to_global hh hg proper
      intro j
      let c := stripCuts gx gy S w hg j
      let d := stripHeight gy j
      let rim (a : T) := stripBoundary gy L R a j
      have hj : j.val≤ h := j.isLt.le
      have hj' : j.val+1≤ h := by have lt := j.isLt; change j.val<h at lt; omega
      have hd : 0<d := Nat.sub_pos_of_lt (yInc j.val j.isLt)
      apply fit_of_criterion hd (strip_boundary_well gx gy L R r edges proper sideLegal j)
      have useBoth (a b : T) (fitA : fill a) (fitB : fill b) (a0 : a j.val=lo j.val)
          (a1 : a (j.val+1)=hi (j.val+1)) (b0 : b j.val=hi j.val)
          (b1 : b (j.val+1)=lo (j.val+1)) : GapCriterion c d (rim r) := by
        have ca : GapCriterion c d (rim a) := criterion_of_fit (global_to_strips hg ((fit_eq a).mp fitA) j)
        have cb : GapCriterion c d (rim b) := criterion_of_fit (global_to_strips hg ((fit_eq b).mp fitB) j)
        refine criterion_between ca cb rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · change path (a j.val) 0 W=path (r j.val) 0 W
          simp only [a0,rise_path]
          exact (lok _ hj).2.2.1.trans (rr _ hj).2.2.1.symm
        · change path (a (j.val+1)) 0 W=path (r (j.val+1)) 0 W
          simp only [a1,rise_path]
          exact (hok _ hj').2.2.1.trans (rr _ hj').2.2.1.symm
        · intro x hx
          change path (a j.val) 0 x≤ path (r j.val) 0 x
          simpa only [a0,rise_path] using (extreme r rr _ hj x hx).1
        · intro x hx
          change path (r j.val) 0 x≤ path (b j.val) 0 x
          simpa only [b0,rise_path] using (extreme r rr _ hj x hx).2
        · intro x hx
          change path (b (j.val+1)) 0 x≤ path (r (j.val+1)) 0 x
          simpa only [b1,rise_path] using (extreme r rr _ hj' x hx).1
        · intro x hx
          change path (r (j.val+1)) 0 x≤ path (a (j.val+1)) 0 x
          simpa only [a1,rise_path] using (extreme r rr _ hj' x hx).2
      by_cases ev : j.val % 2=0
      · have od : (j.val+1) % 2≠0 := by omega
        exact useBoth _ _ fit01 fit10 (even_mix _ _ _ ev) (odd_mix _ _ _ od)
          (even_mix _ _ _ ev) (odd_mix _ _ _ od)
      · have next : (j.val+1) % 2=0 := by omega
        exact useBoth _ _ fit10 fit01 (odd_mix _ _ _ ev) (even_mix _ _ _ next)
          (odd_mix _ _ _ ev) (even_mix _ _ _ next)
