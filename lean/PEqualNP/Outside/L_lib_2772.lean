import PEqualNP.Defs
import Mathlib.Data.Int.Interval

namespace PEqualNP.Outside.L_lib_2772

namespace PNP2569

open Finset

abbrev Coloring := ℕ → ℕ → Fin 3
def step (a c : Fin 3) : ℤ := if (a.val+1)%3=c.val then 1 else -1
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
    ((a.val : ℤ)+step a b)%3=b.val := by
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

theorem path_parity (f : ℕ→Fin 3) (x n : ℕ) : (path f x n-(n:ℤ))%2=0 := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path_succ]
    have h := step_unit (f (x+n)) (f (x+n+1))
    rcases h with h|h <;> omega

theorem path_color (f : ℕ→Fin 3) (x n : ℕ) (good : ∀ i<n, f (x+i)≠f (x+i+1)) :
    ((f x).val+path f x n)%3 = ((f (x+n)).val:ℤ) := by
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
  ⟨(z%3).toNat, by have h := Int.emod_lt_of_pos z (by decide : (0:ℤ)<3); omega⟩

theorem color_val (z : ℤ) : ((color z).val:ℤ)=z%3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem color_eq (z : ℤ) (a : Fin 3) (h : z%3=a.val) : color z=a := by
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
  by_cases up : ((color a).val+1)%3=(color b).val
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

theorem max_unit {a b a' b' : ℤ} (ha : Unit a a') (hb : Unit b b')
    (hab : a % 2=b % 2) (hab' : a' % 2=b' % 2) : Unit (max a b) (max a' b') := by
  unfold Unit at *
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega

theorem max_parity {a b : ℤ} (h : a%2=b%2) : max a b % 2 = a%2 := by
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

theorem maxWhen_parity (p : Prop) {a b : ℤ} (h : a%2=b%2) : maxWhen p a b % 2 = a%2 := by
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
  B.a x y%2=B.b x y%2 ∧ B.a x y%2=B.c x y%2 ∧ B.a x y%2=B.e x y%2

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

namespace PNP2772
open PNP2569

theorem signed_bounds {z : ℤ} {a : ℕ} (bound : z.natAbs≤ a) :
    -(a:ℤ)≤ z ∧ z≤ a := by omega

theorem doubled_row (f : ℕ→Fin 3) {W x : ℕ} (hx : x≤ W) :
    -(W:ℤ)≤2*path f 0 x-path f 0 W ∧ 2*path f 0 x-path f 0 W≤ W := by
  have eq := path_add f 0 x (W-x)
  simp only [Nat.add_sub_of_le hx,Nat.zero_add] at eq
  have pre := path_bounds f 0 x
  have suf := path_bounds f x (W-x)
  omega

theorem doubled_wind (c : Cuts) (cap : Fin c.axis.n→ℕ)
    (bound : ∀ i∈c.holes, (c.wind i).natAbs ≤ cap i) (x : ℕ) :
    -((∑ i, cap i : ℕ):ℤ)≤2*c.windBefore x-(∑ i∈c.holes, c.wind i) ∧
      2*c.windBefore x-(∑ i∈c.holes, c.wind i)≤((∑ i, cap i : ℕ):ℤ) := by
  classical
  let term (i : Fin c.axis.n) := if c.endAt i≤ x then c.wind i else -c.wind i
  have calcSum : 2*c.windBefore x-(∑ i∈c.holes,c.wind i)=∑ i∈c.holes,term i := by
    unfold Cuts.windBefore
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : c.endAt i≤ x
    · simp [term,e,two_mul]
    · simp [term,e]
  have each (i : Fin c.axis.n) (hi : i∈c.holes) : -(cap i:ℤ)≤ term i ∧ term i≤ cap i := by
    have b := signed_bounds (bound i hi)
    by_cases e : c.endAt i≤ x <;> simp only [term,e,ite_true,ite_false] <;> omega
  have lb := Finset.sum_le_sum (fun i hi => (each i hi).1)
  have ub := Finset.sum_le_sum (fun i hi => (each i hi).2)
  rw [Finset.sum_neg_distrib] at lb
  have cardCap : (∑ i∈c.holes, (cap i:ℤ)) ≤ ((∑ i, cap i : ℕ):ℤ) := by
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Int.natCast_nonneg _
  rw [calcSum]
  omega

def Drift (c : Cuts) (d : ℕ) (B : BoxBoundary) : Prop :=
  path B.left 0 d + 6*(∑ i∈c.holes,c.wind i) + path B.top 0 c.W =
    path B.bottom 0 c.W + path B.right 0 d

def Lateral (c : Cuts) (d : ℕ) (B : BoxBoundary) : Prop :=
  c.holes=∅ → ∀ y≤ d, -(c.W:ℤ)≤ path B.bottom 0 c.W+path B.right 0 y-path B.left 0 y ∧
    path B.bottom 0 c.W+path B.right 0 y-path B.left 0 y≤ c.W

theorem drift_iff {c d B} :
    Drift c d B ↔ (B.toBand c d).top c.W=(B.toBand c d).right d := by
  unfold Drift BoxBoundary.toBand
  simp only [Cuts.prefix_right c.right_last]
  omega

theorem lateral_iff {c d B} :
    Lateral c d B ↔ (c.holes=∅ → ∀ y ≤ d,
      (B.toBand c d).left y-c.W≤(B.toBand c d).right y ∧
      (B.toBand c d).right y-c.W≤(B.toBand c d).left y) := by
  unfold Lateral
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  dsimp [BoxBoundary.toBand]
  omega

theorem tall_gap {c d B} (cap : Fin c.axis.n→ℕ)
    (limit : ∀ i∈c.holes, (c.wind i).natAbs≤ cap i)
    (tall : 2*c.W+(path B.left 0 d+path B.right 0 d).natAbs+6*(∑ i, cap i)≤2*d)
    (meeting : Drift c d B) (x : ℕ) (hx : x≤ c.W) :
    (B.toBand c d).bottom x-d≤(B.toBand c d).top x ∧
      (B.toBand c d).top x-d≤(B.toBand c d).bottom x := by
  have b := doubled_row B.bottom hx
  have t := doubled_row B.top hx
  have wind := doubled_wind c cap limit x
  let s := path B.left 0 d+path B.right 0 d
  have sBound := signed_bounds (show s.natAbs≤ s.natAbs from le_rfl)
  change 2*c.W+s.natAbs+6*(∑ i,cap i)≤2*d at tall
  have tallZ : 2*(c.W:ℤ)+(s.natAbs:ℤ)+6*((∑ i,cap i : ℕ):ℤ)≤2*(d:ℤ) := by
    exact_mod_cast tall
  unfold Drift at meeting
  dsimp [BoxBoundary.toBand]
  dsimp [s] at sBound tallZ
  omega

theorem tall_box_iff {c d B} (height : 0<d) (well : B.Well c.W d)
    (cap : Fin c.axis.n→ℕ) (limit : ∀ i∈c.holes, (c.wind i).natAbs≤ cap i)
    (tall : 2*c.W+(path B.left 0 d+path B.right 0 d).natAbs+6*(∑ i, cap i)≤2*d) :
    BoxFit c d B ↔ Drift c d B ∧ Lateral c d B := by
  rw [boxFit_iff height well]
  constructor
  · intro exactGap
    exact ⟨drift_iff.mpr exactGap.rightMeeting,lateral_iff.mpr exactGap.sideGap⟩
  · rintro ⟨vertical,horizontal⟩
    exact ⟨fun x hx _ => tall_gap cap limit tall vertical x hx,drift_iff.mp vertical,lateral_iff.mp horizontal⟩

end PNP2772

namespace PNP2772
open PNP2569

abbrev RailMenu (X Y : GridLine) := Fin (Y.n+1) → Fin (X.width+1) → Fin 3 → Bool
abbrev SideMenu (Y : GridLine) := Fin (Y.width+1) → Fin 3 → Bool
abbrev RailKey (W : ℕ) := Fin 3 × Fin 3 × Fin (2*W+1)
abbrev WindKey (N : ℕ) := Fin (2*N+1)

def signed {W : ℕ} (a : Fin (2*W+1)) : ℤ := (a.val:ℤ)-(W:ℤ)

def RailWord {X Y : GridLine} (A : RailMenu X Y) (j : Fin (Y.n+1))
    (a : RailKey X.width) (v : ℕ→Fin 3) : Prop :=
  v 0=a.1 ∧ v X.width=a.2.1 ∧ path v 0 X.width=signed a.2.2 ∧
    (∀ x<X.width, v x≠v (x+1)) ∧ ∀ x : Fin (X.width+1), A j x (v x.val)=true

def SideWord {Y : GridLine} (D : SideMenu Y) (j : Fin Y.n) (v : ℕ→Fin 3) : Prop :=
  (∀ y<stripHeight Y j, v y≠v (y+1)) ∧
  ∀ y : Fin (Y.width+1), Y.mark j.val≤ y.val →
    y.val≤ Y.mark (j.val+1) → D y (v (y.val-Y.mark j.val))=true

def WindChoices {X Y : GridLine} {N : ℕ} (P : Cell X Y→Bool)
    (M : Cell X Y→WindKey N→Bool) (j : Fin Y.n) (q : ℕ) (wind : ℤ) : Prop :=
  ∃ S : Finset (Fin X.n), ∃ k : Fin X.n→WindKey N,
    (∀ i∈S, 2≤ stripHeight X i ∧ 2≤ stripHeight Y j) ∧
    (∀ i, (i∉S → P (i,j)=true) ∧ (i∈S → M (i,j) (k i)=true)) ∧
    S.card=q ∧ (∑ i∈S,signed (k i))=wind

def SideCheck {Y : GridLine} {W : ℕ} (L R : SideMenu Y) (j : Fin Y.n)
    (a b : RailKey W) (count : ℕ) (wind : ℤ) : Prop :=
  let d := stripHeight Y j
  ∃ l r : ℕ→Fin 3,
    SideWord L j l ∧ SideWord R j r ∧
    (l 0=a.1 ∧ r 0=a.2.1) ∧ (l d=b.1 ∧ r d=b.2.1) ∧
    path l 0 d+6*wind+signed b.2.2=signed a.2.2+path r 0 d ∧
    (count=0 → ∀ y≤ d, -(W:ℤ)≤ signed a.2.2+path r 0 y-path l 0 y ∧
      signed a.2.2+path r 0 y-path l 0 y≤ W)

def TallPromise (X Y : GridLine) {N : ℕ} (L R : SideMenu Y)
    (M : Cell X Y → WindKey N→Bool) : Prop :=
  ∃ cap : Cell X Y→ℕ,
    (∀ z e, M z e=true → (signed e).natAbs≤ cap z) ∧
    ∀ j : Fin Y.n, ∀ l r : ℕ→Fin 3, SideWord L j l → SideWord R j r →
      2*X.width+(path l 0 (stripHeight Y j)+path r 0 (stripHeight Y j)).natAbs+
        6*(∑ i : Fin X.n, cap (i,j))≤2*stripHeight Y j

def ChainSpecs {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K : Fin (X.n*Y.n+1)→Bool) : Prop :=
  ∃ key : Fin (Y.n+1)→RailKey X.width, ∃ q : Fin Y.n→ℕ, ∃ wind : Fin Y.n→ℤ,
    (∀ j, ∃ v, RailWord A j (key j) v) ∧
    (∀ j, WindChoices P M j (q j) (wind j) ∧
      SideCheck L R j (key j.castSucc) (key j.succ) (q j) (wind j)) ∧
    ∃ total : Fin (X.n*Y.n+1), total.val=(∑ j,q j) ∧ K total=true

def Solution {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K : Fin (X.n*Y.n+1)→Bool) : Prop :=
  ∃ S : Finset (Cell X Y), ∃ k : Cell X Y→WindKey N, ∃ f : Coloring,
    GlobalGood X Y S ∧ GlobalLegal X Y S f ∧
    (∀ (j : Fin (Y.n+1)) (x : Fin (X.width+1)), A j x (f x.val (Y.mark j.val))=true) ∧
    (∀ y : Fin (Y.width+1), L y (f 0 y.val)=true ∧ R y (f X.width y.val)=true) ∧
    (∀ z, (z∉S → P z=true) ∧ (z∈S → M z (k z)=true ∧ GlobalCurl X Y f z=6*signed (k z))) ∧
    ∃ count : Fin (X.n*Y.n+1), count.val=S.card ∧ K count=true

end PNP2772

namespace PNP2772
open PNP2569

private theorem interval_last (Y : GridLine) (positive : 0 < Y.n) :
    ∃ j : Fin Y.n, j.val+1=Y.n := by
  exact ⟨⟨Y.n-1,by omega⟩,by dsimp; omega⟩

theorem closed_interval (Y : GridLine) (positive : 0 < Y.n) {y : ℕ} (hy : y ≤ Y.width) :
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

theorem glueSide (Y : GridLine) (positive : 0<Y.n) (corner : ℕ→Fin 3)
    (atStrip : Fin Y.n→ℕ→Fin 3)
    (start : ∀ j, atStrip j 0=corner j.val)
    (finish : ∀ j, atStrip j (stripHeight Y j)=corner (j.val+1)) :
    ∃ side : ℕ→Fin 3, ∀ j : Fin Y.n, ∀ t≤ stripHeight Y j, side (Y.mark j.val+t)=atStrip j t := by
  classical
  let idx (y : ℕ) (b : y≤ Y.width) := Classical.choose (closed_interval Y positive b)
  have bounds (y : ℕ) (b : y≤ Y.width) :
      Y.mark (idx y b).val≤ y ∧ y≤ Y.mark ((idx y b).val+1) :=
    Classical.choose_spec (closed_interval Y positive b)
  let side (y : ℕ) : Fin 3 := if b:y≤ Y.width then atStrip (idx y b) (y-Y.mark (idx y b).val) else 0
  refine ⟨side,?_⟩
  intro j t ht
  let y := Y.mark j.val+t
  have lo : Y.mark j.val≤ y := by dsimp [y]; omega
  have hi : y≤ Y.mark (j.val+1) := by have e := strip_top Y j; dsimp [y];omega
  have b : y≤ Y.width := hi.trans (strip_top_le Y j)
  have ht' : y-Y.mark j.val=t := by simp [y]
  change side y=atStrip j t
  rw [←ht']
  simp only [side,dite_eq_left b]
  let i := idx y b
  change atStrip i (y-Y.mark i.val)=atStrip j (y-Y.mark j.val)
  have meet (a b : Fin Y.n) (adj : a.val+1=b.val) (edge : y=Y.mark (a.val+1)) :
      atStrip a (y-Y.mark a.val)=atStrip b (y-Y.mark b.val) := by
    rw [edge, show Y.mark (a.val+1)-Y.mark a.val=stripHeight Y a from rfl, finish a]
    rw [adj,Nat.sub_self,start b]
  rcases interval_overlap Y (bounds y b).1 (bounds y b).2 lo hi with same|⟨a,e⟩|⟨a,e⟩
  · change i=j at same
    rw [same]
  · exact meet i j a e
  · exact (meet j i a e).symm

theorem box_repin {c d A B} (fit : BoxFit c d A)
    (sameRows : ∀ x ≤ c.W, A.bottom x=B.bottom x ∧ A.top x=B.top x)
    (sameSides : ∀ y ≤ d, A.left y=B.left y ∧ A.right y=B.right y) : BoxFit c d B := by
  obtain ⟨f,h⟩ := fit
  refine ⟨f,h.horizontal,h.vertical,?_,?_,h.wound⟩
  · intro x hx
    exact ⟨(h.rails x hx).1.trans (sameRows x hx).1,(h.rails x hx).2.trans (sameRows x hx).2⟩
  · intro y hy
    exact ⟨(h.sides y hy).1.trans (sameSides y hy).1,(h.sides y hy).2.trans (sameSides y hy).2⟩

end PNP2772

namespace PNP2772
open PNP2569

private def insertIndex {m h : ℕ} (j : Fin h) : Fin m ↪ Fin m × Fin h :=
  ⟨fun i => (i,j),fun _ _ e => congrArg Prod.fst e⟩

noncomputable def gather {m h : ℕ} (rows : Fin h→Finset (Fin m)) : Finset (Fin m×Fin h) :=
  Finset.univ.biUnion (fun j => (rows j).map (insertIndex j))

theorem gather_mem {m h : ℕ} (rows : Fin h→Finset (Fin m)) (i : Fin m) (j : Fin h) :
    (i,j)∈gather rows ↔ i∈rows j := by
  simp only [gather,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · rintro ⟨k,t,ht,e⟩
    change (t,k)=(i,j) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ht
  · intro m
    exact ⟨j,i,m,rfl⟩

theorem gather_card {m h : ℕ} (rows : Fin h→Finset (Fin m)) :
    (gather rows).card=∑ j, (rows j).card := by
  classical
  unfold gather
  rw [Finset.card_biUnion]
  · simp
  · intro j _ k _ ne
    apply Finset.disjoint_left.mpr
    rintro a ha hb
    obtain ⟨i,_,e⟩ := Finset.mem_map.mp ha
    obtain ⟨l,_,f⟩ := Finset.mem_map.mp hb
    exact ne (congrArg Prod.snd (e.trans f.symm))

def keyOf (W : ℕ) (v : ℕ→Fin 3) : RailKey W :=
  let d := path v 0 W
  (v 0,v W,⟨(d+(W:ℤ)).toNat,by
    have b := path_bounds v 0 W
    dsimp [d]
    omega⟩)

theorem keyOf_net (W : ℕ) (v : ℕ→Fin 3) : signed (keyOf W v).2.2=path v 0 W := by
  have b := path_bounds v 0 W
  unfold signed keyOf
  dsimp only
  omega

theorem specs_of_solution {X Y N} {A : RailMenu X Y} {L R : SideMenu Y}
    {P : Cell X Y→Bool} {M : Cell X Y→WindKey N→Bool} {K : Fin (X.n*Y.n+1)→Bool} :
    Solution A L R P M K → ChainSpecs A L R P M K := by
  classical
  rintro ⟨S,k,f,good,legal,rowsAllowed,sidesAllowed,opts,count,countEq,accept⟩
  let rail : Coloring := fun j x => f x (Y.mark j)
  let wind (z : Cell X Y) := signed (k z)
  let atJ (j : Fin Y.n) : Finset (Fin X.n) := (stripCuts X Y S wind good j).holes
  let totals (j : Fin Y.n) := ∑ i∈atJ j, wind (i,j)
  let key (j : Fin (Y.n+1)) := keyOf X.width (rail j.val)
  have found : GlobalFill X Y S wind (f 0) (f X.width) rail :=
    ⟨f,legal,fun _ _ _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩,fun z h => ((opts z).2 h).2⟩
  have proper (j : ℕ) (hj : j≤ Y.n) (x : ℕ) (hx : x<X.width) : rail j x≠rail j (x+1) :=
    (legal x hx.le (Y.mark j) (Y.mono hj le_rfl) (mesh_on_rail X Y S x hj)).1 hx
      (mesh_on_rail X Y S (x+1) hj)
  refine ⟨key,fun j => (atJ j).card,totals,?_,?_,count,?_,accept⟩
  · intro j
    refine ⟨rail j.val,rfl,rfl,(keyOf_net _ _).symm,proper _ (Nat.lt_succ_iff.mp j.isLt),?_⟩
    intro x
    exact rowsAllowed j x
  · intro j
    let c := stripCuts X Y S wind good j
    let d := stripHeight Y j
    let B := stripBoundary Y (f 0) (f X.width) rail j
    have fromFit : BoxFit c d B := global_to_strips good found j
    have criterion := criterion_of_fit fromFit
    obtain ⟨g,hg⟩ := fromFit
    constructor
    · refine ⟨atJ j,fun i => k (i,j),?_,?_,rfl,rfl⟩
      · intro i hi
        exact good (i,j) (Finset.mem_filter.mp hi).2
      · intro i
        refine ⟨fun no => (opts (i,j)).1 (fun hi => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)),
          fun hi => ((opts (i,j)).2 (Finset.mem_filter.mp hi).2).1⟩
    · have fitL : SideWord L j B.left := by
        constructor
        · intro y hy
          have v := hg.vertical 0 (Nat.zero_le _) y hy c.full_zero
          rwa [(hg.sides y hy.le).1,(hg.sides (y+1) (by omega)).1] at v
        · intro y low high
          change L y (f 0 (Y.mark j.val+(y.val-Y.mark j.val)))=true
          rw [Nat.add_sub_of_le low]
          exact (sidesAllowed y).1
      have fitR : SideWord R j B.right := by
        constructor
        · intro y hy
          have v := hg.vertical c.W le_rfl y hy c.full_last
          rwa [(hg.sides y hy.le).2,(hg.sides (y+1) (by omega)).2] at v
        · intro y low high
          change R y (f X.width (Y.mark j.val+(y.val-Y.mark j.val)))=true
          rw [Nat.add_sub_of_le low]
          exact (sidesAllowed y).2
      refine ⟨B.left,B.right,fitL,fitR,?_,?_,?_,?_⟩
      · simp [B,stripBoundary,key,keyOf,rail]
      · simp [B,stripBoundary,key,keyOf,rail,strip_top Y j]
      · have dr := drift_iff.mpr criterion.rightMeeting
        change path B.left 0 (stripHeight Y j)+6*totals j+path (rail (j.val+1)) 0 X.width =
          path (rail j.val) 0 X.width+path B.right 0 (stripHeight Y j) at dr
        simpa only [key,keyOf_net,Fin.val_castSucc,Fin.val_succ,B,stripBoundary] using dr
      · intro zero
        have vacant : c.holes=∅ := Finset.card_eq_zero.mp zero
        have lr := (lateral_iff.mpr criterion.sideGap) vacant
        intro y hy
        have v := lr y hy
        change -(X.width:ℤ)≤ path (rail j.val) 0 X.width+path B.right 0 y-path B.left 0 y ∧
          path (rail j.val) 0 X.width+path B.right 0 y-path B.left 0 y≤ X.width at v
        simpa only [key,keyOf_net,Fin.val_castSucc] using v
  · have collect : gather atJ = S := by
      ext z
      obtain ⟨i,j⟩ := z
      simp [gather_mem,atJ,stripCuts]
    exact countEq.trans ((congrArg Finset.card collect).symm.trans (gather_card atJ))

theorem solution_of_tall_specs {X Y N} {A : RailMenu X Y} {L R : SideMenu Y}
    {P : Cell X Y→Bool} {M : Cell X Y→WindKey N→Bool} {K : Fin (X.n*Y.n+1)→Bool}
    (positive : 0<Y.n) (promise : TallPromise X Y L R M) :
    ChainSpecs A L R P M K → Solution A L R P M K := by
  classical
  obtain ⟨cap,capBounds,height⟩ := promise
  rintro ⟨key,q,total,available,band,count,countEq,accept⟩
  choose v hv using available
  have choices := fun j => (band j).1
  choose holes vals widths options cards totals using choices
  have sideChoices := fun j => (band j).2
  simp only [SideCheck] at sideChoices
  choose left right leftOk rightOk start finish meet gap using sideChoices
  let rail (j x : ℕ) : Fin 3 := if hj : j≤ Y.n then v ⟨j,by omega⟩ x else 0
  have railAt (j : Fin (Y.n+1)) : rail j.val=v j := by
    funext x
    simp only [rail,dite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
  have railLo (j : Fin Y.n) : rail j.val=v j.castSucc := railAt j.castSucc
  have railHi (j : Fin Y.n) : rail (j.val+1)=v j.succ := railAt j.succ
  have railProper (j : ℕ) (hj : j≤ Y.n) (x : ℕ) (hx : x<X.width) : rail j x≠rail j (x+1) := by
    let j' : Fin (Y.n+1) := ⟨j,by omega⟩
    change rail j'.val x≠rail j'.val (x+1)
    rw [railAt j']
    exact (hv j').2.2.2.1 x hx
  let S := gather holes
  let k (z : Cell X Y) := vals z.2 z.1
  let wind (z : Cell X Y) := signed (k z)
  have good : GlobalGood X Y S := by
    rintro ⟨i,j⟩ mem
    exact widths j i ((gather_mem holes i j).mp mem)
  have holesAt (j : Fin Y.n) : (stripCuts X Y S wind good j).holes=holes j := by
    ext i
    simp [stripCuts,S,gather_mem]
  have startL (j : Fin Y.n) : left j 0=rail j.val 0 := by
    rw [railLo j]
    exact (start j).1.trans (hv j.castSucc).1.symm
  have startR (j : Fin Y.n) : right j 0=rail j.val X.width := by
    rw [railLo j]
    exact (start j).2.trans (hv j.castSucc).2.1.symm
  have endL (j : Fin Y.n) : left j (stripHeight Y j)=rail (j.val+1) 0 := by
    rw [railHi j]
    exact (finish j).1.trans (hv j.succ).1.symm
  have endR (j : Fin Y.n) : right j (stripHeight Y j)=rail (j.val+1) X.width := by
    rw [railHi j]
    exact (finish j).2.trans (hv j.succ).2.1.symm
  obtain ⟨L0,atL⟩ := glueSide Y positive (fun j => rail j 0) left startL endL
  obtain ⟨R0,atR⟩ := glueSide Y positive (fun j => rail j X.width) right startR endR
  have strips (j : Fin Y.n) :
      BoxFit (stripCuts X Y S wind good j) (stripHeight Y j) (stripBoundary Y L0 R0 rail j) := by
    let c := stripCuts X Y S wind good j
    let d := stripHeight Y j
    let B : BoxBoundary := ⟨rail j.val,rail (j.val+1),left j,right j⟩
    have jHi : j.val+1≤ Y.n := j.isLt
    have well : B.Well c.W d :=
      ⟨railProper j.val j.isLt.le,railProper (j.val+1) jHi,(leftOk j).1,(rightOk j).1,
        (startL j).symm,(startR j).symm,(endL j).symm,(endR j).symm⟩
    have hPos : 0<d := Nat.sub_pos_of_lt (Y.rising j.val j.isLt)
    have hCap (i : Fin X.n) (hi : i∈c.holes) : (c.wind i).natAbs≤ cap (i,j) := by
      change i∈(stripCuts X Y S wind good j).holes at hi
      rw [holesAt j] at hi
      exact capBounds (i,j) (vals j i) ((options j i).2 hi)
    have tall : 2*c.W+(path B.left 0 d+path B.right 0 d).natAbs+
        6*(∑ i : Fin X.n, cap (i,j))≤2*d := height j _ _ (leftOk j) (rightOk j)
    have hsum : (∑ i∈c.holes,c.wind i)=total j := by
      exact (congrArg (fun t : Finset (Fin X.n) => ∑ i∈t,signed (vals j i)) (holesAt j)).trans (totals j)
    have drift : Drift c d B := by
      unfold Drift
      rw [hsum]
      change path (left j) 0 d+6*total j+path (rail (j.val+1)) 0 X.width =
        path (rail j.val) 0 X.width+path (right j) 0 d
      rw [railLo j,railHi j,(hv j.castSucc).2.2.1,(hv j.succ).2.2.1]
      exact meet j
    have lateral : Lateral c d B := by
      intro empty
      have zero : q j=0 := (cards j).symm.trans (by rw [←holesAt j]; exact Finset.card_eq_zero.mpr empty)
      intro y hy
      change -(X.width:ℤ)≤ path (rail j.val) 0 X.width+path (right j) 0 y-path (left j) 0 y ∧
        path (rail j.val) 0 X.width+path (right j) 0 y-path (left j) 0 y≤ X.width
      rw [railLo j,(hv j.castSucc).2.2.1]
      exact gap j zero y hy
    have localFit := (tall_box_iff hPos well _ hCap tall).mpr ⟨drift,lateral⟩
    refine box_repin localFit (fun _ _ => ⟨rfl,rfl⟩) ?_
    intro y hy
    exact ⟨(atL j y hy).symm,(atR j y hy).symm⟩
  obtain ⟨f,legal,pinRail,pinSide,wound⟩ := strips_to_global positive good railProper strips
  refine ⟨S,k,f,good,legal,?_,?_,?_,count,?_,accept⟩
  · intro j x
    rw [pinRail j.val (Nat.lt_succ_iff.mp j.isLt) x.val (Nat.lt_succ_iff.mp x.isLt),railAt j]
    exact (hv j).2.2.2.2 x
  · intro y
    have bound := Nat.lt_succ_iff.mp y.isLt
    obtain ⟨j,lo,hi⟩ := closed_interval Y positive bound
    let t := y.val-Y.mark j.val
    have ht : t≤ stripHeight Y j := Nat.sub_le_sub_right hi _
    have eq : Y.mark j.val+t=y.val := Nat.add_sub_of_le lo
    have lf := atL j t ht
    have rf := atR j t ht
    rw [eq] at lf rf
    rw [(pinSide y.val bound).1,(pinSide y.val bound).2,lf,rf]
    exact ⟨(leftOk j).2 y lo hi,(rightOk j).2 y lo hi⟩
  · rintro ⟨i,j⟩
    exact ⟨fun no => (options j i).1 (fun h => no ((gather_mem holes i j).mpr h)),
      fun yes => ⟨(options j i).2 ((gather_mem holes i j).mp yes),wound _ yes⟩⟩
  · rw [countEq,gather_card]
    exact Finset.sum_congr rfl fun j _ => (cards j).symm

theorem model_iff {X Y N} {A : RailMenu X Y} {L R : SideMenu Y}
    {P : Cell X Y→Bool} {M : Cell X Y→WindKey N→Bool} {K : Fin (X.n*Y.n+1)→Bool}
    (positive : 0<Y.n) (promise : TallPromise X Y L R M) :
    Solution A L R P M K ↔ ChainSpecs A L R P M K :=
  ⟨specs_of_solution,solution_of_tall_specs positive promise⟩

end PNP2772

namespace PNP2772
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m cost : Nat) (P : Fin m → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (m*cost) (fun D => ∀ i, P i D) := by
  simpa using B.collectList (List.finRange m) cost P mono (fun D e i _ => emit D e i)

end Bank
end PNP2772

namespace PNP2772

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

namespace Bank

variable {n : ℕ}

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

theorem Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f :=
  ⟨h.choose,ext h.choose_spec⟩

theorem literal {B : Bank n} (ext : (Bank.empty n).Ext B) (i : Fin n) :
    B.Wire (fun x => x i) := ⟨0,ext (Bank.input i)⟩

theorem constant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨1,h⟩)

theorem andWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.meet (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem orWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.join (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem collect {A : Type} [Fintype A] (B : Bank n) (cost : ℕ) (P : A → Bank n → Prop)
    (keep : ∀ {B D : Bank n}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card A * cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset A).toList cost P keep (fun D e i _ => emit D e i)

private theorem anyList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.any fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant false
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      orWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def any {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.any (fun i => f i x)

theorem any_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    any f x = true ↔ ∃ a, f a x = true := by
  classical
  simp [any,List.any_eq_true]

theorem orAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (any f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).any fun g => g x) = any f := by
    funext x
    simp [any,source,List.any_map,Function.comp_def]
  rw [← e]
  simpa [source] using anyList B (source.map f) need

noncomputable def layer {A : Type} [Fintype A] (base : A → BitFn n)
    (edge : ℕ → A → A → BitFn n) : ℕ → A → BitFn n
  | 0 => base
  | j+1 => fun v => any (fun u => fun x => layer base edge j u x && edge j u v x)

theorem layer_succ_true {A : Type} [Fintype A] (base : A → BitFn n)
    (edge : ℕ → A → A → BitFn n) (j : ℕ) (v : A) (x : Fin n → Bool) :
    layer base edge (j+1) v x = true ↔
      ∃ u, layer base edge j u x = true ∧ edge j u v x = true := by
  rw [layer,any_true]
  simp only [Bool.and_eq_true]

theorem buildLayer {A : Type} [Fintype A] (B : Bank n)
    (base : A → BitFn n) (edge : ℕ → A → A → BitFn n) (steps : ℕ)
    (initial : ∀ u, B.Wire (base u))
    (moves : ∀ j < steps, ∀ u v, B.Wire (edge j u v)) :
    B.Grow (steps * (Fintype.card A * (2 * Fintype.card A + 1)))
      (fun D => ∀ v, D.Wire (layer base edge steps v)) := by
  induction steps with
  | zero => simpa [layer] using Grow.pure B initial
  | succ j ih =>
    let c := Fintype.card A
    have prev := ih (fun k hk => moves k (hk.trans (Nat.lt_succ_self j)))
    have out := prev.bind (b := c * (2*c+1)) (q := fun E => ∀ v, E.Wire (layer base edge (j+1) v)) (by
      intro D f ready
      have step (v : A) (E : Bank n) (de : D.Ext E) :
          E.Grow (2*c+1) (fun T => T.Wire (layer base edge (j+1) v)) := by
        let term (u : A) : BitFn n := fun x => layer base edge j u x && edge j u v x
        have terms := E.collect 1 (fun u T => T.Wire (term u))
          (fun e _ h => h.extend e)
          (fun T e u => Bank.andWire ((ready u).extend (fun h => e (de h)))
            ((moves j (Nat.lt_succ_self j) u v).extend (fun h => e (de (f h)))))
        have added := terms.bind (b := c+1) (fun T _ ws => T.orAll term ws)
        exact added.weaken (by change c*1+(c+1) ≤ 2*c+1; omega) (by
          intro T h
          simpa only [term,layer] using h)
      exact D.collect (2*c+1) (fun v E => E.Wire (layer base edge (j+1) v))
        (fun e _ h => h.extend e) (fun E e v => step v E e))
    simpa only [Nat.succ_mul] using out

end Bank

end PNP2772

namespace PNP2772

open PNP2569

abbrev railBits (X Y : GridLine) := (Y.n+1)*((X.width+1)*3)
abbrev sideBits (Y : GridLine) := (Y.width+1)*3
abbrev optBits (X Y : GridLine) (N : ℕ) := X.n*(Y.n*((2*N+1)+1))
abbrev countBits (X Y : GridLine) := X.n*Y.n+1
abbrev InputCount (X Y : GridLine) (N : ℕ) :=
  railBits X Y + (sideBits Y + (sideBits Y + (optBits X Y N + (countBits X Y + 2))))

theorem inputCount (X Y : GridLine) (N : ℕ) :
    InputCount X Y N =
    3*((Y.n+1)*(X.width+1)+2*(Y.width+1))+X.n*Y.n*(2*N+2)+(X.n*Y.n+1)+2 := by
  unfold InputCount railBits sideBits optBits countBits
  ring

def array {a b : ℕ} (f : Fin a → Fin b → Bool) : Fin (a*b) → Bool :=
  fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem array_at {a b : ℕ} (f : Fin a → Fin b → Bool) (i : Fin a) (j : Fin b) :
    array f (finProdFinEquiv (i,j)) = f i j := by
  simp [array]

theorem array_list {a b : ℕ} (f : Fin a → Fin b → Bool) :
    List.ofFn (array f) = (List.ofFn (fun i => List.ofFn (f i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  convert array_at f i j using 2
  apply Fin.ext
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

def railIndex {X Y : GridLine} {N : ℕ} (j : Fin (Y.n+1)) (x : Fin (X.width+1))
    (c : Fin 3) : Fin (InputCount X Y N) :=
  Fin.castAdd _ (finProdFinEquiv (j,finProdFinEquiv (x,c)))

def leftIndex {X Y : GridLine} {N : ℕ} (y : Fin (Y.width+1)) (c : Fin 3) :
    Fin (InputCount X Y N) :=
  Fin.natAdd (railBits X Y) (Fin.castAdd _ (finProdFinEquiv (y,c)))

def rightIndex {X Y : GridLine} {N : ℕ} (y : Fin (Y.width+1)) (c : Fin 3) :
    Fin (InputCount X Y N) :=
  Fin.natAdd (railBits X Y) (Fin.natAdd (sideBits Y) (Fin.castAdd _ (finProdFinEquiv (y,c))))

def optionIndex {X Y : GridLine} {N : ℕ} (z : Cell X Y) (e : Fin ((2*N+1)+1)) :
    Fin (InputCount X Y N) :=
  Fin.natAdd (railBits X Y) (Fin.natAdd (sideBits Y) (Fin.natAdd (sideBits Y) (Fin.castAdd _
    (finProdFinEquiv (z.1,finProdFinEquiv (z.2,e))))))

def countIndex {X Y : GridLine} {N : ℕ} (k : Fin (countBits X Y)) : Fin (InputCount X Y N) :=
  Fin.natAdd (railBits X Y) (Fin.natAdd (sideBits Y) (Fin.natAdd (sideBits Y)
    (Fin.natAdd (optBits X Y N) (Fin.castAdd 2 k))))

def encode {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K : Fin (countBits X Y) → Bool) :
    Fin (InputCount X Y N) → Bool :=
  Fin.append (array fun j => array (A j))
    (Fin.append (array L) (Fin.append (array R)
      (Fin.append (array fun i => array fun j => Fin.cases (P (i,j)) (M (i,j)))
        (Fin.append K (![false,true] : Fin 2 → Bool)))))

theorem encode_rail {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (j) (x) (c) :
    encode A L R P M K (railIndex j x c) = A j x c := by
  simp only [encode,railIndex,Fin.append_left,array_at]

theorem encode_left {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (y) (c) :
    encode A L R P M K (leftIndex y c) = L y c := by
  simp only [encode,leftIndex,Fin.append_right,Fin.append_left,array_at]

theorem encode_right {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (y) (c) :
    encode A L R P M K (rightIndex y c) = R y c := by
  simp only [encode,rightIndex,Fin.append_right,Fin.append_left,array_at]

theorem encode_solid {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (z) :
    encode A L R P M K (optionIndex z 0) = P z := by
  simp only [encode,optionIndex,Fin.append_right,Fin.append_left,array_at,Fin.cases_zero]

theorem encode_hole {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (z) (e : WindKey N) :
    encode A L R P M K (optionIndex z e.succ) = M z e := by
  simp only [encode,optionIndex,Fin.append_right,Fin.append_left,array_at,Fin.cases_succ]

theorem encode_count {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (i) :
    encode A L R P M K (countIndex i) = K i := by
  simp only [encode,countIndex,Fin.append_right,Fin.append_left]

theorem encode_list {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) :
    List.ofFn (encode A L R P M K) =
      (List.ofFn (fun j => (List.ofFn (fun x => List.ofFn (A j x))).flatten)).flatten ++
      (List.ofFn (fun y => List.ofFn (L y))).flatten ++
      (List.ofFn (fun y => List.ofFn (R y))).flatten ++
      (List.ofFn (fun i : Fin X.n =>
        (List.ofFn (fun j : Fin Y.n => P (i,j) :: List.ofFn (M (i,j)))).flatten)).flatten ++
      List.ofFn K ++ [false,true] := by
  have constants : List.ofFn (![false,true] : Fin 2 → Bool) = [false,true] := by decide
  have entry (i : Fin X.n) (j : Fin Y.n) :
      List.ofFn (Fin.cases (P (i,j)) (M (i,j))) = P (i,j) :: List.ofFn (M (i,j)) := by
    simp [List.ofFn_succ]
  simp only [encode, List.ofFn_fin_append, array_list, constants, List.append_assoc,entry]

end PNP2772

namespace PNP2772.Bank

variable {n : ℕ}

theorem has_path {A : Type} [Fintype A] (base : A → BitFn n)
    (edge : ℕ → A → A → BitFn n) (x : Fin n → Bool)
    (k : ℕ) (v : A) :
    layer base edge k v x = true ↔
      ∃ f : ℕ → A, f k = v ∧ base (f 0) x = true ∧
        ∀ j < k, edge j (f j) (f (j+1)) x = true := by
  induction k generalizing v with
  | zero =>
    simp only [layer]
    exact ⟨fun h => ⟨fun _ => v,rfl,h,by simp⟩,fun ⟨_,e,h,_⟩ => e ▸ h⟩
  | succ k ih =>
    rw [layer_succ_true]
    constructor
    · rintro ⟨u,reach,last⟩
      obtain ⟨f,atK,start,steps⟩ := (ih u).1 reach
      let g := fun j => if j = k+1 then v else f j
      refine ⟨g,by simp [g],by simpa [g,show 0 ≠ k+1 by omega] using start,?_⟩
      intro j hj
      by_cases eq : j = k
      · subst j
        simpa [g,show k ≠ k+1 by omega,atK] using last
      · have lt : j < k := by omega
        simpa [g,eq,show j ≠ k+1 by omega,show j+1 ≠ k+1 by omega] using steps j lt
    · rintro ⟨f,endAt,start,steps⟩
      exact ⟨f k,(ih (f k)).2 ⟨f,rfl,start,fun j hj => steps j (by omega)⟩,
        endAt ▸ steps k (Nat.lt_succ_self k)⟩

end PNP2772.Bank

namespace PNP2772

open PNP2569

abbrev Counter (R : ℕ) := Fin (2*R+1)
abbrev WalkState (R : ℕ) := Fin 3 × Counter R

def toCounter (R : ℕ) (z : ℤ) : Counter R :=
  if h : -(R:ℤ) ≤ z ∧ z ≤ R then
    ⟨(z+R).toNat,by omega⟩
  else 0

theorem toCounter_ok {R : ℕ} {z : ℤ} (h : -(R:ℤ) ≤ z ∧ z ≤ R) :
    signed (toCounter R z) = z := by
  unfold signed toCounter
  rw [dite_eq_left h]
  change ↑((z+R).toNat) - R = z
  omega

theorem signed_injective (R : ℕ) : Function.Injective (@signed R) := by
  intro l r e
  apply Fin.ext
  unfold signed at e
  omega

def railBase {X Y : GridLine} {N : ℕ} (j : Fin (Y.n+1)) (a : RailKey X.width)
    (v : WalkState X.width) : BitFn (InputCount X Y N) :=
  if v.1 = a.1 ∧ signed v.2 = 0 then fun x => x (railIndex j 0 v.1) else fun _ => false

def railEdge {X Y : GridLine} {N : ℕ} (j : Fin (Y.n+1)) (t : ℕ) (u v : WalkState X.width) :
    BitFn (InputCount X Y N) :=
  if h : t < X.width then
    if u.1 ≠ v.1 ∧ signed v.2 = signed u.2 + step u.1 v.1 then
      fun x => x (railIndex j ⟨t+1,by omega⟩ v.1)
    else fun _ => false
  else fun _ => false

noncomputable def railTest {X Y : GridLine} {N : ℕ} (j : Fin (Y.n+1)) (a : RailKey X.width) :
    BitFn (InputCount X Y N) :=
  Bank.layer (railBase j a) (railEdge j) X.width (a.2.1,a.2.2)

theorem railTest_spec {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (j) (a : RailKey X.width) :
    railTest j a (encode A L R P M K) = true ↔ ∃ w, RailWord A j a w := by
  let x := encode A L R P M K
  have start (v : WalkState X.width) :
      railBase j a v x = true ↔ v.1 = a.1 ∧ signed v.2 = 0 ∧ A j 0 v.1 = true := by
    by_cases g : v.1 = a.1 ∧ signed v.2 = 0
    · simp [railBase,x,encode_rail,g.1,g.2]
    · simp only [railBase,ite_eq_right g,Bool.false_eq_true,false_iff]
      tauto
  have move {t : ℕ} (ht : t < X.width) (u v : WalkState X.width) :
      railEdge j t u v x = true ↔ u.1 ≠ v.1 ∧
      signed v.2 = signed u.2 + step u.1 v.1 ∧ A j ⟨t+1,by omega⟩ v.1 = true := by
    by_cases g : u.1 ≠ v.1 ∧ signed v.2 = signed u.2 + step u.1 v.1
    · simp [railEdge,ht,g.1,g.2,x,encode_rail]
    · simp only [railEdge,dite_eq_left ht,ite_eq_right g,Bool.false_eq_true,false_iff]
      tauto
  change railTest j a x = true ↔ _
  rw [railTest,Bank.has_path]
  constructor
  · rintro ⟨f,last,head,links⟩
    have hs := (start (f 0)).mp head
    have he (t : ℕ) (ht : t < X.width) := (move ht (f t) (f (t+1))).mp (links t ht)
    let word := fun t => (f t).1
    have lift (l : ℕ) (hl : l ≤ X.width) : path word 0 l = signed (f l).2 := by
      induction l with
      | zero => rw [path_zero,hs.2.1]
      | succ l ih =>
        rw [path_succ,ih (by omega),(he l (by omega)).2.1]
        simp [word]
    refine ⟨word,hs.1,congrArg Prod.fst last,?_ ,fun t ht => (he t ht).1,?_⟩
    · rw [lift _ le_rfl,last]
    · intro t
      obtain ⟨u,hu⟩ := t
      cases u with
      | zero => exact hs.2.2
      | succ u => exact (he u (by omega)).2.2
  · rintro ⟨word,first,last,total,proper,ok⟩
    let f (t : ℕ) : WalkState X.width := (word t,toCounter X.width (path word 0 t))
    have lift (t : ℕ) (ht : t ≤ X.width) : signed (f t).2 = path word 0 t := by
      apply toCounter_ok
      have h := path_bounds word 0 t
      omega
    refine ⟨f,Prod.ext last (signed_injective _ ?_),?_ ,?_⟩
    · exact (lift _ le_rfl).trans total
    · exact (start _).mpr ⟨first,(lift _ (Nat.zero_le _)).trans (path_zero _ _),ok 0⟩
    · intro t ht
      apply (move ht _ _).mpr
      refine ⟨proper t ht,?_ ,ok ⟨t+1,by omega⟩⟩
      rw [lift _ (by omega),lift _ ht.le,path_succ]
      simp [f]

def railCost (X Y : GridLine) : ℕ :=
  Fintype.card (Fin (Y.n+1) × RailKey X.width) *
    (X.width * (Fintype.card (WalkState X.width) * (2*Fintype.card (WalkState X.width)+1)))

theorem buildRails {X Y : GridLine} {N : ℕ} (B : Bank (InputCount X Y N))
    (inputs : (Bank.empty (InputCount X Y N)).Ext B) (zero : B.Wire (fun _ => false)) :
    B.Grow (railCost X Y) (fun D =>
      ∀ p : Fin (Y.n+1) × RailKey X.width, D.Wire (railTest p.1 p.2)) := by
  unfold railCost
  apply B.collect _ (fun (p : Fin (Y.n+1) × RailKey X.width) D => D.Wire (railTest p.1 p.2))
  · intro D T e _ h
    exact h.extend e
  · intro D extend p
    have literal (i : Fin (InputCount X Y N)) : D.Wire (fun x => x i) :=
      Bank.literal (fun h => extend (inputs h)) i
    have falseWire := zero.extend extend
    have initial (s : WalkState X.width) : D.Wire (railBase p.1 p.2 s) := by
      unfold railBase
      split
      · exact literal _
      · exact falseWire
    have edges (t : ℕ) (ht : t < X.width) (u v : WalkState X.width) :
        D.Wire (railEdge p.1 t u v) := by
      unfold railEdge
      rw [dite_eq_left ht]
      split
      · exact literal _
      · exact falseWire
    exact (D.buildLayer _ _ _ initial edges).weaken le_rfl (fun _ h => h _)

end PNP2772

namespace PNP2772

open PNP2569

abbrev WindState (m N : ℕ) := Fin (m+1) × Counter (m*N)

def before {m : ℕ} (t : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => i.val < t

def prefixSum {m : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R) (t : ℕ) : R :=
  (before t).sum w

theorem prefixSum_zero {m : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R) :
    prefixSum w 0 = 0 := by simp [prefixSum,before]

theorem prefixSum_full {m : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R) :
    prefixSum w m = ∑ i,w i := by
  unfold prefixSum before
  simp

theorem prefixSum_step {m t : ℕ} {R : Type*} [AddCommMonoid R] (w : Fin m → R) (ht : t < m) :
    prefixSum w (t+1) = prefixSum w t + w ⟨t,ht⟩ := by
  classical
  have half : before (m := m) (t+1) = insert ⟨t,ht⟩ (before t) := by
    ext i
    simp [before,Fin.ext_iff]
    omega
  rw [prefixSum,half,Finset.sum_insert]
  · exact add_comm _ _
  · simp [before]

def chooseCount {N : ℕ} (e : Option (WindKey N)) : ℕ := if e.isSome then 1 else 0
def chooseWind {N : ℕ} (e : Option (WindKey N)) : ℤ := e.elim 0 signed

def windCond {X Y : GridLine} {N : ℕ} (j : Fin Y.n) (i : Fin X.n)
    (u v : WindState X.n N) (e : Option (WindKey N)) : Prop :=
  v.1.val = u.1.val+chooseCount e ∧
  signed v.2 = signed u.2+chooseWind e ∧
  (e.isSome → 2≤stripHeight X i ∧ 2≤stripHeight Y j)

def windAddress {X Y : GridLine} {N : ℕ} (i : Fin X.n) (j : Fin Y.n) (e : Option (WindKey N)) :
    Fin (InputCount X Y N) :=
  match e with
  | none => optionIndex (i,j) 0
  | some e => optionIndex (i,j) e.succ

def windPerm {X Y : GridLine} {N : ℕ} (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool)
    (z : Cell X Y) (e : Option (WindKey N)) : Bool :=
  match e with
  | none => P z
  | some e => M z e

theorem encode_wind {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (i : Fin X.n) (j : Fin Y.n)
    (e : Option (WindKey N)) :
    encode A L R P M K (windAddress i j e) = windPerm P M (i,j) e := by
  cases e
  · exact encode_solid _ _ _ _ _ _ _
  · exact encode_hole _ _ _ _ _ _ _ _

noncomputable def windBase {X Y : GridLine} {N : ℕ} (u : WindState X.n N) :
    BitFn (InputCount X Y N) := by
  classical
  exact fun _ => decide (u.1.val = 0 ∧ signed u.2 = 0)

noncomputable def windEdge {X Y : GridLine} {N : ℕ} (j : Fin Y.n) (t : ℕ)
    (u v : WindState X.n N) : BitFn (InputCount X Y N) := by
  classical
  exact if ht : t < X.n then
    Bank.any (fun e : Option (WindKey N) =>
      if windCond j ⟨t,ht⟩ u v e then fun x => x (windAddress ⟨t,ht⟩ j e) else fun _ => false)
  else fun _ => false

noncomputable def windTest {X Y : GridLine} {N : ℕ} (j : Fin Y.n) (v : WindState X.n N) :
    BitFn (InputCount X Y N) := Bank.layer windBase (windEdge j) X.n v

theorem windEdge_spec {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (j : Fin Y.n)
    {t : ℕ} (ht : t < X.n) (u v : WindState X.n N) :
    windEdge j t u v (encode A L R P M K) = true ↔
      ∃ e : Option (WindKey N), windCond j ⟨t,ht⟩ u v e ∧ windPerm P M (⟨t,ht⟩,j) e = true := by
  unfold windEdge
  rw [dite_eq_left ht,Bank.any_true]
  apply exists_congr
  intro e
  by_cases h : windCond j ⟨t,ht⟩ u v e <;> simp [h,encode_wind]

private theorem count_indicator {m N : ℕ} (g : Fin m → Option (WindKey N)) :
    (∑ i,chooseCount (g i)) = (Finset.univ.filter fun i => (g i).isSome).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rfl

private theorem wind_indicator {m N : ℕ} (g : Fin m → Option (WindKey N)) :
    (∑ i,chooseWind (g i)) =
      ∑ i ∈ Finset.univ.filter (fun i => (g i).isSome), signed ((g i).getD 0) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases g i <;> simp [chooseWind]

private theorem count_prefix_bound {m N : ℕ} (g : Fin m → Option (WindKey N)) (t : ℕ) :
    prefixSum (fun i => chooseCount (g i)) t ≤ m := by
  unfold prefixSum
  have a := Finset.sum_le_sum_of_subset (f := fun i => chooseCount (g i))
    (Finset.subset_univ (before t))
  rw [count_indicator] at a
  exact a.trans (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i => (g i).isSome)))

private theorem wind_prefix_bound {m N : ℕ} (g : Fin m → Option (WindKey N)) (t : ℕ) :
    -((m*N : ℕ):ℤ) ≤ prefixSum (fun i => chooseWind (g i)) t ∧
      prefixSum (fun i => chooseWind (g i)) t ≤ ((m*N : ℕ):ℤ) := by
  have limits (i : Fin m) : -(N:ℤ) ≤ chooseWind (g i) ∧ chooseWind (g i) ≤ N := by
    cases e : g i with
    | none => simp [chooseWind]
    | some v =>
      have hv := v.isLt
      simp only [chooseWind,Option.elim_some,signed]
      omega
  have c : (before (m := m) t).card ≤ m := by simpa using Finset.card_le_univ (before (m := m) t)
  have ci : ((before (m := m) t).card : ℤ) ≤ m := by exact_mod_cast c
  have u1 := (mul_le_mul_of_nonneg_right ci (by positivity : 0 ≤ (N:ℤ)))
  have lo : (∑ i ∈ before t, -(N:ℤ)) ≤ prefixSum (fun i => chooseWind (g i)) t :=
    Finset.sum_le_sum (fun i _ => (limits i).1)
  have hi : prefixSum (fun i => chooseWind (g i)) t ≤ ∑ i ∈ before t,(N:ℤ) :=
    Finset.sum_le_sum (fun i _ => (limits i).2)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul] at lo hi ⊢
  constructor <;> linarith

theorem windTest_spec {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K) (j : Fin Y.n) (v : WindState X.n N) :
    windTest j v (encode A L R P M K) = true ↔ WindChoices P M j v.1.val (signed v.2) := by
  rw [windTest,Bank.has_path]
  constructor
  · rintro ⟨f,last,start,moves⟩
    have hs : (f 0).1.val=0 ∧ signed (f 0).2=0 := by
      simpa [windBase] using start
    have stepData (i : Fin X.n) : ∃ e, windCond j i (f i.val) (f (i.val+1)) e ∧
        windPerm P M (i,j) e = true :=
      (windEdge_spec A L R P M K j i.isLt _ _).mp (moves i.val i.isLt)
    choose g hg using stepData
    have trace (t : ℕ) (ht : t ≤ X.n) :
        (f t).1.val = prefixSum (fun i => chooseCount (g i)) t ∧
        signed (f t).2 = prefixSum (fun i => chooseWind (g i)) t := by
      induction t with
      | zero => simpa [prefixSum_zero] using hs
      | succ t ih =>
        have p : t < X.n := by omega
        obtain ⟨cnt,wnd,_⟩ := (hg ⟨t,p⟩).1
        rw [prefixSum_step _ p,prefixSum_step _ p]
        exact ⟨cnt.trans (congrArg (fun z => z+_) (ih p.le).1),
          wnd.trans (congrArg (fun z => z+_) (ih p.le).2)⟩
    let S := Finset.univ.filter fun i => (g i).isSome
    let k (i) := (g i).getD 0
    have finish := trace X.n le_rfl
    rw [last,prefixSum_full,prefixSum_full,count_indicator,wind_indicator] at finish
    refine ⟨S,k,fun i hi => (hg i).1.2.2 (Finset.mem_filter.mp hi).2,?_ ,
      finish.1.symm,finish.2.symm⟩
    intro i
    have h := (hg i).2
    cases e : g i <;> simp [S,k,windPerm,e] at h ⊢ <;> exact h
  · rintro ⟨S,k,good,ok,hcard,hwind⟩
    classical
    let g (i : Fin X.n) : Option (WindKey N) := if i ∈ S then some (k i) else none
    have sameSet : (Finset.univ.filter fun i => (g i).isSome) = S := by
      ext i
      by_cases h : i∈S <;> simp [g,h]
    have chooseTag (i : Fin X.n) (h : i∈S) : (g i).getD 0 = k i := by simp [g,h]
    let f (t : ℕ) : WindState X.n N :=
      (⟨prefixSum (fun i => chooseCount (g i)) t,
        Nat.lt_succ_of_le (count_prefix_bound g t)⟩,
      toCounter (X.n*N) (prefixSum (fun i => chooseWind (g i)) t))
    have pWind (t : ℕ) : signed (f t).2 = prefixSum (fun i => chooseWind (g i)) t :=
      toCounter_ok (wind_prefix_bound g t)
    have pCount (t : ℕ) : (f t).1.val = prefixSum (fun i => chooseCount (g i)) t := rfl
    refine ⟨f,?_ ,?_ ,?_⟩
    · apply Prod.ext
      · apply Fin.ext
        rw [pCount,prefixSum_full,count_indicator,sameSet,hcard]
      · apply signed_injective _
        rw [pWind,prefixSum_full,wind_indicator,sameSet,← hwind]
        exact Finset.sum_congr rfl (fun i hi => by rw [chooseTag i hi])
    · simp [windBase,pCount,pWind,prefixSum_zero]
    · intro t ht
      apply (windEdge_spec A L R P M K j ht _ _).2
      refine ⟨g ⟨t,ht⟩,⟨?_ ,?_ ,?_⟩,?_⟩
      · rw [pCount,pCount,prefixSum_step _ ht]
      · rw [pWind,pWind,prefixSum_step _ ht]
      · intro h
        have mem : (⟨t,ht⟩ : Fin X.n) ∈ S := by
          by_contra n
          simp [g,n] at h
        exact good _ mem
      · by_cases mem : (⟨t,ht⟩ : Fin X.n) ∈ S
        · simpa [g,mem,windPerm] using (ok ⟨t,ht⟩).2 mem
        · simpa [g,mem,windPerm] using (ok ⟨t,ht⟩).1 mem

theorem choices_bounded {X Y : GridLine} {N : ℕ} {P : Cell X Y→Bool}
    {M : Cell X Y→WindKey N→Bool} {j : Fin Y.n} {q : ℕ} {w : ℤ}
    (eligible : WindChoices P M j q w) :
    q ≤ X.n ∧ -((X.n*N : ℕ):ℤ) ≤ w ∧ w ≤ ((X.n*N : ℕ):ℤ) := by
  classical
  obtain ⟨S,k,_,_,eqCount,eqWind⟩ := eligible
  let g (i : Fin X.n) : Option (WindKey N) := if i ∈ S then some (k i) else none
  have sameSet : (Finset.univ.filter fun i => (g i).isSome) = S := by
    ext i
    by_cases h : i∈S <;> simp [g,h]
  have e : prefixSum (fun i => chooseWind (g i)) X.n = w := by
    rw [prefixSum_full,wind_indicator,sameSet,← eqWind]
    exact Finset.sum_congr rfl (fun i hi => by simp [g,hi])
  refine ⟨?_,?_⟩
  · rw [← eqCount]
    simpa using Finset.card_le_univ S
  · rw [← e]
    exact wind_prefix_bound g _

theorem constWire {n : ℕ} {B : Bank n} (f : B.Wire (fun _ => false))
    (t : B.Wire (fun _ => true)) (b : Bool) :
    B.Wire (fun _ => b) := by
  cases b
  · exact f
  · exact t

def windStripCost (X : GridLine) (N : ℕ) : ℕ :=
  Fintype.card (Fin X.n × WindState X.n N × WindState X.n N) *
    (Fintype.card (Option (WindKey N))+1) +
    X.n * (Fintype.card (WindState X.n N) * (2*Fintype.card (WindState X.n N)+1))

def windCost (X Y : GridLine) (N : ℕ) : ℕ := Y.n * windStripCost X N

theorem buildWinds {X Y : GridLine} {N : ℕ} (B : Bank (InputCount X Y N))
    (inputs : (Bank.empty (InputCount X Y N)).Ext B) (zero : B.Wire (fun _ => false))
    (one : B.Wire (fun _ => true)) :
    B.Grow (windCost X Y N) (fun D => ∀ j : Fin Y.n, ∀ v, D.Wire (windTest j v)) := by
  classical
  suffices B.Grow (Fintype.card (Fin Y.n) * windStripCost X N) (fun D =>
      ∀ j : Fin Y.n, ∀ v, D.Wire (windTest j v)) by simpa [windCost] using this
  apply B.collect _ (fun (j : Fin Y.n) D => ∀ v, D.Wire (windTest j v))
  · intro D T e _ h v
    exact (h v).extend e
  · intro D bd j
    let EdgeKey := Fin X.n × WindState X.n N × WindState X.n N
    have getEdges := D.collect (Fintype.card (Option (WindKey N))+1)
      (fun (p : EdgeKey) T => T.Wire (windEdge j p.1.val p.2.1 p.2.2))
      (fun e _ h => h.extend e) (by
        intro T dt p
        unfold windEdge
        rw [dite_eq_left p.1.isLt]
        apply T.orAll
        intro e
        split
        · exact Bank.literal (fun h => dt (bd (inputs h))) _
        · exact zero.extend (fun h => dt (bd h)))
    exact getEdges.bind (b := _) (by
      intro T dt ready
      have initial (u : WindState X.n N) : T.Wire (windBase u) :=
        constWire (zero.extend (fun h => dt (bd h))) (one.extend (fun h => dt (bd h))) _
      exact T.buildLayer windBase (windEdge j) X.n initial (fun t ht u v => ready (⟨t,ht⟩,u,v)))

end PNP2772

namespace PNP2772
open PNP2569

abbrev SideState (H : ℕ) := (Fin 3 × Fin (2*H+1)) × (Fin 3 × Fin (2*H+1))

theorem sideState_card (H : ℕ) : Fintype.card (SideState H)=(3*(2*H+1))^2 := by
  simp [Fintype.card_prod,pow_two]

def encodeRise (H : ℕ) (z : ℤ) (bounds : -(H:ℤ)≤ z ∧ z≤ H) : Fin (2*H+1) :=
  ⟨(z+(H:ℤ)).toNat,by omega⟩

theorem signed_encoded (H : ℕ) (z : ℤ) (bounds : -(H:ℤ)≤ z ∧ z≤ H) :
    signed (encodeRise H z bounds)=z := by
  unfold signed encodeRise
  dsimp only
  omega

def atTime (Y : GridLine) (j : Fin Y.n) (t : ℕ) (ht : t≤ stripHeight Y j) : Fin (Y.width+1) :=
  ⟨Y.mark j.val+t,by have a:=strip_top Y j; have b:=strip_top_le Y j; omega⟩

theorem word_at_time {Y : GridLine} {D : SideMenu Y} {j : Fin Y.n} {v : ℕ→Fin 3}
    (word : SideWord D j v) (t : ℕ) (ht : t≤ stripHeight Y j) :
    D (atTime Y j t ht) (v t)=true := by
  have le : Y.mark j.val≤(atTime Y j t ht).val := Nat.le_add_right _ _
  have a := strip_top Y j
  have hi : (atTime Y j t ht).val≤ Y.mark (j.val+1) := by dsimp [atTime]; omega
  have e := word.2 _ le hi
  simpa only [atTime,Nat.add_sub_cancel_left] using e

def WidthFits {W H : ℕ} (a : RailKey W) (q : ℕ) (s : SideState H) : Prop :=
  q=0 → -(W:ℤ)≤ signed a.2.2+signed s.2.2-signed s.1.2 ∧
    signed a.2.2+signed s.2.2-signed s.1.2≤ W

structure SideInitial {W H : ℕ} (a : RailKey W) (count : ℕ) (s : SideState H) : Prop where
  leftColor : s.1.1=a.1
  rightColor : s.2.1=a.2.1
  leftNet : signed s.1.2=0
  rightNet : signed s.2.2=0
  width : WidthFits a count s

structure SideAdvance {W H : ℕ} (a : RailKey W) (count : ℕ) (pre next : SideState H) : Prop where
  leftProper : pre.1.1≠next.1.1
  rightProper : pre.2.1≠next.2.1
  leftNet : signed next.1.2=signed pre.1.2+step pre.1.1 next.1.1
  rightNet : signed next.2.2=signed pre.2.2+step pre.2.1 next.2.1
  width : WidthFits a count next

structure SideFinal {W H : ℕ} (a b : RailKey W) (wind : ℤ) (s : SideState H) : Prop where
  leftColor : s.1.1=b.1
  rightColor : s.2.1=b.2.1
  drift : signed s.1.2+6*wind+signed b.2.2=signed a.2.2+signed s.2.2

def SideStarts {Y : GridLine} {W : ℕ} (L R : SideMenu Y) (j : Fin Y.n) (a : RailKey W)
    (count : ℕ) (s : SideState Y.width) : Prop :=
  SideInitial a count s ∧ L (atTime Y j 0 (Nat.zero_le _)) s.1.1=true ∧
    R (atTime Y j 0 (Nat.zero_le _)) s.2.1=true

def SideMoves {Y : GridLine} {W : ℕ} (L R : SideMenu Y) (j : Fin Y.n) (a : RailKey W)
    (count t : ℕ) (u v : SideState Y.width) : Prop :=
  ∃ ht : t<stripHeight Y j, SideAdvance a count u v ∧
    L (atTime Y j (t+1) ht) v.1.1=true ∧ R (atTime Y j (t+1) ht) v.2.1=true

def SideTrace {Y : GridLine} {W : ℕ} (L R : SideMenu Y) (j : Fin Y.n)
    (a b : RailKey W) (count : ℕ) (wind : ℤ) : Prop :=
  ∃ trace : ℕ→SideState Y.width,
    SideStarts L R j a count (trace 0) ∧
    (∀ t<stripHeight Y j, SideMoves L R j a count t (trace t) (trace (t+1))) ∧
    SideFinal a b wind (trace (stripHeight Y j))

theorem trace_of_sideCheck {Y : GridLine} {W : ℕ} {L R : SideMenu Y} {j : Fin Y.n}
    {a b : RailKey W} {q : ℕ} {wind : ℤ} :
    SideCheck L R j a b q wind → SideTrace L R j a b q wind := by
  rintro ⟨l,r,hl,hr,beginAt,endAt,meet,width⟩
  let d := stripHeight Y j
  have dLe : d≤ Y.width := by
    have a := strip_top Y j
    have b := strip_top_le Y j
    omega
  have limit (v : ℕ→Fin 3) {t : ℕ} (ht : t≤ d) : -(Y.width:ℤ)≤ path v 0 t ∧ path v 0 t≤ Y.width := by
    have p := path_bounds v 0 t
    omega
  let make (v : ℕ→Fin 3) (t : ℕ) (ht : t≤ d) :=
    (v t,encodeRise Y.width (path v 0 t) (limit v ht))
  let trace (t : ℕ) : SideState Y.width :=
    if h:t≤ d then (make l t h,make r t h) else ((0,0),(0,0))
  have lc (t) (ht : t≤ d) : (trace t).1.1=l t := by simp [trace,make,ht]
  have rc (t) (ht : t≤ d) : (trace t).2.1=r t := by simp [trace,make,ht]
  have ln (t) (ht : t≤ d) : signed (trace t).1.2=path l 0 t := by simp [trace,make,ht,signed_encoded]
  have rn (t) (ht : t≤ d) : signed (trace t).2.2=path r 0 t := by simp [trace,make,ht,signed_encoded]
  have w (t) (ht : t≤ d) : WidthFits a q (trace t) := by
    intro hz
    rw [rn t ht,ln t ht]
    exact width hz t ht
  refine ⟨trace,?_,?_,?_⟩
  · refine ⟨⟨?_,?_,?_,?_,w _ (Nat.zero_le _)⟩,?_,?_⟩
    · exact (lc _ (Nat.zero_le _)).trans beginAt.1
    · exact (rc _ (Nat.zero_le _)).trans beginAt.2
    · exact (ln _ (Nat.zero_le _)).trans (path_zero ..)
    · exact (rn _ (Nat.zero_le _)).trans (path_zero ..)
    · rw [lc _ (Nat.zero_le _)]
      exact word_at_time hl _ (Nat.zero_le _)
    · rw [rc _ (Nat.zero_le _)]
      exact word_at_time hr _ (Nat.zero_le _)
  · intro t ht
    have low : t≤ d := ht.le
    have high : t+1≤ d := ht
    refine ⟨ht,⟨?_,?_,?_,?_,w _ high⟩,?_,?_⟩
    · rw [lc t low,lc _ high]
      exact hl.1 t ht
    · rw [rc t low,rc _ high]
      exact hr.1 t ht
    · rw [ln t low,ln _ high,lc t low,lc _ high,path_succ,Nat.zero_add]
    · rw [rn t low,rn _ high,rc t low,rc _ high,path_succ,Nat.zero_add]
    · rw [lc _ high]
      exact word_at_time hl _ high
    · rw [rc _ high]
      exact word_at_time hr _ high
  · change SideFinal a b wind (trace d)
    refine ⟨(lc d le_rfl).trans endAt.1,(rc d le_rfl).trans endAt.2,?_⟩
    rw [ln d le_rfl,rn d le_rfl]
    exact meet

theorem sideCheck_of_trace {Y : GridLine} {W : ℕ} {L R : SideMenu Y} {j : Fin Y.n}
    {a b : RailKey W} {q : ℕ} {wind : ℤ} :
    SideTrace L R j a b q wind → SideCheck L R j a b q wind := by
  rintro ⟨s,base,moves,finish⟩
  let l (t : ℕ) := (s t).1.1
  let r (t : ℕ) := (s t).2.1
  let d := stripHeight Y j
  have rising (t : ℕ) (ht : t≤ d) :
      signed (s t).1.2=path l 0 t ∧ signed (s t).2.2=path r 0 t := by
    induction t with
    | zero =>
      exact ⟨base.1.leftNet.trans (path_zero ..).symm,base.1.rightNet.trans (path_zero ..).symm⟩
    | succ t ih =>
      have prev := ih (by omega)
      obtain ⟨_,step,_,_⟩ := moves t ht
      constructor
      · rw [step.leftNet,prev.1,path_succ,Nat.zero_add]
      · rw [step.rightNet,prev.2,path_succ,Nat.zero_add]
  have index (y : Fin (Y.width+1)) (lo : Y.mark j.val≤ y.val)
      (hi : y.val≤ Y.mark (j.val+1)) : ∃ t : ℕ, ∃ ht : t≤ d, y.val-Y.mark j.val=t ∧ atTime Y j t ht=y := by
    let t := y.val-Y.mark j.val
    have ht : t≤ d := Nat.sub_le_sub_right hi _
    exact ⟨t,ht,rfl,Fin.ext (Nat.add_sub_of_le lo)⟩
  refine ⟨l,r,⟨?_,?_⟩,⟨?_,?_⟩,⟨base.1.leftColor,base.1.rightColor⟩,
    ⟨finish.leftColor,finish.rightColor⟩,?_,?_⟩
  · intro t ht
    obtain ⟨_,m,_,_⟩ := moves t ht
    exact m.leftProper
  · intro y lo hi
    obtain ⟨t,ht,eq,idx⟩ := index y lo hi
    cases t with
    | zero => rw [eq,←idx]; exact base.2.1
    | succ t =>
      obtain ⟨hT,_,m,_⟩ := moves t ht
      rw [eq,←idx]
      exact m
  · intro t ht
    obtain ⟨_,m,_,_⟩ := moves t ht
    exact m.rightProper
  · intro y lo hi
    obtain ⟨t,ht,eq,idx⟩ := index y lo hi
    cases t with
    | zero => rw [eq,←idx]; exact base.2.2
    | succ t =>
      obtain ⟨hT,_,_,m⟩ := moves t ht
      rw [eq,←idx]
      exact m
  · have endNet := rising d le_rfl
    change path l 0 d+6*wind+signed b.2.2=signed a.2.2+path r 0 d
    rw [←endNet.1,←endNet.2]
    exact finish.drift
  · intro zero t ht
    have htNet := rising t ht
    have width : WidthFits a q (s t) := by
      cases t with
      | zero => exact base.1.width
      | succ t =>
        obtain ⟨_,m,_,_⟩ := moves t ht
        exact m.width
    simpa only [htNet.1,htNet.2] using width zero

theorem sideTrace_iff {Y : GridLine} {W : ℕ} {L R : SideMenu Y} {j : Fin Y.n}
    {a b : RailKey W} {q : ℕ} {wind : ℤ} :
    SideTrace L R j a b q wind ↔ SideCheck L R j a b q wind :=
  ⟨sideCheck_of_trace,trace_of_sideCheck⟩

end PNP2772

namespace PNP2772
open PNP2569

abbrev SideAddr (n : ℕ) (Y : GridLine) := Fin (Y.width+1) → Fin 3 → Fin n

noncomputable def sideBaseBits {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a : RailKey W) (count : ℕ) (s : SideState Y.width) : BitFn n := by
  classical
  exact fun x => if SideInitial a count s then
    x (addrL (atTime Y j 0 (Nat.zero_le _)) s.1.1) &&
    x (addrR (atTime Y j 0 (Nat.zero_le _)) s.2.1) else false

noncomputable def sideEdgeBits {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a : RailKey W) (count t : ℕ) (u v : SideState Y.width) : BitFn n := by
  classical
  exact fun x => if ht : t<stripHeight Y j then
    if SideAdvance a count u v then x (addrL (atTime Y j (t+1) ht) v.1.1) &&
      x (addrR (atTime Y j (t+1) ht) v.2.1) else false else false

theorem sideBase_spec {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a : RailKey W) (q : ℕ) (s : SideState Y.width) (x : Fin n→Bool) :
    sideBaseBits addrL addrR j a q s x=true ↔
      SideStarts (fun y c => x (addrL y c)) (fun y c => x (addrR y c)) j a q s := by
  classical
  by_cases good : SideInitial a q s <;> simp [sideBaseBits,SideStarts,good]

theorem sideEdge_spec {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a : RailKey W) (q t : ℕ) (u v : SideState Y.width) (x : Fin n→Bool) :
    sideEdgeBits addrL addrR j a q t u v x=true ↔
      SideMoves (fun y c => x (addrL y c)) (fun y c => x (addrR y c)) j a q t u v := by
  classical
  by_cases ht : t<stripHeight Y j
  · by_cases good : SideAdvance a q u v <;> simp [sideEdgeBits,SideMoves,ht,good]
  · simp [sideEdgeBits,SideMoves,ht]

noncomputable def sideAnswerBits {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a b : RailKey W) (count : ℕ) (wind : ℤ) : BitFn n := by
  classical
  exact Bank.any fun s => fun x => if SideFinal a b wind s then
    Bank.layer (sideBaseBits addrL addrR j a count) (sideEdgeBits addrL addrR j a count)
      (stripHeight Y j) s x else false

theorem sideAnswer_spec {n W : ℕ} {Y : GridLine} (addrL addrR : SideAddr n Y)
    (j : Fin Y.n) (a b : RailKey W) (q : ℕ) (wind : ℤ) (x : Fin n→Bool) :
    sideAnswerBits addrL addrR j a b q wind x = true ↔
      SideCheck (fun y c => x (addrL y c)) (fun y c => x (addrR y c)) j a b q wind := by
  classical
  rw [←sideTrace_iff,sideAnswerBits,Bank.any_true]
  constructor
  · rintro ⟨s,hs⟩
    by_cases ok : SideFinal a b wind s
    · simp only [ok,ite_true] at hs
      obtain ⟨f,endAt,ini,steps⟩ := (Bank.has_path _ _ x _ _).mp hs
      exact ⟨f,(sideBase_spec addrL addrR j a q _ x).mp ini,
        fun t ht => (sideEdge_spec addrL addrR j a q t _ _ x).mp (steps t ht),endAt.symm ▸ ok⟩
    · simp [ok] at hs
  · rintro ⟨f,h0,walk,endAt⟩
    refine ⟨f (stripHeight Y j),?_⟩
    simp only [endAt,ite_true]
    exact (Bank.has_path _ _ x _ _).mpr
      ⟨f,rfl,(sideBase_spec addrL addrR j a q _ x).mpr h0,
        fun t ht => (sideEdge_spec addrL addrR j a q t _ _ x).mpr (walk t ht)⟩

def sideCost (H d : ℕ) : ℕ :=
  let c := Fintype.card (SideState H)
  c+d*(c*c)+d*(c*(2*c+1))+(c+1)

theorem buildSideCheck {n W : ℕ} {Y : GridLine} (B : Bank n)
    (inputs : (Bank.empty n).Ext B) (zero : B.Wire (fun _ => false))
    (addrL addrR : SideAddr n Y) (j : Fin Y.n) (a b : RailKey W) (q : ℕ) (wind : ℤ) :
    B.Grow (sideCost Y.width (stripHeight Y j))
      (fun F => F.Wire (sideAnswerBits addrL addrR j a b q wind)) := by
  classical
  let S := SideState Y.width
  let c := Fintype.card S
  let d := stripHeight Y j
  let init := sideBaseBits addrL addrR j a q
  let step := sideEdgeBits addrL addrR j a q
  have starts := B.collect (A:=S) 1 (fun s D => D.Wire (init s)) (fun e _ h => h.extend e) (by
    intro D e s
    by_cases ok : SideInitial a q s
    · let idx := atTime Y j 0 (Nat.zero_le _)
      have version : init s = fun x => x (addrL idx s.1.1) && x (addrR idx s.2.1) := by
        funext x
        simp only [init,sideBaseBits,ok,ite_true,idx]
      rw [version]
      exact Bank.andWire (Bank.literal (fun h => e (inputs h)) (addrL idx s.1.1))
        (Bank.literal (fun h => e (inputs h)) (addrR idx s.2.1))
    · have version : init s = fun _ => false := by
        funext x
        simp only [init,sideBaseBits,ok,ite_false]
      rw [version]
      exact (Bank.Grow.pure D (zero.extend e)).weaken (by decide : 0≤1) (fun _ h => h))
  obtain ⟨D,eD,cD,ready⟩ := starts
  let Trip := Fin d × S × S
  have moves := D.collect (A:=Trip) 1 (fun t E => E.Wire (step t.1.val t.2.1 t.2.2))
      (fun e _ h => h.extend e) (by
    intro E e t
    have ht : t.1.val<stripHeight Y j := t.1.isLt
    have de : (Bank.empty n).Ext E := fun h => e (eD (inputs h))
    by_cases ok : SideAdvance a q t.2.1 t.2.2
    · let idx := atTime Y j (t.1.val+1) ht
      have version : step t.1.val t.2.1 t.2.2 =
          fun x => x (addrL idx t.2.2.1.1) && x (addrR idx t.2.2.2.1) := by
        funext x
        simp only [step,sideEdgeBits,dite_eq_left ht,ok,ite_true,idx]
      rw [version]
      exact Bank.andWire (Bank.literal de (addrL idx t.2.2.1.1))
        (Bank.literal de (addrR idx t.2.2.2.1))
    · have version : step t.1.val t.2.1 t.2.2 = fun _ => false := by
        funext x
        simp only [step,sideEdgeBits,dite_eq_left ht,ok,ite_false]
      rw [version]
      exact (Bank.Grow.pure E ((zero.extend eD).extend e)).weaken (by decide : 0≤1) (fun _ h => h))
  obtain ⟨E,eE,cE,attr⟩ := moves
  have edges (t : ℕ) (ht : t<d) (u v : S) : E.Wire (step t u v) :=
    attr (⟨t,ht⟩,u,v)
  obtain ⟨F,eF,cF,atEnd⟩ := E.buildLayer init step d (fun s => (ready s).extend eE) edges
  let term (s : S) (x : Fin n→Bool) : Bool :=
    if SideFinal a b wind s then Bank.layer init step d s x else false
  have terms (s : S) : F.Wire (term s) := by
    by_cases ok : SideFinal a b wind s
    · simpa only [term,ok,ite_true] using atEnd s
    · simpa only [term,ok,ite_false] using ((zero.extend eD).extend eE).extend eF
  obtain ⟨G,eG,cG,result⟩ := F.orAll term terms
  have cD' : D.gates.length≤ B.gates.length+c := by simpa only [c,Nat.mul_one] using cD
  have cE' : E.gates.length≤ D.gates.length+d*(c*c) := by
    simpa only [Trip,c,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] using cE
  change F.gates.length≤ E.gates.length+d*(c*(2*c+1)) at cF
  change G.gates.length≤ F.gates.length+(c+1) at cG
  refine ⟨G,(fun h => eG (eF (eE (eD h)))),?_,result⟩
  change G.gates.length≤ B.gates.length+(c+d*(c*c)+d*(c*(2*c+1))+(c+1))
  omega

end PNP2772

namespace PNP2772

open PNP2569

abbrev ChainState (X Y : GridLine) := RailKey X.width × Fin (countBits X Y)

noncomputable def chainBase {X Y : GridLine} {N : ℕ} (u : ChainState X Y) :
    BitFn (InputCount X Y N) := if u.2.val=0 then railTest 0 u.1 else fun _ => false

noncomputable def chainTerm {X Y : GridLine} {N : ℕ} (j : Fin Y.n) (u v : ChainState X Y)
    (w : WindState X.n N) : BitFn (InputCount X Y N) :=
  if v.2.val=u.2.val+w.1.val then fun x =>
    railTest j.succ v.1 x &&
      (windTest j w x && sideAnswerBits leftIndex rightIndex j u.1 v.1 w.1.val (signed w.2) x)
  else fun _ => false

noncomputable def chainEdge {X Y : GridLine} {N : ℕ} (t : ℕ) (u v : ChainState X Y) :
    BitFn (InputCount X Y N) :=
  if ht : t < Y.n then Bank.any (chainTerm ⟨t,ht⟩ u v) else fun _ => false

noncomputable def chainEnd {X Y : GridLine} {N : ℕ} (u : ChainState X Y) :
    BitFn (InputCount X Y N) :=
  fun x => Bank.layer chainBase chainEdge Y.n u x && x (countIndex u.2)

noncomputable def chainTest (X Y : GridLine) (N : ℕ) : BitFn (InputCount X Y N) :=
  Bank.any (fun u : ChainState X Y => chainEnd u)

theorem chainTest_spec {X Y : GridLine} {N : ℕ} (A : RailMenu X Y) (L R : SideMenu Y)
    (P : Cell X Y→Bool) (M : Cell X Y→WindKey N→Bool) (K : Fin (countBits X Y)→Bool) :
    chainTest X Y N (encode A L R P M K) = true ↔ ChainSpecs A L R P M K := by
  classical
  let x := encode A L R P M K
  have left : (fun y c => x (leftIndex y c)) = L := by
    funext y c
    exact encode_left A L R P M K y c
  have right : (fun y c => x (rightIndex y c)) = R := by
    funext y c
    exact encode_right A L R P M K y c
  have initial (u : ChainState X Y) : chainBase u x = true ↔
      u.2.val=0 ∧ ∃ v, RailWord A 0 u.1 v := by
    by_cases e : u.2.val=0
    · simp [chainBase,e,x,railTest_spec]
    · simp [chainBase,e]
  have move {t : ℕ} (ht : t < Y.n) (u v : ChainState X Y) :
      chainEdge t u v x = true ↔ ∃ w : WindState X.n N,
        v.2.val=u.2.val+w.1.val ∧ (∃ word, RailWord A (⟨t,ht⟩ : Fin Y.n).succ v.1 word) ∧
        WindChoices P M ⟨t,ht⟩ w.1.val (signed w.2) ∧
        SideCheck L R ⟨t,ht⟩ u.1 v.1 w.1.val (signed w.2) := by
    rw [chainEdge,dite_eq_left ht,Bank.any_true]
    apply exists_congr
    intro w
    have side := sideAnswer_spec leftIndex rightIndex (⟨t,ht⟩ : Fin Y.n)
      u.1 v.1 w.1.val (signed w.2) x
    rw [left,right] at side
    by_cases e : v.2.val=u.2.val+w.1.val
    · rw [chainTerm,ite_eq_left e]
      simp only [e,true_and,Bool.and_eq_true]
      have a := railTest_spec A L R P M K (⟨t,ht⟩ : Fin Y.n).succ v.1
      have b := windTest_spec A L R P M K ⟨t,ht⟩ w
      change railTest (⟨t,ht⟩ : Fin Y.n).succ v.1 x = true ↔ _ at a
      change windTest (⟨t,ht⟩ : Fin Y.n) w x = true ↔ _ at b
      rw [side,a,b]
    · simp [chainTerm,e]
  have endSpec (u : ChainState X Y) : chainEnd u x = true ↔
      (∃ f : ℕ → ChainState X Y, f Y.n = u ∧ chainBase (f 0) x = true ∧
        ∀ j < Y.n, chainEdge j (f j) (f (j+1)) x = true) ∧ K u.2 = true := by
    simp only [chainEnd,Bool.and_eq_true,Bank.has_path]
    have eval : x (countIndex u.2) = K u.2 := encode_count A L R P M K u.2
    rw [eval]
  change chainTest X Y N x = true ↔ _
  rw [chainTest,Bank.any_true]
  constructor
  · rintro ⟨u,endAt⟩
    obtain ⟨⟨f,last,start,links⟩,quota⟩ := (endSpec u).1 endAt
    have startInfo := (initial _).1 start
    have moveInfo (j : Fin Y.n) :=
      (move j.isLt (f j.val) (f (j.val+1))).1 (links j.val j.isLt)
    choose witness spec using moveInfo
    let key (j : Fin (Y.n+1)) := (f j.val).1
    let q (j : Fin Y.n) := (witness j).1.val
    let wind (j : Fin Y.n) := signed (witness j).2
    have counts (t : ℕ) (ht : t ≤ Y.n) : (f t).2.val = prefixSum q t := by
      induction t with
      | zero => rw [prefixSum_zero]; exact startInfo.1
      | succ t ih =>
        have p : t < Y.n := by omega
        rw [prefixSum_step q p,← ih p.le]
        exact (spec ⟨t,p⟩).1
    refine ⟨key,q,wind,?_ ,fun j => (spec j).2.2, u.2,?_ ,quota⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact startInfo.2
      · exact (spec k).2.1
    · simpa only [prefixSum_full,last] using counts Y.n le_rfl
  · rintro ⟨key,q,wind,words,strips,total,totalEq,pass⟩
    have cnt (t : ℕ) : prefixSum q t < countBits X Y := by
      have h := Finset.sum_le_sum_of_subset (f := q) (Finset.subset_univ (before t))
      change prefixSum q t ≤ ∑ j,q j at h
      rw [← totalEq] at h
      exact h.trans_lt total.isLt
    let keyAt (t : ℕ) := if ht : t ≤ Y.n then key ⟨t,by omega⟩ else key 0
    let f (t : ℕ) : ChainState X Y := (keyAt t,⟨prefixSum q t,cnt t⟩)
    refine ⟨f Y.n,(endSpec _).2 ⟨⟨f,rfl,?_ ,?_⟩,?_⟩⟩
    · apply (initial _).2
      refine ⟨prefixSum_zero q,?_⟩
      simpa [f,keyAt] using words 0
    · intro t ht
      let j : Fin Y.n := ⟨t,ht⟩
      obtain ⟨formed,side⟩ := strips j
      have inside := choices_bounded formed
      let w : WindState X.n N := (⟨q j,Nat.lt_succ_of_le inside.1⟩,toCounter (X.n*N) (wind j))
      have wWind : signed w.2 = wind j := toCounter_ok inside.2
      have low : (f t).1 = key j.castSucc := by simp [f,keyAt,ht.le,j]
      have high : (f (t+1)).1 = key j.succ := by
        have hk : t+1≤Y.n := by omega
        simp [f,keyAt,hk,j]
      apply (move ht _ _).2
      refine ⟨w,?_ ,?_ ,?_ ,?_⟩
      · exact prefixSum_step q ht
      · rw [high]
        exact words j.succ
      · rw [wWind]
        exact formed
      · rw [low,high,wWind]
        exact side
    · have eq : (f Y.n).2 = total :=
        Fin.ext ((prefixSum_full q).trans totalEq.symm)
      rw [eq]
      exact pass

end PNP2772

namespace PNP2772

open PNP2569

private theorem height_le_total (Y : GridLine) (j : Fin Y.n) : stripHeight Y j≤Y.width := by
  have top := strip_top Y j
  have le := strip_top_le Y j
  omega

private theorem sideCost_le (H d : ℕ) (le : d≤H) : sideCost H d≤sideCost H H := by
  let c := Fintype.card (SideState H)
  change c+d*(c*c)+d*(c*(2*c+1))+(c+1) ≤ c+H*(c*c)+H*(c*(2*c+1))+(c+1)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right (c*c) le) c)
    (Nat.mul_le_mul_right (c*(2*c+1)) le)) (c+1)

def chainEdgeCost (X Y : GridLine) (N : ℕ) : ℕ :=
  let w := Fintype.card (WindState X.n N)
  w*(sideCost Y.width Y.width+2)+(w+1)

theorem buildChainEdge {X Y : GridLine} {N : ℕ} (C : Bank (InputCount X Y N))
    (inputs : (Bank.empty (InputCount X Y N)).Ext C) (zero : C.Wire (fun _ => false))
    (j : Fin Y.n) (u v : ChainState X Y) (rail : C.Wire (railTest j.succ v.1))
    (wind : ∀ w, C.Wire (windTest j w)) :
    C.Grow (chainEdgeCost X Y N) (fun D => D.Wire (chainEdge j.val u v)) := by
  classical
  let W := WindState X.n N
  let c := sideCost Y.width Y.width+2
  have allTerms := C.collect c (fun (w : W) D => D.Wire (chainTerm j u v w))
    (fun e _ wire => wire.extend e) (by
      intro D e w
      unfold chainTerm
      split
      · have side := buildSideCheck D (fun h => e (inputs h)) (zero.extend e)
          leftIndex rightIndex j u.1 v.1 w.1.val (signed w.2)
        have link := side.bind (b:=2) (by
          intro E eE sideWire
          have first := Bank.andWire ((wind w).extend (fun h => eE (e h))) sideWire
          exact first.bind (b:=1) (fun _ eF one =>
            Bank.andWire ((rail.extend (fun h => eE (e h))).extend eF) one))
        exact link.weaken (Nat.add_le_add_right (sideCost_le _ _ (height_le_total Y j)) _) (fun _ h => h)
      · exact (Bank.Grow.pure D (zero.extend e)).weaken (Nat.zero_le _) (fun _ h => h))
  unfold chainEdge chainEdgeCost
  rw [dite_eq_left j.isLt]
  exact allTerms.bind (b:=Fintype.card W+1) (fun D _ ready => D.orAll (chainTerm j u v) ready)

def chainCost (X Y : GridLine) (N : ℕ) : ℕ :=
  let s := Fintype.card (ChainState X Y)
  2 + railCost X Y + windCost X Y N +
    Fintype.card (Fin Y.n × ChainState X Y × ChainState X Y)*chainEdgeCost X Y N +
    Y.n*(s*(2*s+1)) + s + (s+1)

theorem buildChain (X Y : GridLine) (N : ℕ) :
    (Bank.empty (InputCount X Y N)).Grow (chainCost X Y N) (fun B => B.Wire (chainTest X Y N)) := by
  classical
  let C := Bank.empty (InputCount X Y N)
  let S := ChainState X Y
  let U := Fin Y.n × S × S
  have con := (C.constant false).bind (b:=1)
    (q:=fun D => D.Wire (fun _ => false) ∧ D.Wire (fun _ => true)) (by
      intro D _ z
      obtain ⟨E,ex,amount,o⟩ := D.constant true
      exact ⟨E,ex,amount,z.extend ex,o⟩)
  obtain ⟨D,inputs,cD,zero,one⟩ := con
  obtain ⟨E,eE,cE,rails⟩ := buildRails D inputs zero
  obtain ⟨F,eF,cF,winds⟩ := buildWinds E (fun h => eE (inputs h)) (zero.extend eE) (one.extend eE)
  have inputF : C.Ext F := fun h => eF (eE (inputs h))
  have zeroF := (zero.extend eE).extend eF
  obtain ⟨G,eG,cG,edges⟩ := F.collect (chainEdgeCost X Y N)
    (fun (k : U) E => E.Wire (chainEdge k.1.val k.2.1 k.2.2))
    (fun e _ h => h.extend e) (fun E e k =>
      buildChainEdge E (fun h => e (inputF h)) (zeroF.extend e) k.1 k.2.1 k.2.2
        ((rails (k.1.succ,k.2.2.1)).extend (fun h => e (eF h)))
        (fun w => (winds k.1 w).extend e))
  have start (u : S) : G.Wire (chainBase u) := by
    unfold chainBase
    split
    · exact (rails (0,u.1)).extend (fun h => eG (eF h))
    · exact zeroF.extend eG
  obtain ⟨H,eH,cH,scores⟩ := G.buildLayer chainBase chainEdge Y.n start (fun j hj u v => edges (⟨j,hj⟩,u,v))
  obtain ⟨I,eI,cI,finish⟩ := H.collect 1 (fun (u : S) E => E.Wire (chainEnd u))
    (fun e _ h => h.extend e) (fun E e u => Bank.andWire ((scores u).extend e)
      (Bank.literal (fun h => e (eH (eG (inputF h)))) (countIndex u.2)))
  obtain ⟨J,eJ,cJ,result⟩ := I.orAll chainEnd finish
  simp only [Nat.mul_one] at cI
  refine ⟨J,fun h => eJ (eI (eH (eG (inputF h)))),?_,result⟩
  change J.gates.length≤C.gates.length+chainCost X Y N
  dsimp only [U,S] at cG cI
  simp only [chainCost]
  omega

end PNP2772

namespace PNP2772

open PNP2569

private theorem count_le_width (g : GridLine) : g.n ≤ g.width := by
  have bound (i : ℕ) (hi : i ≤ g.n) : i ≤ g.mark i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have rise := g.rising i (by omega)
      have prev := ih (by omega)
      omega
  exact bound g.n le_rfl

set_option maxHeartbeats 1000000 in
theorem budget_bound (X Y : GridLine) (N : ℕ) (size : X.width + Y.width + 2 ≤ N) :
    let s := Fintype.card (RailKey X.width × Fin (countBits X Y))
    let w := Fintype.card (WindState X.n N)
    let edge := w * (sideCost Y.width Y.width + 2) + (w+1)
    2 + railCost X Y + windCost X Y N + (Y.n * (s * s)) * edge +
      Y.n * (s * (2*s+1)) + s + (s+1) ≤ (128*N)^32 := by
  let t := 128*N
  let s := Fintype.card (RailKey X.width × Fin (countBits X Y))
  let w := Fintype.card (WindState X.n N)
  let edge := w * (sideCost Y.width Y.width + 2) + (w+1)
  change 2 + railCost X Y + windCost X Y N + (Y.n*(s*s))*edge +
      Y.n*(s*(2*s+1)) + s + (s+1) ≤ t^32
  have nz : 1 ≤ N := by omega
  have ample : 7 ≤ t := by dsimp [t]; omega
  have scale (a k : ℕ) (ha : a ≤ 128^k) : a*N^k ≤ t^k := by
    simpa only [t,mul_pow] using Nat.mul_le_mul_right (N^k) ha
  have powers {i j : ℕ} (hij : i ≤ j) : t^i ≤ t^j :=
    Nat.pow_le_pow_right (by omega) hij
  have atLeastTwo {i : ℕ} (hi : 1 ≤ i) : 2 ≤ t^i := by
    have ht : 2 ≤ t^1 := by simpa only [pow_one] using (show 2 ≤ t by omega)
    exact ht.trans (powers hi)
  have pairState (a : ℕ) (ha : a+1 ≤ N) : 3*(2*a+1) ≤ 9*N := by omega
  have wm : X.width+1 ≤ N := by omega
  have wh : Y.width+1 ≤ N := by omega
  have xm : X.n+1 ≤ N := by have := count_le_width X; omega
  have yh : Y.n+1 ≤ N := by have := count_le_width Y; omega
  have smallX : X.n ≤ t := by dsimp [t]; omega
  have smallY : Y.n ≤ t := by dsimp [t]; omega
  have smallW : X.width ≤ t := by dsimp [t]; omega
  have smallH : Y.width ≤ t := by dsimp [t]; omega
  have stage : Y.n+1 ≤ t := by dsimp [t]; omega
  have railKey : Fintype.card (RailKey X.width) ≤ 27*N := by
    simp only [RailKey,Fintype.card_prod,Fintype.card_fin]
    have := pairState X.width wm
    omega
  have walk : Fintype.card (WalkState X.width) ≤ 9*N := by
    simp only [WalkState,Counter,Fintype.card_prod,Fintype.card_fin]
    exact pairState _ wm
  have railBound : railCost X Y ≤ t^5 := by
    unfold railCost
    simp only [Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ t*t*(t*(t*t)) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul stage _) (Nat.mul_le_mul smallW _)
        · dsimp [t]; omega
        · apply Nat.mul_le_mul <;> dsimp [t] <;> omega
      _ = _ := by ring
  have onePower (k : ℕ) : 1 ≤ N^k := by
    simpa only [one_pow] using Nat.pow_le_pow_left nz k
  have oneSquare := onePower 2
  have oneCube := onePower 3
  have widthWind : X.n*N ≤ N^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right N (show X.n ≤ N by omega)
  have windRaw : w ≤ 3*N^3 := by
    change Fintype.card (WindState X.n N) ≤ _
    simp only [WindState,Counter,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ N * (3*N^2) := Nat.mul_le_mul xm (by omega)
      _ = _ := by ring
  have winds : w ≤ t^3 := windRaw.trans (scale 3 3 (by decide))
  have windPair : 2*w+1 ≤ t^3 :=
    (show 2*w+1 ≤ 7*N^3 by omega).trans (scale 7 3 (by decide))
  have windNext : w+1 ≤ t^3 := (show w+1 ≤ 2*w+1 by omega).trans windPair
  have option : Fintype.card (Option (WindKey N))+1 ≤ t := by
    simp only [WindKey,Fintype.card_option,Fintype.card_fin]
    dsimp [t]
    omega
  have windEdges : X.n*(w*w)*(Fintype.card (Option (WindKey N))+1) ≤ t^8 := by
    calc
      _ ≤ t*(t^3*t^3)*t := Nat.mul_le_mul (Nat.mul_le_mul smallX (Nat.mul_le_mul winds winds)) option
      _ = _ := by ring
  have windLayer : X.n*(w*(2*w+1)) ≤ t^7 := by
    calc
      _ ≤ t*(t^3*t^3) := Nat.mul_le_mul smallX (Nat.mul_le_mul winds windPair)
      _ = _ := by ring
  have windBound : windCost X Y N ≤ t^10 := by
    have edgeSize : Fintype.card (Fin X.n × WindState X.n N × WindState X.n N) = X.n*(w*w) := by
      simp only [w,Fintype.card_prod,Fintype.card_fin]
    rw [windCost,windStripCost,edgeSize]
    change Y.n*(X.n*(w*w)*(Fintype.card (Option (WindKey N))+1)+X.n*(w*(2*w+1))) ≤ _
    calc
      _ ≤ t*(t^8+t^8) := Nat.mul_le_mul smallY
        (Nat.add_le_add windEdges (windLayer.trans (powers (by decide))))
      _ = 2*t^9 := by ring
      _ ≤ t*t^9 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let c := Fintype.card (SideState Y.width)
  have sideRaw : c ≤ 81*N^2 := by
    change Fintype.card (SideState Y.width) ≤ _
    simp only [SideState,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ (9*N)*(9*N) := Nat.mul_le_mul (pairState _ wh) (pairState _ wh)
      _ = _ := by ring
  have sides : c ≤ t^2 := sideRaw.trans (scale 81 2 (by decide))
  have sidePair : 2*c+1 ≤ t^2 :=
    (show 2*c+1 ≤ 163*N^2 by omega).trans (scale 163 2 (by decide))
  have sideNext : c+1 ≤ t^2 := (show c+1 ≤ 2*c+1 by omega).trans sidePair
  have sideEdges : Y.width*(c*c) ≤ t^5 := by
    calc
      _ ≤ t*(t^2*t^2) := Nat.mul_le_mul smallH (Nat.mul_le_mul sides sides)
      _ = _ := by ring
  have sideLayer : Y.width*(c*(2*c+1)) ≤ t^5 := by
    calc
      _ ≤ t*(t^2*t^2) := Nat.mul_le_mul smallH (Nat.mul_le_mul sides sidePair)
      _ = _ := by ring
  have sideBound : sideCost Y.width Y.width ≤ t^6 := by
    change c + Y.width*(c*c) + Y.width*(c*(2*c+1)) + (c+1) ≤ _
    have s0 := sides.trans (powers (show 2 ≤ 5 by decide))
    have s1 := sideNext.trans (powers (show 2 ≤ 5 by decide))
    calc
      _ ≤ 4*t^5 := by omega
      _ ≤ t*t^5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have sideAnd : sideCost Y.width Y.width+2 ≤ t^7 := by
    calc
      _ ≤ 2*t^6 := by have := atLeastTwo (show 1 ≤ 6 by decide); omega
      _ ≤ t*t^6 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have edgeBound : edge ≤ t^11 := by
    have terms : w*(sideCost Y.width Y.width+2) ≤ t^10 := by
      calc
        _ ≤ t^3*t^7 := Nat.mul_le_mul winds sideAnd
        _ = _ := by ring
    change w*(sideCost Y.width Y.width+2)+(w+1) ≤ _
    calc
      _ ≤ 2*t^10 := by have := windNext.trans (powers (show 3≤10 by decide)); omega
      _ ≤ t*t^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have countBound : countBits X Y ≤ N^2 := by
    calc
      _ ≤ (X.n+1)*(Y.n+1) := by simp only [countBits,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
      _ ≤ N*N := Nat.mul_le_mul xm yh
      _ = _ := by ring
  have chainRaw : s ≤ 27*N^3 := by
    change Fintype.card (RailKey X.width × Fin (countBits X Y)) ≤ _
    have stateSize : Fintype.card (RailKey X.width × Fin (countBits X Y)) =
        Fintype.card (RailKey X.width) * countBits X Y := by
      simp only [Fintype.card_prod,Fintype.card_fin]
    rw [stateSize]
    calc
      _ ≤ (27*N)*N^2 := Nat.mul_le_mul railKey countBound
      _ = _ := by ring
  have states : s ≤ t^3 := chainRaw.trans (scale 27 3 (by decide))
  have chainPair : 2*s+1 ≤ t^3 :=
    (show 2*s+1 ≤ 55*N^3 by omega).trans (scale 55 3 (by decide))
  have chainNext : s+1 ≤ t^3 := (show s+1 ≤ 2*s+1 by omega).trans chainPair
  have chainEdges : (Y.n*(s*s))*edge ≤ t^18 := by
    calc
      _ ≤ (t*(t^3*t^3))*t^11 := Nat.mul_le_mul
        (Nat.mul_le_mul smallY (Nat.mul_le_mul states states)) edgeBound
      _ = _ := by ring
  have chainLayer : Y.n*(s*(2*s+1)) ≤ t^7 := by
    calc
      _ ≤ t*(t^3*t^3) := Nat.mul_le_mul smallY (Nat.mul_le_mul states chainPair)
      _ = _ := by ring
  have c0 := atLeastTwo (show 1 ≤ 18 by decide)
  have c1 := railBound.trans (powers (show 5 ≤ 18 by decide))
  have c2 := windBound.trans (powers (show 10 ≤ 18 by decide))
  have c4 := chainLayer.trans (powers (show 7 ≤ 18 by decide))
  have c5 := states.trans (powers (show 3 ≤ 18 by decide))
  have c6 := chainNext.trans (powers (show 3 ≤ 18 by decide))
  calc
    _ ≤ 7*t^18 := by omega
    _ ≤ t*t^18 := Nat.mul_le_mul_right _ ample
    _ = t^19 := by ring
    _ ≤ _ := powers (by decide)

theorem chainCost_bound (X Y : GridLine) (N : ℕ) (size : X.width + Y.width + 2 ≤ N) :
    chainCost X Y N ≤ (128*N)^32 := by
  simpa only [chainCost,chainEdgeCost,ChainState,Fintype.card_prod,Fintype.card_fin]
    using budget_bound X Y N size

end PNP2772

namespace PNP2772

open PNP2569
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev problemSize (X Y : GridLine) : ℕ := X.width+Y.width+2

def HasChainCircuit (X Y : GridLine) : Prop :=
  let N := problemSize X Y
  ∃ G : Circuit,
    Monotone2 G ∧ ReadsBack (InputCount X Y N) G ∧
    G.size≤(128*N)^32 ∧ G.output<InputCount X Y N+G.size ∧
    ∀ (A : RailMenu X Y) (L R : SideMenu Y) (P : Cell X Y→Bool)
      (M : Cell X Y→WindKey N→Bool) (K : Fin (countBits X Y)→Bool),
      G.eval (List.ofFn (encode A L R P M K))=true ↔ ChainSpecs A L R P M K

theorem chain_circuit_of_bank (X Y : GridLine) {b : ℕ}
    {signal : BitFn (InputCount X Y (problemSize X Y))}
    (grown : (Bank.empty (InputCount X Y (problemSize X Y))).Grow b (fun B => B.Wire signal))
    (budget : b≤(128*problemSize X Y)^32)
    (spec : ∀ (A : RailMenu X Y) (L R : SideMenu Y) (P : Cell X Y→Bool)
      (M : Cell X Y→WindKey (problemSize X Y)→Bool) (K : Fin (countBits X Y)→Bool),
      signal (encode A L R P M K)=true ↔ ChainSpecs A L R P M K) : HasChainCircuit X Y := by
  obtain ⟨B,_,cost,d,i,ok,depth,value⟩ := grown
  have cost' : B.gates.length≤ b := by simpa only [Bank.empty,List.length_nil,Nat.zero_add] using cost
  refine ⟨⟨B.gates,i⟩,B.mono,B.back,cost'.trans budget,ok,?_⟩
  intro A L R P M K
  change B.val i (encode A L R P M K)=true ↔ ChainSpecs A L R P M K
  rw [value]
  exact spec A L R P M K

theorem normalize_ite {α : Sort u} {p : Prop} [d : Decidable p] (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

end PNP2772

namespace PNP2772

open PNP2569

theorem hasChainCircuit (X Y : GridLine) : HasChainCircuit X Y :=
  chain_circuit_of_bank X Y (buildChain X Y (problemSize X Y))
    (chainCost_bound X Y (problemSize X Y) le_rfl)
    (fun A L R P M K => chainTest_spec (X := X) (Y := Y) (N := problemSize X Y) A L R P M K)

end PNP2772

end PEqualNP.Outside.L_lib_2772

open PEqualNP.Outside.L_lib_2772 PEqualNP.Outside.L_lib_2772.PNP2569 PEqualNP.Outside.L_lib_2772.PNP2772 in
set_option maxHeartbeats 2200000 in
theorem PEqualNP.Outside.L_lib_2772 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let N := W+H+2
  let J := Fin (2*N+1)
  let inputs := 3*((h+1)*(W+1)+2*(H+1))+m*h*(2*N+2)+(m*h+1)+2
  ∃ G : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 G ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs G ∧
    G.size ≤ (128*N)^32 ∧ G.output < inputs+G.size ∧
    ∀ (A : Fin (h+1) → Fin (W+1) → Fin 3 → Bool) (L R : Fin (H+1) → Fin 3 → Bool)
      (P : I → Bool) (M : I → J → Bool) (K : Fin (m*h+1) → Bool),
      let rails := (List.ofFn (fun j => (List.ofFn (fun x => List.ofFn (A j x))).flatten)).flatten
      let left := (List.ofFn (fun y => List.ofFn (L y))).flatten
      let right := (List.ofFn (fun y => List.ofFn (R y))).flatten
      let opts := (List.ofFn (fun i : Fin m =>
        (List.ofFn (fun j : Fin h => P (i,j) :: List.ofFn (M (i,j)))).flatten)).flatten
      let wires := G.wires (rails ++ left ++ right ++ opts ++ List.ofFn K ++ [false,true])
      let side := fun (D : Fin (H+1) → Fin 3 → Bool) (j : Nat) (v : Nat → Fin 3) =>
        (∀ y < rows j, v y ≠ v (y+1)) ∧ ∀ y : Fin (H+1), Y j ≤ y.val →
          y.val ≤ Y (j+1) → D y (v (y.val-Y j)) = true
      let net := fun (j : Nat) (v : Nat → Fin 3) =>
        ∑ y ∈ Finset.range (rows j), step (v y) (v (y+1))
      (∃ cap : I → Nat, (∀ z : I, ∀ e : J, M z e = true → ((e.val : Int)-(N : Int)).natAbs ≤ cap z) ∧
        ∀ j : Fin h, ∀ u v : Nat → Fin 3, side L j.val u → side R j.val v →
          2*W+(net j.val u+net j.val v).natAbs+6*(∑ i : Fin m, cap (i,j)) ≤ 2*rows j.val) →
      (wires.getD G.output false = true ↔ ∃ (S : Finset I) (k : I → J) (f : C),
        good S ∧ legal S f ∧ (∀ j : Fin (h+1), ∀ x : Fin (W+1), A j x (f x.val (Y j.val)) = true) ∧
        (∀ y : Fin (H+1), L y (f 0 y.val) = true ∧ R y (f W y.val) = true) ∧
        (∀ z : I, (z ∉ S → P z = true) ∧ (z ∈ S → M z (k z) = true ∧
          curl f z = 6*(((k z).val : Int) - (N : Int)))) ∧
        ∃ count : Fin (m*h+1), count.val = S.card ∧ K count = true)) := by
  intro m h hx hy X Y xzero yzero xInc yInc W H cols rows I good mesh C step east north curl legal N J inputs
  classical
  let gx : GridLine := ⟨m,X,xzero,xInc⟩
  let gy : GridLine := ⟨h,Y,yzero,yInc⟩
  obtain ⟨G,mono,reads,cost,out,spec⟩ := hasChainCircuit gx gy
  have count_eq : InputCount gx gy N=inputs := inputCount gx gy N
  have xadd (i : Fin m) : X i.val+(X (i.val+1)-X i.val)=X (i.val+1) :=
    Nat.add_sub_of_le (xInc i.val i.isLt).le
  have yadd (j : Fin h) : Y j.val+(Y (j.val+1)-Y j.val)=Y (j.val+1) :=
    Nat.add_sub_of_le (yInc j.val j.isLt).le
  have east_eq (f : C) (x y n : ℕ) : east f x y n=PNP2569.east f x y n := by
    simp only [east,PNP2569.east,path,step,PNP2569.step,normalize_ite]
  have north_eq (f : C) (x y n : ℕ) : north f x y n=PNP2569.north f x y n := by
    simp only [north,PNP2569.north,path,step,PNP2569.step,normalize_ite]
  have curl_eq (f : C) (z : I) : curl f z=GlobalCurl gx gy f z := by
    simp only [curl,GlobalCurl,circ,east_eq,north_eq,gx,gy,cols,rows,xadd,yadd]
  refine ⟨G,mono,?_,cost,?_,?_⟩
  · rw [←count_eq]
    exact reads
  · rw [←count_eq]
    exact out
  intro A L R P M K rails left right opts wires side net promise
  have net_eq (j : ℕ) (v : ℕ→Fin 3) : net j v=path v 0 (rows j) := by
    simp only [net,path,step,PNP2569.step,Nat.zero_add,normalize_ite]
  have normPromise : TallPromise gx gy L R M := by
    obtain ⟨cap,limit,height⟩ := promise
    refine ⟨cap,limit,?_⟩
    intro j l r hl hr
    have bound := height j l r hl hr
    simpa only [net_eq] using bound
  have inputEq : rails++left++right++opts++List.ofFn K++[false,true]
      =List.ofFn (encode (X:=gx) (Y:=gy) (N:=N) A L R P M K) :=
    (encode_list (X:=gx) (Y:=gy) (N:=N) A L R P M K).symm
  change (G.wires (rails++left++right++opts++List.ofFn K++[false,true])).getD G.output false=true ↔ _
  rw [inputEq]
  refine (spec A L R P M K).trans ((model_iff hy normPromise).symm.trans ?_)
  unfold Solution
  apply exists_congr
  intro S
  apply exists_congr
  intro k
  apply exists_congr
  intro f
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ?_ Iff.rfl))))
  apply forall_congr'
  intro z
  refine and_congr Iff.rfl ?_
  apply imp_congr_right
  intro present
  exact and_congr Iff.rfl (iff_of_eq (congrArg (fun a : ℤ => a=6*signed (k z)) (curl_eq f z).symm))
