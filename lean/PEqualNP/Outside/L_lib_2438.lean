import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace PEqualNP.Outside.L_lib_2438_aux.Mesh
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

def mesh (p b x y : ℕ) := x%p≤b ∨ y%p≤b
def legal (D p b : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, mesh p b x y →
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w≤D) (by' : y+h≤D)
    (cells : ∀ i≤w, ∀ j≤h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
  have unit (i j : ℕ) (hi : i<w) (hj : j<h) : circ f (x+i) (y+j) 1 1=0 := by
    have c00:=cells i (by omega) j (by omega)
    have c10:=cells (i+1) (by omega) j (by omega)
    have c01:=cells i (by omega) (j+1) (by omega)
    have c11:=cells (i+1) (by omega) (j+1) (by omega)
    simp only [← Nat.add_assoc] at c10 c01 c11
    have a:=law (x+i) (by omega) (y+j) (by omega) c00
    have d:=law (x+i) (by omega) (y+j+1) (by omega) c01
    have b':=law (x+i+1) (by omega) (y+j) (by omega) c10
    simpa [circ,east,north,path] using square _ _ _ _ (a.1 (by omega) c10)
      (b'.2 (by omega) c11) (d.1 (by omega) c11) (a.2 (by omega) c01)
  calc
    circ f x y w h = ∑ i ∈ range w, circ f (x+i) y 1 h := by simpa using tiledX f x y 1 h w
    _ = 0 := by
      apply sum_eq_zero
      intro i hi
      calc
        circ f (x+i) y 1 h = ∑ j ∈ range h, circ f (x+i) (y+j) 1 1 := by
          simpa using tiledY f (x+i) y 1 1 h
        _ = 0 := sum_eq_zero (fun j hj => unit i j (mem_range.mp hi) (mem_range.mp hj))

theorem xstrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {i y h : ℕ} (bx : i*p+b≤D) (by' : y+h≤D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w≤D) (by' : j*p+b≤D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p≤D) (by' : j*p+p≤D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ)≤path v x n ∧ path v x n≤n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [show n+1=n+1 by rfl,path_add]
    have h : path v (x+n) 1=-1 ∨ path v (x+n) 1=1 := by
      simp only [path,sum_range_one,Nat.add_zero,step]
      split <;> simp
    push_cast
    omega

theorem affine_path (v : ℕ → Fin 3) (o x n : ℕ)
    (aff : ∀ i≤n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p≤s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1≤s by omega)
  rw [Nat.succ_mul] at h
  omega

theorem row_sum {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) {j : ℕ} (hj : j<s) :
    circ f 0 (j*p) (s*p+b) p =
      ∑ i : Fin s, circ f (i.val*p+b) (j*p+b) l l := by
  rw [splitX,tiledX]
  simp only [Nat.zero_add]
  rw [xstrip law bp (by omega) (dim_bound p b hj),add_zero,
    Fin.sum_univ_eq_sum_range (fun i => circ f (i*p+b) (j*p+b) l l) s]
  apply sum_congr rfl
  intro i hi
  exact coarse law bp hp (dim_bound p b (mem_range.mp hi)) (dim_bound p b hj)

theorem east_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x+n≤D) (by' : y≤D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x≤D) (by' : y+n≤D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h≤D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h≤D) :
    circ f 0 y D h=east f 0 y D-east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add]
  rw [north_rim pin (le_refl _) bound (Or.inr rfl),north_rim pin (Nat.zero_le _) bound (Or.inl rfl)]
  ring

theorem suffix_max (v : ℕ→Fin 3) (n w : ℕ) (full : path v 0 (n+w)=((n+w : ℕ):ℤ)) :
    path v n w=w := by
  rw [path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n w
  omega

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n≤D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0≤mark q ∧ mark q≤1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a≤b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y≤b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y≤b <;> simp_all <;> omega

theorem mark_mul (P Q : Prop) : mark P*mark Q=mark (P∧Q) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h,h']

structure Route where
  start : ℕ
  bend : ℕ
  stop : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def Route.potential (r : Route) (x y : ℕ) : ℤ :=
  mark (r.start<x)*mark (r.hi<y) + mark (r.bend<x)*(mark (r.lo<y)-mark (r.hi<y)) -
    mark (r.stop<x)*mark (r.lo<y)
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y≤r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x≤r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x≤r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo≤r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start≤r.bend) (b : r.bend≤r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start<x)*mark (sy≤y)-mark (stop<x)*mark (ey≤y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy≤y)-mark (x=stop)*mark (ey≤y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x≤stop ∧ stop<x+w)*mark (y<ey ∧ ey≤y+h) -
    mark (x≤start ∧ start<x+w)*mark (y<sy ∧ sy≤y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x≤a ∧ a<x+w) := by
    by_cases left : x≤a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a≤y+h)-mark (a≤y)=mark (y<a ∧ a≤y+h) := by
    by_cases low : y<a <;> by_cases high : a≤y+h <;> by_cases lower : a≤y <;> simp_all <;> omega
  simp only [cutValue,←hor,←ver]
  ring

noncomputable def modColor (h : ℤ) : Fin 3 := ⟨(h%3).toNat,by omega⟩
theorem modColor_shift (h z : ℤ) : modColor (h+3*z)=modColor h := by
  apply Fin.ext; simp only [modColor]; omega

theorem color_step {a b : ℤ} (valid : b-a=1 ∨ b-a= -1) :
    modColor a≠modColor b ∧ step (modColor a) (modColor b)=b-a := by
  constructor
  · intro eq
    have v:=congrArg Fin.val eq
    simp only [modColor] at v
    omega
  · unfold step
    split <;> simp only [modColor] at * <;> omega

theorem integral {v : ℕ→Fin 3} {P : ℕ→ℤ} (x w : ℕ)
    (edges : ∀ i<w, step (v (x+i)) (v (x+i+1))=P (x+i+1)-P (x+i)) :
    path v x w=P (x+w)-P x := by
  calc
    _ = ∑ i ∈ range w, (P (x+i+1)-P (x+i)) := sum_congr rfl (fun i hi => edges i (mem_range.mp hi))
    _ = _ := by simpa [Nat.add_assoc] using sum_range_sub (fun i => P (x+i)) w

theorem unique_load {T : Type} [Fintype T] (occupied : T→Prop)
    (uniq : ∀ i j, occupied i → occupied j → i=j) : (∑ i, mark (occupied i))=0 ∨
      (∑ i, mark (occupied i))=1 := by
  classical
  by_cases ex : ∃ i, occupied i
  · obtain ⟨i,hi⟩:=ex
    right
    rw [sum_eq_single i,mark_true _ hi]
    · intro j hj ne
      exact mark_false _ (fun h => ne (uniq _ _ h hi))
    · simp
  · exact Or.inl (sum_eq_zero (fun i _ => mark_false _ (fun h => ex ⟨i,h⟩)))

theorem block_index {a c p x : ℕ} (ax : a*p≤x) (xa : x<a*p+p) (cx : c*p≤x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1≤c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1≤a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b≤t) (hi : t<a*p+p) (gap : y%p≤b) :
    (t<y) ↔ a*p+p≤y := by
  constructor
  · intro above
    by_contra h
    have := rem_interior (a:=a) (p:=p) (b:=b) (x:=y) (by omega) (by omega)
    omega
  · omega

theorem vertical_gap {a j p b x : ℕ} (bp : b+1<p) (low : j*p+b<x) (high : x<j*p+p)
    (legal' : mesh p b x (a*p+b+1)) : False := by
  have remx:=rem_interior low high
  have remy : (a*p+b+1)%p=b+1 := by
    rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt bp]
  rcases legal' with h|h <;> omega

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

end PEqualNP.Outside.L_lib_2438_aux.Mesh

namespace PEqualNP.Outside.L_lib_2438_aux.Mesh.General
open Finset

abbrev UnitAt {s : ℕ} (d : Cell s→ℕ) := (h : Cell s) × Fin (d h)
abbrev Ticket {s : ℕ} (d : Cell s→ℕ) := UnitAt d × Fin 3
abbrev dest {s : ℕ} {d : Cell s→ℕ} (u : Ticket d) : Cell s := u.1.1

theorem count_units {s : ℕ} (d : Cell s→ℕ) : Fintype.card (UnitAt d)=∑ h, d h := by
  simp [UnitAt,Fintype.card_sigma]

def xbase {s : ℕ} (p : ℕ) (a : Cell s) := a.1.val*p
def ybase {s : ℕ} (p : ℕ) (a : Cell s) := a.2.val*p
def beginX {s : ℕ} (p b : ℕ) (a : Cell s) := xbase p a+b
def finishX {s : ℕ} (p : ℕ) (a : Cell s) := xbase p a+p-1
def ceilingY {s : ℕ} (p : ℕ) (a : Cell s) := ybase p a+p

theorem three {T : Type} [Fintype T] (g : T→ℤ) : (∑ u : T × Fin 3, g u.1)=3*∑ i, g i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by simp)

noncomputable def jump {s : ℕ} (p b : ℕ) (a t : Cell s) (x y : ℕ) :=
  cutValue (beginX p b a) (finishX p t) (ceilingY p a) (ceilingY p t) x y

def possible {s : ℕ} (b l : ℕ) (w : Cell s→ℤ) :=
  let p:=b+l
  let D:=s*p+b
  ∃ f : Coloring, legal D p b f ∧ rim D f ∧
    ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*w h

end PEqualNP.Outside.L_lib_2438_aux.Mesh.General

namespace PEqualNP.Outside.L_lib_2438_aux.Mesh.Several
open Finset General

theorem conservation {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∑ q, w q=0 := by
  let D:=s*p+b
  have zero : circ f 0 0 D D=0 := by
    rw [full_run pin (by omega),Nat.zero_add,
      east_rim pin (by omega) (by omega) (Or.inl rfl),
      east_rim pin (by omega) (le_refl D) (Or.inr rfl),sub_self]
  have split : circ f 0 0 D D=circ f 0 0 D (s*p)+circ f 0 (s*p) D b := by
    simpa only [Nat.zero_add] using splitY f 0 0 D (s*p) b
  rw [split,ystrip law bp (by omega) (le_refl D),add_zero,tiledY] at zero
  simp only [Nat.zero_add] at zero
  rw [← Fin.sum_univ_eq_sum_range (fun j => circ f 0 (j*p) D p) s] at zero
  have charge (j : Fin s) : circ f 0 (j.val*p) D p = 6*∑ i : Fin s, w (i,j) := by
    rw [row_sum law bp hp j.isLt,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => winds (i,j))
  simp_rw [charge] at zero
  rw [← Finset.mul_sum,Finset.sum_comm] at zero
  rw [Fintype.sum_prod_type]
  omega

theorem individual {s p b l : ℕ} {f : Coloring} {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∀ q, 3*(w q).natAbs≤2*l := by
  intro q
  let x:=q.1.val*p+b
  let y:=q.2.val*p+b
  have e:=path_bounds (fun i => f i y) x l
  have n:=path_bounds (f (x+l)) y l
  have t:=path_bounds (fun i => f i (y+l)) x l
  have v:=path_bounds (f x) y l
  have h:=winds q
  change path (fun i => f i y) x l+path (f (x+l)) y l-path (fun i => f i (y+l)) x l-path (f x) y l=6*w q at h
  have bound : 3*|w q|≤2*(l:ℤ) := by
    rcases le_total 0 (w q) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_nonpos neg]; omega
  zify
  simpa only [Int.natCast_natAbs] using bound

theorem prefix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (left : F 0=0) (pos : ∀ i≤n, 0≤F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0≤G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i≤n, 0≤F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0≤G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1≤h.1 ∧ h.2≤a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h)≤0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0≤U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0≤R i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have total : east f 0 (s*p) D=D := by
    have move:=row_transport pin (y:=s*p) (h:=b) (le_refl D) (ystrip law bp (by omega) (le_refl D))
    exact move.trans (east_rim pin (by omega) (le_refl D) (Or.inr rfl))
  have ut (i : Fin s) : U i.val s=0 := by
    have upto:=prefix_max (fun x => f x (s*p)) (n:=i.val*p+p) (dim_bound p b i.isLt) total
    have atseg:=suffix_max (fun x => f x (s*p)) (i.val*p) p upto
    exact sub_eq_zero.mpr atseg.symm
  have rt (j : Fin s) : R 0 j.val=0 := by
    have side:=north_rim pin (x:=0) (y:=j.val*p) (n:=p) (by omega) (dim_bound p b j.isLt) (Or.inl rfl)
    simpa [R] using sub_eq_zero.mpr side.symm
  have balance (i j : Fin s) : 6*w (i,j) =
      (U i.val (j.val+1)-U i.val j.val)+(R i.val j.val-R (i.val+1) j.val) := by
    rw [←winds (i,j),←coarse law bp hp (dim_bound p b i.isLt) (dim_bound p b j.isLt)]
    simp only [U,R,circ,Nat.succ_mul]
    ring
  let hd:=fun (i j : Fin s) => if (i,j)∈I then U i.val (j.val+1)-U i.val j.val else 0
  let vd:=fun (i j : Fin s) => if (i,j)∈I then R i.val j.val-R (i.val+1) j.val else 0
  have rows (j : Fin s) : (∑ i : Fin s, vd i j)≤0 := by
    let yes:=fun t : ℕ => ∃ i : Fin s, i.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes (t+1) → yes t := by
      rintro ⟨i,eq,inside⟩
      refine ⟨⟨t,lt⟩,rfl,closed _ inside _ ⟨?_,le_refl _⟩⟩
      change t ≤ i.val; omega
    have bound:=prefix_flux s (fun t => R t j.val) yes (rt j) (fun t _ => rn t _) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then R t j.val-R (t+1) j.val else 0) s] at bound
    have eq (i : Fin s) : yes i.val ↔ (i,j)∈I := by
      constructor
      · rintro ⟨h,e,inside⟩
        exact Fin.ext e ▸ inside
      · intro inside; exact ⟨i,rfl,inside⟩
    simpa only [eq,vd] using bound
  have cols (i : Fin s) : (∑ j : Fin s, hd i j)≤0 := by
    let yes:=fun t : ℕ => t=s ∨ ∃ j : Fin s, j.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1<s := by omega
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val≤t+1; omega⟩⟩
    have bound:=suffix_flux s (U i.val) yes (ut i) (fun t _ => un _ t) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then U i.val (t+1)-U i.val t else 0) s] at bound
    have eq (j : Fin s) : yes j.val ↔ (i,j)∈I := by
      constructor
      · rintro (eq|⟨h,e,inside⟩)
        · exact False.elim (j.isLt.ne eq)
        · exact Fin.ext e ▸ inside
      · intro inside; exact Or.inr ⟨j,rfl,inside⟩
    simpa only [eq,hd] using bound
  have each (i j : Fin s) : (if (i,j)∈I then 6*w (i,j) else 0)=hd i j+vd i j := by
    by_cases h : (i,j)∈I <;> simp [h,hd,vd,balance]
  have full : (∑ h∈I, 6*w h)≤0 := by
    have filtered : univ.filter (fun h : Cell s => h∈I)=I := by ext; simp
    calc
      _ = ∑ h : Cell s, if h∈I then 6*w h else 0 := by rw [←sum_filter,filtered]
      _ = (∑ i : Fin s, ∑ j : Fin s, hd i j)+(∑ j : Fin s, ∑ i : Fin s, vd i j) := by
        rw [Fintype.sum_prod_type]
        simp_rw [each,sum_add_distrib]
        rw [sum_comm (f:=vd)]
      _ ≤ 0 := add_nonpos (sum_nonpos (fun i _ => cols i)) (sum_nonpos (fun j _ => rows j))
  rw [←Finset.mul_sum] at full
  omega

def plus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (w q).toNat
def minus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (-(w q)).toNat
theorem difference {s : ℕ} (w : Cell s→ℤ) (q : Cell s) : w q=(plus w q:ℤ)-(minus w q:ℤ) := by
  unfold plus minus; omega

theorem copies_in {s : ℕ} (d : Cell s→ℕ) (I : Finset (Cell s)) :
    (univ.filter (fun v : UnitAt d => v.1∈I)).card=∑ h∈I,d h := by
  rw [Finset.card_filter,Fintype.sum_sigma]
  change (∑ h : Cell s, ∑ _ : Fin (d h), if h∈I then 1 else 0)=∑ h∈I,d h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have each (h : Cell s) : d h*(if h∈I then 1 else 0)=if h∈I then d h else 0 := by
    by_cases mem : h∈I <;> simp [mem]
  simp_rw [each]
  rw [←sum_filter]
  congr 1
  ext; simp

theorem matching {s : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    ∃ e : UnitAt (plus w) ≃ UnitAt (minus w), ∀ v, Before (e v).1 v.1 := by
  classical
  let choices:=fun v : UnitAt (plus w) => univ.filter (fun u : UnitAt (minus w) => Before u.1 v.1)
  have hall (S : Finset (UnitAt (plus w))) : S.card≤(S.biUnion choices).card := by
    let I:=univ.filter (fun q : Cell s => ∃ v∈S, Before q v.1)
    have mem (h : Cell s) : h∈I ↔ ∃ v∈S, Before h v.1 := by simp [I]
    have closed : ∀ h∈I, ∀ a, Before a h → a∈I := by
      intro h hh a prior
      obtain ⟨v,hv,prev⟩:=(mem h).mp hh
      exact (mem a).mpr ⟨v,hv,prior.1.trans prev.1,prev.2.trans prior.2⟩
    have le:=cuts I closed
    have when (h : Cell s) (hh : h∈I) : w h=(plus w h:ℤ)-(minus w h:ℤ) := difference w h
    rw [sum_congr rfl when,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at le
    have num : (∑ q∈I,plus w q)≤∑ q∈I,minus w q := by omega
    have left : S⊆univ.filter (fun v : UnitAt (plus w) => v.1∈I) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem _).mpr ⟨v,hv,le_refl _,le_refl _⟩⟩
    have right : S.biUnion choices=univ.filter (fun u : UnitAt (minus w) => u.1∈I) := by
      ext u
      simp [choices,mem]
    rw [right,copies_in]
    exact (card_le_card left).trans ((copies_in (plus w) I) ▸ num)
  obtain ⟨f,inj,valid⟩:=(all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have equal : Fintype.card (UnitAt (plus w))=Fintype.card (UnitAt (minus w)) := by
    rw [count_units,count_units]
    have sum:=Finset.sum_congr (s₁:=univ) rfl (fun h _ => difference w h)
    rw [total,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at sum
    omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,equal⟩
  exact ⟨Equiv.ofBijective f bij,fun v => (mem_filter.mp (valid v)).2⟩

theorem pair_split {G T : Type} [Fintype G] [Fintype T]
    (left right : T→G × Fin 2) (li : Function.Injective left) (ri : Function.Injective right) :
    ∃ useE : T→Bool,
      (∀ u v, useE u=useE v → (left u).1=(left v).1 → u=v) ∧
      (∀ u v, useE u=useE v → (right u).1=(right v).1 → u=v) := by
  classical
  obtain ⟨π,extends'⟩:=Equiv.Perm.exists_extending_pair left right li ri
  let nb:=fun g : G => univ.image (fun t : Fin 2 => (π (g,t)).1)
  have hall (A : Finset G) : A.card≤(A.biUnion nb).card := by
    have incl : (A ×ˢ (univ : Finset (Fin 2))).image π ⊆ A.biUnion nb ×ˢ univ := by
      intro x hx
      obtain ⟨⟨g,t⟩,src,rfl⟩:=mem_image.mp hx
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨g,(mem_product.mp src).1,mem_image_of_mem _ (mem_univ t)⟩,mem_univ _⟩
    have sz:=card_le_card incl
    rw [card_image_of_injective _ π.injective] at sz
    simp only [card_product,card_univ,Fintype.card_fin] at sz
    omega
  obtain ⟨f,fi,neighbor⟩:=(all_card_le_biUnion_card_iff_existsInjective' nb).mp hall
  have surj:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩).2
  have exists_slot (g : G) : ∃ t : Fin 2, (π (g,t)).1=f g := by
    obtain ⟨t,_,e⟩:=mem_image.mp (neighbor g)
    exact ⟨t,e⟩
  choose pick hp using exists_slot
  let chosen:=fun x : G × Fin 2 => x.2=pick x.1
  have assigned (x : G × Fin 2) (h : chosen x) : (π x).1=f x.1 := by
    rcases x with ⟨g,t⟩
    change t=pick g at h
    subst t; exact hp g
  have left_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : x.1=y.1) : x=y := by
    apply Prod.ext group
    by_cases hx : chosen x
    · exact hx.trans ((congrArg pick group).trans (same.mp hx).symm)
    · have hy:=mt same.mpr hx
      change x.2≠pick x.1 at hx
      change y.2≠pick y.1 at hy
      rw [group] at hx
      have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
      exact dis _ _ _ hx hy
  have right_pos (x y : G × Fin 2) (hx : chosen x) (hy : chosen y) (group : (π x).1=(π y).1) : x=y := by
    exact left_unique _ _ (iff_of_true hx hy) (fi ((assigned x hx).symm.trans (group.trans (assigned y hy))))
  have right_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : (π x).1=(π y).1) : x=y := by
    by_cases hx : chosen x
    · exact right_pos _ _ hx (same.mp hx) group
    have hy:=mt same.mpr hx
    obtain ⟨g,eg⟩:=surj (π x).1
    let z: G × Fin 2 := (g,pick g)
    have hz : chosen z := rfl
    have center : (π z).1=(π x).1 := (hp g).trans eg
    have other (q : G × Fin 2) (no : ¬chosen q) (key : (π z).1=(π q).1) : (π q).2≠(π z).2 := by
      intro e
      have eq:=π.injective (Prod.ext key.symm e)
      exact no (eq ▸ hz)
    have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
    exact π.injective (Prod.ext group (dis _ _ _ (other x hx center) (other y hy (center.trans group))))
  refine ⟨fun t => decide (chosen (left t)),?_,?_⟩
  · intro u v eq gr
    exact li (left_unique _ _ (by simpa using eq) gr)
  · intro u v eq gr
    exact li (right_unique _ _ (by simpa using eq) (by simpa only [extends'] using gr))

abbrev Jobs {s : ℕ} (w : Cell s→ℤ) := UnitAt (plus w)
abbrev Threads {s : ℕ} (w : Cell s→ℤ) := Jobs w × Fin 3
abbrev Group (s l : ℕ) := Cell s × Fin l
def Separate {s : ℕ} (w : Cell s→ℤ) :=
  ∀ a h : Cell s, w a≠0 → w h≠0 → a≠h → a.1≠h.1 ∧ a.2≠h.2

def ticket_no {s : ℕ} {d : Cell s→ℕ} (t : Ticket d) := 3*t.1.2.val+t.2.val
def port {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) (t : Ticket d) : Group s l × Fin 2 :=
  ((t.1.1,⟨ticket_no t/2,by have h:=cap t.1.1; have a:=t.1.2.isLt; have b:=t.2.isLt; unfold ticket_no; omega⟩),
    ⟨ticket_no t%2,Nat.mod_lt _ (by decide)⟩)

theorem port_inj {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) : Function.Injective (port cap) := by
  rintro ⟨⟨h,i⟩,t⟩ ⟨⟨j,k⟩,v⟩ eq
  have same:=congrArg (fun x : Group s l × Fin 2 => x.1.1) eq
  change h=j at same
  subst j
  have a:=congrArg (fun x : Group s l × Fin 2 => x.1.2.val) eq
  have b:=congrArg (fun x : Group s l × Fin 2 => x.2.val) eq
  simp only [port,ticket_no] at a b
  have ti:=t.isLt
  have vi:=v.isLt
  have ik : i=k := Fin.ext (by omega)
  have tv : t=v := Fin.ext (by omega)
  subst k; subst v; rfl

structure Network {s : ℕ} (w : Cell s→ℤ) (l : ℕ) where
  assign : Jobs w ≃ UnitAt (minus w)
  direction : Threads w→Bool
  laneS : Threads w→Fin l
  laneT : Threads w→Fin l
  ahead : ∀ j, Before (assign j).1 j.1
  source_unique : ∀ u v, direction u=direction v → (assign u.1).1=(assign v.1).1 → laneS u=laneS v → u=v
  sink_unique : ∀ u v, direction u=direction v → u.1.1=v.1.1 → laneT u=laneT v → u=v

theorem network_exists {s l : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cap : ∀ h,3*(w h).natAbs≤2*l)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    Nonempty (Network w l) := by
  classical
  obtain ⟨e,he⟩:=matching w total cuts
  have split_cap (q : Cell s) : 3*plus w q≤2*l ∧ 3*minus w q≤2*l := by
    have h:=cap q
    unfold plus minus
    cases z : w q with
    | ofNat n => simpa [z] using h
    | negSucc n => simpa [z] using h
  let move : Threads w ≃ Ticket (minus w) := e.prodCongr (Equiv.refl _)
  let L:=fun t : Threads w => port (fun q => (split_cap q).2) (move t)
  let R:=fun t : Threads w => port (fun q => (split_cap q).1) t
  have li : Function.Injective L := (port_inj _).comp move.injective
  have ri : Function.Injective R := port_inj _
  obtain ⟨dir,u,v⟩:=pair_split L R li ri
  exact ⟨⟨e,dir,fun t => (L t).1.2,fun t => (R t).1.2,he,
    fun i j eq same lane => u i j eq (Prod.ext same lane),
    fun i j eq same lane => v i j eq (Prod.ext same lane)⟩⟩

abbrev src {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) := (net.assign j).1
abbrev dst {s : ℕ} {w : Cell s→ℤ} (j : Jobs w) := j.1

theorem signs {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) :
    w (src net j)<0 ∧ 0<w (dst j) := by
  have x:=(net.assign j).2.isLt
  have y:=j.2.isLt
  change _ < (-(w (src net j))).toNat at x
  change _ < (w (dst j)).toNat at y
  omega

theorem strict_order {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (j : Jobs w) :
    (src net j).1.val<(dst j).1.val ∧ (dst j).2.val<(src net j).2.val := by
  obtain ⟨neg,pos⟩:=signs net j
  have diff : src net j≠dst j := by intro eq; rw [eq] at neg; omega
  obtain ⟨x,y⟩:=sep _ _ neg.ne pos.ne' diff
  obtain ⟨x',y'⟩:=net.ahead j
  exact ⟨lt_of_le_of_ne x' (fun e => x (Fin.ext e)),lt_of_le_of_ne y' (fun e => y.symm (Fin.ext e))⟩

theorem separate_x {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.1.val=b.1.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).1 (Fin.ext same)

theorem separate_y {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.2.val=b.2.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).2 (Fin.ext same)

def terminal {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then src net u.1 else dst u.1
def lane {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then net.laneS u else net.laneT u
theorem nonzero {s l} {w : Cell s→ℤ} (net : Network w l) (side : Bool) (u : Threads w) :
    w (terminal net side u)≠0 := by
  obtain ⟨neg,pos⟩:=signs net u.1
  cases side <;> simp [terminal,neg.ne,pos.ne']

theorem identify {s l} {w : Cell s→ℤ} (net : Network w l) (u v : Threads w) (r t : Bool)
    (same : r=t → net.direction u=net.direction v) (host : terminal net r u=terminal net t v)
    (eq : lane net r u=lane net t v) : u=v := by
  obtain ⟨un,up⟩:=signs net u.1
  obtain ⟨vn,vp⟩:=signs net v.1
  cases r <;> cases t <;> simp only [terminal,lane,Bool.false_eq_true,ite_false,ite_true] at host eq
  · exact net.sink_unique u v (same rfl) host eq
  · rw [host] at up; omega
  · rw [host] at un; omega
  · exact net.source_unique u v (same rfl) host eq

noncomputable def layout {s l} {w : Cell s→ℤ} (net : Network w l) (p b : ℕ) (u : Threads w) : Route :=
  let source:=src net u.1
  let target:=dst u.1
  let flag:=net.direction u
  {start:=beginX p b source, stop:=finishX p target,
   bend:=xbase p (terminal net (!flag) u)+b+(lane net (!flag) u).val,
   hi:=ybase p source+b+(if flag then (net.laneS u).val else 0),
   lo:=ybase p target+b+(if flag then 0 else (net.laneT u).val)}

theorem margins {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (u : Threads w) :
    let r:=layout net p b u
    r.start≤r.bend ∧ r.bend≤r.stop ∧ ybase p (src net u.1)+b≤r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b≤r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo≤r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1≤(dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1≤(src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p≤xbase p (dst u.1) at left
  change ybase p (dst u.1)+p≤ybase p (src net u.1) at up
  have a:=(net.laneS u).isLt
  have c:=(net.laneT u).isLt
  cases flag : net.direction u <;> simp [layout,flag,terminal,lane,beginX,finishX,ceilingY] <;> omega

theorem unique_h {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (x y : ℕ) (u v : Threads w) (hu : (layout net p b u).crossX x y)
    (hv : (layout net p b v).crossX x y) : u=v := by
  let r:= !(net.direction u)
  let t:= !(net.direction v)
  have xu:=hu.1
  have xv:=hv.1
  change x=xbase p (terminal net r u)+b+(lane net r u).val at xu
  change x=xbase p (terminal net t v)+b+(lane net t v).val at xv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).1.val) (c:=(terminal net t v).1.val) (p:=p) (x:=x)
    (by change xbase p (terminal net r u)≤x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v)≤x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2≤l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u : Threads w) (cross : (layout net p b u).crossY x y) :
    y=ybase p (terminal net (net.direction u) u)+b+(lane net (net.direction u) u).val := by
  have bp : b+1<p := by omega
  cases flag : net.direction u
  · rcases cross with ⟨hit,lo,hi⟩|c
    · simp [layout,flag,terminal,lane,beginX] at hit lo hi
      subst y
      have n:=(net.laneS u).isLt
      exact False.elim (vertical_gap (a:=(src net u.1).2.val) (j:=(src net u.1).1.val) bp lo
        (by change x<xbase p (src net u.1)+p; omega) allowed)
    · simpa [layout,flag,terminal,lane] using c.1
  · rcases cross with c|⟨hit,lo,hi⟩
    · simpa [layout,flag,terminal,lane] using c.1
    · simp [layout,flag,terminal,lane,finishX] at hit lo hi
      subst y
      exact False.elim (vertical_gap (a:=(dst u.1).2.val) (j:=(dst u.1).1.val) bp
        (by change xbase p (dst u.1)+b<x; omega) (by change x<xbase p (dst u.1)+p; omega) allowed)

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u v : Threads w) (hu : (layout net p b u).crossY x y)
    (hv : (layout net p b v).crossY x y) : u=v := by
  let r:=net.direction u
  let t:=net.direction v
  have yu:=level net hl hp x y allowed u hu
  have yv:=level net hl hp x y allowed v hv
  change y=ybase p (terminal net r u)+b+(lane net r u).val at yu
  change y=ybase p (terminal net t v)+b+(lane net t v).val at yv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).2.val) (c:=(terminal net t v).2.val) (p:=p) (x:=y)
    (by change ybase p (terminal net r u)≤y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v)≤y; omega) (by change y<ybase p (terminal net t v)+p; omega)
  have same:=separate_y sep (nonzero net r u) (nonzero net t v) index
  rw [same] at yu
  exact identify net u v r t id same (Fin.ext (by omega))

noncomputable def height {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) : ℤ :=
  (x:ℤ)+y-2*∑ u : Threads w, (layout net p b u).potential x y
noncomputable def jumps {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  ∑ j : Jobs w, jump p b (src net j) (dst j) x y
noncomputable def topHeight {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  height net p b x y+6*jumps net p b x y
noncomputable def coloring {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  modColor (height net p b x y)

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a≤y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p≤b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a≤y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t≤y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p≤b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t≤y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) :
    coloring net p b x y≠coloring net p b (x+1) y ∧
      step (coloring net p b x y) (coloring net p b (x+1) y)=topHeight net p b (x+1) y-topHeight net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossX x y
  have load:=unique_load used (unique_h net sep hp x y)
  have balance : (∑ u : Threads w, (layout net p b u).potential (x+1) y)-
      (∑ u : Threads w, (layout net p b u).potential x y)=(∑ u, mark (used u))+
      3*(jumps net p b (x+1) y-jumps net p b x y) := by
    rw [←sum_sub_distrib]
    simp_rw [corrected net sep hl hp at0 at1]
    rw [sum_add_distrib,three (fun j : Jobs w => jump p b (src net j) (dst j) (x+1) y-jump p b (src net j) (dst j) x y)]
    simp only [jumps,sum_sub_distrib,used]
  have val : topHeight net p b (x+1) y-topHeight net p b x y=1 ∨ topHeight net p b (x+1) y-topHeight net p b x y= -1 := by
    simp only [topHeight,height,Nat.cast_add,Nat.cast_one]
    rcases load with v|v
    · left; omega
    · right; omega
  have same (z t : ℕ) : modColor (topHeight net p b z t)=coloring net p b z t := by
    unfold topHeight coloring
    rw [show 6*jumps net p b z t=3*(2*jumps net p b z t) by ring,modColor_shift]
  simpa only [same] using color_step val

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
    {x y : ℕ} (at1 : mesh p b x (y+1)) : coloring net p b x y≠coloring net p b x (y+1) ∧
      step (coloring net p b x y) (coloring net p b x (y+1))=height net p b x (y+1)-height net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossY x y
  have load:=unique_load used (unique_v net sep hl hp x y at1)
  have balance : (∑ u : Threads w, (layout net p b u).potential x (y+1))-
      (∑ u : Threads w, (layout net p b u).potential x y)=∑ u, mark (used u) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    have lim:=margins net sep hp u
    exact Route.dy _ _ _ lim.1 lim.2.1
  apply color_step
  simp only [height,Nat.cast_add,Nat.cast_one]
  rcases load with z|z
  · left; omega
  · right; omega

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l) :
    legal D p b (coloring net p b) := by
  intro x hx y hy at0
  exact ⟨fun _ at1 => (dx net sep hl hp at0 at1).1,fun _ at1 => (dy net sep hl hp at1).1⟩

theorem rim_net {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l) :
    rim (s*p+b) (coloring net p b) := by
  let D:=s*p+b
  intro x hx y hy boundary
  have sufficient (val : ∃ z : ℤ, height net p b x y=(x:ℤ)+y+3*z) :
      (coloring net p b x y).val=(x+y)%3 := by
    obtain ⟨z,eq⟩:=val
    simp only [coloring,eq,modColor]; omega
  apply sufficient
  rcases boundary with rfl|rfl|rfl|rfl
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have vanish (u : Threads w) : (layout net p b u).potential D y=0 := by
      have end' : (layout net p b u).stop<D := by
        have v:=dim_bound p b (dst u.1).1.isLt
        change xbase p (dst u.1)+p≤D at v
        change xbase p (dst u.1)+p-1<D
        have pos:=(net.laneT u).isLt
        omega
      have lim:=margins net sep hp u
      have bend : (layout net p b u).bend<D := by omega
      have start : (layout net p b u).start<D := by omega
      simp [Route.potential,end',bend,start]
    exact ⟨0,by change height net p b D y=_; simp [height,vanish,D]⟩
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have top (u : Threads w) : (layout net p b u).potential x D =
        mark (beginX p b (src net u.1)<x)-mark (finishX p (dst u.1)<x) := by
      have lim:=margins net sep hp u
      have by':=dim_bound p b (src net u.1).2.isLt
      change ceilingY p (src net u.1)≤D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2≤l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p≤r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x≤beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x≤finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t≤y+l) ↔ z.2.val=t.2.val :=
    bump z.2.val t.2.val
  have pair (t : Cell s) : (z.1.val=t.1.val ∧ z.2.val=t.2.val) ↔ z=t := by
    constructor
    · rintro ⟨i,j⟩; exact Prod.ext (Fin.ext i) (Fin.ext j)
    · rintro rfl; exact ⟨rfl,rfl⟩
  have single (t : Cell s) :
      jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
    unfold jump
    rw [cut_mixed,west,east,row,row,mark_mul,mark_mul,pair,pair]
  exact single t

theorem mass {s : ℕ} (d : Cell s→ℕ) (z : Cell s) : (∑ q : UnitAt d, mark (z=q.1))=(d z:ℤ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_eq_single z,mark_true _ rfl,mul_one]
  · intro t _ ne; simp [ne.symm]
  · simp

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
    (hp : p=b+l) (z : Cell s) : circ (coloring net p b) (z.1.val*p+b) (z.2.val*p+b) l l=6*w z := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have charge : jumps net p b (x+l) y-jumps net p b x y-jumps net p b (x+l) (y+l)+jumps net p b x (y+l)=w z := by
    unfold jumps
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    have each (j : Jobs w) :
        jump p b (src net j) (dst j) (x+l) y-jump p b (src net j) (dst j) x y-
        jump p b (src net j) (dst j) (x+l) (y+l)+jump p b (src net j) (dst j) x (y+l)=
        mark (z=dst j)-mark (z=src net j) := corners (src net j) (dst j) z hl hp
    rw [sum_congr rfl (fun j _ => each j),sum_sub_distrib]
    have red : (∑ j : Jobs w, mark (z=src net j))=(minus w z:ℤ) := by
      calc
        _ = ∑ q : UnitAt (minus w), mark (z=q.1) := Equiv.sum_comp net.assign (fun q => mark (z=q.1))
        _ = _ := mass (minus w) z
    rw [red,show (∑ j : Jobs w, mark (z=dst j))=(plus w z:ℤ) from mass (plus w) z]
    exact (difference w z).symm
  have low (i : ℕ) : (i*p+b)%p≤b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p≤b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p≤b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p≤b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2≤l) (w : Cell s→ℤ) (sep : Separate w) :
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs≤2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0 := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end PEqualNP.Outside.L_lib_2438_aux.Mesh.Several

namespace PEqualNP.Outside.L_lib_2438_aux.Cov2437

def cube3 (n : ℕ) (z : Fin n → ℤ) : Prop := ∀ i, (z i).natAbs ≤ 1

def total3 (n : ℕ) (z : Fin n → ℤ) : ℤ := ∑ i : Fin n, z i

def positives3 (n : ℕ) (z : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 0 < z i)).card

def pref3 (n : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ i : Fin n, if i < a then z (o i) else 0

def detects3 (n t : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) : Prop :=
  ∃ a b : Fin n, t < (pref3 n o z a - pref3 n o z b).natAbs

def covers3 (n t f q : ℕ) : Prop :=
  open Classical in
  ∃ orders : Fin q → (Fin n ≃ Fin n), ∀ z : Fin n → ℤ,
    cube3 n z → total3 n z = 0 → t < positives3 n z →
    f < (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card

lemma pref3_sub_eq (n : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) (a b : Fin n) (hab : a ≤ b) :
    pref3 n o z b - pref3 n o z a = ∑ i : Fin n, if a ≤ i ∧ i < b then z (o i) else 0 := by
  dsimp only [pref3]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi1 : i < a
  · have hi2 : i < b := lt_of_lt_of_le hi1 hab
    have hnot : ¬ (a ≤ i ∧ i < b) := fun h => not_le.mpr hi1 h.1
    rw [if_pos hi2, if_pos hi1, if_neg hnot, sub_self]
  · have ha : a ≤ i := le_of_not_gt hi1
    by_cases hi2 : i < b
    · rw [if_pos hi2, if_neg hi1, if_pos ⟨ha, hi2⟩, sub_zero]
    · have hnot : ¬ (a ≤ i ∧ i < b) := fun h => hi2 h.2
      rw [if_neg hi2, if_neg hi1, if_neg hnot, sub_self]

lemma detects3_iff_ordered (n t : ℕ) (o : Fin n ≃ Fin n) (z : Fin n → ℤ) :
    detects3 n t o z ↔ ∃ a b : Fin n, a ≤ b ∧ t < (pref3 n o z b - pref3 n o z a).natAbs := by
  constructor
  · rintro ⟨a, b, h⟩
    rcases le_total a b with hab | hba
    · refine ⟨a, b, hab, ?_⟩
      rwa [show (pref3 n o z b - pref3 n o z a).natAbs = (pref3 n o z a - pref3 n o z b).natAbs by omega]
    · exact ⟨b, a, hba, h⟩
  · rintro ⟨a, b, _, h⟩
    exact ⟨b, a, h⟩

lemma mk_vec_props (n s : ℕ) (P N : Finset (Fin n)) (hP : P.card = s) (hN : N.card = s)
    (hdisj : Disjoint P N) :
    let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
    cube3 n z ∧ total3 n z = 0 ∧ positives3 n z = s := by
  intro z
  have hcube : cube3 n z := by
    intro i; dsimp only [z]; split_ifs <;> omega
  have htot : total3 n z = 0 := by
    dsimp only [total3, z]
    have h1 : ∀ i : Fin n, (if i ∈ P then (1 : ℤ) else if i ∈ N then -1 else 0) =
        (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
      intro i
      by_cases hp : i ∈ P
      · have hn : i ∉ N := Finset.disjoint_left.mp hdisj hp
        simp [hp, hn]
      · by_cases hn : i ∈ N <;> simp [hp, hn]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]
    have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext i; simp
    have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext i; simp
    rw [hSP, hSN, hP, hN]; ring
  have hpos : positives3 n z = s := by
    dsimp only [positives3, z]
    have heq : Finset.univ.filter (fun i : Fin n => 0 < if i ∈ P then (1 : ℤ) else if i ∈ N then -1 else 0) = P := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : i ∈ P
      · simp [hp]
      · rw [if_neg hp]; by_cases hn : i ∈ N <;> simp [hp, hn]
    rw [heq, hP]
  exact ⟨hcube, htot, hpos⟩

lemma part1_f_lt_q (n t f q : ℕ) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) : f < q := by
  open Classical in
  obtain ⟨orders, hord⟩ := hcov
  let s := t + 1
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < s)
  let N : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => s ≤ i.val ∧ i.val < 2 * s)
  have hP : P.card = s := by
    have hbij : P.card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
    rw [hbij, Finset.card_range]
  have hN : N.card = s := by
    have hbij : N.card = (Finset.range s).card := by
      refine Finset.card_bij (fun i _ => i.val - s) ?_ ?_ ?_
      · intro i hi; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega
      · intro i1 h1 i2 h2 heq
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨s + r, by omega⟩, by simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
  obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P N hP hN hdisj
  have hlt := hord z hcube htot (by rw [hpos]; dsimp only [s]; omega)
  have hle : (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card ≤ q := by
    calc (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)).card
        ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
      _ = q := by rw [Finset.card_univ, Fintype.card_fin]
  omega

lemma detects3_balanced_s_iff (n t : ℕ) (P N : Finset (Fin n)) (hP : P.card = t + 1) (hN : N.card = t + 1)
    (hdisj : Disjoint P N) (o : Fin n ≃ Fin n) :
    let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
    detects3 n t o z →
      ∃ a b : Fin n, a ≤ b ∧
        ((∀ i ∈ P, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ N, ¬(a ≤ o.symm i ∧ o.symm i < b)) ∨
         (∀ i ∈ N, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ P, ¬(a ≤ o.symm i ∧ o.symm i < b))) := by
  intro z hdet
  rw [detects3_iff_ordered] at hdet
  obtain ⟨a, b, hab, hgt⟩ := hdet
  rw [pref3_sub_eq n o z a b hab] at hgt
  let Iab : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => a ≤ o.symm i ∧ o.symm i < b)
  have hsum : (∑ r : Fin n, if a ≤ r ∧ r < b then z (o r) else 0) =
      ((P ∩ Iab).card : ℤ) - ((N ∩ Iab).card : ℤ) := by
    have hre : (∑ r : Fin n, if a ≤ r ∧ r < b then z (o r) else 0) =
        ∑ i : Fin n, if i ∈ Iab then z i else 0 := by
      have h1 := Equiv.sum_comp o (fun i : Fin n => if i ∈ Iab then z i else 0)
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Iab, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    rw [hre]
    have hsplit : ∀ i : Fin n, (if i ∈ Iab then z i else 0) =
        (if i ∈ P ∩ Iab then (1 : ℤ) else 0) - (if i ∈ N ∩ Iab then (1 : ℤ) else 0) := by
      intro i
      by_cases hi : i ∈ Iab
      · rw [if_pos hi]; dsimp only [z]
        by_cases hp : i ∈ P
        · have hn : i ∉ N := Finset.disjoint_left.mp hdisj hp
          simp [hp, hn, hi]
        · by_cases hn : i ∈ N <;> simp [hp, hn, hi]
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib]
    have hSP : (∑ i : Fin n, if i ∈ P ∩ Iab then (1 : ℤ) else 0) = ((P ∩ Iab).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
    have hSN : (∑ i : Fin n, if i ∈ N ∩ Iab then (1 : ℤ) else 0) = ((N ∩ Iab).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
    rw [hSP, hSN]
  rw [hsum] at hgt
  have hP_le : (P ∩ Iab).card ≤ t + 1 := by rw [← hP]; exact Finset.card_le_card Finset.inter_subset_left
  have hN_le : (N ∩ Iab).card ≤ t + 1 := by rw [← hN]; exact Finset.card_le_card Finset.inter_subset_left
  refine ⟨a, b, hab, ?_⟩
  by_cases hpos : (P ∩ Iab).card = t + 1 ∧ (N ∩ Iab).card = 0
  · left
    have hPsub : P ⊆ Iab := by
      have hEq : P ∩ Iab = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro i hi; rw [← hEq] at hi; exact (Finset.mem_inter.mp hi).2
    have hNemp : N ∩ Iab = ∅ := Finset.card_eq_zero.mp hpos.2
    refine ⟨fun i hi => (Finset.mem_filter.mp (hPsub hi)).2, fun i hi hmem => ?_⟩
    have : i ∈ N ∩ Iab := Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
    rw [hNemp] at this; simp at this
  · right
    have hneg : (N ∩ Iab).card = t + 1 ∧ (P ∩ Iab).card = 0 := by omega
    have hNsub : N ⊆ Iab := by
      have hEq : N ∩ Iab = N := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      intro i hi; rw [← hEq] at hi; exact (Finset.mem_inter.mp hi).2
    have hPemp : P ∩ Iab = ∅ := Finset.card_eq_zero.mp hneg.2
    refine ⟨fun i hi => (Finset.mem_filter.mp (hNsub hi)).2, fun i hi hmem => ?_⟩
    have : i ∈ P ∩ Iab := Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
    rw [hPemp] at this; simp at this

lemma mod_add_split (M a b : ℕ) (ha : a < M) (hb : b < M) :
    (a + b) % M = if a + b < M then a + b else a + b - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a + b = (a + b - M) + M := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma part3_count_bound (n t f q : ℕ) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) :
    (f + 1) * Nat.choose (2 * (t + 1)) (t + 1) ≤ 2 * (t + 1) * q := by
  open Classical in
  obtain ⟨orders, hord⟩ := hcov
  let s := t + 1
  have hs_pos : 0 < s := Nat.succ_pos t
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2 * s)
  have hS0_card : S0.card = 2 * s := by
    have hbij : S0.card = (Finset.range (2 * s)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
    rw [hbij, Finset.card_range]
  let AllP : Finset (Finset (Fin n)) := S0.powersetCard s
  have hAllP_card : AllP.card = Nat.choose (2 * s) s := by
    rw [Finset.card_powersetCard, hS0_card]
  let mkZ : Finset (Fin n) → (Fin n → ℤ) := fun P i =>
    if i ∈ P then 1 else if i ∈ S0 \ P then -1 else 0
  have hper_P : ∀ P ∈ AllP,
      f + 1 ≤ (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card := by
    intro P hP
    obtain ⟨hPsub, hPc⟩ := Finset.mem_powersetCard.mp hP
    have hNc : (S0 \ P).card = s := by
      rw [Finset.card_sdiff_of_subset hPsub, hS0_card, hPc]; omega
    obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P (S0 \ P) hPc hNc Finset.disjoint_sdiff
    have hlt := hord (mkZ P) hcube htot (by rw [hpos]; dsimp only [s]; omega)
    omega
  have hper_o : ∀ o : Fin n ≃ Fin n,
      (AllP.filter (fun P => detects3 n t o (mkZ P))).card ≤ 2 * s := by
    intro o
    let R : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => o r ∈ S0)
    have hR_card : R.card = 2 * s := by
      have hbij : R.card = S0.card := by
        refine Finset.card_bij (fun r _ => o r) ?_ ?_ ?_
        · intro r hr; exact (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ heq; exact o.injective heq
        · intro x hx; exact ⟨o.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, Equiv.apply_symm_apply o x⟩
      rw [hbij, hS0_card]
    let emb : Fin (2 * s) ≃o R := R.orderIsoOfFin hR_card
    let cycArc : Fin (2 * s) → Finset (Fin n) := fun start =>
      (Finset.range s).image (fun d => o (emb ⟨(start.val + d) % (2 * s), Nat.mod_lt _ (by omega)⟩).1)
    have hsub : AllP.filter (fun P => detects3 n t o (mkZ P)) ⊆ Finset.univ.image cycArc := by
      intro P hPmem
      obtain ⟨hPAll, hdet⟩ := Finset.mem_filter.mp hPmem
      obtain ⟨hPsub, hPc⟩ := Finset.mem_powersetCard.mp hPAll
      have hNc : (S0 \ P).card = s := by
        rw [Finset.card_sdiff_of_subset hPsub, hS0_card, hPc]; omega
      obtain ⟨a, b, hab, hcases⟩ := detects3_balanced_s_iff n t P (S0 \ P) hPc hNc Finset.disjoint_sdiff o hdet
      have hinterval_eq : ∀ Q : Finset (Fin n), Q ⊆ S0 → Q.card = s →
          (∀ i ∈ Q, a ≤ o.symm i ∧ o.symm i < b) →
          (∀ i ∈ S0 \ Q, ¬(a ≤ o.symm i ∧ o.symm i < b)) →
          ∃ st : Fin (2 * s), Q = cycArc st := by
        intro Q hQsub hQc hin hout
        let Idx : Finset (Fin (2 * s)) := Finset.univ.filter (fun k : Fin (2 * s) => o (emb k).1 ∈ Q)
        have hIdx_card : Idx.card = s := by
          have hbij : Idx.card = Q.card := by
            refine Finset.card_bij (fun k _ => o (emb k).1) ?_ ?_ ?_
            · intro k hk; exact (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ heq
              exact emb.injective (Subtype.ext (o.injective heq))
            · intro x hx
              have hxR : o.symm x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hQsub hx⟩
              refine ⟨emb.symm ⟨o.symm x, hxR⟩, ?_, ?_⟩
              · simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and]
                have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
                dsimp only at this; rw [this, Equiv.apply_symm_apply]; exact hx
              · have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
                dsimp only at this; rw [this, Equiv.apply_symm_apply]
          rw [hbij, hQc]
        have hIdx_ne : Idx.Nonempty := Finset.card_pos.mp (by omega)
        let kmin : Fin (2 * s) := Idx.min' hIdx_ne
        have hkmin_mem : kmin ∈ Idx := Finset.min'_mem Idx hIdx_ne
        have hkmin_le : ∀ k ∈ Idx, kmin ≤ k := fun k hk => Finset.min'_le Idx k hk
        have hIdx_convex : ∀ k1 ∈ Idx, ∀ k2 ∈ Idx, ∀ k : Fin (2 * s), k1 ≤ k → k ≤ k2 → k ∈ Idx := by
          intro k1 hk1 k2 hk2 k h1 h2
          have hQ1 : o (emb k1).1 ∈ Q := (Finset.mem_filter.mp hk1).2
          have hQ2 : o (emb k2).1 ∈ Q := (Finset.mem_filter.mp hk2).2
          have h1ab := hin _ hQ1
          have h2ab := hin _ hQ2
          simp only [Equiv.symm_apply_apply] at h1ab h2ab
          have he1 : (emb k1).1 ≤ (emb k).1 := emb.monotone h1
          have he2 : (emb k).1 ≤ (emb k2).1 := emb.monotone h2
          have hkab : a ≤ (emb k).1 ∧ (emb k).1 < b := ⟨le_trans h1ab.1 he1, lt_of_le_of_lt he2 h2ab.2⟩
          simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnotQ
          have hS0k : o (emb k).1 ∈ S0 := (Finset.mem_filter.mp (emb k).2).2
          have hdiff : o (emb k).1 ∈ S0 \ Q := Finset.mem_sdiff.mpr ⟨hS0k, hnotQ⟩
          have := hout _ hdiff
          simp only [Equiv.symm_apply_apply] at this
          exact this hkab
        let kmax : Fin (2 * s) := Idx.max' hIdx_ne
        have hkmax_mem : kmax ∈ Idx := Finset.max'_mem Idx hIdx_ne
        have hIcc : Idx = Finset.Icc kmin kmax := by
          ext k
          simp only [Finset.mem_Icc]
          constructor
          · intro hk; exact ⟨Finset.min'_le Idx k hk, Finset.le_max' Idx k hk⟩
          · rintro ⟨h1, h2⟩; exact hIdx_convex kmin hkmin_mem kmax hkmax_mem k h1 h2
        have hcard_Icc : (Finset.Icc kmin kmax).card = kmax.val + 1 - kmin.val := by
          have hbij : (Finset.Icc kmin kmax).card = (Finset.Icc kmin.val kmax.val).card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_Icc] at hx ⊢; exact hx
            · intro x1 _ x2 _ heq; exact Fin.ext heq
            · intro r hr; rw [Finset.mem_Icc] at hr
              exact ⟨⟨r, lt_of_le_of_lt hr.2 kmax.isLt⟩, Finset.mem_Icc.mpr hr, rfl⟩
          rw [hbij, Nat.card_Icc]
        have hkmin_le_max : kmin.val ≤ kmax.val := Finset.min'_le Idx kmax hkmax_mem
        have hlen : kmax.val + 1 - kmin.val = s := by rw [← hcard_Icc, ← hIcc, hIdx_card]
        have hbound : kmin.val + s ≤ 2 * s := by have := kmax.isLt; omega
        refine ⟨kmin, ?_⟩
        ext x
        simp only [cycArc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hxQ
          have hxR : o.symm x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hQsub hxQ⟩
          let k : Fin (2 * s) := emb.symm ⟨o.symm x, hxR⟩
          have hkx : o (emb k).1 = x := by
            have := congrArg Subtype.val (emb.apply_symm_apply ⟨o.symm x, hxR⟩)
            dsimp only [k]; rw [this, Equiv.apply_symm_apply]
          have hkIdx : k ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hkx]; exact hxQ⟩
          rw [hIcc, Finset.mem_Icc] at hkIdx
          refine ⟨k.val - kmin.val, by omega, ?_⟩
          have hfin : (⟨(kmin.val + (k.val - kmin.val)) % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = k := by
            apply Fin.ext; dsimp only
            rw [show kmin.val + (k.val - kmin.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
          rw [hfin, hkx]
        · rintro ⟨d, hd, rfl⟩
          let k : Fin (2 * s) := ⟨(kmin.val + d) % (2 * s), Nat.mod_lt _ (by omega)⟩
          have hkval : k.val = kmin.val + d := Nat.mod_eq_of_lt (by omega)
          have hkIcc : k ∈ Finset.Icc kmin kmax := by
            rw [Finset.mem_Icc]; exact ⟨by show kmin.val ≤ k.val; omega, by show k.val ≤ kmax.val; omega⟩
          rw [← hIcc] at hkIcc
          exact (Finset.mem_filter.mp hkIcc).2
      rcases hcases with ⟨hPin, hNout⟩ | ⟨hNin, hPout⟩
      · obtain ⟨st, hst⟩ := hinterval_eq P hPsub hPc hPin hNout
        exact Finset.mem_image.mpr ⟨st, Finset.mem_univ st, hst.symm⟩
      · have hNsub : S0 \ P ⊆ S0 := Finset.sdiff_subset
        have hS0diff : S0 \ (S0 \ P) = P := Finset.sdiff_sdiff_eq_self hPsub
        obtain ⟨st, hst⟩ := hinterval_eq (S0 \ P) hNsub hNc hNin (by rw [hS0diff]; exact hPout)
        let st' : Fin (2 * s) := ⟨(st.val + s) % (2 * s), Nat.mod_lt _ (by omega)⟩
        have hcompl : cycArc st' = P := by
          have hdisj_arcs : Disjoint (cycArc st) (cycArc st') := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hx2
            rw [Finset.mem_range] at hd1 hd2
            have heq' : ((st'.val + d2) % (2 * s)) = ((st.val + d1) % (2 * s)) :=
              congrArg Fin.val (emb.injective (Subtype.ext (o.injective heq)))
            dsimp only [st'] at heq'
            have hst_lt := st.isLt
            have hmod1 := mod_add_split (2 * s) st.val d1 st.isLt (by omega)
            have hmod_st' : st'.val = if st.val + s < 2 * s then st.val + s else st.val + s - 2 * s :=
              mod_add_split (2 * s) st.val s st.isLt (by omega)
            have hmod2 := mod_add_split (2 * s) st'.val d2 st'.isLt (by omega)
            rw [hmod1, hmod2] at heq'
            split_ifs at heq' <;> split_ifs at hmod_st' <;> omega
          have hsub_S0 : cycArc st' ⊆ S0 := by
            intro x hx
            obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp (emb _).2).2
          have hsub_P : cycArc st' ⊆ P := by
            intro x hx
            have hxS0 := hsub_S0 hx
            by_contra hnotP
            have hxN : x ∈ S0 \ P := Finset.mem_sdiff.mpr ⟨hxS0, hnotP⟩
            rw [hst] at hxN
            exact Finset.disjoint_left.mp hdisj_arcs hxN hx
          have hcard_st' : (cycArc st').card = s := by
            dsimp only [cycArc]
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro d1 hd1 d2 hd2 heq
            rw [Finset.mem_coe, Finset.mem_range] at hd1 hd2
            have heq' : (st'.val + d1) % (2 * s) = (st'.val + d2) % (2 * s) :=
              congrArg Fin.val (emb.injective (Subtype.ext (o.injective heq)))
            have hm1 := mod_add_split (2 * s) st'.val d1 st'.isLt (by omega)
            have hm2 := mod_add_split (2 * s) st'.val d2 st'.isLt (by omega)
            rw [hm1, hm2] at heq'
            split_ifs at heq' <;> omega
          exact Finset.eq_of_subset_of_card_le hsub_P (by omega)
        exact Finset.mem_image.mpr ⟨st', Finset.mem_univ st', hcompl⟩
    calc (AllP.filter (fun P => detects3 n t o (mkZ P))).card
        ≤ (Finset.univ.image cycArc).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * s))).card := Finset.card_image_le
      _ = 2 * s := by rw [Finset.card_univ, Fintype.card_fin]
  have hdouble : ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card =
      ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card := by
    have hL : ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card =
        ∑ P ∈ AllP, ∑ j : Fin q, if detects3 n t (orders j) (mkZ P) then 1 else 0 := by
      refine Finset.sum_congr rfl fun P _ => by rw [Finset.card_filter]
    have hR : ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card =
        ∑ j : Fin q, ∑ P ∈ AllP, if detects3 n t (orders j) (mkZ P) then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
    rw [hL, hR, Finset.sum_comm]
  have hLB : (f + 1) * Nat.choose (2 * s) s ≤
      ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card := by
    calc (f + 1) * Nat.choose (2 * s) s
        = ∑ _P ∈ AllP, (f + 1) := by rw [Finset.sum_const, hAllP_card, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ P ∈ AllP, (Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) (mkZ P))).card :=
          Finset.sum_le_sum hper_P
  have hUB : ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card ≤ 2 * s * q := by
    calc ∑ j : Fin q, (AllP.filter (fun P => detects3 n t (orders j) (mkZ P))).card
        ≤ ∑ _j : Fin q, (2 * s) := Finset.sum_le_sum fun j _ => hper_o (orders j)
      _ = 2 * s * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  dsimp only [s] at hLB hUB
  omega

lemma sep_from_interval (n : ℕ) (o : Fin n ≃ Fin n) (u v : Fin n) (P N : Finset (Fin n))
    (huP : u ∈ P) (hvN : v ∈ N) (a b : Fin n) (hab : a ≤ b)
    (hcases : ((∀ i ∈ P, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ N, ¬(a ≤ o.symm i ∧ o.symm i < b))) ∨
              ((∀ i ∈ N, a ≤ o.symm i ∧ o.symm i < b) ∧ (∀ i ∈ P, ¬(a ≤ o.symm i ∧ o.symm i < b)))) :
    let rk : Fin n → ℕ := fun w => ((o.symm w).val + n - (o.symm u).val) % n
    ∃ α β : ℕ, 0 < α ∧ α ≤ rk v ∧ rk v < β ∧ β ≤ n ∧
      (∀ w ∈ N, α ≤ rk w ∧ rk w < β) ∧
      (∀ w ∈ P, rk w < α ∨ β ≤ rk w) := by
  intro rk
  let u0 := (o.symm u).val
  have hu0 : u0 < n := (o.symm u).isLt
  have hrk : ∀ w : Fin n, rk w =
      if u0 ≤ (o.symm w).val then (o.symm w).val - u0 else (o.symm w).val + n - u0 := by
    intro w; dsimp only [rk, u0]
    have hw := (o.symm w).isLt
    split_ifs with h
    · rw [show (o.symm w).val + n - (o.symm u).val = ((o.symm w).val - (o.symm u).val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rcases hcases with ⟨hPin, hNout⟩ | ⟨hNin, hPout⟩
  · have hu_in := hPin u huP
    have hv_out := hNout v hvN
    have hu_le : a.val ≤ u0 := hu_in.1
    have hu_lt : u0 < b.val := hu_in.2
    refine ⟨b.val - u0, a.val + n - u0, by omega, ?_, ?_, by omega, ?_, ?_⟩
    · rw [hrk v]; have := (o.symm v).isLt; have : ¬(a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val) := hv_out; split_ifs <;> omega
    · rw [hrk v]; have := (o.symm v).isLt; have : ¬(a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val) := hv_out; split_ifs <;> omega
    · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hNout w hw
      rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
    · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hPin w hw
      rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
  · have hu_out : ¬(a.val ≤ u0 ∧ u0 < b.val) := hPout u huP
    have hv_in : a.val ≤ (o.symm v).val ∧ (o.symm v).val < b.val := hNin v hvN
    by_cases hua : u0 < a.val
    · refine ⟨a.val - u0, b.val - u0, by omega, ?_, ?_, by have := b.isLt; omega, ?_, ?_⟩
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hNin w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
      · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hPout w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
    · have hbu : b.val ≤ u0 := by omega
      refine ⟨a.val + n - u0, b.val + n - u0, by omega, ?_, ?_, by omega, ?_, ?_⟩
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · rw [hrk v]; have := (o.symm v).isLt; split_ifs <;> omega
      · intro w hw; have hwi : a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val := hNin w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega
      · intro w hw; have hwo : ¬(a.val ≤ (o.symm w).val ∧ (o.symm w).val < b.val) := hPout w hw
        rw [hrk w]; have := (o.symm w).isLt; split_ifs <;> omega

lemma exists_disj_pairs_same_fiber {n m : ℕ} (path : Fin n → (Fin m → Bool)) (S : Finset (Fin n)) :
    ∃ L : List (Fin n × Fin n),
      S.card ≤ 2 * L.length + 2 ^ m ∧
      (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ path p.1 = path p.2) ∧
      L.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) := by
  have hgen : ∀ (sz : ℕ) (S : Finset (Fin n)), S.card ≤ sz →
      ∃ L : List (Fin n × Fin n),
        S.card ≤ 2 * L.length + 2 ^ m ∧
        (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ path p.1 = path p.2) ∧
        L.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) := by
    intro sz
    induction sz with
    | zero =>
      intro S hS
      have hempty : S.card = 0 := by omega
      exact ⟨[], by rw [hempty]; exact Nat.zero_le _, fun _ h => by simp at h, List.Pairwise.nil⟩
    | succ sz ih =>
      intro S hS
      by_cases hle : S.card ≤ 2 ^ m
      · exact ⟨[], by omega, fun _ h => by simp at h, List.Pairwise.nil⟩
      · have hcard_B : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
        have hnot_inj : ¬ Set.InjOn path (S : Set (Fin n)) := by
          intro hinj
          have hle1 : S.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_univ _
          rw [Finset.card_univ, hcard_B] at hle1; omega
        unfold Set.InjOn at hnot_inj
        push_neg at hnot_inj
        obtain ⟨x, hx, y, hy, hpxy, hxy⟩ := hnot_inj
        rw [Finset.mem_coe] at hx hy
        let S' := S \ {x, y}
        have hS'_card : S'.card = S.card - 2 := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ S := by
            intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy]
        have hS'_le : S'.card ≤ sz := by omega
        obtain ⟨L', hlen', hmem', hpw'⟩ := ih S' hS'_le
        refine ⟨(x, y) :: L', by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hx, hy, hxy, hpxy⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hmem' p hp'
            exact ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1, h3, h4⟩
        · refine List.Pairwise.cons ?_ hpw'
          intro b hb
          obtain ⟨hb1, hb2, _, _⟩ := hmem' b hb
          have hb1' := (Finset.mem_sdiff.mp hb1).2
          have hb2' := (Finset.mem_sdiff.mp hb2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb1' hb2'
          exact ⟨Ne.symm hb1'.1, Ne.symm hb2'.1, Ne.symm hb1'.2, Ne.symm hb2'.2⟩
  exact hgen S.card S le_rfl

lemma card_filter_ge_fin (q f : ℕ) (hfq : f < q) :
    (Finset.univ.filter (fun j : Fin q => q - f ≤ j.val)).card = f := by
  have hbij : (Finset.univ.filter (fun j : Fin q => q - f ≤ j.val)).card = (Finset.range f).card := by
    refine Finset.card_bij (fun j _ => j.val - (q - f)) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [Finset.mem_range]; omega
    · intro j1 h1 j2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Fin.ext (by omega)
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨⟨(q - f) + r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

lemma part2_n_bound (n t f q : ℕ) (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) :
    n ≤ 2 + 3 * 2 ^ (q - f) := by
  have hfq : f < q := part1_f_lt_q n t f q h2s hcov
  obtain ⟨orders, hord⟩ := hcov
  by_contra hgt
  push_neg at hgt
  let m := q - f
  have hm_pos : 0 < m := by omega
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp only [u, v] at this; omega
  let Rest : Finset (Fin n) := Finset.univ \ {u, v}
  have hRest_card : Rest.card = n - 2 := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
  let rank : Fin m → Fin n → ℕ := fun j w =>
    (((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm w).val + n -
      ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val) % n
  have hrank_lt : ∀ j w, rank j w < n := fun j w => Nat.mod_lt _ (by omega)
  have hrank_inj : ∀ j w1 w2, rank j w1 = rank j w2 → w1 = w2 := by
    intro j w1 w2 heq
    let o := orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩
    have h1 := (o.symm w1).isLt; have h2 := (o.symm w2).isLt; have hu := (o.symm u).isLt
    have hm1 : rank j w1 = if (o.symm u).val ≤ (o.symm w1).val then (o.symm w1).val - (o.symm u).val
        else (o.symm w1).val + n - (o.symm u).val := by
      change ((o.symm w1).val + n - (o.symm u).val) % n = _
      split_ifs with h
      · rw [show (o.symm w1).val + n - (o.symm u).val = ((o.symm w1).val - (o.symm u).val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hm2 : rank j w2 = if (o.symm u).val ≤ (o.symm w2).val then (o.symm w2).val - (o.symm u).val
        else (o.symm w2).val + n - (o.symm u).val := by
      change ((o.symm w2).val + n - (o.symm u).val) % n = _
      split_ifs with h
      · rw [show (o.symm w2).val + n - (o.symm u).val = ((o.symm w2).val - (o.symm u).val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at heq
    exact o.symm.injective (Fin.ext (by split_ifs at heq <;> omega))
  have hrank_u : ∀ j, rank j u = 0 := by
    intro j; dsimp only [rank]
    have hu := ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).isLt
    rw [show ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val + n -
      ((orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩).symm u).val = n by omega, Nat.mod_self]
  have hrank_v_pos : ∀ j, 0 < rank j v := by
    intro j
    have hne : rank j v ≠ rank j u := fun h => huv (hrank_inj j v u h).symm
    rw [hrank_u j] at hne; omega
  let path : Fin n → (Fin m → Bool) := fun w j => decide (rank j w < rank j v)
  obtain ⟨L, hL_len, hL_mem, hL_pw⟩ := exists_disj_pairs_same_fiber path Rest
  have hL_gt : 2 ^ m < L.length := by
    have hgt' : 2 + 3 * 2 ^ m < n := hgt
    omega
  let ori : Fin n × Fin n → (Fin m → Bool) := fun p j =>
    if path p.1 j then decide (rank j p.1 < rank j p.2) else decide (rank j p.2 < rank j p.1)
  have hdup_ori : ∃ i1 i2 : Fin L.length, i1 < i2 ∧ ori (L.get i1) = ori (L.get i2) := by
    have hcard_B : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
    have hlt : Fintype.card (Fin m → Bool) < Fintype.card (Fin L.length) := by
      rw [hcard_B, Fintype.card_fin]; exact hL_gt
    obtain ⟨i1, i2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin L.length => ori (L.get i)) hlt
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ⟨i1, i2, h1, heq⟩
    · exact ⟨i2, i1, h2, heq.symm⟩
  obtain ⟨i1, i2, hi12, hori_eq⟩ := hdup_ori
  let x1 := (L.get i1).1; let y1 := (L.get i1).2
  let x2 := (L.get i2).1; let y2 := (L.get i2).2
  have hm1 := hL_mem (L.get i1) (List.get_mem L i1)
  have hm2 := hL_mem (L.get i2) (List.get_mem L i2)
  have hpw12 := List.pairwise_iff_get.mp hL_pw i1 i2 hi12
  have hne_uv : ∀ w ∈ Rest, w ≠ u ∧ w ≠ v := by
    intro w hw; have := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have hx1_uv := hne_uv x1 hm1.1; have hy1_uv := hne_uv y1 hm1.2.1
  have hx2_uv := hne_uv x2 hm2.1; have hy2_uv := hne_uv y2 hm2.2.1
  let P0 : Finset (Fin n) := {u, x1, y2}
  let N0 : Finset (Fin n) := {v, y1, x2}
  have hP0_card : P0.card = 3 := by
    dsimp only [P0]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hpw12.2.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx1_uv.1, Ne.symm hy2_uv.1⟩
  have hN0_card : N0.card = 3 := by
    dsimp only [N0]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hpw12.2.2.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hy1_uv.2, Ne.symm hx2_uv.2⟩
  have hdisj0 : Disjoint P0 N0 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [P0, N0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact huv h
    · exact hy1_uv.1 h.symm
    · exact hx2_uv.1 h.symm
    · exact hx1_uv.2 h
    · exact hm1.2.2.1 h
    · exact hpw12.1 h
    · exact hy2_uv.2 h
    · exact hpw12.2.2.2 h.symm
    · exact hm2.2.2.1 h.symm
  let Rem : Finset (Fin n) := Finset.univ \ (P0 ∪ N0)
  have hRem_card : Rem.card = n - 6 := by
    have hsub : P0 ∪ N0 ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj0, hP0_card, hN0_card]
  let s := t + 1
  have hpad_le : 2 * (s - 3) ≤ Rem.card := by omega
  obtain ⟨P1, hP1_sub, hP1_card⟩ := Finset.exists_subset_card_eq (show s - 3 ≤ Rem.card by omega)
  have hRem1_card : (Rem \ P1).card = Rem.card - (s - 3) := by
    rw [Finset.card_sdiff_of_subset hP1_sub, hP1_card]
  obtain ⟨N1, hN1_sub, hN1_card⟩ := Finset.exists_subset_card_eq (show s - 3 ≤ (Rem \ P1).card by omega)
  let P := P0 ∪ P1
  let N := N0 ∪ N1
  have hdisj_P0_P1 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_sdiff.mp (hP1_sub h2)).2
    exact this (Finset.mem_union_left N0 h1)
  have hdisj_N0_N1 : Disjoint N0 N1 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hN1_sub h2)).1).2
    exact this (Finset.mem_union_right P0 h1)
  have hP_card : P.card = s := by
    rw [Finset.card_union_of_disjoint hdisj_P0_P1, hP0_card, hP1_card]; omega
  have hN_card : N.card = s := by
    rw [Finset.card_union_of_disjoint hdisj_N0_N1, hN0_card, hN1_card]; omega
  have hdisj_PN : Disjoint P N := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact Finset.disjoint_left.mp hdisj0 h1 h2
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hN1_sub h2)).1).2 (Finset.mem_union_left N0 h1)
    · exact (Finset.mem_sdiff.mp (hP1_sub h1)).2 (Finset.mem_union_right P0 h2)
    · exact (Finset.mem_sdiff.mp (hN1_sub h2)).2 h1
  let z : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ N then -1 else 0
  obtain ⟨hcube, htot, hpos⟩ := mk_vec_props n s P N hP_card hN_card hdisj_PN
  have hno_det : ∀ j : Fin m, ¬ detects3 n t (orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩) z := by
    intro j hdet
    let o := orders ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le q f)⟩
    obtain ⟨a, b, hab, hcases⟩ := detects3_balanced_s_iff n t P N hP_card hN_card hdisj_PN o hdet
    have huP : u ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hx1P : x1 ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hy2P : y2 ∈ P := Finset.mem_union_left P1 (by simp [P0])
    have hvN : v ∈ N := Finset.mem_union_left N1 (by simp [N0])
    have hy1N : y1 ∈ N := Finset.mem_union_left N1 (by simp [N0])
    have hx2N : x2 ∈ N := Finset.mem_union_left N1 (by simp [N0])
    obtain ⟨α, β, _, hαv, hvβ, _, hN_in, hP_out⟩ :=
      sep_from_interval n o u v P N huP hvN a b hab hcases
    have hdir : ∀ p ∈ P, ∀ r ∈ N, path p j = path r j →
        if path p j then rank j p < rank j r else rank j r < rank j p := by
      intro p hp r hr hpeq
      have hpo : rank j p < α ∨ β ≤ rank j p := hP_out p hp
      have hri : α ≤ rank j r ∧ rank j r < β := hN_in r hr
      have hαv' : α ≤ rank j v := hαv
      have hvβ' : rank j v < β := hvβ
      split_ifs with hp_t
      · have hpl : rank j p < rank j v := of_decide_eq_true hp_t
        have hrl : rank j r < rank j v := of_decide_eq_true (hpeq.symm.trans hp_t)
        omega
      · have hp_f : path p j = false := Bool.eq_false_iff.mpr hp_t
        have hpl : ¬ rank j p < rank j v := of_decide_eq_false hp_f
        have hrl : ¬ rank j r < rank j v := of_decide_eq_false (hpeq.symm.trans hp_f)
        omega
    have h1 := hdir x1 hx1P y1 hy1N (congrFun hm1.2.2.2 j)
    have h2 := hdir y2 hy2P x2 hx2N (congrFun hm2.2.2.2.symm j)
    have hori1 : ori (L.get i1) j = true := by
      dsimp only [ori, x1, y1] at h1 ⊢
      split_ifs with hp
      · rw [if_pos hp] at h1; exact decide_eq_true h1
      · rw [if_neg hp] at h1; exact decide_eq_true h1
    have hori2 : ori (L.get i2) j = false := by
      have hp2eq : path y2 j = path x2 j := congrFun hm2.2.2.2.symm j
      dsimp only [ori, x2, y2] at h2 hp2eq ⊢
      rw [hp2eq] at h2
      split_ifs with hp
      · rw [if_pos hp] at h2; exact decide_eq_false (not_lt.mpr (le_of_lt h2))
      · rw [if_neg hp] at h2; exact decide_eq_false (not_lt.mpr (le_of_lt h2))
    have heqj := congrFun hori_eq j
    rw [hori1, hori2] at heqj
    cases heqj
  have hdet_card := hord z hcube htot (by rw [hpos]; exact Nat.lt_succ_self t)
  have hsub_f : (@Finset.filter (Fin q) (fun j : Fin q => detects3 n t (orders j) z)
      (Classical.decPred _) Finset.univ) ⊆
      Finset.univ.filter (fun j : Fin q => q - f ≤ j.val) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hlt
    exact hno_det ⟨j.val, Nat.lt_of_not_ge hlt⟩ hj
  have hle_f := Finset.card_le_card hsub_f
  rw [card_filter_ge_fin q f hfq] at hle_f
  exact absurd (lt_of_lt_of_le hdet_card hle_f) (lt_irrefl f)

lemma choose_le_central (s p : ℕ) (hp : p ≤ 2 * s) :
    Nat.choose (2 * s) p ≤ Nat.choose (2 * s) s := by
  have hmono : ∀ a : ℕ, a ≤ s → Nat.choose (2 * s) a ≤ Nat.choose (2 * s) s := by
    intro a ha
    have hstep : ∀ k : ℕ, k < s → Nat.choose (2 * s) k ≤ Nat.choose (2 * s) (k + 1) := by
      intro k hk
      have h1 : (k + 1) * Nat.choose (2 * s) (k + 1) = (2 * s - k) * Nat.choose (2 * s) k := by
        have := Nat.choose_succ_right_eq (2 * s) k
        linarith
      have h2 : k + 1 ≤ 2 * s - k := by omega
      have h3 : (k + 1) * Nat.choose (2 * s) k ≤ (k + 1) * Nat.choose (2 * s) (k + 1) := by
        calc (k + 1) * Nat.choose (2 * s) k
            ≤ (2 * s - k) * Nat.choose (2 * s) k := Nat.mul_le_mul_right _ h2
          _ = (k + 1) * Nat.choose (2 * s) (k + 1) := h1.symm
      exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
    have hadd : ∀ d : ℕ, a + d ≤ s → Nat.choose (2 * s) a ≤ Nat.choose (2 * s) (a + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstep (a + d) (by omega)
        exact le_trans h1 h2
    have h := hadd (s - a) (by omega)
    rwa [show a + (s - a) = s by omega] at h
  by_cases hps : p ≤ s
  · exact hmono p hps
  · rw [← Nat.choose_symm hp]
    exact hmono (2 * s - p) (by omega)

lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma choose_le_pow (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (r + 1) * Nat.choose n (r + 1) = (n - r) * Nat.choose n r := by
      have := Nat.choose_succ_right_eq n r
      linarith
    have h2 : (r + 1) * Nat.choose n (r + 1) ≤ (r + 1) * (n * n ^ r) := by
      calc (r + 1) * Nat.choose n (r + 1)
          = (n - r) * Nat.choose n r := h1
        _ ≤ n * n ^ r := Nat.mul_le_mul (Nat.sub_le n r) ih
        _ ≤ (r + 1) * (n * n ^ r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
    have h3 : Nat.choose n (r + 1) ≤ n * n ^ r := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos r)
    rw [pow_succ']; exact h3

lemma one_sub_inv_pow_le_half (C : ℕ) (hC : 1 ≤ C) :
    (1 - (1 : ℚ) / (C : ℚ)) ^ C ≤ (1 : ℚ) / 2 := by
  by_cases hC1 : C = 1
  · subst hC1; norm_num
  · have hC2 : 2 ≤ C := by omega
    have hCpos : (0 : ℚ) < (C : ℚ) := by exact_mod_cast (show 0 < C by omega)
    have hCm1 : (0 : ℚ) < ((C - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < C - 1 by omega)
    have hbern : ∀ (m : ℕ) (x : ℚ), 0 ≤ x → 1 + (m : ℚ) * x ≤ (1 + x) ^ m := by
      intro m x hx
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        have hmx : 0 ≤ (m : ℚ) * x := mul_nonneg (Nat.cast_nonneg m) hx
        have hstep : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hsq : 0 ≤ (m : ℚ) * x * x := mul_nonneg hmx hx
        linarith
    let x : ℚ := 1 / ((C - 1 : ℕ) : ℚ)
    have hx_nn : 0 ≤ x := div_nonneg zero_le_one (le_of_lt hCm1)
    have h1px : 1 + x = (C : ℚ) / ((C - 1 : ℕ) : ℚ) := by
      dsimp only [x]
      have hcast : ((C - 1 : ℕ) : ℚ) + 1 = (C : ℚ) := by
        have : (C - 1) + 1 = C := by omega
        exact_mod_cast this
      have hne : ((C - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hCm1
      rw [one_add_div hne, hcast]
    have hge2 : (2 : ℚ) ≤ (1 + x) ^ C := by
      have hb := hbern C x hx_nn
      have hCx : (1 : ℚ) ≤ (C : ℚ) * x := by
        dsimp only [x]
        rw [mul_one_div, le_div_iff₀ hCm1, one_mul]
        exact_mod_cast (show C - 1 ≤ C by omega)
      linarith
    have hinv : 1 - (1 : ℚ) / (C : ℚ) = ((C - 1 : ℕ) : ℚ) / (C : ℚ) := by
      have hcast : ((C - 1 : ℕ) : ℚ) + 1 = (C : ℚ) := by
        have : (C - 1) + 1 = C := by omega
        exact_mod_cast this
      have hne : (C : ℚ) ≠ 0 := ne_of_gt hCpos
      rw [sub_div' hne, one_mul]
      congr 1; linarith
    rw [hinv]
    have hprod : (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) ^ C = 1 := by
      rw [← mul_pow]
      have h1 : ((C - 1 : ℕ) : ℚ) / (C : ℚ) * ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) = 1 := by
        have hne1 : (C : ℚ) ≠ 0 := ne_of_gt hCpos
        have hne2 : ((C - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hCm1
        field_simp
      rw [h1, one_pow]
    have hpow_pos : (0 : ℚ) < ((C : ℚ) / ((C - 1 : ℕ) : ℚ)) ^ C :=
      pow_pos (div_pos hCpos hCm1) C
    rw [← h1px] at hprod hpow_pos
    have hnn : (0 : ℚ) ≤ (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C :=
      pow_nonneg (div_nonneg (le_of_lt hCm1) (le_of_lt hCpos)) C
    have h2mul : (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * 2 ≤ 1 := by
      calc (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * 2
          ≤ (((C - 1 : ℕ) : ℚ) / (C : ℚ)) ^ C * (1 + x) ^ C :=
            mul_le_mul_of_nonneg_left hge2 hnn
        _ = 1 := hprod
    linarith

lemma geom_half_sum_lt_one (M : ℕ) :
    ∑ r ∈ Finset.range M, ((1 : ℚ) / 2) ^ (r + 3) < 1 := by
  have hsum : ∑ r ∈ Finset.range M, ((1 : ℚ) / 2) ^ (r + 3) =
      (1 : ℚ) / 4 - ((1 : ℚ) / 2) ^ (M + 2) := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have : ((1 : ℚ) / 2) ^ (M + 1 + 2) = ((1 : ℚ) / 2) ^ (M + 2) / 2 := by
        rw [show M + 1 + 2 = (M + 2) + 1 by omega, pow_succ]; ring
      have : ((1 : ℚ) / 2) ^ (M + 3) = ((1 : ℚ) / 2) ^ (M + 2) / 2 := by
        rw [show M + 3 = (M + 2) + 1 by omega, pow_succ]; ring
      linarith
  rw [hsum]
  have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ (M + 2) := by positivity
  linarith

lemma exists_perm_image_eq (m k : ℕ) (S1 S2 : Finset (Fin m)) (h1 : S1.card = k) (h2 : S2.card = k) :
    ∃ σ : Fin m ≃ Fin m, S1.image σ = S2 := by
  have hc1 : Fintype.card {x : Fin m // x ∈ S1} = Fintype.card {x : Fin m // x ∈ S2} := by
    simp [h1, h2]
  have hc2 : Fintype.card {x : Fin m // x ∉ S1} = Fintype.card {x : Fin m // x ∉ S2} := by
    have hS1 : (Finset.univ.filter (fun x : Fin m => x ∉ S1)).card = m - k := by
      have : Finset.univ.filter (fun x : Fin m => x ∉ S1) = Finset.univ \ S1 := by ext x; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h1]
    have hS2 : (Finset.univ.filter (fun x : Fin m => x ∉ S2)).card = m - k := by
      have : Finset.univ.filter (fun x : Fin m => x ∉ S2) = Finset.univ \ S2 := by ext x; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h2]
    simp only [Fintype.card_subtype, hS1, hS2]
  let e1 : {x : Fin m // x ∈ S1} ≃ {x : Fin m // x ∈ S2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin m // x ∉ S1} ≃ {x : Fin m // x ∉ S2} := Fintype.equivOfCardEq hc2
  let σ : Fin m ≃ Fin m := {
    toFun := fun x => if hx : x ∈ S1 then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
    invFun := fun y => if hy : y ∈ S2 then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x ∈ S1
      · simp [hx, (e1 ⟨x, hx⟩).2]
      · simp [hx, (e2 ⟨x, hx⟩).2]
    right_inv := fun y => by
      by_cases hy : y ∈ S2
      · simp [hy, (e1.symm ⟨y, hy⟩).2]
      · simp [hy, (e2.symm ⟨y, hy⟩).2]
  }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simp only [σ, Equiv.coe_fn_mk, dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp only [σ, Equiv.coe_fn_mk, dif_pos (e1.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

lemma perm_image_count (m p : ℕ) (A B0 : Finset (Fin m)) (hA : A.card = p) (hB0 : B0.card = p) :
    Nat.choose m p * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B0)).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
  let AllB : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard p
  have hAllB_card : AllB.card = Nat.choose m p := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfiber_eq : ∀ B ∈ AllB,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B0)).card := by
    intro B hB
    have hBc : B.card = p := (Finset.mem_powersetCard.mp hB).2
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq m p B B0 hBc hB0
    refine Finset.card_bij (fun π _ => σ.symm.trans π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : A.image (σ.symm.trans π).symm = (A.image π.symm).image σ := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨π.symm x, ⟨x, hx, rfl⟩, by simp [Equiv.symm_trans_apply]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [Equiv.symm_trans_apply]⟩
      rw [himg, hπ, hσ]
    · intro π1 _ π2 _ heq
      exact Equiv.ext fun x => by
        have := congrFun (congrArg DFunLike.coe heq) (σ x)
        simpa using this
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨σ.trans π, ?_, by ext x; simp⟩
      have himg : A.image (σ.trans π).symm = (A.image π.symm).image σ.symm := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨π.symm x, ⟨x, hx, rfl⟩, by simp [Equiv.symm_trans_apply]⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [Equiv.symm_trans_apply]⟩
      rw [himg, hπ, ← hσ]
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
      · intro hy; exact ⟨σ y, ⟨y, hy, rfl⟩, by simp⟩
  have hpart : Fintype.card (Equiv.Perm (Fin m)) =
      ∑ B ∈ AllB, (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => A.image π.symm = B)).card := by
    rw [← Finset.card_univ]
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), A.image π.symm ∈ AllB := by
      intro π _
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ π.symm.injective, hA]
    exact Finset.card_eq_sum_card_fiberwise hmap
  rw [hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, hAllB_card, smul_eq_mul]

lemma div_lt_of_lt_mul_left {u a m : ℕ} (ha : 0 < a) (h : u < a * m) : u / a < m :=
  (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm]; exact h)

def blockPermFun (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (u : Fin (2 * r)) : Fin (2 * r) :=
  if hu : u.val < 2 * s * m then
    let b := u.val / (2 * s)
    let j := u.val % (2 * s)
    have hb : b < m := div_lt_of_lt_mul_left (by omega) hu
    have hj : j < 2 * s := Nat.mod_lt _ (by omega)
    ⟨2 * s * b + (g ⟨b, hb⟩ ⟨j, hj⟩).val, by
      have h1 := (g ⟨b, hb⟩ ⟨j, hj⟩).isLt
      have h2 : 2 * s * (b + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) hb
      linarith⟩
  else u

lemma blockPermFun_inv (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (u : Fin (2 * r)) :
    blockPermFun m s r h2sm hs (fun ℓ => (g ℓ).symm) (blockPermFun m s r h2sm hs g u) = u := by
  apply Fin.ext
  by_cases hu : u.val < 2 * s * m
  · set b := u.val / (2 * s)
    set j := u.val % (2 * s)
    have hb : b < m := div_lt_of_lt_mul_left (by omega) hu
    have hj : j < 2 * s := Nat.mod_lt _ (by omega)
    set w := g ⟨b, hb⟩ ⟨j, hj⟩
    set v := blockPermFun m s r h2sm hs g u
    have h1 : v.val = 2 * s * b + w.val := by
      dsimp only [v]; unfold blockPermFun; rw [dif_pos hu]
    have hlt : v.val < 2 * s * m := by
      rw [h1]
      have hw := w.isLt
      have h2 : 2 * s * (b + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) hb
      linarith
    have hdiv : v.val / (2 * s) = b := by
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt w.isLt, add_zero]
    have hmod : v.val % (2 * s) = w.val := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
    unfold blockPermFun
    rw [dif_pos hlt]
    dsimp only
    have hfb : (⟨v.val / (2 * s), div_lt_of_lt_mul_left (by omega) hlt⟩ : Fin m) = ⟨b, hb⟩ :=
      Fin.ext hdiv
    have hfw : (⟨v.val % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = w :=
      Fin.ext hmod
    rw [hfb, hfw, hdiv]
    dsimp only [w]
    rw [Equiv.symm_apply_apply]
    exact Nat.div_add_mod u.val (2 * s)
  · have h1 : blockPermFun m s r h2sm hs g u = u := by unfold blockPermFun; rw [dif_neg hu]
    rw [h1]; unfold blockPermFun; rw [dif_neg hu]

def blockPerm (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) : Equiv.Perm (Fin (2 * r)) where
  toFun := blockPermFun m s r h2sm hs g
  invFun := blockPermFun m s r h2sm hs (fun ℓ => (g ℓ).symm)
  left_inv := blockPermFun_inv m s r h2sm hs g
  right_inv := fun u => by
    have h := blockPermFun_inv m s r h2sm hs (fun ℓ => (g ℓ).symm) u
    simpa only [Equiv.symm_symm] using h

lemma blockPerm_apply_block (m s r : ℕ) (h2sm : 2 * s * m ≤ 2 * r) (hs : 0 < s)
    (g : Fin m → Equiv.Perm (Fin (2 * s))) (ℓ : Fin m) (j : Fin (2 * s)) :
    (blockPerm m s r h2sm hs g ⟨2 * s * ℓ.val + j.val, by
      have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
      have h2 := j.isLt; linarith⟩).val =
    2 * s * ℓ.val + (g ℓ j).val := by
  have hlt : 2 * s * ℓ.val + j.val < 2 * s * m := by
    have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
    have h2 := j.isLt; linarith
  change (blockPermFun m s r h2sm hs g ⟨2 * s * ℓ.val + j.val, _⟩).val = _
  unfold blockPermFun
  rw [dif_pos hlt]
  dsimp only
  have hdiv : (2 * s * ℓ.val + j.val) / (2 * s) = ℓ.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (2 * s * ℓ.val + j.val) % (2 * s) = j.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hfin_ℓ : (⟨(2 * s * ℓ.val + j.val) / (2 * s), div_lt_of_lt_mul_left (by omega) hlt⟩ : Fin m) = ℓ :=
    Fin.ext hdiv
  have hfin_j : (⟨(2 * s * ℓ.val + j.val) % (2 * s), Nat.mod_lt _ (by omega)⟩ : Fin (2 * s)) = j :=
    Fin.ext hmod
  rw [hfin_ℓ, hfin_j, hdiv]

def liftToFin (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) where
  toFun := fun pos =>
    if hp : pos ∈ R then (R.orderIsoOfFin hR (φ ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 else pos
  invFun := fun pos =>
    if hp : pos ∈ R then (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 else pos
  left_inv := fun pos => by
    by_cases hp : pos ∈ R
    · simp only [dif_pos hp]
      have hmem : (R.orderIsoOfFin hR (φ ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
        (R.orderIsoOfFin hR _).2
      simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.symm_apply_apply,
        OrderIso.apply_symm_apply]
    · simp only [dif_neg hp]
  right_inv := fun pos => by
    by_cases hp : pos ∈ R
    · simp only [dif_pos hp]
      have hmem : (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
        (R.orderIsoOfFin hR _).2
      simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.apply_symm_apply,
        OrderIso.apply_symm_apply]
    · simp only [dif_neg hp]

lemma liftToFin_mem_iff (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k))
    (pos : Fin n) : liftToFin n k R hR φ pos ∈ R ↔ pos ∈ R := by
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  by_cases hp : pos ∈ R
  · rw [dif_pos hp]; exact iff_of_true (R.orderIsoOfFin hR _).2 hp
  · rw [dif_neg hp]

lemma liftToFin_orderIso (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k))
    (u : Fin k) :
    liftToFin n k R hR φ (R.orderIsoOfFin hR u).1 = (R.orderIsoOfFin hR (φ u)).1 := by
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  have hmem : (R.orderIsoOfFin hR u).1 ∈ R := (R.orderIsoOfFin hR u).2
  rw [dif_pos hmem]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

lemma liftToFin_comp_symm (n k : ℕ) (R : Finset (Fin n)) (hR : R.card = k) (φ : Equiv.Perm (Fin k)) :
    (liftToFin n k R hR φ.symm).trans (liftToFin n k R hR φ) = Equiv.refl (Fin n) := by
  ext pos
  simp only [Equiv.trans_apply, Equiv.refl_apply]
  dsimp only [liftToFin, Equiv.coe_fn_mk]
  by_cases hp : pos ∈ R
  · rw [dif_pos hp]
    have hmem : (R.orderIsoOfFin hR (φ.symm ((R.orderIsoOfFin hR).symm ⟨pos, hp⟩))).1 ∈ R :=
      (R.orderIsoOfFin hR _).2
    rw [dif_pos hmem]
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  · rw [dif_neg hp, dif_neg hp]

lemma single_order_miss_bound (n t : ℕ) (ht : 2 ≤ t) (z : Fin n → ℤ)
    (hcube : cube3 n z) (htot : total3 n z = 0) (hr : t < positives3 n z) :
    open Classical in
    let s := t + 1
    let C := Nat.choose (2 * s) s
    let r := positives3 n z
    let m := r / s
    ((Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t o z)).card : ℚ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤ (1 - (1 : ℚ) / (C : ℚ)) ^ m := by
  open Classical in
  intro s C r m
  have hs_pos : 0 < s := by omega
  have hC_pos : 0 < C := Nat.choose_pos (by omega)
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < z i)
  let N : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z i < 0)
  let Supp : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z i ≠ 0)
  have hP_card : P.card = r := rfl
  have hval : ∀ i : Fin n, z i = (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
    intro i; have hc := hcube i
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hN_card : N.card = r := by
    have hsum : (∑ i : Fin n, z i) = (P.card : ℤ) - (N.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_sub_distrib]
      have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
      have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
      rw [hSP, hSN]
    dsimp only [total3] at htot
    omega
  have hSupp_eq : Supp = P ∪ N := by
    ext i; simp only [Supp, P, N, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj_PN : Disjoint P N := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hSupp_card : Supp.card = 2 * r := by
    rw [hSupp_eq, Finset.card_union_of_disjoint hdisj_PN, hP_card, hN_card]; omega
  have h2sm : 2 * s * m ≤ 2 * r := by
    have : s * m ≤ r := Nat.mul_div_le r s
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 this
  let Rof : Equiv.Perm (Fin n) → Finset (Fin n) := fun o => Finset.univ.filter (fun pos : Fin n => o pos ∈ Supp)
  have hRof_card : ∀ o : Equiv.Perm (Fin n), (Rof o).card = 2 * r := by
    intro o
    have hbij : (Rof o).card = Supp.card := by
      refine Finset.card_bij (fun pos _ => o pos) ?_ ?_ ?_
      · intro pos hpos; exact (Finset.mem_filter.mp hpos).2
      · intro p1 _ p2 _ heq; exact o.injective heq
      · intro x hx; exact ⟨o.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, Equiv.apply_symm_apply o x⟩
    rw [hbij, hSupp_card]
  let G := Fin m → Equiv.Perm (Fin (2 * s))
  let act : G → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun g o =>
    (liftToFin n (2 * r) (Rof o) (hRof_card o) (blockPerm m s r h2sm hs_pos g)).trans o
  have hRof_act : ∀ g o, Rof (act g o) = Rof o := by
    intro g o; ext pos
    have h := liftToFin_mem_iff n (2 * r) (Rof o) (hRof_card o) (blockPerm m s r h2sm hs_pos g) pos
    dsimp only [Rof, act] at h ⊢
    rw [Finset.mem_filter, Finset.mem_filter] at h ⊢
    simp only [Finset.mem_univ, true_and, Equiv.trans_apply] at h ⊢
    exact h
  have hact_inj : ∀ g : G, Function.Injective (act g) := by
    intro g o1 o2 heq
    have hR : Rof o1 = Rof o2 := by rw [← hRof_act g o1, heq, hRof_act g o2]
    let φ := blockPerm m s r h2sm hs_pos g
    have hτ : liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ =
        liftToFin n (2 * r) (Rof o2) (hRof_card o2) φ := by
      congr 1
    have h1 : (liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).trans o1 =
        (liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).trans o2 := by
      dsimp only [act] at heq
      conv_rhs => rw [hτ]
      exact heq
    exact Equiv.ext fun pos => by
      have h2 := congrFun (congrArg DFunLike.coe h1) ((liftToFin n (2 * r) (Rof o1) (hRof_card o1) φ).symm pos)
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using h2
  have hact_bij : ∀ g : G, Function.Bijective (act g) := fun g =>
    Finite.injective_iff_bijective.mp (hact_inj g)
  let Miss : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun o => ¬ detects3 n t o z)
  have hdouble : Fintype.card G * Miss.card =
      ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card := by
    have h1 : ∀ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card = Miss.card := by
      intro g
      refine Finset.card_bij (fun o _ => act g o) ?_ ?_ ?_
      · intro o ho; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2⟩
      · intro o1 _ o2 _ heq; exact hact_inj g heq
      · intro o ho
        obtain ⟨o0, ho0⟩ := (hact_bij g).2 o
        refine ⟨o0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho0⟩
        rw [ho0]; exact (Finset.mem_filter.mp ho).2
    have h2 : ∑ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card =
        ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card := by
      have hL : ∑ g : G, (Finset.univ.filter (fun o : Equiv.Perm (Fin n) => ¬ detects3 n t (act g o) z)).card =
          ∑ g : G, ∑ o : Equiv.Perm (Fin n), if ¬ detects3 n t (act g o) z then 1 else 0 := by
        refine Finset.sum_congr rfl fun g _ => by rw [Finset.card_filter]
      have hR : ∑ o : Equiv.Perm (Fin n), (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card =
          ∑ o : Equiv.Perm (Fin n), ∑ g : G, if ¬ detects3 n t (act g o) z then 1 else 0 := by
        refine Finset.sum_congr rfl fun o _ => by rw [Finset.card_filter]
      rw [hL, hR, Finset.sum_comm]
    rw [← h2, Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hper_o : ∀ o : Equiv.Perm (Fin n),
      ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) ≤
        (1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ) := by
    intro o
    let emb := (Rof o).orderIsoOfFin (hRof_card o)
    let blockIdx : Fin m → Fin (2 * s) → Fin (2 * r) := fun ℓ j =>
      ⟨2 * s * ℓ.val + j.val, by
        have h1 : 2 * s * (ℓ.val + 1) ≤ 2 * s * m := Nat.mul_le_mul_left (2 * s) ℓ.isLt
        have h2 := j.isLt; linarith⟩
    let posSet : Fin m → Finset (Fin (2 * s)) := fun ℓ =>
      Finset.univ.filter (fun j : Fin (2 * s) => z (o (emb (blockIdx ℓ j)).1) = 1)
    let BadBlock : Fin m → Finset (Equiv.Perm (Fin (2 * s))) := fun ℓ =>
      let A := posSet ℓ
      if s ≤ A.card then
        if A.card = 2 * s then ∅
        else Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) =>
          A.image π.symm ≠ Finset.univ.filter (fun j : Fin (2 * s) => j.val < A.card))
      else
        if A.card = 0 then ∅
        else Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) =>
          (Finset.univ \ A).image π.symm ≠ Finset.univ.filter (fun j : Fin (2 * s) => j.val < (Finset.univ \ A).card))
    have hblock_det : ∀ (g : G) (ℓ : Fin m), g ℓ ∉ BadBlock ℓ → detects3 n t (act g o) z := by
      intro g ℓ hnot
      let A := posSet ℓ
      have hseg_sum : ∀ (len : ℕ) (hlen : len < 2 * s) (sgn : ℤ),
          (∀ j : Fin (2 * s), j.val < len → z (o (emb (blockIdx ℓ (g ℓ j))).1) = sgn) →
          pref3 n (act g o) z (emb (blockIdx ℓ ⟨len, hlen⟩)).1 -
            pref3 n (act g o) z (emb (blockIdx ℓ ⟨0, by omega⟩)).1 = (len : ℤ) * sgn := by
        intro len hlen sgn hsgn
        let a := (emb (blockIdx ℓ ⟨0, by omega⟩)).1
        let b := (emb (blockIdx ℓ ⟨len, hlen⟩)).1
        have hab : a ≤ b := emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + len; omega)
        rw [pref3_sub_eq n (act g o) z a b hab]
        have hsum_R : (∑ pos : Fin n, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0) =
            ∑ pos ∈ Rof o, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun pos _ hnotR => ?_
          split_ifs
          · have hnotS : (act g o) pos ∉ Supp := by
              intro hmem
              have : pos ∈ Rof (act g o) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
              rw [hRof_act] at this; exact hnotR this
            simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
            exact hnotS
          · rfl
        rw [hsum_R]
        have hsum_u : (∑ pos ∈ Rof o, if a ≤ pos ∧ pos < b then z ((act g o) pos) else 0) =
            ∑ u : Fin (2 * r), if 2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len then
              z ((act g o) (emb u).1) else 0 := by
          refine Finset.sum_bij (fun pos hp => emb.symm ⟨pos, hp⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p1 hp1 p2 hp2 heq
            have := congrArg (fun u => (emb u).1) heq
            simpa only [OrderIso.apply_symm_apply] using this
          · intro u _; exact ⟨(emb u).1, (emb u).2, by simp⟩
          · intro pos hp
            set u := emb.symm ⟨pos, hp⟩
            have hpos_eq : (emb u).1 = pos := by simp [u]
            rw [hpos_eq]
            have hiff : (a ≤ pos ∧ pos < b) ↔ (2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len) := by
              rw [← hpos_eq]
              have h1 : a ≤ (emb u).1 ↔ blockIdx ℓ ⟨0, by omega⟩ ≤ u := emb.le_iff_le
              have h2 : (emb u).1 < b ↔ u < blockIdx ℓ ⟨len, hlen⟩ := emb.lt_iff_lt
              rw [h1, h2]
              constructor <;> (rintro ⟨p1, p2⟩; exact ⟨by dsimp only [blockIdx] at p1 ⊢; omega, by dsimp only [blockIdx] at p2 ⊢; omega⟩)
            by_cases hcond : a ≤ pos ∧ pos < b
            · rw [if_pos hcond, if_pos (hiff.mp hcond)]
            · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]
        rw [hsum_u]
        have hsum_range : (∑ u : Fin (2 * r), if 2 * s * ℓ.val ≤ u.val ∧ u.val < 2 * s * ℓ.val + len then
              z ((act g o) (emb u).1) else 0) = ∑ _j ∈ Finset.range len, sgn := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun u _ => u.val - 2 * s * ℓ.val) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; rw [Finset.mem_range]; omega
          · intro u1 h1 u2 h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Fin.ext (by omega)
          · intro j hj; rw [Finset.mem_range] at hj
            refine ⟨blockIdx ℓ ⟨j, by omega⟩, ?_, by dsimp only [blockIdx]; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockIdx]; omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            let j : Fin (2 * s) := ⟨u.val - 2 * s * ℓ.val, by omega⟩
            have hu_eq : u = blockIdx ℓ j := Fin.ext (by dsimp only [blockIdx, j]; omega)
            rw [hu_eq]
            have hact_val : (act g o) (emb (blockIdx ℓ j)).1 = o (emb (blockIdx ℓ (g ℓ j))).1 := by
              dsimp only [act, Equiv.trans_apply]
              congr 1
              rw [liftToFin_orderIso]
              congr 1; congr 1
              exact Fin.ext (blockPerm_apply_block m s r h2sm hs_pos g ℓ j)
            rw [hact_val]
            exact hsgn j (by dsimp only [j]; omega)
        rw [hsum_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hneg_val : ∀ j : Fin (2 * s), j ∉ A → z (o (emb (blockIdx ℓ j)).1) = -1 := by
        intro j hnotA
        have hmemS : o (emb (blockIdx ℓ j)).1 ∈ Supp := (Finset.mem_filter.mp (emb (blockIdx ℓ j)).2).2
        have hne0 : z (o (emb (blockIdx ℓ j)).1) ≠ 0 := (Finset.mem_filter.mp hmemS).2
        have hc := hcube (o (emb (blockIdx ℓ j)).1)
        simp only [A, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA
        omega
      dsimp only [BadBlock] at hnot
      by_cases hA_ge : s ≤ A.card
      · rw [if_pos hA_ge] at hnot
        by_cases hA_full : A.card = 2 * s
        · have hallA : ∀ j : Fin (2 * s), j ∈ A := by
            have hEq : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; exact hA_full)
            intro j; rw [hEq]; exact Finset.mem_univ j
          have hsum := hseg_sum s (by omega) 1 (fun j _ => (Finset.mem_filter.mp (hallA (g ℓ j))).2)
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨s, by omega⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + s; omega), ?_⟩
          rw [hsum, mul_one]; dsimp only [s]; omega
        · rw [if_neg hA_full] at hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          have hA_lt : A.card < 2 * s := by
            have hle : A.card ≤ 2 * s := by simpa [Fintype.card_fin] using Finset.card_le_univ A
            omega
          have hsgn : ∀ j : Fin (2 * s), j.val < A.card → z (o (emb (blockIdx ℓ (g ℓ j))).1) = 1 := by
            intro j hj
            have hj_img : j ∈ A.image (g ℓ).symm := by
              rw [hnot]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            obtain ⟨x, hxA, hxj⟩ := Finset.mem_image.mp hj_img
            have hgj : g ℓ j = x := by rw [← hxj, Equiv.apply_symm_apply]
            rw [hgj]; exact (Finset.mem_filter.mp hxA).2
          have hsum := hseg_sum A.card hA_lt 1 hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨A.card, hA_lt⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + A.card; omega), ?_⟩
          rw [hsum, mul_one]; omega
      · rw [if_neg hA_ge] at hnot
        by_cases hA_zero : A.card = 0
        · have hempA : A = ∅ := Finset.card_eq_zero.mp hA_zero
          have hsgn : ∀ j : Fin (2 * s), j.val < s → z (o (emb (blockIdx ℓ (g ℓ j))).1) = -1 := by
            intro j _; exact hneg_val (g ℓ j) (by rw [hempA]; simp)
          have hsum := hseg_sum s (by omega) (-1) hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨s, by omega⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + s; omega), ?_⟩
          rw [hsum]; dsimp only [s]; omega
        · rw [if_neg hA_zero] at hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          let B := Finset.univ \ A
          have hB_card : B.card = 2 * s - A.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
          have hB_lt : B.card < 2 * s := by omega
          have hsgn : ∀ j : Fin (2 * s), j.val < B.card → z (o (emb (blockIdx ℓ (g ℓ j))).1) = -1 := by
            intro j hj
            have hj_img : j ∈ B.image (g ℓ).symm := by
              rw [hnot]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            obtain ⟨x, hxB, hxj⟩ := Finset.mem_image.mp hj_img
            have hgj : g ℓ j = x := by rw [← hxj, Equiv.apply_symm_apply]
            rw [hgj]; exact hneg_val x (Finset.mem_sdiff.mp hxB).2
          have hsum := hseg_sum B.card hB_lt (-1) hsgn
          rw [detects3_iff_ordered]
          refine ⟨(emb (blockIdx ℓ ⟨0, by omega⟩)).1, (emb (blockIdx ℓ ⟨B.card, hB_lt⟩)).1,
            emb.monotone (by show 2 * s * ℓ.val + 0 ≤ 2 * s * ℓ.val + B.card; omega), ?_⟩
          rw [hsum]; omega
    have hBad_card : ∀ ℓ : Fin m,
        ((BadBlock ℓ).card : ℚ) ≤ (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by
      intro ℓ
      let A := posSet ℓ
      have hPerm_nn : (0 : ℚ) ≤ (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := Nat.cast_nonneg _
      have h1mC_nn : (0 : ℚ) ≤ 1 - (1 : ℚ) / (C : ℚ) := by
        have h1 : (1 : ℚ) / (C : ℚ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hC_pos)]; exact_mod_cast hC_pos
        linarith
      have hcompl_bound : ∀ (X : Finset (Fin (2 * s))),
          let B0 := Finset.univ.filter (fun j : Fin (2 * s) => j.val < X.card)
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card : ℚ) ≤
            (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by
        intro X B0
        have hX_le : X.card ≤ 2 * s := by simpa [Fintype.card_fin] using Finset.card_le_univ X
        have hB0_card : B0.card = X.card := by
          have hbij : B0.card = (Finset.range X.card).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj
            · intro j1 _ j2 _ heq; exact Fin.ext heq
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩, by simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
          rw [hbij, Finset.card_range]
        have hcnt := perm_image_count (2 * s) X.card X B0 rfl hB0_card
        have hsplit : (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card +
            (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card =
            Fintype.card (Equiv.Perm (Fin (2 * s))) := by
          have hdj : Disjoint (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0))
              (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)) := by
            rw [Finset.disjoint_left]; intro π h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hdj]
          have hun : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0) ∪
              Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0) = Finset.univ := by
            ext π; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact ne_or_eq _ _
          rw [hun, Finset.card_univ]
        have hchoose_le : Nat.choose (2 * s) X.card ≤ C := choose_le_central s X.card hX_le
        have hgood_lb : (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) / (C : ℚ) ≤
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card : ℚ) := by
          rw [div_le_iff₀ (by exact_mod_cast hC_pos)]
          have hnat : Fintype.card (Equiv.Perm (Fin (2 * s))) ≤
              (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card * C := by
            rw [← hcnt, Nat.mul_comm]
            exact Nat.mul_le_mul_left _ hchoose_le
          exact_mod_cast hnat
        have hsplit_q : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm ≠ B0)).card : ℚ) +
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * s)) => X.image π.symm = B0)).card : ℚ) =
            (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) := by exact_mod_cast hsplit
        linarith [show (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) =
          (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) - (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) / (C : ℚ) by ring]
      dsimp only [BadBlock]
      split_ifs
      · simp only [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg h1mC_nn hPerm_nn
      · exact hcompl_bound A
      · simp only [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg h1mC_nn hPerm_nn
      · exact hcompl_bound (Finset.univ \ A)
    have hsub_pi : Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z) ⊆ Fintype.piFinset BadBlock := by
      intro g hg
      have hndet : ¬ detects3 n t (act g o) z := (Finset.mem_filter.mp hg).2
      rw [Fintype.mem_piFinset]
      intro ℓ
      by_contra hnot
      exact hndet (hblock_det g ℓ hnot)
    have hcard_le : (Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card ≤
        ∏ ℓ : Fin m, (BadBlock ℓ).card := by
      rw [← Fintype.card_piFinset]
      exact Finset.card_le_card hsub_pi
    have hcard_q : ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) ≤
        ∏ ℓ : Fin m, ((BadBlock ℓ).card : ℚ) := by
      exact_mod_cast hcard_le
    have hprod_le : ∏ ℓ : Fin m, ((BadBlock ℓ).card : ℚ) ≤
        ∏ _ℓ : Fin m, ((1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ)) := by
      have hgen : ∀ S : Finset (Fin m), ∏ ℓ ∈ S, ((BadBlock ℓ).card : ℚ) ≤
          ∏ _ℓ ∈ S, ((1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hnn : 0 ≤ ∏ ℓ ∈ S, ((BadBlock ℓ).card : ℚ) :=
            Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg _
          have ha_nn : 0 ≤ (1 - (1 : ℚ) / (C : ℚ)) * (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) :=
            le_trans (Nat.cast_nonneg _) (hBad_card a)
          exact mul_le_mul (hBad_card a) ih hnn ha_nn
      exact hgen Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hprod_le
    have hG_card : (Fintype.card (Equiv.Perm (Fin (2 * s))) : ℚ) ^ m = (Fintype.card G : ℚ) := by
      dsimp only [G]; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hG_card] at hprod_le
    exact le_trans hcard_q hprod_le
  have hsum_le : (Fintype.card G : ℚ) * (Miss.card : ℚ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) := by
    have hdq : (Fintype.card G : ℚ) * (Miss.card : ℚ) =
        ∑ o : Equiv.Perm (Fin n), ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ) := by
      exact_mod_cast hdouble
    rw [hdq]
    calc ∑ o : Equiv.Perm (Fin n), ((Finset.univ.filter (fun g : G => ¬ detects3 n t (act g o) z)).card : ℚ)
        ≤ ∑ _o : Equiv.Perm (Fin n), ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) :=
          Finset.sum_le_sum fun o _ => hper_o o
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((1 - (1 : ℚ) / (C : ℚ)) ^ m * (Fintype.card G : ℚ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG_pos : (0 : ℚ) < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hP_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  rw [div_le_iff₀ hP_pos]
  nlinarith

lemma part4_prob_bound (n t f d : ℕ) (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) (hnd : n ≤ 2 ^ d) :
    covers3 n t f (8 * (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) * (2 * f + 2 * d + 1)) := by
  open Classical in
  let s := t + 1
  let C := Nat.choose (2 * s) s
  let B := 8 * s * C
  let K := 2 * f + 2 * d + 1
  let L := f + 2 * d + 1
  have hC_pos : 1 ≤ C := Nat.choose_pos (by omega)
  have hB_pos : 0 < B := by
    have : 1 ≤ s := by omega
    have : 0 < 8 * s := by omega
    exact Nat.mul_pos this hC_pos
  have hK_pos : 0 < K := by omega
  have hLK : L ≤ K := by omega
  let Batch := Fin B → Equiv.Perm (Fin n)
  let Space := Fin K → Batch
  let wordDetects : Space → (Fin n → ℤ) → Prop := fun M z =>
    f < (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card
  let AllBadZ : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (Fin n)).powerset ×ˢ (Finset.univ : Finset (Fin n)).powerset).image
      (fun p => fun i : Fin n => if i ∈ p.1 then (1 : ℤ) else if i ∈ p.2 then -1 else 0) |>.filter
      (fun z => cube3 n z ∧ total3 n z = 0 ∧ t < positives3 n z)
  have hAllBadZ_mem : ∀ z : Fin n → ℤ, cube3 n z → total3 n z = 0 → t < positives3 n z → z ∈ AllBadZ := by
    intro z hc htot hpos
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(Finset.univ.filter (fun i => z i = 1),
      Finset.univ.filter (fun i => z i = -1)), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, funext fun i => ?_⟩, hc, htot, hpos⟩
    have hi := hc i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hword_miss : ∀ z ∈ AllBadZ,
      ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) ≤
        ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) := by
    intro z hz
    obtain ⟨_, hcube, htot, hpos⟩ := Finset.mem_filter.mp hz
    let r := positives3 n z
    let m := r / s
    have hm_bound : 4 * r ≤ 8 * s * m := by
      have hdiv : r < (m + 1) * s := by
        have := Nat.lt_div_mul_add (a := r) (b := s) (by omega)
        dsimp only [m]; linarith
      have hm_ge1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
      nlinarith
    have hsingle := single_order_miss_bound n t ht z hcube htot hpos
    let Miss1 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun o => ¬ detects3 n t o z)
    let MissB : Finset Batch := Fintype.piFinset (fun _ : Fin B => Miss1)
    have hMissB_frac : (MissB.card : ℚ) / (Fintype.card Batch : ℚ) ≤ ((1 : ℚ) / 2) ^ (4 * r) := by
      have hBc : (MissB.card : ℚ) = (Miss1.card : ℚ) ^ B := by
        rw [Fintype.card_piFinset_const, Nat.cast_pow]
      have hTotB : (Fintype.card Batch : ℚ) = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ^ B := by
        dsimp only [Batch]; rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hBc, hTotB, ← div_pow]
      have hnn : 0 ≤ (Miss1.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpow1 : ((Miss1.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) ^ B ≤
          ((1 - (1 : ℚ) / (C : ℚ)) ^ m) ^ B := pow_le_pow_left₀ hnn hsingle B
      have hpow2 : ((1 - (1 : ℚ) / (C : ℚ)) ^ m) ^ B =
          ((1 - (1 : ℚ) / (C : ℚ)) ^ C) ^ (8 * s * m) := by
        rw [← pow_mul, ← pow_mul]; congr 1; dsimp only [B]; ring
      have h1mC_nn : 0 ≤ (1 - (1 : ℚ) / (C : ℚ)) ^ C := by
        refine pow_nonneg ?_ C
        have : (1 : ℚ) / (C : ℚ) ≤ 1 := by rw [div_le_one (by exact_mod_cast hC_pos)]; exact_mod_cast hC_pos
        linarith
      have hpow3 : ((1 - (1 : ℚ) / (C : ℚ)) ^ C) ^ (8 * s * m) ≤ ((1 : ℚ) / 2) ^ (8 * s * m) :=
        pow_le_pow_left₀ h1mC_nn (one_sub_inv_pow_le_half C hC_pos) (8 * s * m)
      have hpow4 : ((1 : ℚ) / 2) ^ (8 * s * m) ≤ ((1 : ℚ) / 2) ^ (4 * r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_bound
      exact le_trans hpow1 (by rw [hpow2]; exact le_trans hpow3 hpow4)
    let FailS : Finset (Fin K) → Finset Space := fun S =>
      Fintype.piFinset (fun k : Fin K => if k ∈ S then MissB else Finset.univ)
    have hsub_union : Finset.univ.filter (fun M : Space => ¬ wordDetects M z) ⊆
        ((Finset.univ : Finset (Fin K)).powersetCard L).biUnion FailS := by
      intro M hM
      have hnotw : ¬ wordDetects M z := (Finset.mem_filter.mp hM).2
      dsimp only [wordDetects] at hnotw
      let GoodK : Finset (Fin K) := Finset.univ.filter (fun k : Fin K => ∃ i : Fin B, detects3 n t (M k i) z)
      have hGoodK_le : GoodK.card ≤ f := by
        have hle_pairs : GoodK.card ≤ (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card := by
          have hsub : GoodK ⊆ (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).image Prod.fst := by
            intro k hk
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
            exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        omega
      let BadK : Finset (Fin K) := Finset.univ \ GoodK
      have hBadK_ge : L ≤ BadK.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        dsimp only [K, L]; omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hBadK_ge
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hkS : k ∈ S
      · rw [if_pos hkS, Fintype.mem_piFinset]
        intro i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hdet
        have hkBad := hSsub hkS
        have hnotG := (Finset.mem_sdiff.mp hkBad).2
        exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hdet⟩)
      · rw [if_neg hkS]; exact Finset.mem_univ _
    have hFailS_frac : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L,
        ((FailS S).card : ℚ) / (Fintype.card Space : ℚ) ≤ ((1 : ℚ) / 2) ^ (4 * r * L) := by
      intro S hS
      have hSc : S.card = L := (Finset.mem_powersetCard.mp hS).2
      have hSpace_card : (Fintype.card Space : ℚ) = (Fintype.card Batch : ℚ) ^ K := by
        dsimp only [Space]; rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hFail_card : ((FailS S).card : ℚ) = (MissB.card : ℚ) ^ L * (Fintype.card Batch : ℚ) ^ (K - L) := by
        dsimp only [FailS]
        rw [Fintype.card_piFinset]
        have hprod : ∏ k : Fin K, (if k ∈ S then MissB else (Finset.univ : Finset Batch)).card =
            (∏ _k ∈ S, MissB.card) * (∏ _k ∈ Finset.univ \ S, Fintype.card Batch) := by
          have hun : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
          conv_lhs => rw [← hun]
          rw [Finset.prod_union Finset.disjoint_sdiff]
          congr 1
          · refine Finset.prod_congr rfl fun k hk => by rw [if_pos hk]
          · refine Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.mem_sdiff.mp hk).2, Finset.card_univ]
        rw [hprod, Finset.prod_const, Finset.prod_const, hSc,
            Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]
        push_cast; rfl
      have hBatch_pos : (0 : ℚ) < (Fintype.card Batch : ℚ) := by
        exact_mod_cast Fintype.card_pos (α := Batch)
      rw [hFail_card, hSpace_card]
      have hK_split : (Fintype.card Batch : ℚ) ^ K = (Fintype.card Batch : ℚ) ^ L * (Fintype.card Batch : ℚ) ^ (K - L) := by
        rw [← pow_add, show L + (K - L) = K by omega]
      rw [hK_split, mul_div_mul_right _ _ (ne_of_gt (pow_pos hBatch_pos _)), ← div_pow]
      have hnn : 0 ≤ (MissB.card : ℚ) / (Fintype.card Batch : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc ((MissB.card : ℚ) / (Fintype.card Batch : ℚ)) ^ L
          ≤ (((1 : ℚ) / 2) ^ (4 * r)) ^ L := pow_le_pow_left₀ hnn hMissB_frac L
        _ = ((1 : ℚ) / 2) ^ (4 * r * L) := by rw [← pow_mul]
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have hcard_le : (Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card ≤
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, (FailS S).card :=
      le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    calc ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ)
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((FailS S).card : ℚ)) / (Fintype.card Space : ℚ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hSp_pos); exact_mod_cast hcard_le
      _ = ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((FailS S).card : ℚ) / (Fintype.card Space : ℚ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin K)).powersetCard L, ((1 : ℚ) / 2) ^ (4 * r * L) :=
          Finset.sum_le_sum hFailS_frac
      _ = ((Nat.choose K L : ℕ) : ℚ) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
          exact_mod_cast choose_le_two_pow K L
  have hlayer_card : ∀ r : ℕ, (AllBadZ.filter (fun z => positives3 n z = r)).card ≤ n ^ (2 * r) := by
    intro r
    let PairR := (Finset.univ : Finset (Fin n)).powersetCard r ×ˢ (Finset.univ : Finset (Fin n)).powersetCard r
    let mkZ : Finset (Fin n) × Finset (Fin n) → (Fin n → ℤ) := fun p i =>
      if i ∈ p.1 then 1 else if i ∈ p.2 then -1 else 0
    have hsub : AllBadZ.filter (fun z => positives3 n z = r) ⊆ PairR.image mkZ := by
      intro z hz
      obtain ⟨hzA, hpos⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hcube, htot, _⟩ := Finset.mem_filter.mp hzA
      let P := Finset.univ.filter (fun i : Fin n => z i = 1)
      let N := Finset.univ.filter (fun i : Fin n => z i = -1)
      have hP_eq : P = Finset.univ.filter (fun i : Fin n => 0 < z i) := by
        ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; have := hcube i; omega
      have hPc : P.card = r := by rw [hP_eq]; exact hpos
      have hNc : N.card = r := by
        have hval : ∀ i : Fin n, z i = (if i ∈ P then (1 : ℤ) else 0) - (if i ∈ N then (1 : ℤ) else 0) := by
          intro i; have := hcube i; simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
        have hsum : (∑ i : Fin n, z i) = (P.card : ℤ) - (N.card : ℤ) := by
          rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_sub_distrib]
          have hSP : (∑ i : Fin n, if i ∈ P then (1 : ℤ) else 0) = (P.card : ℤ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
          have hSN : (∑ i : Fin n, if i ∈ N then (1 : ℤ) else 0) = (N.card : ℤ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; congr 1; ext i; simp
          rw [hSP, hSN]
        dsimp only [total3] at htot; omega
      refine Finset.mem_image.mpr ⟨(P, N), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPc⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hNc⟩⟩, funext fun i => ?_⟩
      dsimp only [mkZ]; have := hcube i; simp only [P, N, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
    calc (AllBadZ.filter (fun z => positives3 n z = r)).card
        ≤ (PairR.image mkZ).card := Finset.card_le_card hsub
      _ ≤ PairR.card := Finset.card_image_le
      _ = Nat.choose n r * Nat.choose n r := by
          dsimp only [PairR]
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ n ^ r * n ^ r := Nat.mul_le_mul (choose_le_pow n r) (choose_le_pow n r)
      _ = n ^ (2 * r) := by rw [← pow_add, show r + r = 2 * r by omega]
  have htotal_miss :
      ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
        (Fintype.card Space : ℚ) < 1 := by
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have h1 : ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
        (Fintype.card Space : ℚ) ≤
        ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) := by
      have hsd : ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) =
          (∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ)) / (Fintype.card Space : ℚ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
      rw [hsd]
      apply div_le_div_of_nonneg_right _ (le_of_lt hSp_pos)
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ z ∈ AllBadZ, ((Finset.univ.filter (fun M : Space => ¬ wordDetects M z)).card : ℚ) / (Fintype.card Space : ℚ) ≤
        ∑ z ∈ AllBadZ, ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) :=
      Finset.sum_le_sum hword_miss
    have hpart : ∑ z ∈ AllBadZ, ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * positives3 n z * L) =
        ∑ r ∈ Finset.Icc s n, ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r),
          ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
      have hmaps : ∀ z ∈ AllBadZ, positives3 n z ∈ Finset.Icc s n := by
        intro z hz
        obtain ⟨_, _, _, hpos⟩ := Finset.mem_filter.mp hz
        have hle : positives3 n z ≤ n := by
          dsimp only [positives3]; simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    have hlayer_bound : ∀ r ∈ Finset.Icc s n,
        ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r), ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) ≤
          ((1 : ℚ) / 2) ^ r := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.sum_const, nsmul_eq_mul]
      have hr3 : 3 ≤ r := by omega
      have hcard_q : ((AllBadZ.filter (fun z => positives3 n z = r)).card : ℚ) ≤ (2 : ℚ) ^ (2 * d * r) := by
        have hnat : (AllBadZ.filter (fun z => positives3 n z = r)).card ≤ 2 ^ (2 * d * r) := by
          calc (AllBadZ.filter (fun z => positives3 n z = r)).card
              ≤ n ^ (2 * r) := hlayer_card r
            _ ≤ (2 ^ d) ^ (2 * r) := Nat.pow_le_pow_left hnd (2 * r)
            _ = 2 ^ (2 * d * r) := by rw [← pow_mul, show d * (2 * r) = 2 * d * r by ring]
        exact_mod_cast hnat
      have hexp : 2 * d * r + K + r ≤ 4 * r * L := by
        dsimp only [K, L]
        nlinarith
      calc ((AllBadZ.filter (fun z => positives3 n z = r)).card : ℚ) * (((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L))
          ≤ (2 : ℚ) ^ (2 * d * r) * (((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L)) := by
            apply mul_le_mul_of_nonneg_right hcard_q (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
        _ = (2 : ℚ) ^ (2 * d * r + K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
            rw [← mul_assoc, ← pow_add]
        _ ≤ (2 : ℚ) ^ (2 * d * r + K) * ((1 : ℚ) / 2) ^ (2 * d * r + K + r) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        _ = ((1 : ℚ) / 2) ^ r := by
            rw [pow_add ((1 : ℚ) / 2) (2 * d * r + K) r, ← mul_assoc, ← mul_pow]; norm_num
    have hsum_Icc : ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r < 1 := by
      have hsub : Finset.Icc s n ⊆ (Finset.range (n + 1)).image (fun k => k + 3) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        exact Finset.mem_image.mpr ⟨r - 3, Finset.mem_range.mpr (by omega), by omega⟩
      have hle1 : ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r ≤
          ∑ r ∈ (Finset.range (n + 1)).image (fun k => k + 3), ((1 : ℚ) / 2) ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (by norm_num) _)
      rw [Finset.sum_image (fun a _ b _ h => by omega)] at hle1
      exact lt_of_le_of_lt hle1 (geom_half_sum_lt_one (n + 1))
    calc ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) /
            (Fintype.card Space : ℚ)
        ≤ ∑ r ∈ Finset.Icc s n, ∑ _z ∈ AllBadZ.filter (fun z => positives3 n z = r),
            ((2 : ℚ) ^ K) * ((1 : ℚ) / 2) ^ (4 * r * L) := by
          rw [← hpart]; exact le_trans h1 h2
      _ ≤ ∑ r ∈ Finset.Icc s n, ((1 : ℚ) / 2) ^ r := Finset.sum_le_sum hlayer_bound
      _ < 1 := hsum_Icc
  have hcard_lt : (AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card <
      Fintype.card Space := by
    have hSp_pos : (0 : ℚ) < (Fintype.card Space : ℚ) := by exact_mod_cast Fintype.card_pos (α := Space)
    have hq : ((AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).card : ℚ) <
        (Fintype.card Space : ℚ) := (div_lt_one hSp_pos).mp htotal_miss
    exact_mod_cast hq
  have hne : (Finset.univ \ AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Space) ⊆
        AllBadZ.biUnion (fun z => Finset.univ.filter (fun M : Space => ¬ wordDetects M z)) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨M, hM⟩ := hne
  have hM_good : ∀ z ∈ AllBadZ, wordDetects M z := by
    intro z hz
    have hnot := (Finset.mem_sdiff.mp hM).2
    by_contra hbad
    exact hnot (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hbad⟩⟩)
  let e : Fin (B * K) ≃ Fin K × Fin B :=
    (Equiv.cast (congrArg Fin (Nat.mul_comm B K))).trans finProdFinEquiv.symm
  refine ⟨fun j => M (e j).1 (e j).2, fun z hcube htot hpos => ?_⟩
  have hwd := hM_good z (hAllBadZ_mem z hcube htot hpos)
  dsimp only [wordDetects] at hwd
  have hcard_eq : (Finset.univ.filter (fun j : Fin (B * K) => detects3 n t (M (e j).1 (e j).2) z)).card =
      (Finset.univ.filter (fun p : Fin K × Fin B => detects3 n t (M p.1 p.2) z)).card := by
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j1 _ j2 _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply e p⟩
      simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hp).2
  simpa only [B, K, s, C, hcard_eq] using hwd

lemma ite_dec_eq {α : Type*} (P : Prop) (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_lib_2438_aux.Cov2437

namespace PEqualNP.Outside.L_lib_2438_aux.Part1

open PEqualNP.Outside.L_lib_2438_aux.Mesh
open PEqualNP.Outside.L_lib_2438_aux.Mesh.General
open PEqualNP.Outside.L_lib_2438_aux.Mesh.Several
open PEqualNP.Outside.L_lib_2438_aux.Cov2437

def prof (n t : ℕ) (z : Fin n → ℤ) (h : Cell (n + 2 * t)) : ℤ :=
  if h.1.val < t ∧ h.2.val = t + n + h.1.val then (-1 : ℤ)
  else if h.2.val < t ∧ h.1.val = t + n + h.2.val then 1
  else if h.1.val = h.2.val then
    ∑ i : Fin n, if h.1.val = t + i.val then z i else 0
  else 0

def negCell {n t : ℕ} (r : Fin t) : Cell (n + 2 * t) :=
  (⟨r.val, by omega⟩, ⟨t + n + r.val, by omega⟩)

def posCell {n t : ℕ} (r : Fin t) : Cell (n + 2 * t) :=
  (⟨t + n + r.val, by omega⟩, ⟨r.val, by omega⟩)

def diagCell {n t : ℕ} (i : Fin n) : Cell (n + 2 * t) :=
  (⟨t + i.val, by omega⟩, ⟨t + i.val, by omega⟩)

lemma prof_negCell {n t : ℕ} (r : Fin t) (z : Fin n → ℤ) :
    prof n t z (negCell r) = -1 := by
  simp only [prof, negCell, r.isLt, true_and, ↓reduceIte]

lemma prof_posCell {n t : ℕ} (r : Fin t) (z : Fin n → ℤ) :
    prof n t z (posCell r) = 1 := by
  have h1 : ¬ (t + n + r.val < t ∧ r.val = t + n + (t + n + r.val)) := by omega
  simp only [prof, posCell, h1, ↓reduceIte, r.isLt, true_and]

lemma prof_diagCell {n t : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    prof n t z (diagCell i) = z i := by
  have h1 : ¬ (t + i.val < t ∧ t + i.val = t + n + (t + i.val)) := by omega
  simp only [prof, diagCell, h1, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : t + i.val ≠ t + j.val := by
      intro h; exact hji (Fin.ext (by omega))
    exact if_neg hne
  · intro h; exact absurd (Finset.mem_univ i) h

lemma prof_ne_zero_cases {n t : ℕ} {z : Fin n → ℤ} {h : Cell (n + 2 * t)} (hnz : prof n t z h ≠ 0) :
    (∃ r : Fin t, h = negCell r) ∨
    (∃ r : Fin t, h = posCell r) ∨
    (∃ i : Fin n, h = diagCell i) := by
  unfold prof at hnz
  split_ifs at hnz with h1 h2 h3
  · exact Or.inl ⟨⟨h.1.val, h1.1⟩, Prod.ext (Fin.ext rfl) (Fin.ext h1.2)⟩
  · exact Or.inr (Or.inl ⟨⟨h.2.val, h2.1⟩, Prod.ext (Fin.ext h2.2) (Fin.ext rfl)⟩)
  · by_cases hlt : t ≤ h.1.val ∧ h.1.val < t + n
    · refine Or.inr (Or.inr ⟨⟨h.1.val - t, by omega⟩,
        Prod.ext (Fin.ext (by dsimp [diagCell]; omega))
          (Fin.ext (by dsimp [diagCell]; omega))⟩)
    · exfalso; apply hnz
      apply Finset.sum_eq_zero
      intro i _
      have : h.1.val ≠ t + i.val := by omega
      simp [this]
  · exact absurd rfl hnz

lemma prof_separate {n t : ℕ} (z : Fin n → ℤ) : Separate (prof n t z) := by
  intro a h ha hh hne
  rcases prof_ne_zero_cases ha with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases prof_ne_zero_cases hh with ⟨r', rfl⟩ | ⟨r', rfl⟩ | ⟨i', rfl⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [negCell] at hv; exact congrArg negCell (Fin.ext hv)),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [negCell] at hv; exact congrArg negCell (Fin.ext (by omega)))⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [negCell, posCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [negCell, posCell] at hv; omega⟩
  · have := r.isLt; have := i'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [negCell, diagCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [negCell, diagCell] at hv; omega⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [posCell, negCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [posCell, negCell] at hv; omega⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [posCell] at hv; exact congrArg posCell (Fin.ext (by omega))),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [posCell] at hv; exact congrArg posCell (Fin.ext hv))⟩
  · have := r.isLt; have := i'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [posCell, diagCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [posCell, diagCell] at hv; omega⟩
  · have := i.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, negCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, negCell] at hv; omega⟩
  · have := i.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, posCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, posCell] at hv; omega⟩
  · have := i.isLt; have := i'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [diagCell] at hv; exact congrArg diagCell (Fin.ext (by omega))),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [diagCell] at hv; exact congrArg diagCell (Fin.ext (by omega)))⟩

lemma negCell_inj {n t : ℕ} : Function.Injective (@negCell n t) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [negCell] at this
  exact Fin.ext this

lemma posCell_inj {n t : ℕ} : Function.Injective (@posCell n t) := by
  intro a b h
  have := congrArg (fun p => p.2.val) h
  dsimp [posCell] at this
  exact Fin.ext this

lemma diagCell_inj {n t : ℕ} : Function.Injective (@diagCell n t) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [diagCell] at this
  exact Fin.ext (by omega)

lemma prof_sum_univ {n t : ℕ} (z : Fin n → ℤ) :
    (∑ h : Cell (n + 2 * t), prof n t z h) = ∑ i : Fin n, z i := by
  let Sneg : Finset (Cell (n + 2 * t)) := Finset.univ.image negCell
  let Spos : Finset (Cell (n + 2 * t)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (n + 2 * t)) := Finset.univ.image diagCell
  have hd12 : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, posCell] at this; omega
  have hd13 : Disjoint Sneg Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, diagCell] at this; omega
  have hd23 : Disjoint Spos Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [posCell, diagCell] at this; omega
  have hsupp : ∀ h : Cell (n + 2 * t), h ∉ Sneg ∪ Spos ∪ Sdiag → prof n t z h = 0 := by
    intro h hnot
    by_contra hnz
    apply hnot
    rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Sneg ∪ Spos ∪ Sdiag)) (fun h _ hn => hsupp h hn)]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
  rw [Finset.sum_union hd12]
  have s1 : (∑ h ∈ Sneg, prof n t z h) = -(t : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => negCell_inj h)]
    simp [prof_negCell]
  have s2 : (∑ h ∈ Spos, prof n t z h) = (t : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => posCell_inj h)]
    simp [prof_posCell]
  have s3 : (∑ h ∈ Sdiag, prof n t z h) = ∑ i : Fin n, z i := by
    rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
    exact Finset.sum_congr rfl (fun i _ => prof_diagCell i z)
  rw [s1, s2, s3]
  omega

lemma prof_cap_iff {n t : ℕ} (z : Fin n → ℤ) :
    (∀ h : Cell (n + 2 * t), 3 * (prof n t z h).natAbs ≤ 2 * 2) ↔ ∀ i : Fin n, (z i).natAbs ≤ 1 := by
  constructor
  · intro h i
    have hi := h (diagCell i)
    rw [prof_diagCell] at hi
    omega
  · intro hz h
    by_cases hnz : prof n t z h = 0
    · rw [hnz]; simp
    · rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
      · rw [prof_negCell]; norm_num
      · rw [prof_posCell]; norm_num
      · rw [prof_diagCell]; have := hz i; omega

lemma prof_ideals_iff {n t : ℕ} (z : Fin n → ℤ)
    (htot : total3 n z = 0)
    (hcube : cube3 n z) :
    (∀ I : Finset (Cell (n + 2 * t)), (∀ h ∈ I, ∀ a, Before a h → a ∈ I) →
      (∑ h ∈ I, prof n t z h) ≤ 0) ↔
    positives3 n z ≤ t := by
  classical
  let Sneg : Finset (Cell (n + 2 * t)) := Finset.univ.image negCell
  let Spos : Finset (Cell (n + 2 * t)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (n + 2 * t)) := Finset.univ.image diagCell
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < z i)
  have hd12 : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, posCell] at this; omega
  have hd13 : Disjoint Sneg Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, diagCell] at this; omega
  have hd23 : Disjoint Spos Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [posCell, diagCell] at this; omega
  have hsum_split : ∀ I : Finset (Cell (n + 2 * t)),
      (∑ h ∈ I, prof n t z h) =
        -((I ∩ Sneg).card : ℤ) + ((I ∩ Spos).card : ℤ) + ∑ h ∈ I ∩ Sdiag, prof n t z h := by
    intro I
    have hsub : I ∩ (Sneg ∪ Spos ∪ Sdiag) ⊆ I := Finset.inter_subset_left
    have hzero : ∀ h ∈ I, h ∉ I ∩ (Sneg ∪ Spos ∪ Sdiag) → prof n t z h = 0 := by
      intro h hI hn
      by_contra hnz
      apply hn
      refine Finset.mem_inter.mpr ⟨hI, ?_⟩
      rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← Finset.sum_subset hsub hzero]
    have heq : I ∩ (Sneg ∪ Spos ∪ Sdiag) = (I ∩ Sneg) ∪ (I ∩ Spos) ∪ (I ∩ Sdiag) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [heq]
    have hd12' : Disjoint (I ∩ Sneg) (I ∩ Spos) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd12
    have hd13' : Disjoint (I ∩ Sneg) (I ∩ Sdiag) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd13
    have hd23' : Disjoint (I ∩ Spos) (I ∩ Sdiag) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd23
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13', hd23'⟩), Finset.sum_union hd12']
    have s1 : (∑ h ∈ I ∩ Sneg, prof n t z h) = -((I ∩ Sneg).card : ℤ) := by
      have : ∀ h ∈ I ∩ Sneg, prof n t z h = -1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_negCell r z
      rw [Finset.sum_congr rfl this]; simp
    have s2 : (∑ h ∈ I ∩ Spos, prof n t z h) = ((I ∩ Spos).card : ℤ) := by
      have : ∀ h ∈ I ∩ Spos, prof n t z h = 1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_posCell r z
      rw [Finset.sum_congr rfl this]; simp
    rw [s1, s2]
  constructor
  · intro hI
    let T : Finset (Cell (n + 2 * t)) := Sneg ∪ P.image diagCell
    let I : Finset (Cell (n + 2 * t)) := Finset.univ.filter (fun a => ∃ h ∈ T, Before a h)
    have hI_closed : ∀ h ∈ I, ∀ a, Before a h → a ∈ I := by
      intro h hh a hah
      obtain ⟨h0, hh0, hh0'⟩ := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0, ?_⟩
      exact ⟨le_trans hah.1 hh0'.1, le_trans hh0'.2 hah.2⟩
    have hle := hI I hI_closed
    rw [hsum_split I] at hle
    have hneg_eq : I ∩ Sneg = Sneg := by
      apply Finset.inter_eq_right.mpr
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_union_left _ hx, le_rfl, le_rfl⟩
    have hpos_eq : I ∩ Spos = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxI, hxP⟩ := Finset.mem_inter.mp hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxP
      obtain ⟨h0, hh0, hbef⟩ := (Finset.mem_filter.mp hxI).2
      have h1 : t + n + r.val ≤ h0.1.val := hbef.1
      rcases Finset.mem_union.mp hh0 with hN | hD
      · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN; dsimp [negCell] at h1; omega
      · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hD; dsimp [diagCell] at h1; omega
    have hdiag_eq : I ∩ Sdiag = P.image diagCell := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Sdiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, i, rfl⟩
        obtain ⟨h0, hh0, hbef⟩ := (Finset.mem_filter.mp hxI).2
        rcases Finset.mem_union.mp hh0 with hN | hD
        · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN
          have h1 : t + i.val ≤ r'.val := hbef.1; omega
        · obtain ⟨i', hi'P, rfl⟩ := Finset.mem_image.mp hD
          have h1 : t + i.val ≤ t + i'.val := hbef.1
          have h2 : t + i'.val ≤ t + i.val := hbef.2
          have : i = i' := Fin.ext (by omega)
          exact ⟨i', hi'P, by rw [this]⟩
      · rintro ⟨i, hiP, rfl⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, diagCell i,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiP, rfl⟩), le_rfl, le_rfl⟩, i, rfl⟩
    rw [hneg_eq, hpos_eq, hdiag_eq] at hle
    have hcneg : Sneg.card = t := by
      rw [Finset.card_image_of_injective _ negCell_inj]; simp
    have hsdiag : (∑ h ∈ P.image diagCell, prof n t z h) = (P.card : ℤ) := by
      rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
      have : ∀ i ∈ P, prof n t z (diagCell i) = 1 := by
        intro i hi
        rw [prof_diagCell]
        have hpos := (Finset.mem_filter.mp hi).2
        have hc := hcube i
        omega
      rw [Finset.sum_congr rfl this]; simp
    rw [hcneg, hsdiag] at hle
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hle
    change P.card ≤ t
    omega
  · intro hPt I hI_closed
    rw [hsum_split I]
    by_cases hpos_ne : (I ∩ Spos).Nonempty
    · obtain ⟨x0, hx0⟩ := hpos_ne
      obtain ⟨hx0I, hx0P⟩ := Finset.mem_inter.mp hx0
      obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hx0P
      have hneg_eq : I ∩ Sneg = Sneg := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        have := r.isLt; have := r0.isLt
        exact hI_closed (posCell r0) hx0I (negCell r)
          ⟨Fin.le_def.mpr (by dsimp [negCell, posCell]; omega),
           Fin.le_def.mpr (by dsimp [negCell, posCell]; omega)⟩
      have hdiag_eq : I ∩ Sdiag = Sdiag := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have := i.isLt; have := r0.isLt
        exact hI_closed (posCell r0) hx0I (diagCell i)
          ⟨Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega),
           Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega)⟩
      rw [hneg_eq, hdiag_eq]
      have hcneg : Sneg.card = t := by
        rw [Finset.card_image_of_injective _ negCell_inj]; simp
      have hcpos : (I ∩ Spos).card ≤ t := by
        calc (I ∩ Spos).card ≤ Spos.card := Finset.card_le_card Finset.inter_subset_right
          _ = t := by rw [Finset.card_image_of_injective _ posCell_inj]; simp
      have hsdiag : (∑ h ∈ Sdiag, prof n t z h) = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
        rw [Finset.sum_congr rfl (fun i _ => prof_diagCell i z)]
        exact htot
      rw [hcneg, hsdiag]
      omega
    · have hpos_emp : I ∩ Spos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpos_ne
      rw [hpos_emp, Finset.card_empty, Nat.cast_zero, add_zero]
      by_cases hdiag_ne : (I ∩ Sdiag).Nonempty
      · obtain ⟨x0, hx0⟩ := hdiag_ne
        obtain ⟨hx0I, hx0D⟩ := Finset.mem_inter.mp hx0
        obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hx0D
        have hneg_eq : I ∩ Sneg = Sneg := by
          apply Finset.inter_eq_right.mpr
          intro x hx
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          have := r.isLt; have := i0.isLt
          exact hI_closed (diagCell i0) hx0I (negCell r)
            ⟨Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega),
             Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega)⟩
        rw [hneg_eq]
        have hcneg : Sneg.card = t := by
          rw [Finset.card_image_of_injective _ negCell_inj]; simp
        have hsdiag_le : (∑ h ∈ I ∩ Sdiag, prof n t z h) ≤ (P.card : ℤ) := by
          have h1 : (∑ h ∈ I ∩ Sdiag, prof n t z h) ≤
              ∑ h ∈ I ∩ Sdiag, if h ∈ P.image diagCell then (1 : ℤ) else 0 := by
            apply Finset.sum_le_sum
            intro h hh
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2
            rw [prof_diagCell]
            have hzi := hcube i
            by_cases hi1 : 0 < z i
            · have hm : @diagCell n t i ∈ P.image (@diagCell n t) :=
                Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩
              rw [if_pos hm]; omega
            · split_ifs <;> omega
          have h2 : (∑ h ∈ I ∩ Sdiag, if h ∈ P.image (@diagCell n t) then (1 : ℤ) else 0) ≤
              ∑ h ∈ P.image (@diagCell n t), (1 : ℤ) := by
            rw [← Finset.sum_filter]
            have hsub : (I ∩ Sdiag).filter (fun h => h ∈ P.image (@diagCell n t)) ⊆ P.image (@diagCell n t) :=
              fun x hx => (Finset.mem_filter.mp hx).2
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
          have h3 : (∑ h ∈ P.image (@diagCell n t), (1 : ℤ)) = (P.card : ℤ) := by
            simp [Finset.card_image_of_injective _ diagCell_inj]
          linarith
        rw [hcneg]
        have hPt' : P.card ≤ t := hPt
        omega
      · have hdiag_emp : I ∩ Sdiag = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdiag_ne
        rw [hdiag_emp, Finset.sum_empty]
        omega

lemma prof_possible_iff {n t b : ℕ} (z : Fin n → ℤ) :
    possible b 2 (prof n t z) ↔ cube3 n z ∧ total3 n z = 0 ∧ positives3 n z ≤ t := by
  rw [characterization (by omega : 2 ≤ 2) (prof n t z) (prof_separate z)]
  rw [prof_sum_univ z, prof_cap_iff z]
  constructor
  · rintro ⟨htot, hcube, hid⟩
    exact ⟨hcube, htot, (prof_ideals_iff z htot hcube).mp hid⟩
  · rintro ⟨hcube, htot, hpos⟩
    exact ⟨htot, hcube, (prof_ideals_iff z htot hcube).mpr hpos⟩

end PEqualNP.Outside.L_lib_2438_aux.Part1


namespace PEqualNP.Outside.L_lib_2438_aux.Part2

open PEqualNP.Outside.L_lib_2438_aux.Cov2437

def validVec (n t : ℕ) (z : Fin n → ℤ) : Prop :=
  cube3 n z ∧ total3 n z = 0 ∧ positives3 n z ≤ t

def Feas {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ) : Prop :=
  ∀ u v c, bound u v = some c → H v - H u ≤ c

def singleDef (n : ℕ) (A : (Fin n → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ), ∀ z, A z ↔
      ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)

lemma feas_shift {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ)
    (hH : Feas bound H) (c : ℤ) : Feas bound (fun v => H v + c) := by
  intro u v d hd; have := hH u v d hd; show H v + c - (H u + c) ≤ d; omega

lemma feas_inf {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option ℤ)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.inf' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_inf' hs (fun j => G j u)
  have h1 : s.inf' hs (fun j => G j v) ≤ G j0 v := Finset.inf'_le (fun j => G j v) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.inf' hs (fun j => G j v) - s.inf' hs (fun j => G j u) ≤ d
  rw [he]; linarith

lemma feas_sup {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option ℤ)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.sup' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_sup' hs (fun j => G j v)
  have h1 : G j0 u ≤ s.sup' hs (fun j => G j u) := Finset.le_sup' (fun j => G j u) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.sup' hs (fun j => G j v) - s.sup' hs (fun j => G j u) ≤ d
  rw [he]; linarith

lemma lattice {N n : ℕ} (hn : 0 < n) (bound : Fin N → Fin N → Option ℤ)
    (a : Fin n → Fin N) (g : Fin n → ℤ)
    (h : ∀ i j : Fin n, ∃ H : Fin N → ℤ, Feas bound H ∧ H (a j) - H (a i) ≤ g j - g i) :
    ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ j, H (a j) = g j := by
  choose G hG1 hG2 using h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨G', hG', e1, e2⟩ : ∃ G' : Fin n → Fin n → Fin N → ℤ,
      (∀ i j, Feas bound (G' i j)) ∧ (∀ i j, G' i j (a i) = g i) ∧
      (∀ i j, G' i j (a j) ≤ g j) := by
    refine ⟨fun i j v => G i j v + (g i - G i j (a i)),
      fun i j => feas_shift bound _ (hG1 i j) _, ?_, ?_⟩
    · intro i j; show G i j (a i) + (g i - G i j (a i)) = g i; omega
    · intro i j; have := hG2 i j; show G i j (a j) + (g i - G i j (a i)) ≤ g j; omega
  obtain ⟨K, hK, k1, k2⟩ : ∃ K : Fin n → Fin N → ℤ,
      (∀ i, Feas bound (K i)) ∧ (∀ i, K i (a i) = g i) ∧ (∀ i j, K i (a j) ≤ g j) := by
    refine ⟨fun i v => Finset.univ.inf' hne (fun j => G' i j v),
      fun i => feas_inf bound _ hne _ (fun j _ => hG' i j), ?_, ?_⟩
    · intro i
      apply le_antisymm
      · exact (Finset.inf'_le (fun j => G' i j (a i)) (Finset.mem_univ i)).trans (le_of_eq (e1 i i))
      · apply Finset.le_inf'; intro j _; exact le_of_eq (e1 i j).symm
    · intro i j
      exact (Finset.inf'_le (fun j' => G' i j' (a j)) (Finset.mem_univ j)).trans (e2 i j)
  refine ⟨fun v => Finset.univ.sup' hne (fun i => K i v),
    feas_sup bound _ hne _ (fun i _ => hK i), ?_⟩
  intro j
  apply le_antisymm
  · apply Finset.sup'_le; intro i _; exact k2 i j
  · exact (le_of_eq (k1 j).symm).trans (Finset.le_sup' (fun i => K i (a j)) (Finset.mem_univ j))

lemma raise {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 : Fin N → ℤ)
    (h0 : Feas bound H0) (χ : Fin N → ℤ) (h01 : ∀ v, χ v = 0 ∨ χ v = 1)
    (hc : ∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) :
    Feas bound (fun v => H0 v + χ v) := by
  intro u v c hb
  have h1 := h0 u v c hb
  have h2 := hc u v c hb
  show H0 v + χ v - (H0 u + χ u) ≤ c
  by_cases ht : H0 v - H0 u = c
  · have h3 := h2 ht
    rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> first | omega | (have := h3 hv; omega)
  · rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> omega

def Tight {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 : Fin N → ℤ) (u v : Fin N) : Prop :=
  ∃ c, bound u v = some c ∧ H0 v - H0 u = c

lemma tight_path {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 H : Fin N → ℤ)
    (hH : Feas bound H) {u w : Fin N}
    (h : Relation.ReflTransGen (Tight bound H0) u w) : H w - H u ≤ H0 w - H0 u := by
  induction h with
  | refl => omega
  | tail _ hbc ih =>
    obtain ⟨c, hc1, hc2⟩ := hbc
    have := hH _ _ c hc1
    omega

lemma walk_sum {n N : ℕ} (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (o : ℕ → Fin n) (κ : ℕ → ℤ) (H : Fin N → ℤ)
    (hκ : ∀ k, H (dst (o k)) - H (src (o (k + 1))) = κ k) (j : ℕ) :
    (∑ k ∈ Finset.range j, (shift (o k) + H (dst (o k)) - H (src (o k)))) =
      (∑ k ∈ Finset.range j, (shift (o k) + κ k)) + H (src (o j)) - H (src (o 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have := hκ j
    omega

lemma cycle_exists {α : Type} [Finite α] [Nonempty α] (f : α → α) :
    ∃ (p : α) (m : ℕ), 0 < m ∧ f^[m] p = p ∧
      ∀ a b, a < m → b < m → f^[a] p = f^[b] p → a = b := by
  obtain ⟨i0⟩ := ‹Nonempty α›
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : ℕ, f^[a] i0 = f^[b] i0 ∧ a ≠ b := by
    by_contra hc
    apply not_injective_infinite_finite (fun k : ℕ => f^[k] i0)
    intro a b hab
    by_contra hne
    exact hc ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (by omega)
  have hper : Function.IsPeriodicPt f (b - a) (f^[a] i0) := by
    show f^[b - a] (f^[a] i0) = f^[a] i0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hab]
  refine ⟨f^[a] i0, Function.minimalPeriod f (f^[a] i0),
    hper.minimalPeriod_pos (by omega), Function.iterate_minimalPeriod, ?_⟩
  intro x y hx hy hxy
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hx) (Set.mem_Iio.2 hy) hxy

lemma next_exists_cube {n N : ℕ} (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (A : (Fin n → ℤ) → Prop)
    (hA : ∀ z, A z ↔ ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i))
    (hbal : ∀ z, cube3 n z → A z → total3 n z = 0)
    (H0 : Fin N → ℤ) (h0 : Feas bound H0) (h0z : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0)
    (i : Fin n) :
    ∃ j, ∀ H, Feas bound H → H (dst i) - H (src j) = H0 (dst i) - H0 (src j) := by
  classical
  have key : ∀ χ : Fin N → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) →
      (∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) →
      (∑ t : Fin n, χ (dst t)) = ∑ t : Fin n, χ (src t) := by
    intro χ h01 hc
    have hf := raise bound H0 h0 χ h01 hc
    let z' : Fin n → ℤ := fun t => shift t + (H0 (dst t) + χ (dst t)) - (H0 (src t) + χ (src t))
    have hz'_eq : ∀ t, z' t = χ (dst t) - χ (src t) := by
      intro t; have := h0z t; dsimp only [z']; omega
    have hz'_cube : cube3 n z' := by
      intro t; rw [hz'_eq t]
      rcases h01 (dst t) with h1 | h1 <;> rcases h01 (src t) with h2 | h2 <;> simp [h1, h2]
    have hz'_A : A z' := (hA z').mpr ⟨_, hf, fun _ => rfl⟩
    have htot := hbal z' hz'_cube hz'_A
    unfold total3 at htot
    simp_rw [hz'_eq] at htot
    rw [Finset.sum_sub_distrib] at htot
    linarith
  obtain ⟨R, hR⟩ : ∃ R : Fin N → Fin N → Prop,
      ∀ u v, R u v ↔ Relation.ReflTransGen (Tight bound H0) u v := ⟨_, fun _ _ => Iff.rfl⟩
  have hhead : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R v w → R u w := by
    intro u v w c hb ht hvw; rw [hR] at hvw ⊢; exact Relation.ReflTransGen.head ⟨c, hb, ht⟩ hvw
  have htail : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R w u → R w v := by
    intro u v w c hb ht hwu; rw [hR] at hwu ⊢; exact Relation.ReflTransGen.tail hwu ⟨c, hb, ht⟩
  have hrefl : ∀ u, R u u := fun u => (hR u u).2 Relation.ReflTransGen.refl
  have k1 := key (fun v => if R v (dst i) then 1 else 0)
    (fun v => by show (if R v (dst i) then (1 : ℤ) else 0) = 0 ∨ _; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) := by by_contra hno; rw [if_neg hno] at hv'; omega
      rw [if_pos (hhead u v _ c hb ht hRv)])
  have k2 := key (fun v => if R v (dst i) ∧ ¬ R (dst i) v then 1 else 0)
    (fun v => by show (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 0 ∨ _; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) ∧ ¬ R (dst i) u then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) ∧ ¬ R (dst i) v := by by_contra hno; rw [if_neg hno] at hv'; omega
      rw [if_pos ⟨hhead u v _ c hb ht hRv.1, fun hwu => hRv.2 (htail u v _ c hb ht hwu)⟩])
  by_contra hno
  have hsrc : ∀ j, ¬ (R (src j) (dst i) ∧ R (dst i) (src j)) := by
    intro j hj; apply hno
    refine ⟨j, fun H hH => ?_⟩
    have a1 := tight_path bound H0 H hH ((hR _ _).1 hj.1)
    have a2 := tight_path bound H0 H hH ((hR _ _).1 hj.2)
    omega
  have e1 : (∑ t : Fin n, (fun v => if R v (dst i) then (1 : ℤ) else 0) (src t))
      = ∑ t : Fin n, (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (src t) := by
    apply Finset.sum_congr rfl; intro t _
    show (if R (src t) (dst i) then (1 : ℤ) else 0) = (if R (src t) (dst i) ∧ ¬ R (dst i) (src t) then (1 : ℤ) else 0)
    have := hsrc t
    by_cases hA' : R (src t) (dst i)
    · rw [if_pos hA', if_pos ⟨hA', fun hB => this ⟨hA', hB⟩⟩]
    · rw [if_neg hA', if_neg (fun h => hA' h.1)]
  have e2 : (∑ t : Fin n, (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (dst t))
      < ∑ t : Fin n, (fun v => if R v (dst i) then (1 : ℤ) else 0) (dst t) := by
    apply Finset.sum_lt_sum
    · intro t _
      show (if R (dst t) (dst i) ∧ ¬ R (dst i) (dst t) then (1 : ℤ) else 0) ≤ (if R (dst t) (dst i) then (1 : ℤ) else 0)
      by_cases hA' : R (dst t) (dst i)
      · rw [if_pos hA']; split_ifs <;> omega
      · rw [if_neg hA', if_neg (fun h => hA' h.1)]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      show (if R (dst i) (dst i) ∧ ¬ R (dst i) (dst i) then (1 : ℤ) else 0) < (if R (dst i) (dst i) then (1 : ℤ) else 0)
      rw [if_pos (hrefl _), if_neg (fun h => h.2 (hrefl _))]; omega
  linarith

lemma pref3_eq_sum_range {n : ℕ} (hn : 0 < n) (o : Fin n ≃ Fin n) (w : Fin n → ℤ) (a : Fin n) :
    pref3 n o w a = ∑ r ∈ Finset.range a.val, w (o ⟨r % n, Nat.mod_lt _ hn⟩) := by
  unfold pref3
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range]
    exact (Finset.mem_filter.mp hi).2
  · intro i1 _ i2 _ h
    exact Fin.ext h
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨⟨r, lt_trans hr a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
  · intro i _
    have : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [this]

lemma balanced_single_detects {n t : ℕ} (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n)
    (A : (Fin n → ℤ) → Prop)
    (hsing : singleDef n A)
    (hsub : ∀ z, validVec n t z → A z)
    (hbal : ∀ z, cube3 n z → A z → total3 n z = 0) :
    ∃ order : Fin n ≃ Fin n,
      ∀ z : Fin n → ℤ, cube3 n z → total3 n z = 0 → ¬ detects3 n t order z → A z := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨N, bound, src, dst, shift, hA⟩ := hsing
  have h0valid : validVec n t (fun _ : Fin n => (0 : ℤ)) := by
    refine ⟨fun _ => by simp, by simp [total3], ?_⟩
    unfold positives3
    have : (Finset.univ.filter (fun _ : Fin n => (0 : ℤ) < 0)) = ∅ := by ext x; simp
    rw [this]; simp
  obtain ⟨H0, h0, h0z⟩ := (hA _).mp (hsub _ h0valid)
  have h0z' : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0 := fun i => (h0z i).symm
  have hnext := next_exists_cube bound src dst shift A hA hbal H0 h0 h0z'
  choose f hf using hnext
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, m, hm, hper, hinj⟩ := cycle_exists f
  let o : ℕ → Fin n := fun r => f^[r] p
  have hos : ∀ r, o (r + 1) = f (o r) := fun r => Function.iterate_succ_apply' f r p
  have hom : o m = o 0 := hper
  let κ : ℕ → ℤ := fun r => H0 (dst (o r)) - H0 (src (f (o r)))
  have hκ : ∀ H, Feas bound H → ∀ r, H (dst (o r)) - H (src (o (r + 1))) = κ r := by
    intro H hH r; rw [hos r]; exact hf (o r) H hH
  let Sσ : ℕ → ℤ := fun j => ∑ r ∈ Finset.range j, (shift (o r) + κ r)
  have hW : ∀ x, A x → ∃ H : Fin N → ℤ, Feas bound H ∧
      (∀ i, x i = shift i + H (dst i) - H (src i)) ∧
      ∀ j, (∑ r ∈ Finset.range j, x (o r)) = Sσ j + H (src (o j)) - H (src (o 0)) := by
    intro x hx
    obtain ⟨H, hH, hxe⟩ := (hA x).mp hx
    refine ⟨H, hH, hxe, fun j => ?_⟩
    rw [← walk_sum src dst shift o κ H (hκ H hH) j]
    exact Finset.sum_congr rfl (fun r _ => hxe (o r))
  have hSu : (Finset.range m).image o = Finset.univ := by
    by_contra hne
    have hne_sub : ∃ b : Fin n, b ∉ (Finset.range m).image o := by
      by_contra hall; push Not at hall; apply hne
      ext x; simp [hall x]
    obtain ⟨b, hb⟩ := hne_sub
    let a := o 0
    have ha : a ∈ (Finset.range m).image o := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let x : Fin n → ℤ := fun i => if i = a then 1 else if i = b then -1 else 0
    have hx_valid : validVec n t x := by
      refine ⟨fun i => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
      · unfold total3
        have : (∑ i : Fin n, x i) = x a + x b := by
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
          · rw [Finset.sum_pair hab]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [x, hi.1, hi.2]
        rw [this]; simp [x, hab, hab.symm]
      · unfold positives3
        have hfilt : Finset.univ.filter (fun i : Fin n => 0 < x i) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases h1 : i = a
          · simp [h1]
          · by_cases h2 : i = b
            · simp only [h1, h2, ↓reduceIte, iff_false]; omega
            · simp [h1, h2]
        rw [hfilt, Finset.card_singleton]; omega
    have inj' : ∀ r1 ∈ Finset.range m, ∀ r2 ∈ Finset.range m, o r1 = o r2 → r1 = r2 :=
      fun r1 h1 r2 h2 he => hinj r1 r2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) he
    have hsum_eq : (∑ i ∈ (Finset.range m).image o, x i) = ∑ i ∈ (Finset.range m).image o, (0 : ℤ) := by
      rw [Finset.sum_image inj', Finset.sum_image inj']
      obtain ⟨H1, _, _, e1⟩ := hW x (hsub x hx_valid)
      obtain ⟨H2, _, _, e2⟩ := hW (fun _ => 0) (hsub _ h0valid)
      rw [e1 m, e2 m, hom]; ring
    have hsum_x : (∑ i ∈ (Finset.range m).image o, x i) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [x]
      · intro i hi hia
        have hib : i ≠ b := fun h => hb (h ▸ hi)
        simp [x, hia, hib]
      · intro h; exact absurd ha h
    rw [hsum_x, Finset.sum_const_zero] at hsum_eq
    omega
  have hmn : m = n := by
    have c1 : ((Finset.range m).image o).card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      exact hinj a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
        (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h
    rw [hSu, Finset.card_univ, Fintype.card_fin] at c1
    exact c1.symm
  have hsurj : ∀ i : Fin n, ∃ r, r < n ∧ o r = i := by
    intro i
    have : i ∈ (Finset.range m).image o := by rw [hSu]; exact Finset.mem_univ _
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp this
    exact ⟨r, by rw [← hmn]; exact Finset.mem_range.mp hr, hri⟩
  let order : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun u : Fin n => o u.val) ⟨
      fun s u hsu => Fin.ext (hinj s.val u.val (by omega) (by omega) hsu),
      fun i => let ⟨r, hr, hri⟩ := hsurj i; ⟨⟨r, hr⟩, hri⟩⟩
  have htot_o : ∀ z : Fin n → ℤ, total3 n z = ∑ r ∈ Finset.range n, z (o r) := by
    intro z
    unfold total3
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun r => z (o r)) n]
    rfl
  have hS0 : Sσ 0 = 0 := by simp [Sσ]
  have hSm : Sσ n = 0 := by
    obtain ⟨H, _, _, e⟩ := hW (fun _ => 0) (hsub _ h0valid)
    have h1 := e n
    have hon : o n = o 0 := (congrArg o hmn.symm).trans hom
    rw [hon] at h1
    simp only [Finset.sum_const_zero] at h1
    linarith
  have hA_tot0 : ∀ z, A z → total3 n z = 0 := by
    intro z hz
    obtain ⟨H, _, _, e⟩ := hW z hz
    have hon : o n = o 0 := (congrArg o hmn.symm).trans hom
    rw [htot_o z, e n, hon, hSm]
    ring
  refine ⟨order, fun z hcz htz hndet => ?_⟩
  let Psum : (Fin n → ℤ) → Fin n → ℤ := fun w j => ∑ r ∈ Finset.range j.val, w (o r)
  have hPsum_pref : ∀ w (j : Fin n), Psum w j = pref3 n order w j := by
    intro w j
    rw [pref3_eq_sum_range hn]
    dsimp only [Psum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hlt : r < n := lt_trans (Finset.mem_range.mp hr) j.isLt
    change w (o r) = w (o (r % n))
    rw [Nat.mod_eq_of_lt hlt]
  have hbound_diff : ∀ i j : Fin n, -(t : ℤ) ≤ Psum z j - Psum z i := by
    intro i j
    have hnot : ¬ (t < (pref3 n order z j - pref3 n order z i).natAbs) := fun h => hndet ⟨j, i, h⟩
    rw [← hPsum_pref z j, ← hPsum_pref z i] at hnot
    omega
  have hpair : ∀ i j : Fin n, ∃ x : Fin n → ℤ, validVec n t x ∧
      Psum x j - Psum x i ≤ Psum z j - Psum z i := by
    intro i j
    have hex_min : ∀ B : Finset (Fin n), -(t : ℤ) ≤ ∑ u ∈ B, z u →
        ∃ x : Fin n → ℤ, validVec n t x ∧ (∑ u ∈ B, x u) ≤ ∑ u ∈ B, z u := by
      intro B hBle
      let Bc := Finset.univ \ B
      let k := min (min B.card Bc.card) t
      have hkB : k ≤ B.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have hkBc : k ≤ Bc.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have hkt : k ≤ t := Nat.min_le_right _ _
      obtain ⟨E1, hE1B, hE1c⟩ := Finset.exists_subset_card_eq hkB
      obtain ⟨E2, hE2Bc, hE2c⟩ := Finset.exists_subset_card_eq hkBc
      have hdisj : Disjoint E1 E2 := Disjoint.mono hE1B hE2Bc Finset.disjoint_sdiff
      let x : Fin n → ℤ := fun u => if u ∈ E2 then 1 else if u ∈ E1 then -1 else 0
      have hx_valid : validVec n t x := by
        refine ⟨fun u => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
        · unfold total3
          have hsub' : E1 ∪ E2 ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub']
          · rw [Finset.sum_union hdisj]
            have s1 : (∑ u ∈ E1, x u) = -(E1.card : ℤ) := by
              have : ∀ u ∈ E1, x u = -1 := fun u hu => by
                have hn2 : u ∉ E2 := Finset.disjoint_left.mp hdisj hu
                simp [x, hu, hn2]
              rw [Finset.sum_congr rfl this]; simp
            have s2 : (∑ u ∈ E2, x u) = (E2.card : ℤ) := by
              have : ∀ u ∈ E2, x u = 1 := fun u hu => by simp [x, hu]
              rw [Finset.sum_congr rfl this]; simp
            rw [s1, s2, hE1c, hE2c]; ring
          · intro u _ hu
            simp only [Finset.mem_union, not_or] at hu
            simp [x, hu.1, hu.2]
        · unfold positives3
          have hfilt : Finset.univ.filter (fun u : Fin n => 0 < x u) = E2 := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
            by_cases h2 : u ∈ E2
            · simp [h2]
            · by_cases h1 : u ∈ E1 <;> simp [h1, h2]
          rw [hfilt, hE2c]; exact hkt
      have hx_sum : (∑ u ∈ B, x u) = -(k : ℤ) := by
        rw [← Finset.sum_subset hE1B]
        · have : ∀ u ∈ E1, x u = -1 := fun u hu => by
            have hn2 : u ∉ E2 := Finset.disjoint_left.mp hdisj hu
            simp [x, hu, hn2]
          rw [Finset.sum_congr rfl this]; simp [hE1c]
        · intro u huB huE1
          have hn2 : u ∉ E2 := fun h => (Finset.mem_sdiff.mp (hE2Bc h)).2 huB
          simp [x, huE1, hn2]
      refine ⟨x, hx_valid, ?_⟩
      rw [hx_sum]
      have hlbB : -(B.card : ℤ) ≤ ∑ u ∈ B, z u := by
        have : ∑ u ∈ B, (-1 : ℤ) ≤ ∑ u ∈ B, z u :=
          Finset.sum_le_sum (fun u _ => by have := hcz u; omega)
        simpa using this
      have hlbBc : -(Bc.card : ℤ) ≤ ∑ u ∈ B, z u := by
        have htot_split : (∑ u ∈ B, z u) + (∑ u ∈ Bc, z u) = 0 := by
          have hu : B ∪ Bc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact htz
        have hbc_le : (∑ u ∈ Bc, z u) ≤ (Bc.card : ℤ) := by
          have : ∑ u ∈ Bc, z u ≤ ∑ u ∈ Bc, (1 : ℤ) :=
            Finset.sum_le_sum (fun u _ => by have := hcz u; omega)
          simpa using this
        omega
      have hk_cases : k = B.card ∨ k = Bc.card ∨ k = t := by
        dsimp only [k]
        rcases min_choice (min B.card Bc.card) t with h1 | h1
        · rcases min_choice B.card Bc.card with h2 | h2
          · exact Or.inl (h1.trans h2)
          · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr h1)
      rcases hk_cases with h | h | h <;> rw [h] <;> assumption
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · let B : Finset (Fin n) := (Finset.Ico i.val j.val).image o
      have hinj_ico : ∀ r1 ∈ Finset.Ico i.val j.val, ∀ r2 ∈ Finset.Ico i.val j.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin n → ℤ, Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w
        rw [Finset.sum_image hinj_ico]
        have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hij)
        dsimp only [Psum]; linarith
      obtain ⟨x, hxv, hxle⟩ := hex_min B (by rw [← hdiff z]; exact hbound_diff i j)
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x, hdiff z]; exact hxle
    · refine ⟨fun _ => 0, h0valid, ?_⟩
      have heq : i = j := Fin.ext hij; subst heq; simp
    · let Aji : Finset (Fin n) := (Finset.Ico j.val i.val).image o
      let B : Finset (Fin n) := Finset.univ \ Aji
      have hinj_ico : ∀ r1 ∈ Finset.Ico j.val i.val, ∀ r2 ∈ Finset.Ico j.val i.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin n → ℤ, total3 n w = 0 → Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w hwt
        have h1 : Psum w i - Psum w j = ∑ u ∈ Aji, w u := by
          rw [Finset.sum_image hinj_ico]
          have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hji)
          dsimp only [Psum]; linarith
        have h2 : (∑ u ∈ Aji, w u) + (∑ u ∈ B, w u) = 0 := by
          have hu : Aji ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Aji)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact hwt
        linarith
      obtain ⟨x, hxv, hxle⟩ := hex_min B (by rw [← hdiff z htz]; exact hbound_diff i j)
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x hxv.2.1, hdiff z htz]; exact hxle
  have hlat := lattice hn bound (fun j : Fin n => src (o j.val))
    (fun j => Psum z j - Sσ j.val) (by
      intro i j
      obtain ⟨x, hxv, hle⟩ := hpair i j
      obtain ⟨H, hH, _, e⟩ := hW x (hsub x hxv)
      refine ⟨H, hH, ?_⟩
      have ei := e i.val
      have ej := e j.val
      dsimp only [Psum] at hle ⊢
      linarith)
  obtain ⟨H, hH, hHg⟩ := hlat
  have hxA : A (fun i => shift i + H (dst i) - H (src i)) := (hA _).mpr ⟨H, hH, fun _ => rfl⟩
  rw [hA]
  refine ⟨H, hH, ?_⟩
  have hw := walk_sum src dst shift o κ H (hκ H hH)
  have hP : ∀ j, j ≤ n → (∑ r ∈ Finset.range j, (shift (o r) + H (dst (o r)) - H (src (o r))))
      = ∑ r ∈ Finset.range j, z (o r) := by
    intro j hj
    rcases Nat.lt_or_ge j n with hlt | hge
    · rw [hw j]
      have a1 : H (src (o j)) = Psum z ⟨j, hlt⟩ - Sσ j := hHg ⟨j, hlt⟩
      have a0 : H (src (o 0)) = Psum z ⟨0, hn⟩ - Sσ 0 := hHg ⟨0, hn⟩
      dsimp only [Psum] at a1 a0
      simp only [Finset.range_zero, Finset.sum_empty, hS0] at a0
      change Sσ j + H (src (o j)) - H (src (o 0)) = _
      linarith
    · have hjm : j = n := by omega
      subst hjm
      have := hA_tot0 _ hxA
      rw [htot_o] at this
      rw [← htot_o z, htz]
      exact this
  intro i
  obtain ⟨r, hr, rfl⟩ := hsurj i
  have a1 := hP (r + 1) (by omega)
  have a2 := hP r (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at a1
  linarith

lemma single_of_order {n t : ℕ} (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) (o : Fin n ≃ Fin n) :
    ∃ A : (Fin n → ℤ) → Prop, singleDef n A ∧
      ∀ z, A z ↔ cube3 n z ∧ total3 n z = 0 ∧ ¬ detects3 n t o z := by
  have hn : 0 < n := by omega
  let bound : Fin n → Fin n → Option ℤ := fun u v =>
    if v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n then some 1 else some (t : ℤ)
  let src : Fin n → Fin n := fun i => o.symm i
  let dst : Fin n → Fin n := fun i => ⟨((o.symm i).val + 1) % n, Nat.mod_lt _ hn⟩
  let shift : Fin n → ℤ := fun _ => 0
  let A : (Fin n → ℤ) → Prop := fun z =>
    ∃ H : Fin n → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)
  refine ⟨A, ⟨n, bound, src, dst, shift, fun _ => Iff.rfl⟩, fun z => ?_⟩
  constructor
  · rintro ⟨H, hH, hz⟩
    have hstep : ∀ u : Fin n, H ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩ - H u = z (o u) := by
      intro u
      have := hz (o u)
      simp only [shift, dst, src, Equiv.symm_apply_apply, zero_add] at this
      exact this.symm
    have hcube : cube3 n z := by
      intro i
      have hb1 : bound (src i) (dst i) = some 1 := by
        dsimp only [bound, dst, src]
        rw [if_pos (Or.inl rfl)]
      have hb2 : bound (dst i) (src i) = some 1 := by
        dsimp only [bound, dst, src]
        rw [if_pos (Or.inr rfl)]
      have h1 := hH (src i) (dst i) 1 hb1
      have h2 := hH (dst i) (src i) 1 hb2
      have hzi := hz i
      dsimp only [shift] at hzi
      omega
    have hpref_H : ∀ m : ℕ, m ≤ n →
        (∑ r ∈ Finset.range m, z (o ⟨r % n, Nat.mod_lt _ hn⟩)) =
          H ⟨m % n, Nat.mod_lt _ hn⟩ - H ⟨0, hn⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have hs := hstep ⟨m, by omega⟩
        have hmod : (⟨m % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod]
        linarith
    have htot : total3 n z = 0 := by
      unfold total3
      rw [← Equiv.sum_comp o z]
      have hsum : (∑ u : Fin n, z (o u)) = ∑ r ∈ Finset.range n, z (o ⟨r % n, Nat.mod_lt _ hn⟩) := by
        refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr u.isLt
        · intro u1 _ u2 _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
        · intro u _
          have : (⟨u.val % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
          rw [this]
      rw [hsum, hpref_H n le_rfl]
      have h0 : (⟨n % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.mod_self n)
      rw [h0, sub_self]
    have hndet : ¬ detects3 n t o z := by
      rintro ⟨a, b, hab⟩
      have ha : pref3 n o z a = H a - H ⟨0, hn⟩ := by
        rw [pref3_eq_sum_range hn, hpref_H a.val (le_of_lt a.isLt)]
        have : (⟨a.val % n, Nat.mod_lt _ hn⟩ : Fin n) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
        rw [this]
      have hb : pref3 n o z b = H b - H ⟨0, hn⟩ := by
        rw [pref3_eq_sum_range hn, hpref_H b.val (le_of_lt b.isLt)]
        have : (⟨b.val % n, Nat.mod_lt _ hn⟩ : Fin n) = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
        rw [this]
      have hba : H a - H b ≤ (t : ℤ) := by
        by_cases hcond : a.val = (b.val + 1) % n ∨ b.val = (a.val + 1) % n
        · have h1 := hH b a 1 (by dsimp only [bound]; rw [if_pos hcond])
          omega
        · exact hH b a (t : ℤ) (by dsimp only [bound]; rw [if_neg hcond])
      have hab' : H b - H a ≤ (t : ℤ) := by
        by_cases hcond : b.val = (a.val + 1) % n ∨ a.val = (b.val + 1) % n
        · have h1 := hH a b 1 (by dsimp only [bound]; rw [if_pos hcond])
          omega
        · exact hH a b (t : ℤ) (by dsimp only [bound]; rw [if_neg hcond])
      rw [ha, hb] at hab
      omega
    exact ⟨hcube, htot, hndet⟩
  · rintro ⟨hcube, htot, hndet⟩
    let H : Fin n → ℤ := fun u => pref3 n o z u
    have hstep : ∀ u : Fin n, H ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩ - H u = z (o u) := by
      intro u
      by_cases hlast : u.val + 1 < n
      · have hm : (⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨u.val + 1, hlast⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlast)
        rw [hm]
        dsimp only [H]
        rw [pref3_eq_sum_range hn, pref3_eq_sum_range hn, Finset.sum_range_succ]
        have hu' : (⟨u.val % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
        rw [hu']
        ring
      · have hu : u.val + 1 = n := by omega
        have hm : (⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
          Fin.ext (by show (u.val + 1) % n = 0; rw [hu, Nat.mod_self])
        rw [hm]
        dsimp only [H]
        have h0 : pref3 n o z ⟨0, hn⟩ = 0 := by
          rw [pref3_eq_sum_range hn]; simp
        have hsum : (∑ r ∈ Finset.range n, z (o ⟨r % n, Nat.mod_lt _ hn⟩)) = 0 := by
          have : (∑ r ∈ Finset.range n, z (o ⟨r % n, Nat.mod_lt _ hn⟩)) = ∑ v : Fin n, z (o v) := by
            symm
            refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
            · intro v _; exact Finset.mem_range.mpr v.isLt
            · intro v1 _ v2 _ h; exact Fin.ext h
            · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
            · intro v _
              have : (⟨v.val % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
              rw [this]
          rw [this, Equiv.sum_comp o z]
          exact htot
        have hsplit : (∑ r ∈ Finset.range (u.val + 1), z (o ⟨r % n, Nat.mod_lt _ hn⟩)) = 0 := by
          simpa [hu] using hsum
        rw [Finset.sum_range_succ] at hsplit
        have hu' : (⟨u.val % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
        rw [hu'] at hsplit
        rw [h0, pref3_eq_sum_range hn]
        linarith
    refine ⟨H, ?_, ?_⟩
    · intro u v c hc
      dsimp only [bound] at hc
      split_ifs at hc with hcond
      · injection hc with hc; subst hc
        rcases hcond with hv | hu
        · have hv' : v = ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext hv
          rw [hv', hstep u]
          have := hcube (o u); omega
        · have hu' : u = ⟨(v.val + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext hu
          rw [hu']
          have hs := hstep v
          have := hcube (o v); omega
      · injection hc with hc; subst hc
        have hnot : ¬ (t < (pref3 n o z v - pref3 n o z u).natAbs) := fun h => hndet ⟨v, u, h⟩
        dsimp only [H]
        omega
    · intro i
      dsimp only [shift, dst, src]
      have hs := hstep (o.symm i)
      rw [Equiv.apply_symm_apply] at hs
      omega

lemma valid_not_detects {n t : ℕ} (o : Fin n ≃ Fin n) (z : Fin n → ℤ)
    (hv : validVec n t z) : ¬ detects3 n t o z := by
  classical
  rcases hv with ⟨hcube, htot, hpos⟩
  rintro ⟨a, b, hab⟩
  have hsub_le : ∀ S : Finset (Fin n), (∑ i ∈ S, z i) ≤ (t : ℤ) := by
    intro S
    let P := Finset.univ.filter (fun i : Fin n => 0 < z i)
    have h1 : (∑ i ∈ S, z i) ≤ ∑ i ∈ S, if i ∈ P then (1 : ℤ) else 0 := by
      apply Finset.sum_le_sum; intro i _
      have hc := hcube i
      by_cases hi : 0 < z i
      · have hm : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [if_pos hm]; omega
      · have hnm : i ∉ P := fun h => hi (Finset.mem_filter.mp h).2
        rw [if_neg hnm]; omega
    have h2 : (∑ i ∈ S, if i ∈ P then (1 : ℤ) else 0) ≤ (P.card : ℤ) := by
      rw [← Finset.sum_filter]
      calc (∑ _i ∈ S.filter (fun i => i ∈ P), (1 : ℤ))
          ≤ ∑ _i ∈ P, (1 : ℤ) := Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => by norm_num)
        _ = (P.card : ℤ) := by simp
    have hpt : P.card ≤ t := hpos
    omega
  have hsub_abs : ∀ S : Finset (Fin n), -(t : ℤ) ≤ ∑ i ∈ S, z i := by
    intro S
    have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hsplit : (∑ i ∈ S, z i) + (∑ i ∈ Finset.univ \ S, z i) = 0 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact htot
    have hcomp := hsub_le (Finset.univ \ S)
    omega
  have hdiff_bound : ∀ u v : Fin n, u ≤ v → (pref3 n o z v - pref3 n o z u).natAbs ≤ t := by
    intro u v huv
    rw [pref3_sub_eq n o z u v huv]
    let S : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => u ≤ i ∧ i < v)).image o
    have hsum : (∑ i : Fin n, if u ≤ i ∧ i < v then z (o i) else 0) = ∑ x ∈ S, z x := by
      rw [← Finset.sum_filter, Finset.sum_image (fun a _ b _ h => o.injective h)]
    rw [hsum]
    have h1 := hsub_le S
    have h2 := hsub_abs S
    omega
  rcases le_total a b with hle | hle
  · have := hdiff_bound a b hle
    have : (pref3 n o z a - pref3 n o z b).natAbs = (pref3 n o z b - pref3 n o z a).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    omega
  · have := hdiff_bound b a hle
    omega

lemma bank_iff_covers {n t f q : ℕ} (ht : 2 ≤ t) (h2s : 2 * (t + 1) ≤ n) :
    (∃ A : Fin q → (Fin n → ℤ) → Prop,
      (∀ j, singleDef n (A j)) ∧ (∀ j z, cube3 n z → A j z → total3 n z = 0) ∧
      ∀ (z : Fin n → ℤ) (E : Finset (Fin q)), E.card ≤ f →
        (validVec n t z ↔ ∀ j, j ∉ E → A j z)) ↔
    covers3 n t f q := by
  classical
  constructor
  · rintro ⟨A, hsing, hbal, hbank⟩
    have hsub : ∀ j z, validVec n t z → A j z := by
      intro j z hv
      exact ((hbank z ∅ (Nat.zero_le f)).mp hv) j (Finset.notMem_empty j)
    have hex_ord : ∀ j : Fin q, ∃ o : Fin n ≃ Fin n,
        ∀ z, cube3 n z → total3 n z = 0 → ¬ detects3 n t o z → A j z :=
      fun j => balanced_single_detects ht h2s (A j) (hsing j) (hsub j) (hbal j)
    choose orders horders using hex_ord
    refine ⟨orders, fun z hcz htz hpos => ?_⟩
    by_contra hle
    push Not at hle
    let E : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)
    have hEcard : E.card ≤ f := by
      convert hle using 1
    have hall : ∀ j : Fin q, j ∉ E → A j z := by
      intro j hj
      have hnd : ¬ detects3 n t (orders j) z := by
        intro hd
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩)
      exact horders j z hcz htz hnd
    have hv := (hbank z E hEcard).mpr hall
    have hpt : positives3 n z ≤ t := hv.2.2
    omega
  · intro hcov
    have hfq : f < q := part1_f_lt_q n t f q h2s hcov
    obtain ⟨orders, hord⟩ := hcov
    have hex_A : ∀ j : Fin q, ∃ Aj : (Fin n → ℤ) → Prop,
        singleDef n Aj ∧ ∀ z, Aj z ↔ cube3 n z ∧ total3 n z = 0 ∧ ¬ detects3 n t (orders j) z :=
      fun j => single_of_order ht h2s (orders j)
    choose A hAsing hAspec using hex_A
    refine ⟨A, hAsing, fun j z _ hAj => ((hAspec j z).mp hAj).2.1, fun z E hEcard => ?_⟩
    constructor
    · intro hv j _
      exact (hAspec j z).mpr ⟨hv.1, hv.2.1, valid_not_detects (orders j) z hv⟩
    · intro hall
      have hne_compl : (Finset.univ \ E).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsubE : (Finset.univ : Finset (Fin q)) ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsubE
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega
      obtain ⟨j0, hj0⟩ := hne_compl
      have hj0E : j0 ∉ E := (Finset.mem_sdiff.mp hj0).2
      have hA0 := (hAspec j0 z).mp (hall j0 hj0E)
      refine ⟨hA0.1, hA0.2.1, ?_⟩
      by_contra hgt
      push Not at hgt
      have hdet := hord z hA0.1 hA0.2.1 hgt
      let D : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => detects3 n t (orders j) z)
      have hDgt : f < D.card := by
        convert hdet using 1
      have hnot_sub : ¬ D ⊆ E := by
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨j1, hj1D, hj1nE⟩ := Finset.not_subset.mp hnot_sub
      have hdet1 : detects3 n t (orders j1) z := (Finset.mem_filter.mp hj1D).2
      exact ((hAspec j1 z).mp (hall j1 hj1nE)).2.2 hdet1

lemma covers3_mono {n t f q q' : ℕ} (h2s : 2 * (t + 1) ≤ n) (hcov : covers3 n t f q) (hle : q ≤ q') :
    covers3 n t f q' := by
  classical
  have hfq : f < q := part1_f_lt_q n t f q h2s hcov
  have hqpos : 0 < q := by omega
  obtain ⟨orders, hord⟩ := hcov
  let orders' : Fin q' → (Fin n ≃ Fin n) := fun j =>
    if hj : j.val < q then orders ⟨j.val, hj⟩ else orders ⟨0, hqpos⟩
  refine ⟨orders', fun z hcz htz hpos => ?_⟩
  have h1 := hord z hcz htz hpos
  let S := @Finset.filter (Fin q) (fun j => detects3 n t (orders j) z) (Classical.decPred _) Finset.univ
  let S' := @Finset.filter (Fin q') (fun j => detects3 n t (orders' j) z) (Classical.decPred _) Finset.univ
  have hcard : S.card ≤ S'.card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin q => (⟨j.val, lt_of_lt_of_le j.isLt hle⟩ : Fin q')) ?_ ?_
    · intro j hj
      have hj' : detects3 n t (orders j) z := (Finset.mem_filter.mp hj).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      dsimp only [orders']
      rw [dif_pos j.isLt]
      exact hj'
    · intro a _ b _ h
      have h' : (⟨a.val, lt_of_lt_of_le a.isLt hle⟩ : Fin q') = ⟨b.val, lt_of_lt_of_le b.isLt hle⟩ := h
      exact Fin.ext (congrArg (fun x : Fin q' => x.val) h')
  exact lt_of_lt_of_le h1 hcard

end PEqualNP.Outside.L_lib_2438_aux.Part2


theorem PEqualNP.Outside.L_lib_2438 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t f b : ℕ, 2 ≤ t → 2*(t+1) ≤ n → 0 < b →
  let side := n+2*t
  let l := 2
  let p := b+l
  let D := side*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (color : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → color x y ≠ color (x+1) y) ∧
    (y < D → mesh x (y+1) → color x y ≠ color x (y+1))
  let rim := fun (color : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (color x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (color : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (color (x+i) y) (color (x+i+1) y)
  let vy := fun (color : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (color x (y+i)) (color x (y+i+1))
  let around := fun (color : C) (x y : ℕ) =>
    hx color x y + vy color (x+l) y - hx color x (y+l) - vy color x y
  let F := Fin side × Fin side
  let V := F → ℤ
  let fits := fun (w : V) => ∃ color : C, legal color ∧ rim color ∧
    ∀ i : F, around color (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin n → ℤ) (h : F) =>
    if h.1.val < t ∧ h.2.val = t+n+h.1.val then (-1 : ℤ)
    else if h.2.val < t ∧ h.1.val = t+n+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin n, if h.1.val = t+i.val then z i else 0
    else 0
  let I := Fin n
  let W := I → ℤ
  let cube := fun (z : W) => ∀ i, (z i).natAbs ≤ 1
  let total := fun (z : W) => ∑ i, z i
  let positives := fun (z : W) => (Finset.univ.filter (fun i => 0 < z i)).card
  let pref := fun (o : I ≃ I) (z : W) (a : I) => ∑ i : I, if i < a then z (o i) else 0
  let detects := fun (o : I ≃ I) (z : W) =>
    ∃ u v : I, t < (pref o z u - pref o z v).natAbs
  let covers := fun (q : ℕ) => ∃ orders : Fin q → (I ≃ I), ∀ z : W,
    cube z → total z = 0 → t < positives z →
    f < (Finset.univ.filter (fun j => detects (orders j) z)).card
  let single := fun (A : W → Prop) =>
    ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : I → Fin N) (shift : I → ℤ), ∀ z, A z ↔
        ∃ H : Fin N → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i, z i = shift i + H (dst i) - H (src i)
  let bank := fun (q : ℕ) => ∃ A : Fin q → W → Prop,
    (∀ j, single (A j)) ∧ (∀ j z, cube z → A j z → total z = 0) ∧
    ∀ (z : W) (E : Finset (Fin q)), E.card ≤ f →
      (fits (profile z) ↔ ∀ j, j ∉ E → A j z)
  let s := t+1
  let M := Nat.choose (2*s) s
  (∀ q, bank q ↔ covers q) ∧
    ∃ h : ℕ, (∀ q, bank q ↔ h ≤ q) ∧ f < h ∧
      n ≤ 2+3*2^(h-f) ∧ (f+1)*M ≤ 2*s*h ∧
      ∀ d : ℕ, n ≤ 2^d → h ≤ 8*s*M*(2*f+2*d+1) := by
  intro n t f b ht h2s hb side l p D mesh C legal rim step hx vy around F V fits profile
    I W cube total positives pref detects covers single bank s M
  have hpos_eq : positives = PEqualNP.Outside.L_lib_2438_aux.Cov2437.positives3 n := by
    funext z
    dsimp only [positives, PEqualNP.Outside.L_lib_2438_aux.Cov2437.positives3]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hpref_eq : pref = PEqualNP.Outside.L_lib_2438_aux.Cov2437.pref3 n := by
    funext o z a
    dsimp only [pref, PEqualNP.Outside.L_lib_2438_aux.Cov2437.pref3]
    refine Finset.sum_congr rfl fun i _ =>
      PEqualNP.Outside.L_lib_2438_aux.Cov2437.ite_dec_eq _ _ _ _ _
  have hdet_eq : detects = PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3 n t := by
    funext o z
    dsimp only [detects, PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3]
    rw [hpref_eq]
  have hcov_eq : covers = PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3 n t f := by
    funext q
    dsimp only [covers, PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3, cube, total]
    rw [hpos_eq, hdet_eq]
    apply propext
    constructor
    · rintro ⟨orders, hord⟩
      refine ⟨orders, fun z hc ht0 hp => ?_⟩
      have h1 := hord z hc ht0 hp
      have heq : (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3 n t (orders j) z)
          (fun j => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3 n t (orders j) z)
          (Classical.decPred _) Finset.univ).card := by
        congr 1
      rwa [← heq]
    · rintro ⟨orders, hord⟩
      refine ⟨orders, fun z hc ht0 hp => ?_⟩
      have h1 := hord z hc ht0 hp
      have heq : (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3 n t (orders j) z)
          (fun j => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin q) (fun j => PEqualNP.Outside.L_lib_2438_aux.Cov2437.detects3 n t (orders j) z)
          (Classical.decPred _) Finset.univ).card := by
        congr 1
      rwa [heq]
  have hfits_eq : ∀ z : W, fits (profile z) ↔ PEqualNP.Outside.L_lib_2438_aux.Part2.validVec n t z := by
    intro z
    have hprof_eq : profile z = PEqualNP.Outside.L_lib_2438_aux.Part1.prof n t z := by
      funext h
      dsimp only [profile, PEqualNP.Outside.L_lib_2438_aux.Part1.prof]
      by_cases h1 : h.1.val < t ∧ h.2.val = t + n + h.1.val
      · simp [h1]
      · by_cases h2 : h.2.val < t ∧ h.1.val = t + n + h.2.val
        · simp [h1, h2]
        · by_cases h3 : h.1.val = h.2.val
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
    have hstep_eq : step = PEqualNP.Outside.L_lib_2438_aux.Mesh.step := by
      funext a c
      dsimp only [step, PEqualNP.Outside.L_lib_2438_aux.Mesh.step]
      exact PEqualNP.Outside.L_lib_2438_aux.Cov2437.ite_dec_eq _ _ _ _ _
    have haround_eq : ∀ color x y,
        around color x y = PEqualNP.Outside.L_lib_2438_aux.Mesh.circ color x y 2 2 := by
      intro color x y
      dsimp only [around, hx, vy, l, PEqualNP.Outside.L_lib_2438_aux.Mesh.circ,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.east, PEqualNP.Outside.L_lib_2438_aux.Mesh.north,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.path]
      rw [hstep_eq]
    have hposs : fits (profile z) ↔
        PEqualNP.Outside.L_lib_2438_aux.Mesh.General.possible b 2
          (PEqualNP.Outside.L_lib_2438_aux.Part1.prof n t z) := by
      rw [hprof_eq]
      dsimp only [fits, legal, rim, mesh, p, D, l, side,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.General.possible,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.legal,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.rim,
        PEqualNP.Outside.L_lib_2438_aux.Mesh.mesh]
      constructor
      · rintro ⟨color, hleg, hrim, hw⟩
        refine ⟨color, hleg, hrim, fun i => ?_⟩
        rw [← haround_eq]
        exact hw i
      · rintro ⟨color, hleg, hrim, hw⟩
        refine ⟨color, hleg, hrim, fun i => ?_⟩
        rw [haround_eq]
        exact hw i
    rw [hposs]
    exact PEqualNP.Outside.L_lib_2438_aux.Part1.prof_possible_iff z
  have hbank_iff : ∀ q, bank q ↔ PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3 n t f q := by
    intro q
    have h1 : bank q ↔ (∃ A : Fin q → (Fin n → ℤ) → Prop,
        (∀ j, PEqualNP.Outside.L_lib_2438_aux.Part2.singleDef n (A j)) ∧
        (∀ j z, PEqualNP.Outside.L_lib_2438_aux.Cov2437.cube3 n z → A j z →
          PEqualNP.Outside.L_lib_2438_aux.Cov2437.total3 n z = 0) ∧
        ∀ (z : Fin n → ℤ) (E : Finset (Fin q)), E.card ≤ f →
          (PEqualNP.Outside.L_lib_2438_aux.Part2.validVec n t z ↔ ∀ j, j ∉ E → A j z)) := by
      dsimp only [bank, single, cube, total, PEqualNP.Outside.L_lib_2438_aux.Part2.singleDef,
        PEqualNP.Outside.L_lib_2438_aux.Part2.Feas,
        PEqualNP.Outside.L_lib_2438_aux.Cov2437.cube3,
        PEqualNP.Outside.L_lib_2438_aux.Cov2437.total3]
      constructor
      · rintro ⟨A, h1, h2, h3⟩
        refine ⟨A, h1, h2, fun z E hE => ?_⟩
        rw [← hfits_eq z]
        exact h3 z E hE
      · rintro ⟨A, h1, h2, h3⟩
        refine ⟨A, h1, h2, fun z E hE => ?_⟩
        rw [hfits_eq z]
        exact h3 z E hE
    rw [h1]
    exact PEqualNP.Outside.L_lib_2438_aux.Part2.bank_iff_covers ht h2s
  have hbank_cov : ∀ q, bank q ↔ covers q := by
    intro q
    rw [hbank_iff q, hcov_eq]
  refine ⟨hbank_cov, ?_⟩
  have hex : ∃ q, PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3 n t f q :=
    ⟨8 * (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) * (2 * f + 2 * n + 1),
      PEqualNP.Outside.L_lib_2438_aux.Cov2437.part4_prob_bound n t f n ht h2s
        (le_of_lt Nat.lt_two_pow_self)⟩
  classical
  let h := Nat.find hex
  have hh_cov : PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3 n t f h := Nat.find_spec hex
  have hh_min : ∀ q, PEqualNP.Outside.L_lib_2438_aux.Cov2437.covers3 n t f q → h ≤ q :=
    fun q hq => Nat.find_min' hex hq
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hbank_iff q]
    exact ⟨fun hq => hh_min q hq,
      fun hle => PEqualNP.Outside.L_lib_2438_aux.Part2.covers3_mono h2s hh_cov hle⟩
  · exact PEqualNP.Outside.L_lib_2438_aux.Cov2437.part1_f_lt_q n t f h h2s hh_cov
  · exact PEqualNP.Outside.L_lib_2438_aux.Cov2437.part2_n_bound n t f h ht h2s hh_cov
  · exact PEqualNP.Outside.L_lib_2438_aux.Cov2437.part3_count_bound n t f h h2s hh_cov
  · intro d hnd
    exact hh_min _ (PEqualNP.Outside.L_lib_2438_aux.Cov2437.part4_prob_bound n t f d ht h2s hnd)
