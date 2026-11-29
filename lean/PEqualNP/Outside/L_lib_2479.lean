import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh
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

end PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh

namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.General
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

end PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.General

namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.Several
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

end PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.Several

namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Part1

open PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh
open PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.General
open PEqualNP.Outside.L_lib_2479_aux.Tile.Mesh.Several

def prof {n : ℕ} (k : ℕ) (z : Fin n → ℤ) (h : Cell (n + 2 * k)) : ℤ :=
  if h.1.val < k ∧ h.2.val = (k + n) + h.1.val then (-1 : ℤ)
  else if h.2.val < k ∧ h.1.val = (k + n) + h.2.val then 1
  else if h.1.val = h.2.val then
    ∑ i : Fin n, if h.1.val = k + i.val then z i else 0
  else 0

def negCell {n k : ℕ} (r : Fin k) : Cell (n + 2 * k) :=
  (⟨r.val, by omega⟩, ⟨(k + n) + r.val, by omega⟩)

def posCell {n k : ℕ} (r : Fin k) : Cell (n + 2 * k) :=
  (⟨(k + n) + r.val, by omega⟩, ⟨r.val, by omega⟩)

def diagCell {n k : ℕ} (i : Fin n) : Cell (n + 2 * k) :=
  (⟨k + i.val, by omega⟩, ⟨k + i.val, by omega⟩)

lemma prof_negCell {n k : ℕ} (r : Fin k) (z : Fin n → ℤ) :
    prof k z (negCell r) = -1 := by
  simp only [prof, negCell, r.isLt, true_and, ↓reduceIte]

lemma prof_posCell {n k : ℕ} (r : Fin k) (z : Fin n → ℤ) :
    prof k z (posCell r) = 1 := by
  have h1 : ¬ ((k + n) + r.val < k ∧ r.val = (k + n) + ((k + n) + r.val)) := by omega
  simp only [prof, posCell, h1, ↓reduceIte, r.isLt, true_and]

lemma prof_diagCell {n k : ℕ} (i : Fin n) (z : Fin n → ℤ) :
    prof k z (diagCell i) = z i := by
  have h1 : ¬ (k + i.val < k ∧ k + i.val = (k + n) + (k + i.val)) := by omega
  simp only [prof, diagCell, h1, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : k + i.val ≠ k + j.val := by
      intro h; exact hji (Fin.ext (by omega))
    exact if_neg hne
  · intro h; exact absurd (Finset.mem_univ i) h

lemma prof_ne_zero_cases {n k : ℕ} {z : Fin n → ℤ} {h : Cell (n + 2 * k)} (hnz : prof k z h ≠ 0) :
    (∃ r : Fin k, h = negCell r) ∨
    (∃ r : Fin k, h = posCell r) ∨
    (∃ i : Fin n, h = diagCell i) := by
  unfold prof at hnz
  split_ifs at hnz with h1 h2 h3
  · exact Or.inl ⟨⟨h.1.val, h1.1⟩, Prod.ext (Fin.ext rfl) (Fin.ext h1.2)⟩
  · exact Or.inr (Or.inl ⟨⟨h.2.val, h2.1⟩, Prod.ext (Fin.ext h2.2) (Fin.ext rfl)⟩)
  · by_cases hlt : k ≤ h.1.val ∧ h.1.val < (k + n)
    · refine Or.inr (Or.inr ⟨⟨h.1.val - k, by omega⟩, Prod.ext (Fin.ext (by dsimp [diagCell]; omega))
        (Fin.ext (by dsimp [diagCell]; omega))⟩)
    · exfalso; apply hnz
      apply Finset.sum_eq_zero
      intro i _
      have : h.1.val ≠ k + i.val := by omega
      simp [this]
  · exact absurd rfl hnz

lemma prof_separate {n k : ℕ} (z : Fin n → ℤ) : Separate (prof k z) := by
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

lemma negCell_inj {n k : ℕ} : Function.Injective (@negCell n k) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [negCell] at this
  exact Fin.ext this

lemma posCell_inj {n k : ℕ} : Function.Injective (@posCell n k) := by
  intro a b h
  have := congrArg (fun p => p.2.val) h
  dsimp [posCell] at this
  exact Fin.ext this

lemma diagCell_inj {n k : ℕ} : Function.Injective (@diagCell n k) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [diagCell] at this
  exact Fin.ext (by omega)

lemma prof_sum_univ {n k : ℕ} (z : Fin n → ℤ) :
    (∑ h : Cell (n + 2 * k), prof k z h) = ∑ i : Fin n, z i := by
  let Sneg : Finset (Cell (n + 2 * k)) := Finset.univ.image negCell
  let Spos : Finset (Cell (n + 2 * k)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (n + 2 * k)) := Finset.univ.image diagCell
  have hd12 : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, posCell] at this; omega
  have hd13 : Disjoint Sneg Sdiag := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, diagCell] at this; omega
  have hd23 : Disjoint Spos Sdiag := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [posCell, diagCell] at this; omega
  have hsupp : ∀ h : Cell (n + 2 * k), h ∉ Sneg ∪ Spos ∪ Sdiag → prof k z h = 0 := by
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
  have s1 : (∑ h ∈ Sneg, prof k z h) = -((k : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => negCell_inj h)]
    simp [prof_negCell]
  have s2 : (∑ h ∈ Spos, prof k z h) = ((k : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => posCell_inj h)]
    simp [prof_posCell]
  have s3 : (∑ h ∈ Sdiag, prof k z h) = ∑ i : Fin n, z i := by
    rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
    exact Finset.sum_congr rfl (fun i _ => prof_diagCell i z)
  rw [s1, s2, s3]
  omega

lemma prof_cap_iff {n k : ℕ} (z : Fin n → ℤ) :
    (∀ h : Cell (n + 2 * k), 3 * (prof k z h).natAbs ≤ 2 * 2) ↔ ∀ i : Fin n, (z i).natAbs ≤ 1 := by
  constructor
  · intro h i
    have hi := h (diagCell i)
    rw [prof_diagCell] at hi
    omega
  · intro hz h
    by_cases hnz : prof k z h = 0
    · rw [hnz]; simp
    · rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
      · rw [prof_negCell]; norm_num
      · rw [prof_posCell]; norm_num
      · rw [prof_diagCell]; have := hz i; omega

lemma prof_ideals_iff {n k : ℕ} (hk : 1 ≤ k) (z : Fin n → ℤ)
    (htot : (∑ i : Fin n, z i) = 0)
    (hcube : ∀ i : Fin n, (z i).natAbs ≤ 1) :
    (∀ I : Finset (Cell (n + 2 * k)), (∀ h ∈ I, ∀ a, Before a h → a ∈ I) →
      (∑ h ∈ I, prof k z h) ≤ 0) ↔
    (Finset.univ.filter (fun i : Fin n => z i = 1)).card ≤ k := by
  classical
  let Sneg : Finset (Cell (n + 2 * k)) := Finset.univ.image negCell
  let Spos : Finset (Cell (n + 2 * k)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (n + 2 * k)) := Finset.univ.image diagCell
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z i = 1)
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
  have hsum_split : ∀ I : Finset (Cell (n + 2 * k)),
      (∑ h ∈ I, prof k z h) =
        -((I ∩ Sneg).card : ℤ) + ((I ∩ Spos).card : ℤ) + ∑ h ∈ I ∩ Sdiag, prof k z h := by
    intro I
    have hsub : I ∩ (Sneg ∪ Spos ∪ Sdiag) ⊆ I := Finset.inter_subset_left
    have hzero : ∀ h ∈ I, h ∉ I ∩ (Sneg ∪ Spos ∪ Sdiag) → prof k z h = 0 := by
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
    have s1 : (∑ h ∈ I ∩ Sneg, prof k z h) = -((I ∩ Sneg).card : ℤ) := by
      have : ∀ h ∈ I ∩ Sneg, prof k z h = -1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_negCell r z
      rw [Finset.sum_congr rfl this]; simp
    have s2 : (∑ h ∈ I ∩ Spos, prof k z h) = ((I ∩ Spos).card : ℤ) := by
      have : ∀ h ∈ I ∩ Spos, prof k z h = 1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_posCell r z
      rw [Finset.sum_congr rfl this]; simp
    rw [s1, s2]
  constructor
  · intro hI
    let T : Finset (Cell (n + 2 * k)) := Sneg ∪ P.image (@diagCell n k)
    let I : Finset (Cell (n + 2 * k)) := Finset.univ.filter (fun a => ∃ h ∈ T, Before a h)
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
      have h1 : (k + n) + r.val ≤ h0.1.val := hbef.1
      rcases Finset.mem_union.mp hh0 with hN | hD
      · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN; dsimp [negCell] at h1; omega
      · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hD; dsimp [diagCell] at h1; omega
    have hdiag_eq : I ∩ Sdiag = P.image (@diagCell n k) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Sdiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, i, rfl⟩
        obtain ⟨h0, hh0, hbef⟩ := (Finset.mem_filter.mp hxI).2
        rcases Finset.mem_union.mp hh0 with hN | hD
        · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN
          have h1 : k + i.val ≤ r'.val := hbef.1; omega
        · obtain ⟨i', hi'P, rfl⟩ := Finset.mem_image.mp hD
          have h1 : k + i.val ≤ k + i'.val := hbef.1
          have h2 : k + i'.val ≤ k + i.val := hbef.2
          have : i = i' := Fin.ext (by omega)
          exact ⟨i', hi'P, by rw [this]⟩
      · rintro ⟨i, hiP, rfl⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, diagCell i,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiP, rfl⟩), le_rfl, le_rfl⟩, i, rfl⟩
    rw [hneg_eq, hpos_eq, hdiag_eq] at hle
    have hcneg : Sneg.card = k := by
      rw [Finset.card_image_of_injective _ negCell_inj]; simp
    have hsdiag : (∑ h ∈ P.image (@diagCell n k), prof k z h) = (P.card : ℤ) := by
      rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
      have : ∀ i ∈ P, prof k z (diagCell i) = 1 := by
        intro i hi; rw [prof_diagCell]; exact (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this]; simp
    rw [hcneg, hsdiag] at hle
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hle
    change P.card ≤ k
    omega
  · intro hPk I hI_closed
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
          ⟨Fin.le_def.mpr (by dsimp [negCell, posCell]; omega), Fin.le_def.mpr (by dsimp [negCell, posCell]; omega)⟩
      have hdiag_eq : I ∩ Sdiag = Sdiag := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have := i.isLt; have := r0.isLt
        exact hI_closed (posCell r0) hx0I (diagCell i)
          ⟨Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega), Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega)⟩
      rw [hneg_eq, hdiag_eq]
      have hcneg : Sneg.card = k := by
        rw [Finset.card_image_of_injective _ negCell_inj]; simp
      have hcpos : (I ∩ Spos).card ≤ k := by
        calc (I ∩ Spos).card ≤ Spos.card := Finset.card_le_card Finset.inter_subset_right
          _ = k := by rw [Finset.card_image_of_injective _ posCell_inj]; simp
      have hsdiag : (∑ h ∈ Sdiag, prof k z h) = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
        rw [Finset.sum_congr rfl (fun i _ => prof_diagCell i z), htot]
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
            ⟨Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega), Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega)⟩
        rw [hneg_eq]
        have hcneg : Sneg.card = k := by
          rw [Finset.card_image_of_injective _ negCell_inj]; simp
        have hsdiag_le : (∑ h ∈ I ∩ Sdiag, prof k z h) ≤ (P.card : ℤ) := by
          have h1 : (∑ h ∈ I ∩ Sdiag, prof k z h) ≤ ∑ h ∈ I ∩ Sdiag, if h ∈ P.image (@diagCell n k) then (1 : ℤ) else 0 := by
            apply Finset.sum_le_sum
            intro h hh
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2
            rw [prof_diagCell]
            have hzi := hcube i
            by_cases hi1 : z i = 1
            · have hm : diagCell (k := k) i ∈ P.image (@diagCell n k) :=
                Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩
              rw [if_pos hm, hi1]
            · split_ifs <;> omega
          have h2 : (∑ h ∈ I ∩ Sdiag, if h ∈ P.image (@diagCell n k) then (1 : ℤ) else 0) ≤
              ∑ h ∈ P.image (@diagCell n k), (1 : ℤ) := by
            rw [← Finset.sum_filter]
            have hsub : (I ∩ Sdiag).filter (fun h => h ∈ P.image (@diagCell n k)) ⊆ P.image (@diagCell n k) :=
              fun x hx => (Finset.mem_filter.mp hx).2
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
          have h3 : (∑ h ∈ P.image (@diagCell n k), (1 : ℤ)) = (P.card : ℤ) := by
            simp [Finset.card_image_of_injective _ diagCell_inj]
          linarith
        rw [hcneg]
        have hPk' : P.card ≤ k := hPk
        omega
      · have hdiag_emp : I ∩ Sdiag = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdiag_ne
        rw [hdiag_emp, Finset.sum_empty]
        omega

lemma possible_prof_iff {n k b : ℕ} (hk : 1 ≤ k) (z : Fin n → ℤ) :
    possible b 2 (prof k z) ↔
      (∀ i : Fin n, (z i).natAbs ≤ 1) ∧
      (∑ i : Fin n, z i) = 0 ∧
      (Finset.univ.filter (fun i : Fin n => z i = 1)).card ≤ k := by
  rw [characterization (b := b) (le_refl 2) (prof k z) (prof_separate z)]
  rw [prof_sum_univ, prof_cap_iff]
  constructor
  · rintro ⟨htot, hcube, hideals⟩
    exact ⟨hcube, htot, (prof_ideals_iff hk z htot hcube).mp hideals⟩
  · rintro ⟨hcube, htot, hpk⟩
    exact ⟨htot, hcube, (prof_ideals_iff hk z htot hcube).mpr hpk⟩

end PEqualNP.Outside.L_lib_2479_aux.Tile.Part1

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset

lemma margin (s n : ℕ) (hs : 2 ≤ s) (hn : 2*s ≤ n) :
    let M := (2*s).choose s
    let U := (n-1).factorial / 2
    let D := 2*s*U / M
    0 < D ∧ M*D = 2*s*U := by
  dsimp only
  have htwo : 2 ∣ s.factorial := Nat.dvd_factorial (by decide) hs
  have hM := Nat.choose_pos (n := 2*s) (k := s) (by omega)
  have hpos := Nat.factorial_pos s
  have hpos' := Nat.factorial_pos (n-1)
  have h2 : 2 ∣ (n-1).factorial := Nat.dvd_factorial (by decide) (by omega)
  have he : 2*((n-1).factorial/2) = (n-1).factorial := Nat.mul_div_cancel' h2
  have hh := Nat.choose_mul_factorial_mul_factorial (n := 2*s) (k := s) (by omega)
  rw [show 2*s-s=s by omega] at hh
  have hv : (2*s).factorial = (2*s)*(2*s-1).factorial := by
    conv_lhs => rw [show 2*s=(2*s-1)+1 by omega, Nat.factorial_succ]
    rw [show 2*s-1+1=2*s by omega]
  obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial (show 2*s-1 ≤ n-1 by omega)
  obtain ⟨d,hd⟩ := htwo
  have hn': 2*s*((n-1).factorial/2) =
      (2*s).choose s * (d*s.factorial*c) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = 2*s*(2*((n-1).factorial/2)) := by ring
      _ = (2*s)*((2*s-1).factorial*c) := by rw [he,hc]
      _ = (2*s).factorial*c := by rw [hv]; ring
      _ = _ := by rw [← hh]; nth_rewrite 1 [hd]; ring
  have hu : 0 < (n-1).factorial/2 := by omega
  have hp : 0 < 2*s*((n-1).factorial/2) := by positivity
  rw [hn',Nat.mul_div_cancel_left _ hM]
  exact ⟨by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hn'; omega,rfl⟩

lemma eventually_flat (f : ℕ → ℕ) (hf : ∀ k, f (k+1) ≤ f k) :
    ∃ K, ∀ k ≥ K, f k = f K := by
  classical
  have hex : ∃ y, ∃ k, f k=y := ⟨_,0,rfl⟩
  obtain ⟨K,hK⟩ := Nat.find_spec hex
  refine ⟨K,fun k hk => le_antisymm ((antitone_nat_of_succ_le hf) hk) ?_⟩
  rw [hK]
  exact Nat.find_min' hex ⟨k,rfl⟩

lemma periodic_cost (P M D U : ℕ) (h : ℕ → ℕ) (hP : 0<P) (hD : 0<D)
    (he : M*D=P*U) (hzero : h 0=0) (lo : ∀ m, M*m ≤ P*h m)
    (step : ∀ m, h (m+D) ≤ h m+U) :
    (∀ a, h (a*D)=a*U) ∧ ∃ m₀, ∀ m ≥ m₀, h (m+D)=h m+U := by
  have up : ∀ a, h (a*D) ≤ a*U := by
    intro a
    induction a with
    | zero => simp [hzero]
    | succ a ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (step _).trans (Nat.add_le_add_right ih U)
  constructor
  · intro a
    apply le_antisymm (up a)
    refine Nat.le_of_mul_le_mul_left ?_ hP
    calc P*(a*U) = a*(P*U) := by ring
         _ = M*(a*D) := by rw [← he]; ring
         _ ≤ P*h (a*D) := lo _
  · let slack := fun m => P*h m - M*m
    have balance (m) : slack m + M*m = P*h m := Nat.sub_add_cancel (lo m)
    have descend (m) : slack (m+D) ≤ slack m := by
      have h1 := balance (m+D)
      have h2 := balance m
      have h3 := Nat.mul_le_mul_left P (step m)
      rw [Nat.mul_add,← he] at h3
      rw [Nat.mul_add] at h1
      omega
    have each (r : Fin D) : ∃ K : ℕ, ∀ k ≥ K, slack (r.val+k*D) = slack (r.val+K*D) := by
      apply eventually_flat
      intro k
      simpa only [Nat.succ_mul,Nat.add_assoc] using descend (r.val+k*D)
    choose K hk using each
    let bound := Finset.univ.sup K
    refine ⟨bound*D,?_⟩
    intro m hm
    let r : Fin D := ⟨m%D,Nat.mod_lt _ hD⟩
    let k := m/D
    have hr : K r ≤ bound := Finset.le_sup (f := K) (Finset.mem_univ r)
    have hb : bound ≤ k := (Nat.le_div_iff_mul_le hD).mpr hm
    have splitM : r.val+k*D=m := by exact Nat.mod_add_div' _ _
    have splitD : r.val+(k+1)*D=m+D := by rw [Nat.succ_mul,← Nat.add_assoc,splitM]
    have stable := (hk r (k+1) (by omega)).trans (hk r k (by omega)).symm
    rw [splitD,splitM] at stable
    have h1 := balance (m+D)
    have h2 := balance m
    rw [Nat.mul_add,he] at h1
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [Nat.mul_add]
    omega
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
noncomputable section
open Classical
def Single {n : ℕ} (A : (Fin n → ℤ) → Prop) := ∃ (N : ℕ) (b : Fin N → Fin N → Option ℤ)
    (u v : Fin n → Fin N) (d : Fin n → ℤ), ∀ z, A z ↔
      ∃ H : Fin N → ℤ, (∀ a f c, b a f = some c → H f - H a ≤ c) ∧ ∀ r, z r = d r + H (v r) - H (u r)
def pad {k n : ℕ} (z : Fin k → ℤ) (r : Fin n) : ℤ := if h : r.val < k then z ⟨r.val,h⟩ else 0
def collapse (s : Finset ℤ) := if h : s.Nonempty then some (s.min' h) else none
lemma collapse_iff (s : Finset ℤ) (d : ℤ) :
    (∀ c, collapse s = some c → d ≤ c) ↔ ∀ c ∈ s, d ≤ c := by
  by_cases h : s.Nonempty
  · simp only [collapse,h,↓reduceDIte,Option.some.injEq,forall_eq']
    exact ⟨fun hb c hc => hb.trans (min'_le _ _ hc),fun hb => hb _ (min'_mem _ _)⟩
  · obtain rfl := not_nonempty_iff_eq_empty.mp h
    simp [collapse]
lemma restrict_single {k n : ℕ} (hn : k ≤ n) {A : (Fin n → ℤ) → Prop} (ha : Single A) :
    Single (fun z : Fin k → ℤ => A (pad z)) := by
  obtain ⟨N,b,u,v,d,ha⟩ := ha
  let inc : Fin k → Fin n := Fin.castLE hn
  let lim := fun (a f : Fin N) => ((b a f).toFinset) ∪
      ((univ.filter fun r : Fin n => k ≤ r.val ∧ u r = a ∧ v r = f).image fun r => -d r) ∪
      ((univ.filter fun r : Fin n => k ≤ r.val ∧ v r = a ∧ u r = f).image d)
  refine ⟨N,(fun a f => collapse (lim a f)),u ∘ inc,v ∘ inc,d ∘ inc,?_⟩
  intro z
  change A (pad z) ↔ _
  rw [ha]
  constructor
  · rintro ⟨H,ho,hz⟩
    refine ⟨H,?_,?_⟩
    · intro a f
      apply (collapse_iff _ _).mpr
      intro c hc
      rcases mem_union.mp hc with h0|h1
      · rcases mem_union.mp h0 with h0|h0
        · apply ho a f c
          cases hb : b a f with
          | none => simp [hb] at h0
          | some val => simp [hb] at h0; exact congrArg some h0.symm
        · obtain ⟨r,hr,rfl⟩ := mem_image.mp h0
          obtain ⟨_,hkr,rfl,rfl⟩ := mem_filter.mp hr
          have e := hz r
          simp [pad,not_lt.mpr hkr] at e
          omega
      · obtain ⟨r,hr,rfl⟩ := mem_image.mp h1
        obtain ⟨_,hkr,rfl,rfl⟩ := mem_filter.mp hr
        have e := hz r
        simp [pad,not_lt.mpr hkr] at e
        omega
    · intro i
      simpa [pad,inc,i.isLt,Function.comp_def] using hz (inc i)
  · rintro ⟨H,hb,hz⟩
    have hlim (a f) := (collapse_iff _ _).mp (hb a f)
    refine ⟨H,?_,?_⟩
    · intro a f c hc
      apply hlim a f
      apply mem_union_left
      apply mem_union_left
      simp [hc]
    · intro r
      by_cases hr : r.val < k
      · simpa [pad,hr,inc,Function.comp_def] using hz ⟨r.val,hr⟩
      · have h1 : -d r ∈ lim (u r) (v r) := mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,Nat.le_of_not_lt hr,rfl,rfl⟩,rfl⟩))
        have h2 : d r ∈ lim (v r) (u r) := mem_union_right _
            (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,Nat.le_of_not_lt hr,rfl,rfl⟩,rfl⟩)
        have := hlim _ _ _ h1
        have := hlim _ _ _ h2
        simp only [pad,hr,↓reduceDIte]
        omega

lemma erasures {V : Type*} {m q : ℕ} (hm : 0<m) (valid : V → Prop) (A : Fin q → V → Prop) :
    (∀ z (E : Finset (Fin q)), E.card < m → (valid z ↔ ∀ j, j ∉ E → A j z)) ↔
    (∀ z, valid z → ∀ j, A j z) ∧
    ∀ z, ¬valid z → m ≤ (univ.filter fun j => ¬ A j z).card := by
  constructor
  · intro h
    constructor
    · intro z hz j
      exact (h z ∅ (by simpa)).mp hz j (notMem_empty _)
    · intro z hz
      by_contra! hlt
      apply hz
      apply (h z _ hlt).mpr
      intro j hj
      by_contra hn
      exact hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
  · rintro ⟨good,bad⟩ z E he
    refine ⟨fun hz j _ => good z hz j,?_⟩
    intro hall
    by_contra hn
    have hs : univ.filter (fun j => ¬ A j z) ⊆ E := by
      intro j hj
      by_contra hje
      exact (mem_filter.mp hj).2 (hall j hje)
    have := card_le_card hs
    have := bad z hn
    omega
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Part2

def arcDef {k : ℕ} (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) => ((order.symm i).val + 2 * k - start.val) % (2 * k) < k)

def coversDef (k q : ℕ) : Prop :=
  ∃ orders : Fin q → (Fin (2 * k) ≃ Fin (2 * k)),
    ∀ S : Finset (Fin (2 * k)), S.card = k → ∃ j t, arcDef (orders j) t = S

lemma arcDef_card {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) :
    (arcDef order start).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card = (arcDef order start).card := by
    apply Finset.card_bij (fun r _ => order ⟨(start.val + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      dsimp only
      have h1 : ((start.val + r.val) % (2 * k) + 2 * k - start.val) % (2 * k) = r.val := by
        have hs := start.isLt
        have hr := r.isLt
        by_cases hsum : start.val + r.val < 2 * k
        · rw [Nat.mod_eq_of_lt hsum]
          have : start.val + r.val + 2 * k - start.val = r.val + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show r.val < 2 * k by omega)]
        · have hmod : (start.val + r.val) % (2 * k) = start.val + r.val - 2 * k := by
            have hlt2 : start.val + r.val - 2 * k < 2 * k := by omega
            have heq : start.val + r.val = (start.val + r.val - 2 * k) + 2 * k := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          have : start.val + r.val - 2 * k + 2 * k - start.val = r.val := by omega
          rw [this, Nat.mod_eq_of_lt (show r.val < 2 * k by omega)]
      rw [h1]
      exact r.isLt
    · intro r1 _ r2 _ heq
      have h1 := order.injective heq
      have hv := congrArg Fin.val h1
      dsimp only at hv
      have hs := start.isLt
      have hr1 := r1.isLt
      have hr2 := r2.isLt
      have hmod_eq : ∀ r : Fin k, (start.val + r.val) % (2 * k) =
          if start.val + r.val < 2 * k then start.val + r.val else start.val + r.val - 2 * k := by
        intro r
        have hr := r.isLt
        by_cases hlt : start.val + r.val < 2 * k
        · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
        · rw [if_neg hlt]
          have hlt2 : start.val + r.val - 2 * k < 2 * k := by omega
          have heq' : start.val + r.val = (start.val + r.val - 2 * k) + 2 * k := by omega
          conv_lhs => rw [heq']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod_eq r1, hmod_eq r2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · intro i hi
      have hcond := (Finset.mem_filter.mp hi).2
      let rval := ((order.symm i).val + 2 * k - start.val) % (2 * k)
      refine ⟨⟨rval, hcond⟩, Finset.mem_univ _, ?_⟩
      apply order.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Fin.ext
      dsimp only [rval]
      have hs := start.isLt
      have hx := (order.symm i).isLt
      by_cases hge : start.val ≤ (order.symm i).val
      · have h1 : ((order.symm i).val + 2 * k - start.val) % (2 * k) = (order.symm i).val - start.val := by
          have heq : (order.symm i).val + 2 * k - start.val = ((order.symm i).val - start.val) + 2 * k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : start.val + ((order.symm i).val - start.val) = (order.symm i).val := by omega
        rw [this, Nat.mod_eq_of_lt hx]
      · have h1 : ((order.symm i).val + 2 * k - start.val) % (2 * k) = (order.symm i).val + 2 * k - start.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have heq : start.val + ((order.symm i).val + 2 * k - start.val) = (order.symm i).val + 2 * k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [← hbij]; simp

lemma arcDef_compl {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) :
    arcDef order ⟨(start.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Finset.univ \ arcDef order start := by
  ext i
  simp only [arcDef, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hs := start.isLt
  have hx := (order.symm i).isLt
  set x := (order.symm i).val
  set t := start.val
  have hmod1 : ∀ a b : ℕ, a < 2 * k → b < 2 * k →
      (a + 2 * k - b) % (2 * k) = if b ≤ a then a - b else a + 2 * k - b := by
    intro a b ha hb
    by_cases hle : b ≤ a
    · rw [if_pos hle]
      have heq : a + 2 * k - b = (a - b) + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]
  have ht' : (t + k) % (2 * k) = if t < k then t + k else t - k := by
    by_cases hlt : t < k
    · rw [if_pos hlt, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hlt]
      have heq : t + k = (t - k) + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod1 x ((t + k) % (2 * k)) hx (Nat.mod_lt _ (by omega)), hmod1 x t hx hs, ht']
  split_ifs <;> omega

end PEqualNP.Outside.L_lib_2479_aux.Tile.Part2
namespace PEqualNP.Outside.L_lib_2479_aux.Tile.Part3

open PEqualNP.Outside.L_lib_2479_aux.Tile.Part2

def cubeDef {k : ℕ} (z : Fin (2 * k) → ℤ) : Prop :=
  ∀ i : Fin (2 * k), (z i).natAbs ≤ 1

def totalDef {k : ℕ} (z : Fin (2 * k) → ℤ) : ℤ :=
  ∑ i : Fin (2 * k), z i

def validVec {k : ℕ} (z : Fin (2 * k) → ℤ) : Prop :=
  cubeDef z ∧ totalDef z = 0 ∧ (Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card < k

def Feas {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ) : Prop :=
  ∀ u v c, bound u v = some c → H v - H u ≤ c

def singleDef {k : ℕ} (A : (Fin (2 * k) → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin (2 * k) → Fin N) (shift : Fin (2 * k) → ℤ), ∀ z, A z ↔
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

lemma next_exists_cube {k N : ℕ} (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin (2 * k) → Fin N) (shift : Fin (2 * k) → ℤ)
    (A : (Fin (2 * k) → ℤ) → Prop)
    (hA : ∀ z, A z ↔ ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i))
    (hbal : ∀ z, cubeDef z → A z → totalDef z = 0)
    (H0 : Fin N → ℤ) (h0 : Feas bound H0) (h0z : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0)
    (i : Fin (2 * k)) :
    ∃ j, ∀ H, Feas bound H → H (dst i) - H (src j) = H0 (dst i) - H0 (src j) := by
  classical
  have key : ∀ χ : Fin N → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) →
      (∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) →
      (∑ t : Fin (2 * k), χ (dst t)) = ∑ t : Fin (2 * k), χ (src t) := by
    intro χ h01 hc
    have hf := raise bound H0 h0 χ h01 hc
    let z' : Fin (2 * k) → ℤ := fun t => shift t + (H0 (dst t) + χ (dst t)) - (H0 (src t) + χ (src t))
    have hz'_eq : ∀ t, z' t = χ (dst t) - χ (src t) := by
      intro t; have := h0z t; dsimp only [z']; omega
    have hz'_cube : cubeDef z' := by
      intro t; rw [hz'_eq t]
      rcases h01 (dst t) with h1 | h1 <;> rcases h01 (src t) with h2 | h2 <;> simp [h1, h2]
    have hz'_A : A z' := (hA z').mpr ⟨_, hf, fun _ => rfl⟩
    have htot := hbal z' hz'_cube hz'_A
    unfold totalDef at htot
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
  have e1 : (∑ t : Fin (2 * k), (fun v => if R v (dst i) then (1 : ℤ) else 0) (src t))
      = ∑ t : Fin (2 * k), (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (src t) := by
    apply Finset.sum_congr rfl; intro t _
    show (if R (src t) (dst i) then (1 : ℤ) else 0) = (if R (src t) (dst i) ∧ ¬ R (dst i) (src t) then (1 : ℤ) else 0)
    have := hsrc t
    by_cases hA' : R (src t) (dst i)
    · rw [if_pos hA', if_pos ⟨hA', fun hB => this ⟨hA', hB⟩⟩]
    · rw [if_neg hA', if_neg (fun h => hA' h.1)]
  have e2 : (∑ t : Fin (2 * k), (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (dst t))
      < ∑ t : Fin (2 * k), (fun v => if R v (dst i) then (1 : ℤ) else 0) (dst t) := by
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

def signVec {k : ℕ} (S : Finset (Fin (2 * k))) : Fin (2 * k) → ℤ :=
  fun i => if i ∈ S then 1 else -1

lemma balanced_single_covers {k : ℕ} (hk : 2 ≤ k) (A : (Fin (2 * k) → ℤ) → Prop)
    (hsing : singleDef A)
    (hsub : ∀ z, validVec z → A z)
    (hbal : ∀ z, cubeDef z → A z → totalDef z = 0) :
    ∃ order : Fin (2 * k) ≃ Fin (2 * k),
      ∀ S : Finset (Fin (2 * k)), S.card = k → ¬ A (signVec S) → ∃ t, arcDef order t = S := by
  classical
  obtain ⟨N, bound, src, dst, shift, hA⟩ := hsing
  have h0valid : validVec (fun _ : Fin (2 * k) => (0 : ℤ)) := by
    refine ⟨fun _ => by simp, by simp [totalDef], ?_⟩
    have : (Finset.univ.filter (fun _ : Fin (2 * k) => (0 : ℤ) = 1)) = ∅ := by ext x; simp
    rw [this]; simp; omega
  obtain ⟨H0, h0, h0z⟩ := (hA _).mp (hsub _ h0valid)
  have h0z' : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0 := fun i => (h0z i).symm
  have hnext := next_exists_cube bound src dst shift A hA hbal H0 h0 h0z'
  choose f hf using hnext
  haveI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, m, hm, hper, hinj⟩ := cycle_exists f
  let o : ℕ → Fin (2 * k) := fun r => f^[r] p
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
    have hne_sub : ∃ b : Fin (2 * k), b ∉ (Finset.range m).image o := by
      by_contra hall; push_neg at hall; apply hne
      ext x; simp [hall x]
    obtain ⟨b, hb⟩ := hne_sub
    let a := o 0
    have ha : a ∈ (Finset.range m).image o := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let x : Fin (2 * k) → ℤ := fun i => if i = a then 1 else if i = b then -1 else 0
    have hx_valid : validVec x := by
      refine ⟨fun i => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
      · unfold totalDef
        have : (∑ i : Fin (2 * k), x i) = x a + x b := by
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin (2 * k))))]
          · rw [Finset.sum_pair hab]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [x, hi.1, hi.2]
        rw [this]; simp [x, hab, hab.symm]
      · have hfilt : Finset.univ.filter (fun i : Fin (2 * k) => x i = 1) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases h1 : i = a
          · simp [h1]
          · by_cases h2 : i = b <;> simp [h1, h2]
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
  have hmn : m = 2 * k := by
    have c1 : ((Finset.range m).image o).card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      exact hinj a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
        (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h
    rw [hSu, Finset.card_univ, Fintype.card_fin] at c1
    exact c1.symm
  have hsurj : ∀ i : Fin (2 * k), ∃ r, r < 2 * k ∧ o r = i := by
    intro i
    have : i ∈ (Finset.range m).image o := by rw [hSu]; exact Finset.mem_univ _
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp this
    exact ⟨r, by rw [← hmn]; exact Finset.mem_range.mp hr, hri⟩
  let order : Fin (2 * k) ≃ Fin (2 * k) :=
    Equiv.ofBijective (fun t : Fin (2 * k) => o t.val) ⟨
      fun s t hst => Fin.ext (hinj s.val t.val (by omega) (by omega) hst),
      fun i => let ⟨r, hr, hri⟩ := hsurj i; ⟨⟨r, hr⟩, hri⟩⟩
  have hord : ∀ t : Fin (2 * k), order t = o t.val := fun _ => rfl
  have htot_o : ∀ z : Fin (2 * k) → ℤ, totalDef z = ∑ r ∈ Finset.range (2 * k), z (o r) := by
    intro z
    unfold totalDef
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun r => z (o r)) (2 * k)]
    rfl
  have hS0 : Sσ 0 = 0 := by simp [Sσ]
  have hSm : Sσ (2 * k) = 0 := by
    obtain ⟨H, _, _, e⟩ := hW (fun _ => 0) (hsub _ h0valid)
    have h1 := e (2 * k)
    have ho2k : o (2 * k) = o 0 := (congrArg o hmn.symm).trans hom
    rw [ho2k] at h1
    simp only [Finset.sum_const_zero] at h1
    linarith
  have hA_tot0 : ∀ z, A z → totalDef z = 0 := by
    intro z hz
    obtain ⟨H, _, _, e⟩ := hW z hz
    have ho2k : o (2 * k) = o 0 := (congrArg o hmn.symm).trans hom
    rw [htot_o z, e (2 * k), ho2k, hSm]
    ring
  refine ⟨order, fun S hScard hnotA => ?_⟩
  by_contra hno_arc
  push_neg at hno_arc
  apply hnotA
  let z := signVec S
  have hz_tot : totalDef z = 0 := by
    unfold totalDef
    dsimp only [z, signVec]
    have h1 : (∑ i : Fin (2 * k), if i ∈ S then (1 : ℤ) else -1) =
        (S.card : ℤ) - ((Finset.univ \ S).card : ℤ) := by
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      conv_lhs => rw [← hu]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have s1 : (∑ i ∈ S, if i ∈ S then (1 : ℤ) else -1) = (S.card : ℤ) := by
        have h : ∀ i ∈ S, (if i ∈ S then (1 : ℤ) else -1) = 1 := fun i hi => if_pos hi
        rw [Finset.sum_congr rfl h]; simp
      have s2 : (∑ i ∈ Finset.univ \ S, if i ∈ S then (1 : ℤ) else -1) = -((Finset.univ \ S).card : ℤ) := by
        have h : ∀ i ∈ Finset.univ \ S, (if i ∈ S then (1 : ℤ) else -1) = -1 :=
          fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
        rw [Finset.sum_congr rfl h]; simp
      rw [s1, s2]; ring
    have hcomp : (Finset.univ \ S).card = k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
      simp [hScard]; omega
    rw [h1, hScard, hcomp]; ring
  let Psum : (Fin (2 * k) → ℤ) → Fin (2 * k) → ℤ := fun w j => ∑ r ∈ Finset.range j.val, w (o r)
  have hpair : ∀ i j : Fin (2 * k), ∃ x : Fin (2 * k) → ℤ, validVec x ∧
      Psum x j - Psum x i ≤ Psum z j - Psum z i := by
    intro i j
    have hex_min : ∀ B : Finset (Fin (2 * k)),
        (B.card = k → B ≠ Finset.univ \ S) →
        ∃ x : Fin (2 * k) → ℤ, validVec x ∧ (∑ u ∈ B, x u) ≤ ∑ u ∈ B, z u := by
      intro B hBne
      let Bc := Finset.univ \ B
      have hB_Bc : B.card + Bc.card = 2 * k := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        change Bc.card + B.card = 2 * k at this
        omega
      let t := min (min B.card Bc.card) (k - 1)
      have htB : t ≤ B.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have htBc : t ≤ Bc.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have htk : t < k := by have := Nat.min_le_right (min B.card Bc.card) (k - 1); omega
      obtain ⟨E1, hE1B, hE1c⟩ := Finset.exists_subset_card_eq htB
      obtain ⟨E2, hE2Bc, hE2c⟩ := Finset.exists_subset_card_eq htBc
      have hdisj : Disjoint E1 E2 :=
        Disjoint.mono hE1B hE2Bc Finset.disjoint_sdiff
      let x : Fin (2 * k) → ℤ := fun u => if u ∈ E2 then 1 else if u ∈ E1 then -1 else 0
      have hx_valid : validVec x := by
        refine ⟨fun u => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
        · unfold totalDef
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
        · have hfilt : Finset.univ.filter (fun u : Fin (2 * k) => x u = 1) = E2 := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
            by_cases h2 : u ∈ E2
            · simp [h2]
            · by_cases h1 : u ∈ E1 <;> simp [h1, h2]
          rw [hfilt, hE2c]; exact htk
      have hx_sum : (∑ u ∈ B, x u) = -(t : ℤ) := by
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
      rcases lt_trichotomy B.card k with hlt | heq | hgt
      · have ht_eq : t = B.card := by omega
        rw [ht_eq]
        have : ∑ u ∈ B, (-1 : ℤ) ≤ ∑ u ∈ B, z u :=
          Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
        simpa using this
      · have ht_eq : t = k - 1 := by omega
        rw [ht_eq]
        have hex_pos : ∃ u ∈ B, u ∈ S := by
          by_contra hall; push_neg at hall
          apply hBne heq
          have hsub' : B ⊆ Finset.univ \ S := fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall u hu⟩
          have hcc : (Finset.univ \ S).card = k := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]; simp [hScard]; omega
          exact Finset.eq_of_subset_of_card_le hsub' (by omega)
        obtain ⟨u0, hu0B, hu0S⟩ := hex_pos
        have h1 : (∑ u ∈ B, z u) = z u0 + ∑ u ∈ B.erase u0, z u := (Finset.add_sum_erase B z hu0B).symm
        have h2 : ∑ u ∈ B.erase u0, (-1 : ℤ) ≤ ∑ u ∈ B.erase u0, z u :=
          Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
        have h3 : (B.erase u0).card = k - 1 := by rw [Finset.card_erase_of_mem hu0B, heq]
        have hz0 : z u0 = 1 := by simp [z, signVec, hu0S]
        simp only [Finset.sum_const, nsmul_eq_mul, h3] at h2
        omega
      · have ht_eq : t = Bc.card := by omega
        rw [ht_eq]
        have htot_split : (∑ u ∈ B, z u) + (∑ u ∈ Bc, z u) = 0 := by
          have hu : B ∪ Bc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact hz_tot
        have hbc_le : (∑ u ∈ Bc, z u) ≤ (Bc.card : ℤ) := by
          have : ∑ u ∈ Bc, z u ≤ ∑ u ∈ Bc, (1 : ℤ) :=
            Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
          simpa using this
        omega
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · let B : Finset (Fin (2 * k)) := (Finset.Ico i.val j.val).image o
      have hinj_ico : ∀ r1 ∈ Finset.Ico i.val j.val, ∀ r2 ∈ Finset.Ico i.val j.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin (2 * k) → ℤ, Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w
        rw [Finset.sum_image hinj_ico]
        have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hij)
        dsimp only [Psum]; linarith
      have hBcard : B.card = j.val - i.val := by
        rw [Finset.card_image_of_injOn (fun r1 h1 r2 h2 he => hinj_ico r1 h1 r2 h2 he), Nat.card_Ico]
      have hBne : B.card = k → B ≠ Finset.univ \ S := by
        intro hcard hBeq
        have hj_eq : j.val = i.val + k := by omega
        have hBarc : B = arcDef order i := by
          ext u
          simp only [B, Finset.mem_image, Finset.mem_Ico, arcDef, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
            have hsym : order.symm (o r) = ⟨r, by omega⟩ := by
              apply order.injective; rw [order.apply_symm_apply]; rfl
            rw [hsym]; dsimp only
            have heq' : r + 2 * k - i.val = (r - i.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show r - i.val < 2 * k by omega)]; omega
          · intro hcond
            set x := (order.symm u).val
            have hx : x < 2 * k := (order.symm u).isLt
            have hi : i.val < k := by omega
            have hxrange : i.val ≤ x ∧ x < j.val := by
              by_cases hle : i.val ≤ x
              · have heq' : x + 2 * k - i.val = (x - i.val) + 2 * k := by omega
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcond; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hcond; omega
            refine ⟨x, hxrange, ?_⟩
            have : o x = order (order.symm u) := rfl
            rw [this, Equiv.apply_symm_apply]
        have hcomp_arc : arcDef order j = S := by
          have hjmod : j = ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [← hj_eq, Nat.mod_eq_of_lt j.isLt]
          rw [hjmod, arcDef_compl (by omega), ← hBarc, hBeq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
        exact hno_arc j hcomp_arc
      obtain ⟨x, hxv, hxle⟩ := hex_min B hBne
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x, hdiff z]; exact hxle
    · refine ⟨fun _ => 0, h0valid, ?_⟩
      have heq : i = j := Fin.ext hij; subst heq; simp
    · let Aji : Finset (Fin (2 * k)) := (Finset.Ico j.val i.val).image o
      let B : Finset (Fin (2 * k)) := Finset.univ \ Aji
      have hinj_ico : ∀ r1 ∈ Finset.Ico j.val i.val, ∀ r2 ∈ Finset.Ico j.val i.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin (2 * k) → ℤ, totalDef w = 0 → Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w hwt
        have h1 : Psum w i - Psum w j = ∑ u ∈ Aji, w u := by
          rw [Finset.sum_image hinj_ico]
          have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hji)
          dsimp only [Psum]; linarith
        have h2 : (∑ u ∈ Aji, w u) + (∑ u ∈ B, w u) = 0 := by
          have hu : Aji ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Aji)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact hwt
        linarith
      have hAjic : Aji.card = i.val - j.val := by
        rw [Finset.card_image_of_injOn (fun r1 h1 r2 h2 he => hinj_ico r1 h1 r2 h2 he), Nat.card_Ico]
      have hBne : B.card = k → B ≠ Finset.univ \ S := by
        intro hcard hBeq
        have hcardA : Aji.card = k := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Aji)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          change B.card + Aji.card = 2 * k at this
          omega
        have hi_eq : i.val = j.val + k := by omega
        have hAarc : Aji = arcDef order j := by
          ext u
          simp only [Aji, Finset.mem_image, Finset.mem_Ico, arcDef, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
            have hsym : order.symm (o r) = ⟨r, by omega⟩ := by
              apply order.injective; rw [order.apply_symm_apply]; rfl
            rw [hsym]; dsimp only
            have heq' : r + 2 * k - j.val = (r - j.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show r - j.val < 2 * k by omega)]; omega
          · intro hcond
            set x := (order.symm u).val
            have hx : x < 2 * k := (order.symm u).isLt
            have hj : j.val < k := by omega
            have hxrange : j.val ≤ x ∧ x < i.val := by
              by_cases hle : j.val ≤ x
              · have heq' : x + 2 * k - j.val = (x - j.val) + 2 * k := by omega
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcond; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hcond; omega
            refine ⟨x, hxrange, ?_⟩
            have : o x = order (order.symm u) := rfl
            rw [this, Equiv.apply_symm_apply]
        have hSeq : Aji = S := by
          have h1 : Finset.univ \ B = Finset.univ \ (Finset.univ \ S) := congrArg (Finset.univ \ ·) hBeq
          simpa [B, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
        exact hno_arc j (hAarc.symm.trans hSeq)
      obtain ⟨x, hxv, hxle⟩ := hex_min B hBne
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x hxv.2.1, hdiff z hz_tot]; exact hxle
  have hlat := lattice (by omega : 0 < 2 * k) bound (fun j : Fin (2 * k) => src (o j.val))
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
  have hP : ∀ j, j ≤ 2 * k → (∑ r ∈ Finset.range j, (shift (o r) + H (dst (o r)) - H (src (o r))))
      = ∑ r ∈ Finset.range j, z (o r) := by
    intro j hj
    rcases Nat.lt_or_ge j (2 * k) with hlt | hge
    · rw [hw j]
      have a1 : H (src (o j)) = Psum z ⟨j, hlt⟩ - Sσ j := hHg ⟨j, hlt⟩
      have a0 : H (src (o 0)) = Psum z ⟨0, by omega⟩ - Sσ 0 := hHg ⟨0, by omega⟩
      dsimp only [Psum] at a1 a0
      simp only [Finset.range_zero, Finset.sum_empty, hS0] at a0
      change Sσ j + H (src (o j)) - H (src (o 0)) = _
      linarith
    · have hjm : j = 2 * k := by omega
      subst hjm
      have := hA_tot0 _ hxA
      rw [htot_o] at this
      rw [← htot_o z, hz_tot]
      exact this
  intro i
  obtain ⟨r, hr, rfl⟩ := hsurj i
  have a1 := hP (r + 1) (by omega)
  have a2 := hP r (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at a1
  linarith

end PEqualNP.Outside.L_lib_2479_aux.Tile.Part3

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset Part2 Part3
noncomputable section
open Classical
def cube {n : ℕ} (z : Fin n → ℤ) := ∀ i, (z i).natAbs ≤ 1
def plus {n : ℕ} (z : Fin n → ℤ) := univ.filter fun i => z i = 1
def good {n : ℕ} (s : ℕ) (z : Fin n → ℤ) := cube z ∧ (∑ i,z i)=0 ∧ (plus z).card < s
def bank (n s m q : ℕ) := ∃ A : Fin q → (Fin n → ℤ) → Prop,
    (∀ j, Single (A j)) ∧ (∀ j z, cube z → A j z → (∑ i,z i)=0) ∧
    ∀ z (E : Finset (Fin q)), E.card < m → (good s z ↔ ∀ j, j ∉ E → A j z)

lemma pad_cube {n k} {z : Fin k → ℤ} (hh : cube z) : cube (pad (n := n) z) := by
  intro r
  by_cases hr : r.val<k
  · simpa [pad,hr] using hh ⟨r.val,hr⟩
  · simp [pad,hr]
lemma pad_total {n k} (hk : k≤n) (z : Fin k → ℤ) : (∑ r : Fin n, pad z r) = ∑ i,z i := by
  let inc : Fin k → Fin n := Fin.castLE hk
  have inj : Function.Injective inc := fun i j e => Fin.ext (congrArg (fun u : Fin n => u.val) e)
  have hsum : (∑ r ∈ univ.image inc, pad z r) = ∑ r : Fin n, pad z r := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    have hn : ¬ r.val<k := fun h => hr (mem_image.mpr ⟨⟨r.val,h⟩,mem_univ _,Fin.ext rfl⟩)
    simp [pad,hn]
  rw [← hsum,sum_image (fun a _ b _ e => inj e)]
  exact sum_congr rfl fun i _ => by simp [pad,inc,i.isLt]
lemma pad_plus {n k} (hk : k≤n) (z : Fin k → ℤ) : (plus (pad (n := n) z)).card = (plus z).card := by
  let inc : Fin k → Fin n := Fin.castLE hk
  have he : plus (pad (n := n) z) = (plus z).image inc := by
    ext r
    constructor
    · intro h
      have eh := (mem_filter.mp h).2
      by_cases hr : r.val<k
      · exact mem_image.mpr ⟨⟨r.val,hr⟩,mem_filter.mpr ⟨mem_univ _,by simpa [pad,hr] using eh⟩,Fin.ext rfl⟩
      · simp [pad,hr] at eh
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by simpa [pad,inc,i.isLt] using (mem_filter.mp hi).2⟩
  rw [he]
  exact card_image_of_injective _ (show Function.Injective inc from fun a b e => Fin.ext (congrArg (fun u : Fin n => u.val) e))
lemma pad_good {n k s} (hk : k≤n) (z : Fin k → ℤ) (hh : good s z) : good s (pad (n := n) z) :=
  ⟨pad_cube hh.1,(pad_total hk _).trans hh.2.1,by rw [pad_plus hk]; exact hh.2.2⟩

lemma count_lower {n s m q : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hb : bank n s m q) :
    (2*s).choose s * m ≤ 2*s*q := by
  by_cases hm : m=0
  · simp [hm]
  have hm' : 0<m := by omega
  obtain ⟨A,As,Ab,tests⟩ := hb
  obtain ⟨accept,reject⟩ := (erasures hm' (good s) A).mp tests
  let test := fun (j : Fin q) (z : Fin (2*s) → ℤ) => A j (pad z)
  have ord (j : Fin q) : ∃ o : Fin (2*s) ≃ Fin (2*s),
      ∀ S : Finset (Fin (2*s)), S.card=s → ¬test j (signVec S) → ∃ t,arcDef o t=S := by
    apply balanced_single_covers hs
    · exact restrict_single hn (As j)
    · intro z hz
      exact accept _ (pad_good hn z hz) j
    · intro z hz ha
      exact (pad_total hn z).symm.trans (Ab j _ (pad_cube hz) ha)
  choose o ho using ord
  let allS := (univ : Finset (Fin (2*s))).powersetCard s
  have hall : allS.card=(2*s).choose s := by simp [allS]
  let failed := fun (S : Finset (Fin (2*s))) (j : Fin q) => ¬ test j (signVec S)
  have rows (S) (hS : S ∈ allS) : m ≤ (univ.filter (failed S)).card := by
    apply reject
    intro hh
    have hc := hh.2.2
    rw [pad_plus hn] at hc
    have eq : plus (signVec S) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [plus,signVec,hi]
    rw [eq,(mem_powersetCard.mp hS).2] at hc
    omega
  have cols (j : Fin q) : (allS.filter (fun S => failed S j)).card ≤ 2*s := by
    have sub : allS.filter (fun S => failed S j) ⊆ univ.image (arcDef (o j)) := by
      intro S hS
      obtain ⟨hm,hf⟩ := mem_filter.mp hS
      obtain ⟨t,ht⟩ := ho j S (mem_powersetCard.mp hm).2 hf
      exact mem_image.mpr ⟨_,mem_univ _,ht⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  calc
    _ = ∑ _ ∈ allS, m := by simp [hall]
    _ ≤ ∑ S ∈ allS, (univ.filter (failed S)).card := sum_le_sum rows
    _ = ∑ j : Fin q, (allS.filter (fun S => failed S j)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : Fin q, 2*s := sum_le_sum (fun j _ => cols j)
    _ = _ := by simp [Nat.mul_comm]
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
noncomputable section
open Classical

lemma empty_single (n) : Single (fun _ : Fin n → ℤ => False) := by
  refine ⟨1,fun _ _ => some (-1),fun _ => 0,fun _ => 0,fun _ => 0,?_⟩
  intro z
  constructor
  · exact False.elim
  · rintro ⟨H,hb,_⟩
    have := hb 0 0 (-1) rfl
    omega
lemma bank_zero (n s q) : bank n s 0 q := by
  refine ⟨fun _ _ => False,fun _ => empty_single n,fun _ _ _ => False.elim,?_⟩
  intro z E hE
  omega
lemma bank_weaken {n s m q k} (hk : k≤m) (hb : bank n s m q) : bank n s k q := by
  obtain ⟨A,ha,hs,he⟩ := hb
  exact ⟨A,ha,hs,fun z E h => he z E (lt_of_lt_of_le h hk)⟩
lemma count_add {q r : ℕ} (f : Fin q → Prop) (g : Fin r → Prop) :
    (univ.filter (Fin.addCases f g)).card = (univ.filter f).card + (univ.filter g).card := by
  simp only [card_filter,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
lemma bank_add {n s m q k r} (hm : 0<m) (hk : 0<k) (hA : bank n s m q) (hB : bank n s k r) :
    bank n s (m+k) (q+r) := by
  obtain ⟨A,aS,aSafe,aE⟩ := hA
  obtain ⟨B,bS,bSafe,bE⟩ := hB
  obtain ⟨ag,ab⟩ := (erasures hm (good s) A).mp aE
  obtain ⟨bg,bb⟩ := (erasures hk (good s) B).mp bE
  refine ⟨Fin.addCases A B,?_,?_,?_⟩
  · exact Fin.addCases (by simpa using aS) (by simpa using bS)
  · exact Fin.addCases (by simpa using aSafe) (by simpa using bSafe)
  · apply (erasures (by omega : 0<m+k) _ _).mpr
    constructor
    · intro z hz
      exact Fin.addCases (by simpa using ag z hz) (by simpa using bg z hz)
    · intro z hz
      have he : (fun j => ¬Fin.addCases A B j z) = Fin.addCases (fun j => ¬A j z) (fun j => ¬B j z) :=
        funext (Fin.addCases (by simp) (by simp))
      have same : (univ.filter (fun j => ¬Fin.addCases A B j z)) =
          univ.filter (Fin.addCases (fun j => ¬A j z) (fun j => ¬B j z)) := by
        apply filter_congr
        intro a _
        exact Iff.of_eq (congrFun he a)
      rw [same,count_add]
      convert! Nat.add_le_add (ab z hz) (bb z hz) using 1 <;> congr!

lemma bank_up {n s m q r} (hn : 0<n) (hqr : q≤r) (hb : bank n s m q) : bank n s m r := by
  by_cases hm : m=0
  · subst m
    exact bank_zero _ _ _
  have hm' : 0<m := by omega
  obtain ⟨A,ha,hs,ht⟩ := hb
  obtain ⟨goodA,badA⟩ := (erasures hm' (good s) A).mp ht
  have nq : 0<q := by
    have bad : ¬good s (fun _ : Fin n => (2:ℤ)) := by
      intro h
      have h1 := h.1 ⟨0,hn⟩
      norm_num at h1
    have h1 := badA _ bad
    have h2 := card_filter_le (univ : Finset (Fin q)) (fun j => ¬A j (fun _ => (2:ℤ)))
    simp at h2
    omega
  let back (i : Fin r) : Fin q := if h : i.val<q then ⟨i.val,h⟩ else ⟨0,nq⟩
  refine ⟨fun i => A (back i),fun i => ha _,fun i => hs _,?_⟩
  apply (erasures hm' _ _).mpr
  constructor
  · exact fun z hz i => goodA _ hz _
  · intro z hz
    apply (badA z hz).trans
    apply card_le_card_of_injOn (Fin.castLE hqr)
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa [back,i.isLt] using (mem_filter.mp hi).2
    · intro i hi j hj e
      exact Fin.ext (congrArg (fun v : Fin r => v.val) e)

lemma from_one_deck {n s M U D : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hD : 0<D)
    (hM : M=(2*s).choose s) (he : M*D=2*s*U) (deck : bank n s D U) :
    ∃ h : ℕ → ℕ, (∀ m q, bank n s m q ↔ h m ≤ q) ∧
    (∀ m, M*m ≤ 2*s*h m ∧ h (m+D) ≤ h m+U) ∧
    (∀ a, h (a*D)=a*U) ∧ ∃ m₀, ∀ m ≥ m₀, h (m+D)=h m+U := by
  have one : bank n s 1 U := bank_weaken hD deck
  have ex : ∀ m, ∃ q, bank n s m q := by
    intro m
    induction m with
    | zero => exact ⟨0,bank_zero _ _ _⟩
    | succ m ih =>
      by_cases hz : m=0
      · subst m; exact ⟨U,one⟩
      · obtain ⟨q,hq⟩ := ih
        exact ⟨q+U,bank_add (by omega) (by decide) hq one⟩
  let h := fun m => Nat.find (ex m)
  have witness (m) : bank n s m (h m) := Nat.find_spec (ex m)
  have threshold (m q) : bank n s m q ↔ h m ≤ q :=
    ⟨Nat.find_min' (ex m),fun he => bank_up (by omega) he (witness m)⟩
  have hzero : h 0=0 := Nat.eq_zero_of_le_zero ((threshold 0 0).mp (bank_zero _ _ _))
  have lo (m) : M*m ≤ 2*s*h m := hM ▸ count_lower hs hn (witness m)
  have step (m) : h (m+D) ≤ h m+U := by
    by_cases hm : m=0
    · subst m; simpa [hzero] using (threshold D U).mp deck
    · exact (threshold _ _).mp (bank_add (by omega) hD (witness m) deck)
  exact ⟨h,threshold,fun m => ⟨lo m,step m⟩,periodic_cost (2*s) M D U h (by omega) hD he hzero lo step⟩
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile

lemma run_factor {p q j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q) (hqp : q ≤ p) :
    (q-j)*(2*p-1-j) ≤ (p-j)*(2*q-1-j) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hqp
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hjq
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  have a : 2*((1+u+w)+v)-1-(1+u)=u+2*w+2*v := by omega
  have b : 2*(1+u+w)-1-(1+u)=u+2*w := by omega
  have c : (1+u+w)+v-(1+u)=w+v := by omega
  rw [a,b,c]
  simp only [Nat.add_sub_cancel_left]
  ring_nf
  omega

lemma triple_run {p q : ℕ} (hq : 3 ≤ q) (hqp : q ≤ p) :
    q.descFactorial 3 * (2*p-1).descFactorial 3 ≤ p.descFactorial 3 * (2*q-1).descFactorial 3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hqp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  have a : 2*(3+u+v)-1=5+2*u+2*v := by omega
  have b : 2*(3+u)-1=5+2*u := by omega
  rw [a,b]
  simp only [show 5+2*u+2*v-2=3+2*u+2*v by omega,
    show 5+2*u+2*v-1=4+2*u+2*v by omega,show 5+2*u-2=3+2*u by omega,
    show 5+2*u-1=4+2*u by omega,show 3+u+v-2=1+u+v by omega,
    show 3+u+v-1=2+u+v by omega,show 3+u-2=1+u by omega,show 3+u-1=2+u by omega]
  ring_nf
  omega

lemma run_ratio {p q s : ℕ} (hs : 3 ≤ s) (hsq : s ≤ q) (hqp : q ≤ p) :
    q.descFactorial s * (2*p-1).descFactorial s ≤ p.descFactorial s * (2*q-1).descFactorial s := by
  induction s,hs using Nat.le_induction with
  | base => exact triple_run hsq hqp
  | succ s hs ih =>
    have a := run_factor (j := s) (by omega) (by omega : s ≤ q) hqp
    have b := ih (by omega)
    simp only [Nat.descFactorial_succ]
    calc
      _ = ((q-s)*(2*p-1-s)) * (q.descFactorial s * (2*p-1).descFactorial s) := by ring
      _ ≤ ((p-s)*(2*q-1-s)) * (p.descFactorial s * (2*q-1).descFactorial s) := Nat.mul_le_mul a b
      _ = _ := by ring
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {L : ℕ} [NeZero L]
def block (s : ℕ) (x : Fin L) := (range s).image (fun k : ℕ => x+(k:Fin L))
def hits (s : ℕ) (S : Finset (Fin L)) (x : Fin L) := x-1 ∉ S ∧ block s x ⊆ S
def marked (s : ℕ) (S : Finset (Fin L)) := univ.filter (hits s S)

lemma block_card {s : ℕ} (hs : s≤L) (x : Fin L) : (block s x).card=s := by
  apply Eq.trans (card_image_of_injOn (f := fun k : ℕ => x+(k:Fin L)) ?_) (card_range _)
  intro a ha b hb he
  have e : (a:Fin L) = (b:Fin L) := add_left_cancel he
  have h := congrArg Fin.val e
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hs),
    Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le hs)] using h

lemma marker_out {s : ℕ} (hs : s<L) (x : Fin L) : x-1 ∉ block s x := by
  intro hm
  obtain ⟨k,hk,he⟩ := mem_image.mp hm
  have hk' := mem_range.mp hk
  have e : x+(k:Fin L)+1=x := by rw [he,sub_add_cancel]
  have ee : (↑(k+1):Fin L)=0 := by
    apply add_left_cancel (a := x)
    push_cast
    simpa [← add_assoc] using e
  have := congrArg Fin.val ee
  change (k+1)%L = 0 at this
  rw [Nat.mod_eq_of_lt (show k+1<L by omega)] at this
  omega

lemma marker_of_overlap {s i j : ℕ} {x y : Fin L} (hij : i<j) (hj : j<s)
    (e : x+(i:Fin L)=y+(j:Fin L)) : x-1 ∈ block s y := by
  let d := j-i-1
  have hd : i+d+1=j := by dsimp [d]; omega
  refine mem_image.mpr ⟨d,mem_range.mpr (by dsimp [d]; omega),?_⟩
  apply eq_sub_iff_add_eq.mpr
  apply add_left_cancel (a := (i:Fin L))
  calc
    _ = y+((i+d+1:ℕ):Fin L) := by push_cast; abel
    _ = x+(i:Fin L) := by rw [hd,e]
    _ = _ := add_comm _ _

lemma blocks_disjoint {s : ℕ} {S : Finset (Fin L)} {x y : Fin L}
    (hx : hits s S x) (hy : hits s S y) (ne : x ≠ y) : Disjoint (block s x) (block s y) := by
  apply disjoint_left.mpr
  intro k hk hl
  obtain ⟨i,hi,ei⟩ := mem_image.mp hk
  obtain ⟨j,hj,ej⟩ := mem_image.mp hl
  have e := ei.trans ej.symm
  rcases lt_trichotomy i j with hij|hij|hij
  · exact hx.1 (hy.2 (marker_of_overlap hij (mem_range.mp hj) e))
  · subst j
    exact ne (add_right_cancel e)
  · exact hy.1 (hx.2 (marker_of_overlap hij (mem_range.mp hi) e.symm))

lemma marks_per_word {s : ℕ} (hs : s≤L) (S : Finset (Fin L)) : (marked s S).card*s ≤ S.card := by
  have hd : ((marked s S : Finset _) : Set (Fin L)).PairwiseDisjoint (block s) :=
    fun _ hx _ hy hne => blocks_disjoint (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne
  have sub : (marked s S).biUnion (block s) ⊆ S := by
    intro a ha
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha
    exact ((mem_filter.mp hj).2).2 h
  have hc := card_le_card sub
  rwa [card_biUnion hd,show (fun j : Fin L => (block s j).card) = (fun _ => s) from funext (block_card hs),sum_const,nsmul_eq_mul] at hc

def words (p : ℕ) (L : ℕ) := (univ : Finset (Fin L)).powersetCard p
lemma words_per_mark {s p : ℕ} (hs : s<L) (hp : s≤p) (x : Fin L) :
    ((words p L).filter fun S => hits s S x).card=(L-s-1).choose (p-s) := by
  let B := block s x
  let O : Finset (Fin L) := (insert (x-1) B)ᶜ
  have hc : B.card=s := block_card hs.le x
  have hO : O.card=L-s-1 := by
    dsimp only [O]
    rw [card_compl,card_insert_of_notMem (marker_out hs x),hc,Fintype.card_fin]
    omega
  rw [← hO,← card_powersetCard]
  apply card_bij (fun S _ => S \ B)
  · intro S hS
    obtain ⟨hw,hm⟩ := mem_filter.mp hS
    apply mem_powersetCard.mpr
    constructor
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
      apply mem_compl.mpr
      intro mem
      rcases mem_insert.mp mem with e|e
      · exact hm.1 (e ▸ ha)
      · exact hb e
    · rw [card_sdiff_of_subset hm.2,(mem_powersetCard.mp hw).2,hc]
  · intro a ha b hb eq
    have hA := (mem_filter.mp ha).2.2
    have hB := (mem_filter.mp hb).2.2
    calc a = a \ B ∪ B := (sdiff_union_of_subset hA).symm
         _ = b \ B ∪ B := by rw [eq]
         _ = b := sdiff_union_of_subset hB
  · intro T hT
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp hT
    have dis : Disjoint B T := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_compl.mp (ht hb)) (mem_insert_of_mem ha)
    refine ⟨B ∪ T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_,subset_union_left⟩,?_⟩
    · rw [card_union_of_disjoint dis,hc,ct]; omega
    · intro h
      rcases mem_union.mp h with h|h
      · exact marker_out hs x h
      · exact (mem_compl.mp (ht h)) (mem_insert_self _ _)
    · ext a
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,nb⟩; exact h.resolve_left nb
      · exact fun ha => ⟨Or.inr ha,fun hb => disjoint_left.mp dis hb ha⟩

def detected (s p L : ℕ) [NeZero L] := (words p L).filter fun S => (marked s S).Nonempty

lemma total_marks {s p : ℕ} (hs : s<L) (hp : s≤p) :
    L*((L-s-1).choose (p-s))*s ≤ (detected s p L).card*p := by
  have swap : (∑ S ∈ words p L, (marked s S).card) = L*((L-s-1).choose (p-s)) := by
    calc _ = ∑ x : Fin L, ((words p L).filter fun S => hits s S x).card := by
            simp only [marked,card_filter]
            rw [sum_comm]
         _ = _ := by simp [words_per_mark hs hp]
  rw [← swap]
  have ha : (∑ S ∈ detected s p L, (marked s S).card) = ∑ S ∈ words p L, (marked s S).card := by
    apply sum_subset (filter_subset _ _)
    intro S hw hS
    by_contra h
    exact hS (mem_filter.mpr ⟨hw,card_pos.mp (Nat.pos_of_ne_zero h)⟩)
  rw [← ha,Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ detected s p L, p := by
      apply sum_le_sum
      intro S hS
      rw [← (mem_powersetCard.mp (mem_filter.mp hS).1).2]
      exact marks_per_word hs.le _
    _ = _ := by simp
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile

lemma doubled_binomial {p : ℕ} (hp : 0<p) :
    (2*p).choose p = 2*((2*p-1).choose p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show 2*(k+1)=(2*k+1)+1 by omega, Nat.choose_succ_succ']
  have e : (2*k+1).choose k = (2*k+1).choose (k+1) := Nat.choose_symm_of_eq_add (by omega)
  simp only [e,Nat.add_sub_cancel]
  exact (two_mul _).symm

lemma extra_signs_bound {s p : ℕ} (hs : 3≤s) (hp : s≤p) :
    (2*p).choose p ≤ (2*s).choose s * ((2*p-s-1).choose (p-s)) := by
  let f := s.factorial
  let B := (2*p-1).choose s
  let A := (2*s-1).choose s
  let C := (2*p-1-s).choose (p-s)
  let X := p.choose s
  have h0 := run_ratio (p := p) (q := s) hs (le_refl s) hp
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_self,mul_one] at h0
  have hf := Nat.factorial_pos s
  have hb : B ≤ X*A := by
    refine Nat.le_of_mul_le_mul_left (calc (f*f)*B = f*(f*B) := by ring
                                          _ ≤ (f*X)*(f*A) := h0
                                          _ = (f*f)*(X*A) := by ring) (Nat.mul_pos hf hf)
  have mid : (2*p-1).choose p * X = B*C := Nat.choose_mul hp
  have h1 : (2*p-1).choose p ≤ A*C := by
    refine Nat.le_of_mul_le_mul_left (calc X*((2*p-1).choose p) = B*C := by rw [Nat.mul_comm,mid]
                                          _ ≤ (X*A)*C := Nat.mul_le_mul_right C hb
                                          _ = X*(A*C) := Nat.mul_assoc ..) (Nat.choose_pos hp)
  rw [doubled_binomial (show 0<p by omega),doubled_binomial (show 0<s by omega)]
  rw [show 2*p-s-1=2*p-1-s by omega,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h1
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {L : ℕ} [NeZero L]
def wins (s p L : ℕ) [NeZero L] := (words p L).filter fun S => ∃ x, block s x ⊆ S

lemma has_two {S : Finset (Fin L)} {x : Fin L} (hx : x∈S) (hy : x+1∈S) : block 2 x ⊆ S := by
  intro a h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have := mem_range.mp hk
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simpa

lemma alternate {p : ℕ} (hn : L=2*p) {S : Finset (Fin L)} (hc : S.card=p) (hnone : ¬∃ x, block 2 x ⊆ S)
    (x : Fin L) : x+1 ∈ S ↔ x ∉ S := by
  let T := S.image (fun a => a+1)
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro a ha hT
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hT
    exact hnone ⟨b,has_two hb ha⟩
  have he : S ∪ T = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd,show T.card = S.card from card_image_of_injective _ (fun _ _ e => add_right_cancel e),hc,Fintype.card_fin,hn]
    omega
  constructor
  · exact fun hy hx => hnone ⟨x,has_two hx hy⟩
  · intro hx
    have hy : x+1 ∈ S ∪ T := he ▸ mem_univ _
    rcases mem_union.mp hy with h|h
    · exact h
    · obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact False.elim (hx (add_right_cancel eq ▸ ha))

lemma two_exceptions (p : ℕ) (hn : L=2*p) :
    ((words p L).filter fun S => ¬∃ x, block 2 x ⊆ S).card ≤ 2 := by
  let bad := (words p L).filter fun S => ¬∃ x, block 2 x ⊆ S
  let f (S : Finset (Fin L)) := decide ((0:Fin L) ∈ S)
  have inj : Set.InjOn f (bad : Set _) := by
    intro S hS T hT eq
    have sAlt := alternate hn (mem_powersetCard.mp (mem_filter.mp hS).1).2 (mem_filter.mp hS).2
    have tAlt := alternate hn (mem_powersetCard.mp (mem_filter.mp hT).1).2 (mem_filter.mp hT).2
    have base : (0:Fin L)∈S ↔ (0:Fin L)∈T := by
      by_cases hs : (0:Fin L)∈S <;> by_cases ht : (0:Fin L)∈T <;> simp_all [f]
    have all (j : ℕ) : (j:Fin L)∈S ↔ (j:Fin L)∈T := by
      induction j with
      | zero => simpa using base
      | succ j ih => simpa only [Nat.cast_succ,sAlt,tAlt] using not_congr ih
    ext i
    have eqi : (↑i.val : Fin L)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [eqi] using all i.val
  have hsub := card_le_card (subset_univ (bad.image f))
  rw [card_image_of_injOn inj] at hsub
  change bad.card ≤ 2
  simpa only [card_univ,Fintype.card_bool] using hsub

lemma winning_fraction (s p : ℕ) (hs : 2≤s) (hp : s≤p) [NeZero (2*p)] :
    2*s*(2*p).choose p ≤ (wins s p (2*p)).card * (2*s).choose s := by
  by_cases h2 : s=2
  · subst s
    let Z := words p (2*p)
    let A := wins 2 p (2*p)
    let B := Z.filter fun S => ¬∃ x,block 2 x ⊆ S
    have hc : Z.card = (2*p).choose p := by simp [Z,words]
    have hpartition : A.card+B.card=Z.card := card_filter_add_card_filter_not ..
    have hb : B.card≤2 := two_exceptions _ rfl
    have hmiddle := Nat.choose_le_middle 2 (2*p)
    rw [show 2*p/2=p by omega] at hmiddle
    have h6 : 6 ≤ (2*p).choose p :=
      le_trans (Nat.choose_le_choose 2 (show 4≤2*p by omega)) hmiddle
    change 4*((2*p).choose p) ≤ A.card*6
    omega
  · have h3 : 3≤s := by omega
    have h1 := total_marks (L := 2*p) (s := s) (p := p) (by omega) hp
    have sub : detected s p (2*p) ⊆ wins s p (2*p) := by
      intro S hS
      obtain ⟨hw,x,hx⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hw,x,(mem_filter.mp hx).2.2⟩
    have hi := card_le_card sub
    let C := (2*p-s-1).choose (p-s)
    have cx : 2*s*C ≤ (wins s p (2*p)).card := by
      refine Nat.le_of_mul_le_mul_left (calc
        p*(2*s*C) = (2*p)*C*s := by ring
        _ ≤ (detected s p (2*p)).card*p := h1
        _ ≤ p*(wins s p (2*p)).card := by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right _ hi) (by omega)
    calc
      _ ≤ 2*s*((2*s).choose s*C) := Nat.mul_le_mul_left _ (extra_signs_bound h3 hp)
      _ = (2*s*C)*(2*s).choose s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cx
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical

variable {n : ℕ}
def indices (n k : ℕ) := univ.filter fun i : Fin n => i.val<k
def pref (a : Fin n → ℤ) (k : ℕ) := ∑ i ∈ indices n k, a i
lemma pref_zero (a : Fin n → ℤ) : pref a 0=0 := by simp [pref,indices]
lemma pref_end (a : Fin n → ℤ) : pref a n=∑ i,a i := by simp [pref,indices]
lemma pref_step (a : Fin n → ℤ) (i : Fin n) : pref a (i.val+1) = pref a i.val + a i := by
  have eq : indices n (i.val+1) = insert i (indices n i.val) := by
    ext j
    simp only [indices,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have notmem : i ∉ indices n i.val := by simp [indices]
  simp only [pref,eq,sum_insert notmem,add_comm]

lemma upper_subset {s : ℕ} {a : Fin n → ℤ} (h : good s a) (S : Finset (Fin n)) :
    (∑ i ∈ S, a i) ≤ (s:ℤ)-1 := by
  have hu (i : Fin n) : a i ≤ if i ∈ plus a then 1 else 0 := by
    have := h.1 i
    by_cases hh : a i=1 <;> simp [plus,hh] <;> omega
  calc
    _ ≤ ∑ i ∈ S, (if i ∈ plus a then (1:ℤ) else 0) := sum_le_sum (fun i _ => hu i)
    _ ≤ ∑ i ∈ plus a, (1:ℤ) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2) (fun _ _ _ => by decide)
    _ ≤ _ := by simp; have := h.2.2; omega

lemma ordered_spread {s : ℕ} {a : Fin n → ℤ} (h : good s a) (v u : ℕ) :
    pref a v - pref a u ≤ (s:ℤ)-1 := by
  let S := indices n u
  let T := indices n v
  change (∑ i ∈ T, a i) - (∑ i ∈ S, a i) ≤ _
  rcases le_total u v with huv|hvu
  · have sub : S⊆T := fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 huv⟩
    have hs := sum_sdiff (f := a) sub
    have hu := upper_subset h (T \ S)
    omega
  · have sub : T⊆S := fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 hvu⟩
    have hs := sum_sdiff (f := a) sub
    have hu := upper_subset h (S \ T)ᶜ
    have hc := sum_add_sum_compl (S \ T) a
    have hz := h.2.1
    omega

variable [NeZero n]
def walk (s : ℕ) (a : Fin n → ℤ) := cube a ∧ ∃ H : Fin n → ℤ,
  (∀ u v, H v-H u ≤ (s:ℤ)-1) ∧ ∀ i, H (i+1)-H i=a i

lemma next_val (i : Fin n) : (i+1 : Fin n).val = (i.val+1)%n := by
  change (i.val+(1%n))%n = _
  exact Nat.add_mod_mod ..

lemma pref_cycle (a : Fin n → ℤ) (ha : (∑ i,a i)=0) (i : Fin n) :
    pref a (i+1 : Fin n).val - pref a i.val = a i := by
  have step := pref_step a i
  by_cases h : i.val+1<n
  · have v : (i+1 : Fin n).val=i.val+1 := by
      rw [next_val,Nat.mod_eq_of_lt h]
    rw [v]; omega
  · have e : i.val+1=n := by omega
    have v : (i+1 : Fin n).val=0 := by rw [next_val,e,Nat.mod_self]
    rw [e,pref_end,ha] at step
    rw [v,pref_zero]; omega

lemma walk_of_good {s : ℕ} {a : Fin n → ℤ} (hh : good s a) : walk s a :=
  ⟨hh.1,fun i => pref a i.val,fun u v => ordered_spread hh _ _,pref_cycle a hh.2.1⟩

lemma walk_total {s : ℕ} {a : Fin n → ℤ} (hh : walk s a) : (∑ i,a i)=0 := by
  obtain ⟨_,H,_,h⟩ := hh
  have he : (∑ i : Fin n, H (i+1))=∑ i,H i := Equiv.sum_comp (Equiv.addRight (1:Fin n)) H
  simp_rw [← h, sum_sub_distrib, he, sub_self]

lemma walk_pref {s : ℕ} {a : Fin n → ℤ} (hh : walk s a) (u v : Fin n) :
    pref a v.val - pref a u.val ≤ (s:ℤ)-1 := by
  obtain ⟨_,H,hbound,hs⟩ := hh
  have eqNat (k : ℕ) (hk : k<n) : H ⟨k,hk⟩ = H 0 + pref a k := by
    induction k with
    | zero => simp [pref_zero]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have en : i+1 = ⟨k+1,hk⟩ := Fin.ext ((next_val i).trans (Nat.mod_eq_of_lt hk))
      have e := hs i
      rw [en] at e
      have h0 := ih (show k<n by omega)
      have h1 := pref_step a i
      change H ⟨k+1,hk⟩ - H ⟨k,_⟩ = a i at e
      change pref a (k+1) = pref a k + a i at h1
      omega
  have eq (i : Fin n) := eqNat i.val i.isLt
  have := hbound u v
  rw [eq u,eq v] at this
  omega

lemma walk_of_pref {s : ℕ} {a : Fin n → ℤ} (hc : cube a) (ht : (∑ i,a i)=0)
    (hh : ∀ u v : Fin n, pref a v.val-pref a u.val ≤ (s:ℤ)-1) : walk s a :=
  ⟨hc,fun i => pref a i.val,hh,pref_cycle a ht⟩

lemma walk_single (s : ℕ) (hs : 2≤s) (e : Equiv.Perm (Fin n)) :
    Single (fun z => walk s (z ∘ e)) := by
  let b (u v : Fin n) : Option ℤ := some (if v=u+1 ∨ u=v+1 then 1 else (s:ℤ)-1)
  refine ⟨n,b,e.symm,fun r => e.symm r+1,fun _ => 0,?_⟩
  intro z
  constructor
  · rintro ⟨hc,H,spread,edges⟩
    refine ⟨H,?_,?_⟩
    · intro u v c he
      obtain rfl := Option.some.inj he
      split_ifs with near
      · rcases near with rfl|rfl
        · have h := hc u; have h' := edges u; omega
        · have h := hc v; have h' := edges v; omega
      · exact spread u v
    · intro r
      simpa [Function.comp_def] using (edges (e.symm r)).symm
  · rintro ⟨H,hb,he⟩
    have edges (i : Fin n) : H (i+1)-H i=z (e i) := by
      simpa using (he (e i)).symm
    have adj (u v : Fin n) (h : v=u+1 ∨ u=v+1) : H v-H u≤1 := hb u v _ (by simp [b,h])
    refine ⟨?_,H,?_,edges⟩
    · intro i
      have a := adj i (i+1) (Or.inl rfl)
      have b := adj (i+1) i (Or.inr rfl)
      change (z (e i)).natAbs ≤ 1
      have := edges i
      omega
    · intro u v
      by_cases near : v=u+1 ∨ u=v+1
      · have := adj u v near; omega
      · exact hb u v _ (by simp [b,near])

lemma walk_reindex {s} {a : Fin n → ℤ} (hh : walk s a) (b : Fin n) :
    walk s (fun i => a (b+i)) := by
  obtain ⟨hc,H,spread,edges⟩ := hh
  refine ⟨fun i => hc _,fun i => H (b+i),fun u v => spread _ _,?_⟩
  intro i
  simpa [add_assoc] using edges (b+i)
lemma walk_reverse {s} {a : Fin n → ℤ} (hh : walk s a) : walk s (fun i => a (-i)) := by
  obtain ⟨hc,H,spread,edges⟩ := hh
  refine ⟨fun i => hc _,fun i => -H (-i+1),?_,?_⟩
  · intro u v
    change -H (-v+1)- -H (-u+1) ≤ _
    have := spread (-v+1) (-u+1); omega
  · intro i
    have x := edges (-i)
    have e : -(i+1)+1 = -i := by abel
    change -H (-(i+1)+1)- -H (-i+1) = a (-i)
    rw [e]; omega
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n : ℕ} [NeZero n]
abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)
abbrev Based (n : ℕ) [NeZero n] := {e : Orders n // e 0=0}
abbrev Canon (n : ℕ) [NeZero n] := {e : Based n // e.val 1 < e.val (-1)}
def turn (e : Orders n) (a : Fin n) := (Equiv.addLeft a).trans e
lemma turn_at (e : Orders n) (a i) : turn e a i=e (a+i) := rfl
def basedEquiv (n : ℕ) [NeZero n] : Orders n ≃ Fin n × Based n where
  toFun e := (e.symm 0,⟨turn e (e.symm 0),by simp [turn_at]⟩)
  invFun v := turn v.2.val (-v.1)
  left_inv e := by ext i; simp [turn_at]
  right_inv := by
    rintro ⟨a,⟨e,he⟩⟩
    have hpre : e.symm 0=0 := e.injective (by simpa using he.symm)
    have key : (turn e (-a)).symm 0 = a := by
      apply (turn e (-a)).injective
      simp [turn_at,he]
    apply Prod.ext key
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change turn (turn e (-a)) ((turn e (-a)).symm 0) i = e i
    simp [key,turn_at]

def reverseOrder (e : Orders n) := (Equiv.neg (Fin n)).trans e
def rev (e : Based n) : Based n := ⟨reverseOrder e.val,by change e.val (-0)=0; simpa using e.property⟩
lemma rev_val (e : Based n) (i : Fin n) : (rev e).val i = e.val (-i) := rfl
lemma rev_rev (e : Based n) : rev (rev e)=e := by apply Subtype.ext; ext i; simp [rev_val]
lemma distinct_neighbors (hn : 3≤n) : (1:Fin n) ≠ -1 := by
  intro h
  have e : (2:Fin n)=0 := by calc
    (2:Fin n) = 1+1 := by norm_num
    _ = 0 := by nth_rewrite 1 [h]; simp
  have eq := congrArg Fin.val e
  change 2%n=0 at eq
  rw [Nat.mod_eq_of_lt (by omega)] at eq
  contradiction
lemma orient_reverse (hn : 3≤n) (e : Based n) (h : ¬e.val 1 < e.val (-1)) :
    (rev e).val 1 < (rev e).val (-1) := by
  simp only [rev_val,neg_neg]
  exact lt_of_le_of_ne (le_of_not_gt h) (fun he => distinct_neighbors hn (e.val.injective he.symm))
def orientEquiv (hn : 3≤n) : Based n ≃ Bool × Canon n where
  toFun e := if h : e.val 1 < e.val (-1) then (false,⟨e,h⟩) else (true,⟨rev e,orient_reverse hn e h⟩)
  invFun v := if v.1 then rev v.2.val else v.2.val
  left_inv e := by
    by_cases h : e.val 1 < e.val (-1) <;> simp [h,rev_rev]
  right_inv := by
    rintro ⟨b,⟨e,h⟩⟩
    cases b
    · simp [h]
    · have neg : ¬ (rev e).val 1 < (rev e).val (-1) := by simpa [rev_val] using not_lt_of_gt h
      simp [neg,rev_rev]

def countOn {α : Type*} [Fintype α] (P : α → Prop) := (univ.filter P).card
lemma equiv_count {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    countOn (fun a => P (e a)) = countOn P := by
  simp only [countOn,card_filter]
  exact Equiv.sum_comp e (fun b => if P b then 1 else 0)
lemma split_count {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (e : α ≃ β × γ)
    (P : α → Prop) (Q : γ → Prop) (he : ∀ v, P (e.symm v) ↔ Q v.2) :
    countOn P=Fintype.card β * countOn Q := by
  rw [← equiv_count e.symm P]
  simp only [countOn,card_filter]
  calc
    _ = ∑ v : β × γ, (if Q v.2 then 1 else 0) := by
      apply sum_congr rfl
      intro v _
      by_cases h : Q v.2 <;> simp [h,(he v)]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : β, (∑ i : γ, if Q i then (1:ℕ) else 0)) = _
      rw [sum_const,card_univ,nsmul_eq_mul]
      congr!
lemma dihedral_count (hn : 3≤n) (P : Orders n → Prop)
    (ht : ∀ e a, P (turn e a) ↔ P e) (hr : ∀ e, P (reverseOrder e) ↔ P e) :
    countOn P = n*2*countOn (fun e : Canon n => P e.val.val) := by
  have h1 := split_count (basedEquiv n) P (fun r : Based n => P r.val)
    (fun v => ht v.2.val (-v.1))
  have h2 := split_count (orientEquiv hn) (fun r : Based n => P r.val)
    (fun r : Canon n => P r.val.val) (by
      rintro ⟨b,e⟩
      cases b
      · exact Iff.rfl
      · exact hr e.val.val)
  rw [h1,h2,Fintype.card_fin,Fintype.card_bool,Nat.mul_assoc]
lemma canon_card (hn : 3≤n) : Fintype.card (Canon n) = (n-1).factorial/2 := by
  have eq := dihedral_count hn (fun _ => True) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
  simp only [countOn,Finset.filter_true,card_univ,Fintype.card_perm,Fintype.card_fin] at eq
  have fac : n.factorial = n*(n-1).factorial := by
    conv_lhs => rw [show n=(n-1)+1 by omega,Nat.factorial_succ]
    rw [show n-1+1=n by omega]
  rw [fac,Nat.mul_assoc] at eq
  have half := Nat.eq_of_mul_eq_mul_left (show 0<n by omega) eq
  rw [half,Nat.mul_div_cancel_left _ (by decide)]
lemma turn_walk (s : ℕ) (z : Fin n → ℤ) (e : Orders n) (a : Fin n) :
    walk s (z ∘ turn e a) ↔ walk s (z ∘ e) := by
  constructor
  · intro h
    have hh := walk_reindex h (-a)
    simpa [Function.comp_def,turn_at] using hh
  · exact fun h => walk_reindex h a
lemma rev_walk (s : ℕ) (z : Fin n → ℤ) (e : Orders n) :
    walk s (z ∘ reverseOrder e) ↔ walk s (z ∘ e) := by
  constructor
  · intro h
    have hh := walk_reverse h
    simpa [Function.comp_def,reverseOrder] using hh
  · exact fun h => walk_reverse h
lemma rejection_orient (hn : 3≤n) (s : ℕ) (z : Fin n→ℤ) :
    countOn (fun e : Orders n => ¬walk s (z ∘ e)) =
      n*2*countOn (fun e : Canon n => ¬walk s (z ∘ e.val.val)) :=
  dihedral_count hn _ (fun e a => not_congr (turn_walk s z e a)) (fun e => not_congr (rev_walk s z e))
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical

lemma total_comp {n} (z : Fin n→ℤ) (e : Equiv.Perm (Fin n)) : (∑ i, (z ∘ e) i) = ∑ i,z i := Equiv.sum_comp e z
lemma good_comp {n s} {z : Fin n→ℤ} (h : good s z) (e : Equiv.Perm (Fin n)) : good s (z ∘ e) := by
  refine ⟨fun i => h.1 _,(total_comp _ e).trans h.2.1,?_⟩
  have eq : plus (z ∘ e) = (plus z).map e.symm.toEmbedding := by
    ext i
    simp [plus,Function.comp_def]
  rw [eq,card_map]
  exact h.2.2

lemma sum_along {n k} (a : Fin n→ℤ) (e : Fin k ↪o Fin n)
    (support : ∀j, a j≠0 → ∃i, e i=j) (U : Finset (Fin k)) (V : Finset (Fin n))
    (matchv : ∀i,i ∈ U ↔ e i ∈ V) :
    (∑ i ∈ U,a (e i)) = ∑ j ∈ V,a j := by
  have sub : U.image e ⊆ V := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (matchv i).mp hi
  trans ∑ j ∈ U.image e, a j
  · exact (sum_image (fun i _ j _ h => e.injective h)).symm
  apply sum_subset sub
  intro j hj notmem
  by_contra nz
  obtain ⟨i,rfl⟩ := support j nz
  exact notmem (mem_image.mpr ⟨i,(matchv i).mpr hj,rfl⟩)

lemma compression {n k s} [NeZero n] [NeZero k] {a : Fin n→ℤ} (h : walk s a)
    (e : Fin k ↪o Fin n) (support : ∀j, a j≠0 → ∃i,e i=j) : walk s (a ∘ e) := by
  apply walk_of_pref (fun i => h.1 _)
  · exact (sum_along a e support univ univ (fun _ => by simp)).trans (walk_total h)
  · have ep (r : Fin k) : pref (a ∘ e) r.val = pref a (e r).val := by
      apply sum_along a e support
      intro i
      simp only [indices,mem_filter,mem_univ,true_and]
      exact (e.lt_iff_lt).symm
    intro u v
    change pref (a ∘ e) v.val - pref (a ∘ e) u.val ≤ _
    rw [ep,ep]
    exact walk_pref h _ _

lemma run_refutes {L s} [NeZero L] {a : Fin L→ℤ} {x : Fin L}
    (ones : ∀ j ∈ block s x, a j=1) : ¬ walk s a := by
  rintro ⟨_,H,spread,edges⟩
  have run (k : ℕ) (hk : k≤s) : H (x+(k:Fin L))-H x = (k:ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : x+(k:Fin L) ∈ block s x := mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
      have h1 := edges (x+(k:Fin L))
      rw [ones _ hmem] at h1
      have h2 := ih (by omega)
      push_cast
      rw [← add_assoc]
      omega
  have := spread x (x+(s:Fin L))
  have := run s (le_refl s)
  omega

end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n p k : ℕ}

def suppZ (z : Fin n → ℤ) := univ.filter fun i => z i ≠ 0
def minus (z : Fin n → ℤ) := univ.filter fun i => z i = -1
lemma size_support (z : Fin n → ℤ) (hc : cube z) (hz : (∑ i,z i)=0) :
    (suppZ z).card = 2*(plus z).card := by
  have e : suppZ z = plus z ∪ minus z := by
    ext i
    have := hc i
    simp only [suppZ,plus,minus,mem_filter,mem_univ,true_and,mem_union]
    omega
  have hd : Disjoint (plus z) (minus z) := by
    apply disjoint_left.mpr
    intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
    omega
  have eq (i) : z i = (if i ∈ plus z then (1:ℤ) else 0)-(if i ∈ minus z then 1 else 0) := by
    have := hc i
    simp only [plus,minus,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_boole] at hz
  have filt (A : Finset (Fin n)) : univ.filter (fun i => i∈A) = A := by ext i; simp
  simp only [filt] at hz
  rw [e,card_union_of_disjoint hd]
  omega

def recolor (T : Finset (Fin n)) (g : Fin k ≃ T) (S : Finset (Fin k)) (i : Fin n) : ℤ :=
  if h : i∈T then if g.symm ⟨i,h⟩ ∈ S then 1 else -1 else 0
def onSupp (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) (i : Fin n) :=
  if h : i∈T then (g (σ (g.symm ⟨i,h⟩))).val else i
lemma shuffle_inv (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) (i : Fin n) :
    onSupp T g σ.symm (onSupp T g σ i) = i := by
  by_cases h : i∈T
  · simp only [onSupp,dif_pos h,dif_pos (g _).property,Subtype.coe_eta,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  · simp [onSupp,h]
def shuffle (T : Finset (Fin n)) (g : Fin k ≃ T) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  ⟨onSupp T g σ,onSupp T g σ.symm,shuffle_inv T g σ,shuffle_inv T g σ.symm⟩

lemma exists_perm_map_set {k : ℕ} {S1 S2 : Finset (Fin (2 * k))}
    (h1 : S1.card = k) (h2 : S2.card = k) :
    ∃ σ : Fin (2 * k) ≃ Fin (2 * k), S1.map σ.toEmbedding = S2 := by
  classical
  have hc1 : Fintype.card {x : Fin (2 * k) // x ∈ S1} = Fintype.card {x : Fin (2 * k) // x ∈ S2} := by
    simp [h1, h2]
  have hc2 : Fintype.card {x : Fin (2 * k) // x ∉ S1} = Fintype.card {x : Fin (2 * k) // x ∉ S2} := by
    have ha : Fintype.card {x : Fin (2 * k) // x ∉ S1} = (Finset.univ \ S1).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hb : Fintype.card {x : Fin (2 * k) // x ∉ S2} = (Finset.univ \ S2).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [ha, hb, Finset.card_sdiff, Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr (Finset.subset_univ _), h1, h2]
  let e1 : {x : Fin (2 * k) // x ∈ S1} ≃ {x : Fin (2 * k) // x ∈ S2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin (2 * k) // x ∉ S1} ≃ {x : Fin (2 * k) // x ∉ S2} := Fintype.equivOfCardEq hc2
  let σ : Fin (2 * k) ≃ Fin (2 * k) :=
    { toFun := fun x => if hx : x ∈ S1 then (e1 ⟨x, hx⟩).val else (e2 ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ S2 then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, hy⟩).val
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ S1
        · rw [dif_pos hx, dif_pos (e1 ⟨x, hx⟩).property]
          simp
        · rw [dif_neg hx, dif_neg (e2 ⟨x, hx⟩).property]
          simp
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ S2
        · rw [dif_pos hy, dif_pos (e1.symm ⟨y, hy⟩).property]
          simp
        · rw [dif_neg hy, dif_neg (e2.symm ⟨y, hy⟩).property]
          simp }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [σ, hx]
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [σ]

lemma recolor_perm {z : Fin n → ℤ} (hc : cube z) (g : Fin (2*p) ≃ (suppZ z)) (hp : (plus z).card=p)
    {S : Finset (Fin (2*p))} (hS : S.card=p) : ∃ e : Equiv.Perm (Fin n), recolor (suppZ z) g S = z ∘ e := by
  let base := univ.filter fun i : Fin (2*p) => z (g i)=1
  have hbase : base.card=p := by
    apply Eq.trans ?_ hp
    apply card_bij (fun i _ => (g i).val)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he; exact g.injective (Subtype.ext he)
    · intro j hj
      have h1 := (mem_filter.mp hj).2
      have nz : j ∈ suppZ z := mem_filter.mpr ⟨mem_univ _,by omega⟩
      exact ⟨g.symm ⟨j,nz⟩,mem_filter.mpr ⟨mem_univ _,by simpa using h1⟩,by simp⟩
  obtain ⟨τ,eτ⟩ := exists_perm_map_set hS hbase
  refine ⟨shuffle (suppZ z) g τ,?_⟩
  funext i
  by_cases hi : i∈suppZ z
  · let a := g.symm ⟨i,hi⟩
    have hmem : τ a∈base ↔ a∈S := by rw [← eτ]; simp
    change (if _ : i∈suppZ z then _ else _) = z (onSupp (suppZ z) g τ i)
    simp only [recolor,onSupp,dif_pos hi]
    change (if a∈S then (1:ℤ) else -1) = z (g (τ a))
    have h1 := hc (g (τ a))
    have h2 := (mem_filter.mp (g (τ a)).property).2
    by_cases ha : a∈S
    · exact (if_pos ha).trans ((mem_filter.mp (hmem.mpr ha)).2).symm
    · rw [if_neg ha]
      have h3 : z (g (τ a)) ≠ 1 := fun e => ha (hmem.mp (mem_filter.mpr ⟨mem_univ _,e⟩))
      omega
  · have hz : z i=0 := by by_contra hn; exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simp [recolor,shuffle,onSupp,hi,hz,Function.comp_def]

lemma many_recolor {n p s : ℕ} [NeZero n] [NeZero (2*p)] (T : Finset (Fin n))
    (g : Fin (2*p) ≃ T) (o : Equiv.Perm (Fin n)) :
    (wins s p (2*p)).card ≤ ((words p (2*p)).filter fun S => ¬ walk s (recolor T g S ∘ o)).card := by
  let T' := T.map o.symm.toEmbedding
  have ht (i : Fin n) : i∈T' ↔ o i ∈T := by simp [T']
  have cT : T'.card=2*p := by
    rw [show T'.card=T.card from card_map ..]
    have h := Fintype.card_congr g
    simpa using h.symm
  let emb := T'.orderEmbOfFin cT
  let eT : T' ≃ T := o.subtypeEquiv (fun i => ht i)
  let u : Equiv.Perm (Fin (2*p)) := ((T'.orderIsoOfFin cT).toEquiv.trans eT).trans g.symm
  have eval (j) : (g (u j)).val = o (emb j) := by simp [u,eT,emb]
  apply card_le_card_of_injOn (fun X : Finset (Fin (2*p)) => X.map u.toEmbedding)
  · intro X hX
    obtain ⟨hw,idx,hidx⟩ := mem_filter.mp hX
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hw).2⟩,?_⟩
    intro h
    have hc : walk s ((recolor T g (X.map u.toEmbedding) ∘ o) ∘ emb) := by
      apply compression h emb
      intro j nz
      have hj : j ∈ T' := by
        apply (ht j).mpr
        by_contra nope
        exact nz (by simp [recolor,Function.comp_def,nope])
      exact ⟨(T'.orderIsoOfFin cT).symm ⟨j,hj⟩,by
        change ((T'.orderIsoOfFin cT) ((T'.orderIsoOfFin cT).symm ⟨j,hj⟩)).val = j
        simp⟩
    apply run_refutes (x := idx) _ hc
    intro j hj
    have hx := hidx hj
    change recolor T g (X.map u.toEmbedding) (o (emb j)) = 1
    rw [← eval]
    simp [recolor,(g (u j)).property,hx]
  · intro A hA B hB he
    exact (map_injective u.toEmbedding) he
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Tile
open Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {n : ℕ} [NeZero n]

def badOrders (s : ℕ) (z : Fin n→ℤ) := countOn (fun e : Orders n => ¬walk s (z ∘ e))
lemma relabel_bad (s : ℕ) (z : Fin n→ℤ) (u : Orders n) : badOrders s (z ∘ u)=badOrders s z := by
  exact equiv_count (Equiv.mulLeft u) (fun e : Orders n => ¬walk s (z ∘ e))
end
end PEqualNP.Outside.L_lib_2479_aux.Tile

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset
open PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
variable {n s q B : ℕ}
def balanced (z : Fin n→ℤ) := cube z ∧ (∑ i,z i)=0
def mass (z : Fin n→ℤ) := (univ.filter fun i => 0<z i).card
def detect (s : ℕ) (o : Orders n) (z : Fin n→ℤ) :=
  ∃ a b : Fin n, s ≤ (pref (z ∘ o) a.val-pref (z ∘ o) b.val).natAbs
def hits (s : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) := (univ.filter fun j => detect s (seed j) z).card
def score (s : ℕ) (seed : Fin q→Orders n) (r : Orders n) (z : Fin n→ℤ) :=
  hits s (fun j => (seed j).trans r) z
lemma hits_after (seed : Fin q→Orders n) (r : Orders n) (z : Fin n→ℤ) : score s seed r z=hits s seed (z ∘ r) := rfl
lemma balanced_perm {z : Fin n→ℤ} (h : balanced z) (r : Orders n) : balanced (z ∘ r) :=
  ⟨fun i => h.1 _, (total_comp _ _).trans h.2⟩
lemma mass_perm (z : Fin n→ℤ) (r : Orders n) : mass (z ∘ r)=mass z := by
  have h : univ.filter (fun i => 0<(z ∘ r) i) = (univ.filter (fun i => 0<z i)).map r.symm.toEmbedding := by
    ext i; simp
  simp only [mass,h,card_map]
lemma mass_eq {z : Fin n→ℤ} (h : cube z) : mass z=(plus z).card := by
  unfold mass plus
  congr 1
  apply filter_congr
  intro i _
  have := h i
  omega

lemma exact_minimal (seed : Fin q→Orders n) (M : ℕ)
    (cal : ∀ z, balanced z → mass z=s → M*hits s seed z=2*s*q)
    (r : Fin B→Orders n) {z} (hb : balanced z) (hm : mass z=s) :
    M*(∑ i,score s seed (r i) z)=2*s*q*B := by
  rw [mul_sum]
  have eq (i : Fin B) : M*score s seed (r i) z=2*s*q := by
    rw [hits_after]
    exact cal _ (balanced_perm hb _) ((mass_perm z _).trans hm)
  rw [sum_congr rfl (fun i _ => eq i)]
  simp [Nat.mul_comm]

lemma detect_iff {n s : ℕ} [NeZero n] (o : Orders n) (z : Fin n→ℤ) (h : balanced z) :
    detect s o z ↔ ¬walk s (z ∘ o) := by
  constructor
  · rintro ⟨a,b,hd⟩ hw
    have lo := walk_pref hw a b
    have hi := walk_pref hw b a
    omega
  · intro hw
    by_contra none
    apply hw
    apply walk_of_pref (fun i => h.1 _) ((total_comp _ _).trans h.2)
    intro a b
    have hh : ¬ s ≤ (pref (z ∘ o) b.val-pref (z ∘ o) a.val).natAbs :=
      fun hn => none ⟨b,a,hn⟩
    change pref (z ∘ o) b.val - pref (z ∘ o) a.val ≤ (s:ℤ)-1
    omega
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
lemma transfer {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hc : cube z) (hz : (∑ i,z i)=0)
    (hp : 0<(plus z).card) [NeZero (2*(plus z).card)] :
    Fintype.card (Orders n)*(wins s (plus z).card (2*(plus z).card)).card ≤
      (2*(plus z).card).choose (plus z).card * badOrders s z := by
  let p := (plus z).card
  have hp' : 0<p := hp

  let g : Fin (2*p) ≃ (suppZ z) := ((suppZ z).orderIsoOfFin (size_support z hc hz)).toEquiv
  let Q := words p (2*p)
  let R := fun S (o : Orders n) => ¬walk s (recolor (suppZ z) g S ∘ o)
  let V := (wins s p (2*p)).card
  let B := badOrders s z
  let N := Fintype.card (Orders n)

  have qs : Q.card=(2*p).choose p := by simp [Q,words]
  have row (S) (hS : S∈Q) : (univ.filter (R S)).card=B := by
    obtain ⟨u,eq⟩ := recolor_perm hc g rfl (mem_powersetCard.mp hS).2
    calc
      _ = countOn (fun e : Orders n => ¬walk s (recolor (suppZ z) g S ∘ e)) := by unfold countOn; congr!
      _ = B := by rw [eq]; exact relabel_bad _ _ _
  have col (o : Orders n) : V ≤ (Q.filter (fun S => R S o)).card := many_recolor _ _ _
  have aggregate : N*V ≤ Q.card*B := by
    calc
      _ = ∑ _ : Orders n, V := by simp [N]
      _ ≤ ∑ o : Orders n, (Q.filter (fun S => R S o)).card := sum_le_sum (fun o _ => col o)
      _ = ∑ S ∈ Q, (univ.filter (R S)).card := by simp only [card_filter]; rw [sum_comm]
      _ = _ := by rw [sum_congr rfl row,sum_const, nsmul_eq_mul]; rfl
  rwa [qs] at aggregate
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical

lemma choose_ratio {s q p : ℕ} (hs : 3≤s) (ht : s≤q) (hp : q≤p) :
    (2*p).choose p * (2*q-s-1).choose (q-s) ≤ (2*q).choose q * (2*p-s-1).choose (p-s) := by
  let X (r : ℕ) := r.choose s
  let A (r : ℕ) := (2*r-1).choose s
  let C (r : ℕ) := (2*r-1-s).choose (r-s)
  let L (r : ℕ) := (2*r-1).choose r
  have iden (r : ℕ) (h : s≤r) : L r * X r = A r * C r := Nat.choose_mul h
  have hr := run_ratio hs ht hp
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at hr
  have ratio : X q * A p ≤ X p * A q := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos s))
    calc _ = (s.factorial*X q)*(s.factorial*A p) := by ring
         _ ≤ (s.factorial*X p)*(s.factorial*A q) := hr
         _ = _ := by ring
  have h : L p * C q ≤ L q * C p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.choose_pos ht) (Nat.choose_pos (ht.trans hp)))
    calc _ = (L p*X p)*X q*C q := by ring
         _ = (X q*A p)*(C p*C q) := by rw [iden p (ht.trans hp)]; ring
         _ ≤ (X p*A q)*(C p*C q) := Nat.mul_le_mul_right _ ratio
         _ = (A q*C q)*X p*C p := by ring
         _ = _ := by rw [←iden q ht]; ring
  rw [doubled_binomial (by omega : 0<p),doubled_binomial (by omega : 0<q),
    show 2*p-s-1=2*p-1-s by omega,show 2*q-s-1=2*q-1-s by omega]
  simpa [Nat.mul_assoc,L,C] using Nat.mul_le_mul_left 2 h

lemma next_ratio {s : ℕ} (hs : 3≤s) :
    8*(2*(s+1)).choose (s+1) ≤ 7*(2*s).choose s*(s+1) := by
  have one := Nat.add_one_mul_choose_eq (2*s) s
  rw [doubled_binomial (by omega : 0<s+1),show 2*(s+1)-1=2*s+1 by omega]
  have pol : 16*(2*s+1) ≤ 7*(s+1)*(s+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s+1)
  calc _ = (8*2)*((2*s+1).choose (s+1)*(s+1)) := by ring
       _ = 16*(2*s+1)*(2*s).choose s := by rw [←one]; ring
       _ ≤ (7*(s+1)*(s+1))*(2*s).choose s := Nat.mul_le_mul_right _ pol
       _ = _ := by ring

lemma strict_wins {s p : ℕ} (hs : 2≤s) (hp : s<p) [NeZero (2*p)] :
    8*(2*s)*(2*p).choose p ≤ 7*(wins s p (2*p)).card*(2*s).choose s := by
  by_cases h2 : s=2
  · subst s
    let Z := words p (2*p)
    let A := wins 2 p (2*p)
    let B := Z.filter fun S => ¬∃ x,block 2 x ⊆ S
    have hc : Z.card = (2*p).choose p := by simp [Z,words]
    have part : A.card+B.card=Z.card := card_filter_add_card_filter_not ..
    have hb : B.card≤2 := two_exceptions _ rfl
    have mid := Nat.choose_le_middle 3 (2*p)
    rw [show 2*p/2=p by omega] at mid
    have h20 : 20 ≤ (2*p).choose p := (Nat.choose_le_choose 3 (show 6≤2*p by omega)).trans mid
    change 32*((2*p).choose p) ≤ 7*A.card*6
    omega
  · have h3 : 3≤s := by omega
    let C := (2*p-s-1).choose (p-s)
    let M := (2*s).choose s
    let Z := (2*p).choose p
    have rat := choose_ratio (p:=p) (q:=s+1) h3 (by omega) (by omega)
    simp only [show 2*(s+1)-s-1=s+1 by omega,show s+1-s=1 by omega,Nat.choose_one_right] at rat
    have bound : 8*Z ≤ 7*M*C := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s+1)
      calc _ = 8*(Z*(s+1)) := by ring
           _ ≤ 8*((2*(s+1)).choose (s+1)*C) := Nat.mul_le_mul_left _ rat
           _ = (8*(2*(s+1)).choose (s+1))*C := by ring
           _ ≤ (7*M*(s+1))*C := Nat.mul_le_mul_right _ (next_ratio h3)
           _ = _ := by ring
    have many := total_marks (L:=2*p) (s:=s) (p:=p) (by omega) hp.le
    have sub : detected s p (2*p) ⊆ wins s p (2*p) := by
      intro S hS
      obtain ⟨hw,x,hx⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hw,x,(mem_filter.mp hx).2.2⟩
    have count : 2*s*C ≤ (wins s p (2*p)).card := by
      refine Nat.le_of_mul_le_mul_left (calc
        p*(2*s*C) = (2*p)*C*s := by ring
        _ ≤ (detected s p (2*p)).card*p := many
        _ ≤ p*(wins s p (2*p)).card := by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right _ (card_le_card sub)) (by omega)
    calc _ = (2*s)*(8*Z) := by ring
         _ ≤ (2*s)*(7*M*C) := Nat.mul_le_mul_left _ bound
         _ = (7*M)*(2*s*C) := by ring
         _ ≤ (7*M)*(wins s p (2*p)).card := Nat.mul_le_mul_left _ count
         _ = _ := by ring
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
open scoped Fin.CommRing
noncomputable section
open Classical

lemma block_misses {L s p k t : ℕ} [NeZero L] (hs : 0<s) (len : L=k*s+t) :
    ((words p L).filter fun S => ¬∃ x,block s x ⊆ S).card ≤ (2^s-1)^k*2^t := by
  let Bad := (words p L).filter fun S => ¬∃ x,block s x ⊆ S
  let F := {f : Fin s→Bool // f≠fun _ => true}
  let u (i : Fin k) (j : Fin s) : Fin L := ⟨i.val*s+j.val, by
    have h := Nat.mul_le_mul_right s i.isLt
    rw [Nat.succ_mul] at h
    have hj := j.isLt
    omega⟩
  let v (j : Fin t) : Fin L := ⟨k*s+j.val,by have := j.isLt; omega⟩
  let segment (A : Bad) (i : Fin k) : F := ⟨fun j => decide (u i j ∈ A.val),by
    intro all
    apply (mem_filter.mp A.property).2
    let x : Fin L := u i ⟨0,hs⟩
    refine ⟨x,?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    let j' : Fin s := ⟨j,mem_range.mp hj⟩
    have e : x+(j:Fin L)=u i j' := by
      apply Fin.ext
      have hu := (u i j').isLt
      change i.val*s+j<L at hu
      change ((i.val*s+0)+(j%L))%L=i.val*s+j
      rw [Nat.mod_eq_of_lt (by omega : j<L),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]
    have := congrFun all j'
    simpa using this⟩
  let enc (A : Bad) : (Fin k→F) × (Fin t→Bool) :=
    (segment A,fun j => decide (v j ∈ A.val))
  have inject : Function.Injective enc := by
    intro A B eq
    apply Subtype.ext
    ext x
    by_cases h : x.val<k*s
    · let i : Fin k := ⟨x.val/s,(Nat.div_lt_iff_lt_mul hs).mpr h⟩
      let j : Fin s := ⟨x.val % s,Nat.mod_lt _ hs⟩
      have e : u i j=x := by
        apply Fin.ext
        exact (Nat.div_add_mod' x.val s)
      have same := congrArg (fun y : (Fin k→F) × (Fin t→Bool) => (y.1 i).val j) eq
      simpa only [enc,segment,e,decide_eq_decide] using same
    · let j : Fin t := ⟨x.val-k*s,by have := x.isLt; omega⟩
      have e : v j=x := by apply Fin.ext; dsimp [v,j]; omega
      have same := congrArg (fun y : (Fin k→F) × (Fin t→Bool) => y.2 j) eq
      simpa only [enc,e,decide_eq_decide] using same
  have cf : Fintype.card F=2^s-1 := by
    change Fintype.card {f : Fin s→Bool // ¬ f=fun _ => true} = _
    rw [Fintype.card_subtype_compl]
    simp
  have h := Fintype.card_le_of_injective enc inject
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,cf,Bad] using h

lemma middle_bound (r : ℕ) : 2^(2*r) ≤ (2*r+1)*(2*r).choose r := by
  calc _ = ∑ j ∈ range (2*r+1),(2*r).choose j := (Nat.sum_range_choose _).symm
       _ ≤ ∑ _ ∈ range (2*r+1),(2*r).choose r := by
         apply sum_le_sum
         intro j _
         simpa only [show 2*r/2=r by omega] using Nat.choose_le_middle j (2*r)
       _ = _ := by simp
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset Real
noncomputable section
open Classical
variable {Ω : Type*} [Fintype Ω]

lemma chord_exp (l y : ℝ) (lo : 0≤y) (hi : y≤1) :
    Real.exp (-l*y) ≤ (1-y)+y*Real.exp (-l) := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-l)) (sub_nonneg.mpr hi) lo (by ring : (1-y)+y=1)
  simpa only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,mul_comm y (-l)] using h

lemma moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) (p l : ℝ) :
    (∑ x, Real.exp (l*(p-Y x))) ≤ Real.exp (l*p)*
      ((Fintype.card Ω:ℝ) - (1-Real.exp (-l))*(∑ x,Y x)) := by
  calc
    _ = Real.exp (l*p)*(∑ x,Real.exp (-l*Y x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [←Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (l*p)*(∑ x, ((1-Y x)+Y x*Real.exp (-l))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => chord_exp l _ (lo x) (hi x)) (Real.exp_pos _).le
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,←sum_mul]; simp; ring

lemma small_moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) {p : ℝ}
    (hp : 0≤p) (mu : 8*p*(Fintype.card Ω:ℝ) ≤ 7*(∑ x,Y x)) :
    (∑ x,Real.exp ((1/16)*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-p/256) := by
  let N : ℝ := Fintype.card Ω
  let S := ∑ x,Y x
  have hn : 0≤N := Nat.cast_nonneg _
  have hS : 0≤S := sum_nonneg fun x _ => lo x
  have h0 := Real.add_one_le_exp (1/16)
  have h1 : Real.exp (-(1/16)) ≤ 16/17 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at *
    linarith
  have hm := moment Y lo hi p (1/16)
  change _ ≤ Real.exp ((1/16)*p)*(N-(1-Real.exp (-(1/16)))*S) at hm
  change 8*p*N ≤ 7*S at mu
  have lin : N-(1-Real.exp (-(1/16)))*S ≤ N*((-(1/16)*p-p/256)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hS, mul_nonneg hp hn]
  calc _ ≤ _ := hm
       _ ≤ Real.exp ((1/16)*p)*(N*Real.exp (-(1/16)*p-p/256)) :=
         mul_le_mul_of_nonneg_left (lin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn)) (Real.exp_pos _).le
       _ = _ := by rw [mul_left_comm,←Real.exp_add]; congr 2 <;> ring

lemma large_moment (Y : Ω→ℝ) (lo : ∀ x, 0≤Y x) (hi : ∀ x,Y x≤1) {p l : ℝ}
    (hp : p≤2/3) (hl : 6≤l)
    (miss : (Fintype.card Ω:ℝ)-(∑ x,Y x) ≤ (Fintype.card Ω:ℝ)*Real.exp (-l)) :
    (∑ x,Real.exp (l*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-l/6) := by
  let N : ℝ := Fintype.card Ω
  let S := ∑ x,Y x
  have hn : 0≤N := Nat.cast_nonneg _
  have hS : S≤N := by
    calc _ ≤ ∑ _ : Ω,(1:ℝ) := sum_le_sum fun x _ => hi x
         _ = _ := by simp [N]
  have hm := moment Y lo hi p l
  change _ ≤ Real.exp (l*p)*(N-(1-Real.exp (-l))*S) at hm
  change N-S ≤ N*Real.exp (-l) at miss
  have lin : N-(1-Real.exp (-l))*S ≤ (N*2)*Real.exp (-l) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) (Real.exp_pos (-l)).le]
  have h2 : 2 ≤ Real.exp (l/6) := by linarith [Real.add_one_le_exp (l/6)]
  calc _ ≤ _ := hm
       _ ≤ Real.exp (l*p)*((N*2)*Real.exp (-l)) := mul_le_mul_of_nonneg_left lin (Real.exp_pos _).le
       _ = N*(2*Real.exp (l*p-l)) := by rw [sub_eq_add_neg,Real.exp_add]; ring
       _ ≤ N*(Real.exp (l/6)*Real.exp (l*p-l)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hn
       _ ≤ _ := by
         rw [←Real.exp_add]
         apply mul_le_mul_of_nonneg_left _ hn
         apply Real.exp_le_exp.mpr
         nlinarith [mul_nonneg (by linarith : 0≤l) (sub_nonneg.mpr hp)]

lemma finite_tail (B : ℕ) (Y : Ω→ℝ) {p l v : ℝ} (hl : 0≤l)
    (mgf : (∑ x,Real.exp (l*(p-Y x))) ≤ (Fintype.card Ω:ℝ)*Real.exp (-v)) :
    (((univ : Finset (Fin B→Ω)).filter fun u => (∑ i,Y (u i)) < (B:ℝ)*p).card:ℝ)
      ≤ (Fintype.card Ω:ℝ)^B*Real.exp (-((B:ℝ)*v)) := by
  let f (x : Ω) := Real.exp (l*(p-Y x))
  let A := (univ : Finset (Fin B→Ω)).filter fun u => (∑ i,Y (u i)) < (B:ℝ)*p
  have step (u : Fin B→Ω) (hu : u∈A) : 1 ≤ ∏ i,f (u i) := by
    rw [show (∏ i, f (u i))=Real.exp (∑ i,l*(p-Y (u i))) from (Real.exp_sum _ _).symm]
    apply Real.one_le_exp
    rw [←mul_sum,sum_sub_distrib]
    apply mul_nonneg hl
    have hh := (mem_filter.mp hu).2.le
    simpa using sub_nonneg.mpr hh
  calc (A.card:ℝ) = ∑ _ ∈ A,(1:ℝ) := by simp
       _ ≤ ∑ u ∈ A,∏ i,f (u i) := sum_le_sum step
       _ ≤ ∑ u : Fin B→Ω,∏ i,f (u i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
       _ = (∑ x,f x)^B := (Fintype.sum_pow f B).symm
       _ ≤ ((Fintype.card Ω:ℝ)*Real.exp (-v))^B := pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) mgf B
       _ = _ := by rw [mul_pow,←Real.exp_nat_mul]; simp
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
variable {n s q : ℕ} [NeZero n]
def Y (s : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) : ℝ := (score s seed o z:ℝ)/q
lemma Y_lo (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) : 0≤Y s seed z o := by unfold Y; positivity
lemma Y_hi (seed : Fin q→Orders n) (z : Fin n→ℤ) (o : Orders n) (hq : 0<q) : Y s seed z o≤1 := by
  apply (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr
  rw [one_mul]
  have h : score s seed o z≤Fintype.card (Fin q) := by
    unfold score PEqualNP.Outside.L_lib_2479_aux.Density.hits
    apply Finset.card_le_univ
  simp only [card_univ,Fintype.card_fin] at h
  exact_mod_cast h
lemma scores_sum (seed : Fin q→Orders n) {z : Fin n→ℤ} (hb : balanced z) :
    (∑ r,score s seed r z)=q*badOrders s z := by
  have h (j : Fin q) : (univ.filter fun r : Orders n => detect s ((seed j).trans r) z).card = badOrders s z := by
    change countOn (fun r : Orders n => detect s ((seed j).trans r) z) = _
    have eq := equiv_count (Equiv.mulRight (seed j)) (fun r : Orders n => detect s r z)
    calc _ = countOn (fun r : Orders n => detect s r z) := eq
         _ = _ := by
           have eqp : (fun r : Orders n => detect s r z) = (fun r : Orders n => ¬walk s (z ∘ r)) := funext (fun r => propext (detect_iff r z hb))
           rw [eqp]; rfl
  calc _ = ∑ j : Fin q,(univ.filter fun r : Orders n => detect s ((seed j).trans r) z).card := by
         simp only [score,PEqualNP.Outside.L_lib_2479_aux.Density.hits,card_filter]; rw [sum_comm]
       _ = _ := by simp [h]
lemma Y_sum (seed : Fin q→Orders n) {z : Fin n→ℤ} (hb : balanced z) (hq : 0<q) :
    (∑ r,Y s seed z r)=(badOrders s z:ℝ) := by
  simp only [Y,←sum_div,←Nat.cast_sum,scores_sum seed hb,Nat.cast_mul]
  field_simp

lemma strict_mean {z : Fin n→ℤ} (hb : balanced z) (hs : 2≤s) (hp : s<mass z) :
    8*(2*s)*Fintype.card (Orders n) ≤ 7*badOrders s z*(2*s).choose s := by
  rw [mass_eq hb.1] at hp
  let p := (plus z).card
  have hp' : s<p := hp
  haveI : NeZero (2*p) := ⟨by omega⟩
  let N := Fintype.card (Orders n)
  let V := (wins s p (2*p)).card
  let C := (2*p).choose p
  let M := (2*s).choose s
  let A := badOrders s z
  have ht : N*V ≤ C*A := transfer hb.1 hb.2 (by omega)
  have hw : 8*(2*s)*C ≤ 7*V*M := strict_wins hs hp'
  have pos : 0<C := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc _ = N*(8*(2*s)*C) := by ring
       _ ≤ N*(7*V*M) := Nat.mul_le_mul_left _ hw
       _ = (N*V)*(7*M) := by ring
       _ ≤ (C*A)*(7*M) := Nat.mul_le_mul_right _ ht
       _ = _ := by ring
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset Real PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical

lemma misses_product {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hb : balanced z) (hs : 0<s)
    (hr : 0<mass z) :
    let r := mass z
    let k := 2*r/s
    let N := Fintype.card (Orders n)
    (N-badOrders s z)*2^(2*r) ≤ N*(2*r+1)*((2^s-1)^k*2^(2*r%s)) := by
  rw [mass_eq hb.1] at hr ⊢
  dsimp only
  let r := (plus z).card
  have hr' : 0<r := hr
  haveI : NeZero (2*r) := ⟨by omega⟩
  let N := Fintype.card (Orders n)
  let V := (wins s r (2*r)).card
  let C := (2*r).choose r
  let A := badOrders s z
  let W := ((words r (2*r)).filter fun S => ¬∃ x,block s x ⊆ S).card
  have hA : A≤N := Finset.card_le_univ _
  have part : V+W=C := by
    have h : V+W=(words r (2*r)).card := card_filter_add_card_filter_not ..
    simpa [words,C] using h
  have tr : N*V≤C*A := transfer hb.1 hb.2 hr
  have diff : (N-A)*C ≤ N*W := by
    have hd := Nat.sub_add_cancel hA
    nlinarith only [hd,congrArg (fun x => x*C) hd,congrArg (fun x => N*x) part,tr]
  have split : 2*r=(2*r/s)*s+(2*r%s) := (Nat.div_add_mod' _ _).symm
  have wc := block_misses (p:=r) hs split
  calc _ ≤ (N-A)*((2*r+1)*C) := Nat.mul_le_mul_left _ (middle_bound r)
       _ = ((N-A)*C)*(2*r+1) := by ring
       _ ≤ (N*W)*(2*r+1) := Nat.mul_le_mul_right _ diff
       _ ≤ _ := by
         rw [mul_right_comm N W]; exact Nat.mul_le_mul_left _ wc

lemma miss_scaled {n s : ℕ} [NeZero n] {z : Fin n→ℤ} (hb : balanced z) (hs : 0<s)
    (hr : 0<mass z) :
    let r := mass z
    let k := 2*r/s
    let N : ℝ := Fintype.card (Orders n)
    N-(badOrders s z:ℝ) ≤ N*(2*(r:ℝ)+1)*(1-(1:ℝ)/2^s)^k := by
  let r := mass z
  let k := 2*r/s
  let t := 2*r%s
  let N : ℝ := Fintype.card (Orders n)
  let T : ℝ := 2^s
  have len : 2*r=k*s+t := (Nat.div_add_mod' _ _).symm
  have hA : badOrders s z ≤ Fintype.card (Orders n) := Finset.card_le_univ _
  have hT : (1:ℕ)≤2^s := Nat.one_le_two_pow
  have ht : 0<T := by dsimp [T]; positivity
  have raw := misses_product hb hs hr
  dsimp only at raw
  have num : (N-(badOrders s z:ℝ))*2^(2*r) ≤ N*(2*(r:ℝ)+1)*((T-1)^k*2^t) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr raw
    push_cast [Nat.cast_sub hA,Nat.cast_sub hT] at hcast
    exact hcast
  have powid : (2:ℝ)^(2*r)=T^k*2^t := by rw [len,pow_add,Nat.mul_comm k s,pow_mul]
  have inv : 1-1/T=(T-1)/T := by field_simp
  change N-_≤N*(2*(r:ℝ)+1)*(1-1/T)^k
  rw [inv,div_pow,mul_div_assoc']
  apply (le_div_iff₀ (pow_pos ht k)).mpr
  apply le_of_mul_le_mul_right (a:= (2:ℝ)^t) _ (by positivity)
  rw [powid] at num
  convert num using 1 <;> ring

lemma soft_decay (r T A : ℝ) (k : ℕ) (ht : 1≤T) (ha : 1≤A)
    (hk : r*T≤(k:ℝ)*A) (hr : 32*A*A≤r) :
    (2*r+1)*(1-1/T)^k ≤ Real.exp (-(r/(2*A))) := by
  have at0 : 0<A := by linarith
  have tt0 : 0<T := by linarith
  let l := r/(2*A)
  have el : l*(2*A)=r := div_mul_cancel₀ _ (by positivity)
  have hl : 16*A≤l := by apply (le_div_iff₀ (by positivity : 0<2*A)).mpr; nlinarith
  have hl0 : 0≤l := by linarith
  have hr0 : 0≤r := by nlinarith [mul_nonneg hl0 at0.le]
  have poly : 2*r+1 ≤ Real.exp l := by
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg hl0)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hl0]
  have ky : r/A ≤ (k:ℝ)/T := (div_le_div_iff₀ at0 tt0).mpr hk
  have hdec : (1-1/T)^k ≤ Real.exp (-(2*l)) := by
    have base : 1-1/T ≤ Real.exp (-(1/T)) := by linarith [Real.add_one_le_exp (-(1/T))]
    have nonneg : 0≤1-1/T := sub_nonneg.mpr ((div_le_one tt0).mpr ht)
    calc _ ≤ (Real.exp (-(1/T)))^k := pow_le_pow_left₀ nonneg base k
         _ = Real.exp (-((k:ℝ)/T)) := by rw [←Real.exp_nat_mul]; congr 1; ring
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have e : 2*l=r/A := by dsimp [l]; ring
           rw [e]; linarith
  have h := mul_le_mul poly hdec (pow_nonneg (sub_nonneg.mpr ((div_le_one tt0).mpr ht)) _) (Real.exp_pos _).le
  calc _ ≤ _ := h
       _ = _ := by rw [←Real.exp_add]; change Real.exp (l+ - (2*l))=Real.exp (-l); congr 1; ring
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
noncomputable section
def P (s : ℕ) : ℝ := (2*(s:ℝ))/(Nat.choose (2*s) s)
def capacity (s d : ℕ) := 2^(16*s)*(d+1)
lemma P_nonneg (s : ℕ) : 0≤P s := by unfold P; positivity
lemma P_hi {s : ℕ} (hs : 2≤s) : P s≤2/3 := by
  have mid := Nat.choose_le_middle 2 (2*s)
  rw [show 2*s/2=s by omega] at mid
  have pair := Nat.choose_succ_right_eq (2*s) 1
  simp only [Nat.choose_one_right] at pair
  norm_num at pair
  have three : 3*s≤(2*s).choose s := by
    have h0 : 3≤2*s-1 := by omega
    have h1 := Nat.mul_le_mul_left (2*s) h0
    omega
  have hm : 0<(2*s).choose s := Nat.choose_pos (by omega)
  unfold P
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<_)).mpr
  have hh : 3*(s:ℝ)≤(2*s).choose s := by exact_mod_cast three
  linarith
lemma pow_mono {u v : ℕ} (h : u≤v) : (2:ℝ)^u≤2^v := pow_le_pow_right₀ (by norm_num) h

lemma small_rate {s r d : ℕ} (hs : 2≤s) (hr : r≤2^(7*s)) :
    4*((d:ℝ)+1)*r ≤ (capacity s d:ℝ)*(P s/256) := by
  let M : ℝ := (2*s).choose s
  have hm : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
  have hM : M≤(2:ℝ)^(2*s) := by dsimp [M]; exact_mod_cast Nat.choose_le_two_pow (2*s) s
  have hr' : (r:ℝ)≤(2:ℝ)^(7*s) := by exact_mod_cast hr
  have cap : 1024*(2:ℝ)^(7*s)*2^(2*s)≤2^(16*s) := by
    rw [show (1024:ℝ)=2^10 by norm_num,←pow_add,←pow_add]
    exact pow_mono (by omega)
  have h : (4*(r:ℝ))*256*M ≤ (2:ℝ)^(16*s)*(2*s) := by
    calc _ = 1024*(r:ℝ)*M := by ring
         _ ≤ 1024*2^(7*s)*2^(2*s) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hM hm.le (by positivity)
         _ ≤ 2^(16*s) := cap
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤2*s by omega))
  have div : 4*(r:ℝ) ≤ (2:ℝ)^(16*s)*(P s/256) := by
    unfold P
    change _ ≤ _*((2*(s:ℝ))/M/256)
    field_simp [hm.ne']
    nlinarith only [h]
  have hh := mul_le_mul_of_nonneg_left div (by positivity : 0≤(d:ℝ)+1)
  push_cast [capacity]
  nlinarith only [hh]

lemma high_params {s r : ℕ} (hs : 2≤s) (hr : 2^(7*s)≤r) :
    let A := (2:ℝ)^(2*s)
    let T := (2:ℝ)^s
    32*A*A≤r ∧ (r:ℝ)*T ≤ ((2*r/s:ℕ):ℝ)*A ∧ 6≤(r:ℝ)/(2*A) := by
  dsimp only
  have raw : (32:ℕ)*2^(2*s)*2^(2*s) ≤ r := by
    rw [show (32:ℕ)=2^5 by decide,←pow_add,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 5+2*s+2*s≤7*s by omega)).trans hr
  have h32 : (32:ℝ)*2^(2*s)*2^(2*s) ≤ r := by exact_mod_cast raw
  have aone : (1:ℝ)≤2^(2*s) := one_le_pow₀ (by norm_num)
  have hs' : s≤2^s := (Nat.lt_two_pow_self).le
  have hr' : s≤r := hs'.trans ((Nat.pow_le_pow_right (by decide) (show s≤7*s by omega)).trans hr)
  have rem := Nat.mod_lt (2*r) (show 0<s by omega)
  have idn := Nat.div_add_mod' (2*r) s
  have len : r≤(2*r/s)*s := by omega
  have hnat : r*2^s ≤ (2*r/s)*2^(2*s) := by
    calc _ ≤ ((2*r/s)*s)*2^s := Nat.mul_le_mul_right _ len
         _ ≤ ((2*r/s)*2^s)*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs')
         _ = _ := by rw [Nat.mul_assoc,←pow_add,show s+s=2*s by omega]
  refine ⟨h32,by exact_mod_cast hnat,?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr aone) (by positivity : (0:ℝ)≤2^(2*s))]
lemma large_rate {s r d : ℕ} (hs : 2≤s) :
    4*((d:ℝ)+1)*r ≤ (capacity s d:ℝ)*((r:ℝ)/(2*2^(2*s))/6) := by
  have cap : 48*(2:ℝ)^(2*s)≤2^(16*s) := by
    calc 48*(2:ℝ)^(2*s) ≤ 2^6*2^(2*s) := mul_le_mul_of_nonneg_right (by norm_num : (48:ℝ)≤2^6) (by positivity)
         _ = 2^(6+2*s) := (pow_add ..).symm
         _ ≤ _ := pow_mono (by omega)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (show 0≤(d:ℝ)+1 by positivity)) (show 0≤(r:ℝ) by positivity)
  push_cast [capacity]
  field_simp
  nlinarith only [h]
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
abbrev Code (n r : ℕ) := (Fin r→Fin n) × (Fin r→Fin n)
def decode {n r : ℕ} (c : Code n r) (i : Fin n) : ℤ :=
  (if ∃ j,c.1 j=i then 1 else 0) - (if ∃ j,c.2 j=i then 1 else 0)
lemma encodes {n : ℕ} {z : Fin n→ℤ} (hb : balanced z) : ∃ c : Code n (mass z), decode c=z := by
  let A := plus z
  let D := minus z
  have eq (i) : z i = (if i∈A then (1:ℤ) else 0)-(if i∈D then 1 else 0) := by
    have := hb.1 i
    simp only [A,D,plus,minus,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have eA : A.card=mass z := (mass_eq hb.1).symm
  have eD : D.card=mass z := by
    have hz := hb.2
    simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_boole] at hz
    have filt (S : Finset (Fin n)) : univ.filter (fun i => i∈S)=S := by ext; simp
    simp only [filt] at hz
    omega
  let a := (A.orderIsoOfFin eA).toEquiv
  let b := (D.orderIsoOfFin eD).toEquiv
  refine ⟨(fun j => (a j).val, fun j => (b j).val),?_⟩
  funext i
  have fir : (∃ j,(a j).val=i) ↔ i∈A := by
    constructor
    · rintro ⟨j,rfl⟩; exact (a j).property
    · intro hi; exact ⟨a.symm ⟨i,hi⟩,by simp⟩
  have sec : (∃ j,(b j).val=i) ↔ i∈D := by
    constructor
    · rintro ⟨j,rfl⟩; exact (b j).property
    · intro hi; exact ⟨b.symm ⟨i,hi⟩,by simp⟩
  simpa only [decode,fir,sec] using (eq i).symm
lemma code_card (n r : ℕ) : Fintype.card (Code n r)=n^r*n^r := by simp [Code,Fintype.card_fun]
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
variable {n s d q : ℕ} [NeZero n]
def shortfall (s d : ℕ) (seed : Fin q→Orders n) (z : Fin n→ℤ) :=
  (univ : Finset (Fin (capacity s d) → Orders n)).filter
    fun u => (∑ i,Y s seed z (u i)) < (capacity s d:ℝ)*P s

lemma tail {z : Fin n→ℤ} (hs : 2≤s) (hq : 0<q) (hb : balanced z) (hr : s<mass z)
    (seed : Fin q→Orders n) :
    ((shortfall s d seed z).card:ℝ) ≤ (Fintype.card (Orders n):ℝ)^(capacity s d)*
      Real.exp (-(4*((d:ℝ)+1)*(mass z))) := by
  let N : ℝ := Fintype.card (Orders n)
  let B := capacity s d
  let r := mass z
  let y := Y s seed z
  have h0 := Y_lo (s:=s) seed z
  have h1 := fun o => Y_hi (s:=s) seed z o hq
  have sm : (∑ o,y o)=(badOrders s z:ℝ) := Y_sum seed hb hq
  have enlarge {l v : ℝ} (hl : 0≤l) (rate : 4*((d:ℝ)+1)*r≤(B:ℝ)*v)
      (mom : (∑ o,Real.exp (l*(P s-y o))) ≤ N*Real.exp (-v)) :
      ((shortfall s d seed z).card:ℝ) ≤ N^B*Real.exp (-(4*((d:ℝ)+1)*r)) := by
    exact (finite_tail B y hl mom).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg rate)) (by positivity))
  by_cases small : r≤2^(7*s)
  · apply enlarge (l:=1/16) (by norm_num) (small_rate hs small)
    rw [←neg_div]
    apply small_moment y h0 h1 (P_nonneg s)
    rw [sm]
    have Mpos : (0:ℝ)<(2*s).choose s := by exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
    have hn : 8*(2*(s:ℝ))*(Fintype.card (Orders n):ℝ) ≤ 7*(badOrders s z:ℝ)*((2*s).choose s:ℝ) := by
      exact_mod_cast strict_mean hb hs hr
    unfold P
    field_simp
    nlinarith only [hn]
  · let A := (2:ℝ)^(2*s)
    let T := (2:ℝ)^s
    let l := (r:ℝ)/(2*A)
    have lar : 2^(7*s)≤r := by omega
    obtain ⟨h32,hk,h6⟩ := high_params hs lar
    apply enlarge (l:=l) (by dsimp [l,A]; positivity) (large_rate hs)
    rw [←neg_div]
    apply large_moment y h0 h1 (P_hi hs) h6
    rw [sm]
    have hmiss := miss_scaled hb (by omega : 0<s) (by omega : 0<mass z)
    have hsoft := soft_decay (r:ℝ) T A (2*r/s)
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hk h32
    calc _ ≤ N*(2*(r:ℝ)+1)*(1-1/T)^(2*r/s) := hmiss
         _ = N*((2*(r:ℝ)+1)*(1-1/T)^(2*r/s)) := by ring
         _ ≤ N*Real.exp (-l) := mul_le_mul_of_nonneg_left hsoft (Nat.cast_nonneg _)

lemma score_threshold (hs : 2≤s) (hq : 0<q) (seed : Fin q→Orders n) (z : Fin n→ℤ)
    (u : Fin (capacity s d)→Orders n) (ok : u∉shortfall s d seed z) :
    2*s*q*(capacity s d) ≤ (2*s).choose s * ∑ i,score s seed (u i) z := by
  have h : (capacity s d:ℝ)*P s ≤ ∑ i,Y s seed z (u i) := by
    by_contra! bad
    exact ok (mem_filter.mpr ⟨mem_univ _,bad⟩)
  simp only [Y,←sum_div,←Nat.cast_sum,P] at h
  have Mpos : (0:ℝ)<(2*s).choose s := by exact_mod_cast Nat.choose_pos (show s≤2*s by omega)
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  field_simp at h
  exact_mod_cast (show 2*(s:ℝ)*q*capacity s d≤((2*s).choose s:ℝ)*↑(∑ i,score s seed (u i) z) by nlinarith only [h])
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset
noncomputable section
open Classical
lemma entropy {n d r : ℕ} (hn : n≤2^d) (hr : 1≤r) :
    ((Fintype.card (Code n r)):ℝ)*Real.exp (-(4*((d:ℝ)+1)*r)) ≤ 1/(2*((n:ℝ)+1)) := by
  have h2 : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have dpos : 0≤(d:ℝ) := Nat.cast_nonneg _
  have nd : (n:ℝ)≤Real.exp d := by
    calc _ ≤ (2:ℝ)^d := by exact_mod_cast hn
         _ ≤ (Real.exp 1)^d := pow_le_pow_left₀ (by norm_num) h2 d
         _ = _ := by rw [←Real.exp_nat_mul,mul_one]
  have npow : (n:ℝ)^r≤Real.exp ((r:ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) nd r
  have hN : (n:ℝ)+1≤2*Real.exp d := by linarith [Real.one_le_exp dpos]
  have cp : ((Fintype.card (Code n r)):ℝ) ≤ Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d) := by
    rw [code_card]; push_cast
    exact mul_le_mul npow npow (by positivity) (Real.exp_pos _).le
  have four : 4≤Real.exp (2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp 1-2)]
  have h : 2*((n:ℝ)+1)*((Fintype.card (Code n r)):ℝ) ≤ Real.exp (4*((d:ℝ)+1)*r) := by
    calc _ ≤ (2*(2*Real.exp d))*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d)) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) cp (by positivity) (by positivity)
         _ = 4*(Real.exp d*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d))) := by ring
         _ ≤ Real.exp 2*(Real.exp d*(Real.exp ((r:ℝ)*d)*Real.exp ((r:ℝ)*d))) :=
           mul_le_mul_of_nonneg_right four (by positivity)
         _ ≤ _ := by
           simp only [←Real.exp_add,Real.exp_le_exp]
           have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
           nlinarith [mul_nonneg (sub_nonneg.mpr hr') dpos]
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  nlinarith only [h]

lemma avoid_all {n d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω] (hn : n≤2^d)
    (bad : (r : ℕ) → Code n r → Finset Ω)
    (hz : ∀ c,bad 0 c=∅)
    (ht : ∀ r, 1≤r → ∀ c, ((bad r c).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Real.exp (-(4*((d:ℝ)+1)*r))) :
    ∃ u : Ω, ∀ r, r≤n → ∀ c,u∉bad r c := by
  let N : ℝ := Fintype.card Ω
  let level (r : ℕ) := univ.biUnion (bad r)
  let all := (range (n+1)).biUnion level
  have hnpos : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=Ω))
  have one (r : ℕ) : ((level r).card:ℝ)≤N*(1/(2*((n:ℝ)+1))) := by
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · have e : level 0=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
        rw [hz] at hc
        exact notMem_empty _ hc
      rw [e,card_empty,Nat.cast_zero]
      positivity
    have sumle : ((level r).card:ℝ) ≤ ∑ c : Code n r,((bad r c).card:ℝ) := by
      exact_mod_cast (card_biUnion_le : (univ.biUnion (bad r)).card ≤ _)
    calc _ ≤ _ := sumle
         _ ≤ ∑ _ : Code n r,N*Real.exp (-(4*((d:ℝ)+1)*r)) := sum_le_sum fun c _ => ht r hr c
         _ = N*(((Fintype.card (Code n r)):ℝ)*Real.exp (-(4*((d:ℝ)+1)*r))) := by simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (entropy hn hr) hnpos.le
  have fewer : (all.card:ℝ)<N := by
    calc _ ≤ ∑ r ∈ range (n+1),((level r).card:ℝ) := by
           exact_mod_cast (card_biUnion_le : ((range (n+1)).biUnion level).card ≤ _)
         _ ≤ ∑ _ ∈ range (n+1),N*(1/(2*((n:ℝ)+1))) := sum_le_sum fun r _ => one r
         _ = N/2 := by simp; field_simp
         _ < _ := by linarith
  have hne : all≠univ := by intro eq; rw [eq,card_univ] at fewer; exact lt_irrefl _ fewer
  have ex : ∃ u,u∉all := by by_contra! hh; exact hne (eq_univ_of_forall hh)
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,fun r hr c hc => hu ?_⟩
  exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_biUnion.mpr ⟨c,mem_univ _,hc⟩⟩
end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux.Density
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical

theorem simultaneous {n s q d : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hd : n≤2^d) (hq : 0<q)
    (seed : Fin q→Orders n)
    (cal : ∀ z, balanced z → mass z=s → (2*s).choose s*PEqualNP.Outside.L_lib_2479_aux.Density.hits s seed z=2*s*q) :
    ∃ u : Fin (capacity s d)→Orders n, ∀ z, balanced z → s≤mass z →
      2*s*q*capacity s d ≤ (2*s).choose s*(∑ i,score s seed (u i) z) ∧
        (mass z=s → (2*s).choose s*(∑ i,score s seed (u i) z)=2*s*q*capacity s d) := by
  haveI : NeZero n := ⟨by omega⟩
  let Ω := Fin (capacity s d)→Orders n
  let bad (r : ℕ) (c : Code n r) : Finset Ω :=
    if balanced (decode c) ∧ mass (decode c)=r ∧ s<r then shortfall s d seed (decode c) else ∅
  have hz (c : Code n 0) : bad 0 c=∅ := by dsimp [bad]; simp
  have ht (r : ℕ) (hr : 1≤r) (c : Code n r) :
      ((bad r c).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Real.exp (-(4*((d:ℝ)+1)*r)) := by
    dsimp only [bad]
    split_ifs with h
    · obtain ⟨hb,eq,large⟩ := h
      have hh := tail (d:=d) hs hq hb (eq.symm ▸ large) seed
      rw [eq] at hh
      simpa only [Ω,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hh
    · simp; positivity
  obtain ⟨u,hu⟩ := avoid_all hd bad hz ht
  refine ⟨u,fun z hb hm => ?_⟩
  have eqm := fun eq => exact_minimal seed ((2*s).choose s) cal u hb eq
  refine ⟨?_,eqm⟩
  by_cases eq : mass z=s
  · exact (eqm eq).ge
  · have hr : s<mass z := by omega
    have bound : mass z≤n := by
      have hh : mass z≤Fintype.card (Fin n) := by unfold mass; apply card_le_univ
      simpa using hh
    obtain ⟨c,hc⟩ := encodes hb
    have h := hu (mass z) bound c
    have gr : balanced (decode c) ∧ mass (decode c)=mass z ∧ s<mass z := by rw [hc]; exact ⟨hb,rfl,hr⟩
    simp only [bad,if_pos gr,hc] at h
    exact score_threshold hs hq seed z u h

end
end PEqualNP.Outside.L_lib_2479_aux.Density

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset
noncomputable section
open Classical
variable {n : ℕ}
def keySet (f : Fin n ↪ ℕ) := univ.map f
def keyEquiv (f : Fin n ↪ ℕ) : Fin n ≃ keySet f :=
  Equiv.ofBijective (fun i => ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),by
      rintro ⟨v,h⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact ⟨i,rfl⟩⟩
def sorted (f : Fin n ↪ ℕ) : Equiv.Perm (Fin n) :=
  ((keySet f).orderIsoOfFin (by simp [keySet])).toEquiv.trans (keyEquiv f).symm
lemma sorted_lt (f : Fin n ↪ ℕ) (i j : Fin n) :
    (sorted f).symm i < (sorted f).symm j ↔ f i<f j :=
  ((keySet f).orderIsoOfFin (by simp [keySet] : (keySet f).card=n)).symm.lt_iff_lt
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset Module
noncomputable section
open Classical
abbrev Vec (p k : ℕ) := Fin k→ ZMod p
abbrev GroupV (p k : ℕ) [Fact p.Prime] := Vec p k ≃ₗ[ZMod p] Vec p k
def point (p k : ℕ) (x : ℕ) : Vec p k := fun j => (x:ZMod p)^j.val
lemma point_inj {n k p : ℕ} (hn : n≤p) (hk : 2≤k) :
    Function.Injective (fun i : Fin n => point p k i.val) := by
  intro i j e
  have h := congrFun e (⟨1,by omega⟩ : Fin k)
  change (i.val:ZMod p)^1=(j.val:ZMod p)^1 at h
  simp only [pow_one] at h
  apply Fin.ext
  have eq := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hn),ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] using eq

lemma point_basis {n k p : ℕ} [Fact p.Prime] (hn : n≤p) (labels : Fin k ↪ Fin n) :
    LinearIndependent (ZMod p) (fun i => point p k (labels i).val) := by
  let x (j : Fin k) : ZMod p := (labels j).val
  have hi : Function.Injective x := by
    intro u v e
    apply labels.injective
    apply Fin.ext
    have hh := congrArg ZMod.val e
    simpa only [x,ZMod.val_natCast_of_lt ((labels u).isLt.trans_le hn),ZMod.val_natCast_of_lt ((labels v).isLt.trans_le hn)] using hh
  have h := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  exact Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

lemma extend_order {n k p : ℕ} [Fact p.Prime] (hn : n≤p) (labels : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k)) :
    ∃ g : GroupV p k, ∀ i,g (point p k (labels i).val)=point p k (labels (σ i)).val := by
  let b := basisOfPiSpaceOfLinearIndependent (point_basis hn labels)
  have e (i : Fin k) : b i=point p k (labels i).val := by
    exact congrFun (coe_basisOfPiSpaceOfLinearIndependent (point_basis hn labels)) i
  exact ⟨b.equiv b σ,fun i => by rw [←e,←e,Basis.equiv_apply]⟩

noncomputable instance groupFinite (p k : ℕ) [Fact p.Prime] : Fintype (GroupV p k) :=
  Fintype.ofInjective (fun g : GroupV p k => fun v : Vec p k => g v) (fun _ _ h => LinearEquiv.ext (congrFun h))
lemma group_size (p k : ℕ) [Fact p.Prime] : Fintype.card (GroupV p k)≤p^(k*k) := by
  let f (g : GroupV p k) := LinearMap.toMatrix' g.toLinearMap
  have hi : Function.Injective f := by
    intro a b e
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.toMatrix'.injective e
  have hh := Fintype.card_le_of_injective f hi
  change _ ≤ Fintype.card (Fin k→Fin k→ZMod p) at hh
  simpa [ZMod.card,←pow_mul] using hh
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux.Tally

open Classical

def sgn (b : Bool) : ℤ := if b then 1 else -1

def P {m : ℕ} (u : Fin m → Bool) (k : ℕ) : ℤ := ∑ i : Fin m, if i.val < k then sgn (u i) else 0

def Det (s : ℕ) {m : ℕ} (u : Fin m → Bool) : Prop :=
  ∃ a ≤ m, ∃ b ≤ m, s ≤ (P u a - P u b).natAbs

noncomputable def words (m k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun u => (Finset.univ.filter (fun i => u i = true)).card = k)

noncomputable def cnt (m k s : ℕ) : ℕ := ((words m k).filter (fun u => Det s u)).card

noncomputable def spanN {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ((Finset.range (m+1)).sup' ⟨0, by simp⟩ (P u) - (Finset.range (m+1)).inf' ⟨0, by simp⟩ (P u)).toNat

noncomputable def pref {n : ℕ} (o : Equiv.Perm (Fin n)) (z : Fin n → ℤ) (a : Fin n) : ℤ :=
  ∑ label : Fin n, if label < a then z (o label) else 0

def detects (s : ℕ) {n : ℕ} (o : Equiv.Perm (Fin n)) (z : Fin n → ℤ) : Prop :=
  ∃ a b : Fin n, s ≤ (pref o z a - pref o z b).natAbs

noncomputable def hits (s : ℕ) {n : ℕ} (z : Fin n → ℤ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun o => detects s o z)

noncomputable def ZT {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter
    (fun z => (∑ l, z l) = 0 ∧ Finset.univ.filter (fun l => z l ≠ 0) = T)

noncomputable def walksC (v l : ℕ) : ℕ :=
  (Finset.univ.filter (fun h : Fin (l+1) → Fin v =>
    h 0 = h (Fin.last l) ∧ ∀ j : Fin l,
      (h j.castSucc).val+1 = (h j.succ).val ∨ (h j.succ).val+1 = (h j.castSucc).val)).card

end PEqualNP.Outside.L_lib_2479_aux.Tally

namespace PEqualNP.Outside.L_lib_2479_aux.Tally

open Classical

theorem words_card (m k : ℕ) : (words m k).card = m.choose k := by
  rw [show m.choose k = (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card by simp]
  apply Finset.card_nbij' (fun u => Finset.univ.filter (fun i => u i = true)) (fun S i => decide (i ∈ S))
  · intro u hu
    simpa [words, Finset.mem_powersetCard] using hu
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
    simp only [words, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    simpa using hS.2
  · intro u _
    funext i
    simp
  · intro S _
    ext i
    simp

theorem mem_ZT_iff {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℤ) :
    z ∈ ZT T ↔ (∀ l, (z l).natAbs ≤ 1) ∧ (∑ l, z l) = 0 ∧ Finset.univ.filter (fun l => z l ≠ 0) = T := by
  unfold ZT
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, h2⟩
    have := h1 l
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun l => ?_, h2⟩
    have := h1 l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem g2_pos_neg {n : ℕ} (z : Fin n → ℤ) (h1 : ∀ l, (z l).natAbs ≤ 1) (h0 : (∑ l, z l) = 0) :
    (Finset.univ.filter (fun l => z l < 0)).card = (Finset.univ.filter (fun l => 0 < z l)).card := by
  have hs : (∑ l, z l) = ∑ l, ((if 0 < z l then 1 else 0 : ℤ) - (if z l < 0 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro l _
    have := h1 l
    split_ifs <;> omega
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole] at hs
  omega

theorem g2_supp {n : ℕ} (z : Fin n → ℤ) :
    (Finset.univ.filter (fun l => z l ≠ 0)).card =
      (Finset.univ.filter (fun l => 0 < z l)).card + (Finset.univ.filter (fun l => z l < 0)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro l _ h
    omega

theorem support_card {n : ℕ} (z : Fin n → ℤ) (h1 : ∀ l, (z l).natAbs ≤ 1) (h0 : (∑ l, z l) = 0) :
    (Finset.univ.filter (fun l => z l ≠ 0)).card = 2 * (Finset.univ.filter (fun l => 0 < z l)).card := by
  rw [g2_supp, g2_pos_neg z h1 h0]
  omega

theorem g2_fiber {n : ℕ} (T : Finset (Fin n)) (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T) (c : ℤ) :
    (Finset.univ.filter (fun l => z' l = c)).card = (Finset.univ.filter (fun l => z l = c)).card := by
  rw [mem_ZT_iff] at hz hz'
  obtain ⟨h1, h0, hT⟩ := hz
  obtain ⟨h1', h0', hT'⟩ := hz'
  have hp : (Finset.univ.filter (fun l => 0 < z l)).card = (Finset.univ.filter (fun l => 0 < z' l)).card := by
    have a := support_card z h1 h0
    have b := support_card z' h1' h0'
    rw [hT] at a
    rw [hT'] at b
    omega
  have hn := g2_pos_neg z h1 h0
  have hn' := g2_pos_neg z' h1' h0'
  by_cases c0 : c = 0
  · subst c0
    have a := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun l => z l = 0)
    have b := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun l => z' l = 0)
    change _ + (Finset.univ.filter (fun l => z l ≠ 0)).card = _ at a
    change _ + (Finset.univ.filter (fun l => z' l ≠ 0)).card = _ at b
    rw [hT] at a
    rw [hT'] at b
    omega
  by_cases c1 : c = 1
  · subst c1
    have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = 1) = Finset.univ.filter (fun l => 0 < w l) := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw l
      omega
    rw [e z h1, e z' h1']
    omega
  by_cases cm : c = -1
  · subst cm
    have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = -1) = Finset.univ.filter (fun l => w l < 0) := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw l
      omega
    rw [e z h1, e z' h1']
    omega
  · have e : ∀ w : Fin n → ℤ, (∀ l, (w l).natAbs ≤ 1) →
        Finset.univ.filter (fun l => w l = c) = ∅ := by
      intro w hw
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := hw l
      omega
    rw [e z h1, e z' h1']

theorem hits_card_eq (s : ℕ) {n : ℕ} (T : Finset (Fin n)) (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T) :
    (hits s z).card = (hits s z').card := by
  have e : ∀ c, {a // z' a = c} ≃ {b // z b = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact g2_fiber T z z' hz hz' c)
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ a, z (τ a) = z' a :=
    ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩
  have hzz : z' = fun l => z (τ l) := by
    funext l
    rw [hτ]
  subst hzz
  apply Finset.card_nbij' (fun o => o.trans τ.symm) (fun o => o.trans τ)
  · intro o ho
    simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    have : (o.trans τ.symm).trans τ = o := by
      ext x
      simp
    change detects s ((o.trans τ.symm).trans τ) z
    rw [this]
    exact ho
  · intro o ho
    simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    exact ho
  · intro o _
    ext x
    simp
  · intro o _
    ext x
    simp

end PEqualNP.Outside.L_lib_2479_aux.Tally

namespace PEqualNP.Outside.L_lib_2479_aux.Tally

open Classical

def g4_blk (s a : ℕ) : Fin (2*s) → Bool := fun i => decide (a ≤ i.val ∧ i.val < a + s)

def g4_nblk (s a : ℕ) : Fin (2*s) → Bool := fun i => !decide (a ≤ i.val ∧ i.val < a + s)

theorem g4_cardIco (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

theorem g4_cardIco_not (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => ¬(a ≤ i.val ∧ i.val < b)).card = n - (b - a) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => a ≤ i.val ∧ i.val < b)
  rw [g4_cardIco n a b hb, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem g4_diff {n : ℕ} (v : Fin n → Bool) (a b : ℕ) (hab : a ≤ b) :
    P v b - P v a = ((Finset.univ.filter fun i => v i = true).card : ℤ)
      - ((Finset.univ.filter fun i : Fin n => ¬((a ≤ i.val ∧ i.val < b) ↔ v i = true)).card : ℤ) := by
  have key : ∀ i : Fin n, ((if i.val < b then sgn (v i) else 0) - (if i.val < a then sgn (v i) else 0))
      = (if v i = true then (1 : ℤ) else 0)
        - (if ¬((a ≤ i.val ∧ i.val < b) ↔ v i = true) then (1 : ℤ) else 0) := by
    intro i
    cases v i <;> by_cases h1 : i.val < a <;> by_cases h2 : i.val < b <;> simp [sgn, h1, h2] <;> omega
  rw [P, P, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

theorem g4_char_aux (s : ℕ) (u : Fin (2*s) → Bool)
    (hu : (Finset.univ.filter fun i => u i = true).card = s) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ 2*s) (h : s ≤ (P u b - P u a).natAbs) :
    ∃ c ≤ s, u = g4_blk s c ∨ u = g4_nblk s c := by
  rw [g4_diff u a b hab, hu] at h
  set M := (Finset.univ.filter fun i : Fin (2*s) => ¬((a ≤ i.val ∧ i.val < b) ↔ u i = true)).card
    with hM
  have hM2 : M ≤ 2*s := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (2*s)))
      (fun i : Fin (2*s) => ¬((a ≤ i.val ∧ i.val < b) ↔ u i = true))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hcases : M = 0 ∨ M = 2*s := by
    rcases Int.natAbs_eq ((s : ℤ) - (M : ℤ)) with h1 | h1 <;> omega
  rcases hcases with h0 | h2
  ·
    have hall := Finset.card_filter_eq_zero_iff.mp h0
    have hu' : ∀ i : Fin (2*s), u i = true ↔ (a ≤ i.val ∧ i.val < b) := by
      intro i; have := hall i (Finset.mem_univ _); tauto
    have hcnt : (Finset.univ.filter fun i : Fin (2*s) => a ≤ i.val ∧ i.val < b).card = s := by
      exact (congrArg Finset.card (Finset.filter_congr (fun i _ => (hu' i).symm))).trans hu
    rw [g4_cardIco _ a b hb] at hcnt
    refine ⟨a, by omega, Or.inl ?_⟩
    funext i
    have := hu' i
    simp only [g4_blk]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    omega
  ·
    have hall := (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin (2*s))))).mp
      (by rw [Finset.card_univ, Fintype.card_fin]; exact h2)
    have hu' : ∀ i : Fin (2*s), u i = true ↔ ¬(a ≤ i.val ∧ i.val < b) := by
      intro i; have := hall i (Finset.mem_univ _); tauto
    have hcnt : (Finset.univ.filter fun i : Fin (2*s) => ¬(a ≤ i.val ∧ i.val < b)).card = s := by
      exact (congrArg Finset.card (Finset.filter_congr (fun i _ => (hu' i).symm))).trans hu
    rw [g4_cardIco_not _ a b hb] at hcnt
    refine ⟨a, by omega, Or.inr ?_⟩
    funext i
    have := hu' i
    simp only [g4_nblk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, this]
    omega

theorem g4_mem_iff (s : ℕ) (hs : 1 ≤ s) (u : Fin (2*s) → Bool) :
    u ∈ (words (2*s) s).filter (fun u => Det s u) ↔
      ∃ c ≤ s, u = g4_blk s c ∨ u = g4_nblk s c := by
  simp only [Finset.mem_filter, words, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hu, a, ha, b, hb, h⟩
    rcases le_total a b with hab | hab
    · exact g4_char_aux s u hu a b hab hb (by rwa [← Int.natAbs_neg, neg_sub])
    · exact g4_char_aux s u hu b a hab ha h
  · rintro ⟨c, hc, rfl | rfl⟩
    · have h1 : (Finset.univ.filter fun i => g4_blk s c i = true).card = s := by
        have := g4_cardIco (2*s) c (c+s) (by omega)
        simp only [g4_blk, decide_eq_true_iff]
        rw [this]; omega
      refine ⟨h1, c, by omega, c+s, by omega, ?_⟩
      rw [← Int.natAbs_neg, neg_sub, g4_diff _ c (c+s) (by omega), h1]
      have h0 : (Finset.univ.filter fun i : Fin (2*s) =>
          ¬((c ≤ i.val ∧ i.val < c + s) ↔ g4_blk s c i = true)).card = 0 := by
        rw [Finset.card_filter_eq_zero_iff]
        intro i _
        simp [g4_blk]
      rw [h0]; simp
    · have h1 : (Finset.univ.filter fun i => g4_nblk s c i = true).card = s := by
        have := g4_cardIco_not (2*s) c (c+s) (by omega)
        simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]
        rw [this]; omega
      refine ⟨h1, c, by omega, c+s, by omega, ?_⟩
      rw [← Int.natAbs_neg, neg_sub, g4_diff _ c (c+s) (by omega), h1]
      have h0 : (Finset.univ.filter fun i : Fin (2*s) =>
          ¬((c ≤ i.val ∧ i.val < c + s) ↔ g4_nblk s c i = true)).card = 2*s := by
        rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
        intro i _
        simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]
        exact iff_not_self
      rw [h0]; omega

theorem g4_set_eq (s : ℕ) (hs : 1 ≤ s) :
    (words (2*s) s).filter (fun u => Det s u) =
      (Finset.range (s+1)).image (g4_blk s) ∪ (Finset.Ioo 0 s).image (g4_nblk s) := by
  have e0 : g4_nblk s 0 = g4_blk s s := by
    funext i; have := i.isLt; simp only [g4_nblk, g4_blk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]; omega
  have es : g4_nblk s s = g4_blk s 0 := by
    funext i; have := i.isLt; simp only [g4_nblk, g4_blk]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]; omega
  ext u
  rw [g4_mem_iff s hs u]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ioo]
  constructor
  · rintro ⟨c, hc, rfl | rfl⟩
    · exact Or.inl ⟨c, by omega, rfl⟩
    · rcases Nat.eq_zero_or_pos c with h0 | hpos
      · subst h0; exact Or.inl ⟨s, by omega, e0.symm⟩
      · rcases Nat.lt_or_ge c s with hlt | hge
        · exact Or.inr ⟨c, ⟨hpos, hlt⟩, rfl⟩
        · obtain rfl : c = s := by omega
          exact Or.inl ⟨0, by omega, es.symm⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, by omega, Or.inl rfl⟩
    · exact ⟨a, by omega, Or.inr rfl⟩

theorem cnt_mid (s : ℕ) (hs : 1 ≤ s) : cnt (2*s) s s = 2*s := by
  have hinj1 : Set.InjOn (g4_blk s) ↑(Finset.range (s+1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 : g4_blk s b ⟨a, by omega⟩ = true := by
      rw [← hab]; simp only [g4_blk, decide_eq_true_iff]; omega
    have h2 : g4_blk s a ⟨b, by omega⟩ = true := by
      rw [hab]; simp only [g4_blk, decide_eq_true_iff]; omega
    simp only [g4_blk, decide_eq_true_iff] at h1 h2
    omega
  have hinj2 : Set.InjOn (g4_nblk s) ↑(Finset.Ioo 0 s) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
    have h1 : g4_nblk s b ⟨a, by omega⟩ = false := by
      rw [← hab]; simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff]; omega
    have h2 : g4_nblk s a ⟨b, by omega⟩ = false := by
      rw [hab]; simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff]; omega
    simp only [g4_nblk, Bool.not_eq_false', decide_eq_true_iff] at h1 h2
    omega
  have hdisj : Disjoint ((Finset.range (s+1)).image (g4_blk s))
      ((Finset.Ioo 0 s).image (g4_nblk s)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioo] at hu1 hu2
    obtain ⟨a, ha, rfl⟩ := hu1
    obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := hu2
    have e1 : g4_blk s a ⟨0, by omega⟩ = true := by
      rw [← hb]; simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have e2 : g4_blk s a ⟨2*s-1, by omega⟩ = true := by
      rw [← hb]; simp only [g4_nblk, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [g4_blk, decide_eq_true_iff] at e1 e2
    omega
  rw [cnt, g4_set_eq s hs, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  simp; omega

end PEqualNP.Outside.L_lib_2479_aux.Tally
namespace PEqualNP.Outside.L_lib_2479_aux.Tally

open Classical

noncomputable def g1_Q {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => o a ∈ T)

theorem g1_mem_Q {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (a : Fin n) :
    a ∈ g1_Q o T ↔ o a ∈ T := by
  simp [g1_Q]

theorem g1_Q_card {n : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (g1_Q o T).card = T.card := by
  have : g1_Q o T = T.map o.symm.toEmbedding := by
    ext a; simp [g1_Q, Finset.mem_map_equiv]
  rw [this, Finset.card_map]

theorem g1_Q_card' {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m) :
    (g1_Q o T).card = m := by rw [g1_Q_card, hm]

noncomputable def g1_q {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m) :
    Fin m ↪o Fin n :=
  (g1_Q o T).orderEmbOfFin (g1_Q_card' o T hm)

noncomputable def g1_Phi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) : Fin m → Bool :=
  fun k => decide (z (o (g1_q o T hm k)) = 1)

noncomputable def g1_Psi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) : Fin n → ℤ :=
  fun l => if h : o.symm l ∈ g1_Q o T then
    sgn (u (((g1_Q o T).orderIsoOfFin (g1_Q_card' o T hm)).symm ⟨o.symm l, h⟩)) else 0

theorem g1_q_mem {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (k : Fin m) : o (g1_q o T hm k) ∈ T := by
  exact (g1_mem_Q o T _).1 (Finset.orderEmbOfFin_mem _ _ k)

theorem g1_q_surj {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (l : Fin n) (hl : l ∈ T) : ∃ k, o (g1_q o T hm k) = l := by
  have h1 : o.symm l ∈ g1_Q o T := (g1_mem_Q o T _).2 (by simpa using hl)
  have h2 : o.symm l ∈ Set.range (g1_q o T hm) := by
    unfold g1_q; rw [Finset.range_orderEmbOfFin]; exact h1
  obtain ⟨k, hk⟩ := h2
  exact ⟨k, by rw [hk]; simp⟩

theorem g1_sum_reindex {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (f : Fin n → ℤ) (hf : ∀ l, o l ∉ T → f l = 0) : ∑ l, f l = ∑ k, f (g1_q o T hm k) := by
  rw [show ∑ k, f (g1_q o T hm k) = ∑ l ∈ g1_Q o T, f l from ?_]
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    apply hf
    rwa [g1_mem_Q] at hl
  · rw [← Finset.map_orderEmbOfFin_univ (g1_Q o T) (g1_Q_card' o T hm), Finset.sum_map]
    rfl

theorem g1_Psi_q {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) (k : Fin m) : g1_Psi o T hm u (o (g1_q o T hm k)) = sgn (u k) := by
  have h : g1_q o T hm k ∈ g1_Q o T := Finset.orderEmbOfFin_mem _ _ k
  simp only [g1_Psi, Equiv.symm_apply_apply, h, dite_true]
  congr 2
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext
  rfl

theorem g1_Psi_off {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) (l : Fin n) (hl : l ∉ T) : g1_Psi o T hm u l = 0 := by
  have h : o.symm l ∉ g1_Q o T := by rw [g1_mem_Q]; simpa using hl
  simp only [g1_Psi, h, dite_false]

theorem g1_sum_sgn {m : ℕ} (u : Fin m → Bool) :
    ∑ k, sgn (u k) = 2 * ((Finset.univ.filter (fun i => u i = true)).card : ℤ) - m := by
  have : ∀ k, sgn (u k) = 2 * (if u k = true then (1:ℤ) else 0) - 1 := by
    intro k; cases u k <;> simp [sgn]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

theorem g1_mem_ZT {n : ℕ} (T : Finset (Fin n)) (z : Fin n → ℤ) :
    z ∈ ZT T ↔ (∀ l, z l = -1 ∨ z l = 0 ∨ z l = 1) ∧ (∑ l, z l) = 0 ∧ (∀ l, z l ≠ 0 ↔ l ∈ T) := by
  simp only [ZT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    Finset.ext_iff, Finset.mem_univ, true_and]

theorem g1_val {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) (k : Fin m) :
    z (o (g1_q o T hm k)) = sgn (g1_Phi o T hm z k) := by
  obtain ⟨h1, -, h3⟩ := (g1_mem_ZT T z).1 hz
  have hne : z (o (g1_q o T hm k)) ≠ 0 := (h3 _).2 (g1_q_mem o T hm k)
  unfold g1_Phi
  rcases h1 (o (g1_q o T hm k)) with h | h | h <;> simp [h, sgn] at hne ⊢

theorem g1_Phi_mem {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) : g1_Phi o T hm z ∈ words (2*r) r := by
  obtain ⟨h1, h2, h3⟩ := (g1_mem_ZT T z).1 hz
  have hsum : ∑ k, sgn (g1_Phi o T hm z k) = 0 := by
    rw [← h2, ← Equiv.sum_comp o z, g1_sum_reindex o T hm (fun l => z (o l)) ?_]
    · exact Finset.sum_congr rfl (fun k _ => (g1_val o T hm z hz k).symm)
    · intro l hl; by_contra h; exact hl ((h3 _).1 h)
  rw [g1_sum_sgn] at hsum
  unfold words
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast at hsum
  omega

theorem g1_Psi_mem {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (u : Fin (2*r) → Bool) (hu : u ∈ words (2*r) r) : g1_Psi o T hm u ∈ ZT T := by
  have hs : ∀ b, sgn b = -1 ∨ sgn b = 0 ∨ sgn b = 1 := by intro b; cases b <;> simp [sgn]
  rw [g1_mem_ZT]
  refine ⟨?_, ?_, ?_⟩
  · intro l; unfold g1_Psi; split_ifs
    · exact hs _
    · simp
  · rw [← Equiv.sum_comp o, g1_sum_reindex o T hm (fun l => g1_Psi o T hm u (o l)) ?_]
    · simp only [g1_Psi_q]
      rw [g1_sum_sgn]
      unfold words at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [hu]; push_cast; ring
    · intro l hl; exact g1_Psi_off o T hm u _ hl
  · intro l; constructor
    · intro h; by_contra hl; exact h (g1_Psi_off o T hm u l hl)
    · intro hl
      obtain ⟨k, rfl⟩ := g1_q_surj o T hm l hl
      rw [g1_Psi_q]; cases u k <;> simp [sgn]

theorem g1_Phi_Psi {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (u : Fin m → Bool) : g1_Phi o T hm (g1_Psi o T hm u) = u := by
  funext k; unfold g1_Phi; rw [g1_Psi_q]; cases u k <;> simp [sgn]

theorem g1_Phi_inj {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z z' : Fin n → ℤ) (hz : z ∈ ZT T) (hz' : z' ∈ ZT T)
    (h : g1_Phi o T hm z = g1_Phi o T hm z') : z = z' := by
  obtain ⟨-, -, h3⟩ := (g1_mem_ZT T z).1 hz
  obtain ⟨-, -, h3'⟩ := (g1_mem_ZT T z').1 hz'
  funext l
  by_cases hl : l ∈ T
  · obtain ⟨k, rfl⟩ := g1_q_surj o T hm l hl
    rw [g1_val o T hm z hz, g1_val o T hm z' hz', h]
  · have a : z l = 0 := by by_contra h'; exact hl ((h3 l).1 h')
    have b : z' l = 0 := by by_contra h'; exact hl ((h3' l).1 h')
    rw [a, b]

theorem g1_card_filter {n r : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = 2*r)
    (p : (Fin n → ℤ) → Prop) [DecidablePred p] (p' : (Fin (2*r) → Bool) → Prop) [DecidablePred p']
    (h : ∀ z ∈ ZT T, p z ↔ p' (g1_Phi o T hm z)) :
    ((ZT T).filter p).card = ((words (2*r) r).filter p').card := by
  apply Finset.card_bij (fun z _ => g1_Phi o T hm z)
  · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨g1_Phi_mem o T hm z hz.1, (h z hz.1).1 hz.2⟩
  · intro z₁ hz₁ z₂ hz₂ he
    exact g1_Phi_inj o T hm z₁ z₂ (Finset.mem_filter.1 hz₁).1 (Finset.mem_filter.1 hz₂).1 he
  · intro u hu; rw [Finset.mem_filter] at hu
    have hm' := g1_Psi_mem o T hm u hu.1
    refine ⟨g1_Psi o T hm u, ?_, g1_Phi_Psi o T hm u⟩
    rw [Finset.mem_filter]; exact ⟨hm', (h _ hm').2 (by rw [g1_Phi_Psi]; exact hu.2)⟩

theorem g1_down {n m : ℕ} (q : Fin m ↪o Fin n) (a : Fin n) :
    ∃ c ≤ m, ∀ k : Fin m, q k < a ↔ k.val < c := by
  refine ⟨(Finset.univ.filter (fun k => q k < a)).card, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · intro k; constructor
    · intro hk
      have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun k => q k < a) := by
        intro j hj; rw [Finset.mem_Iic] at hj; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (q.le_iff_le.2 hj) hk⟩
      have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
    · intro hk; by_contra hk'
      have hsub : Finset.univ.filter (fun k => q k < a) ⊆ Finset.Iio k := by
        intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_Iio]
        by_contra hjk
        exact hk' (lt_of_le_of_lt (q.le_iff_le.2 (not_lt.1 hjk)) hj.2)
      have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega

theorem g1_pref {n m : ℕ} (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hm : T.card = m)
    (z : Fin n → ℤ) (hz : z ∈ ZT T) (a : Fin n) (c : ℕ)
    (hc : ∀ k : Fin m, g1_q o T hm k < a ↔ k.val < c) :
    pref o z a = P (g1_Phi o T hm z) c := by
  obtain ⟨-, -, h3⟩ := (g1_mem_ZT T z).1 hz
  unfold pref P
  rw [g1_sum_reindex o T hm (fun l => if l < a then z (o l) else 0) ?_]
  · apply Finset.sum_congr rfl; intro k _
    simp only [hc k]; rw [g1_val o T hm z hz]
  · intro l hl
    have : z (o l) = 0 := by by_contra h'; exact hl ((h3 _).1 h')
    simp [this]

theorem g1_P_top {r : ℕ} (u : Fin (2*r) → Bool) (hu : u ∈ words (2*r) r) : P u (2*r) = 0 := by
  unfold P
  have : ∀ i : Fin (2*r), (if i.val < 2*r then sgn (u i) else 0) = sgn (u i) := fun i => by simp
  rw [Finset.sum_congr rfl (fun i _ => this i), g1_sum_sgn]
  unfold words at hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rw [hu]; push_cast; ring

theorem g1_P_zero {m : ℕ} (u : Fin m → Bool) : P u 0 = 0 := by
  simp [P]

theorem g1_detects_iff {n s r : ℕ} (hs : 1 ≤ s) (o : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hm : T.card = 2*r) (z : Fin n → ℤ) (hz : z ∈ ZT T) :
    detects s o z ↔ Det s (g1_Phi o T hm z) := by
  have hq : ∀ j : Fin (2*r), pref o z (g1_q o T hm j) = P (g1_Phi o T hm z) j.val :=
    fun j => g1_pref o T hm z hz _ _ (fun k => by rw [(g1_q o T hm).lt_iff_lt, Fin.lt_def])
  have hu := g1_Phi_mem o T hm z hz
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨ca, hca, hca'⟩ := g1_down (g1_q o T hm) a
    obtain ⟨cb, hcb, hcb'⟩ := g1_down (g1_q o T hm) b
    refine ⟨ca, hca, cb, hcb, ?_⟩
    rwa [← g1_pref o T hm z hz a ca hca', ← g1_pref o T hm z hz b cb hcb']
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h1 : a = 0 := by omega
      have h2 : b = 0 := by omega
      subst h1; subst h2
      simp at hab; omega
    · have key : ∀ c ≤ 2*r, ∃ j : Fin (2*r), P (g1_Phi o T hm z) j.val = P (g1_Phi o T hm z) c := by
        intro c hc
        rcases lt_or_eq_of_le hc with h | h
        · exact ⟨⟨c, h⟩, rfl⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [h, g1_P_top _ hu]; exact g1_P_zero _
      obtain ⟨ja, hja⟩ := key a ha
      obtain ⟨jb, hjb⟩ := key b hb
      exact ⟨g1_q o T hm ja, g1_q o T hm jb, by rw [hq, hq, hja, hjb]; exact hab⟩

theorem compress (n s r : ℕ) (hs : 1 ≤ s) (o : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (hT : T.card = 2*r) :
    ((ZT T).filter (fun z => detects s o z)).card = cnt (2*r) r s := by
  unfold cnt
  exact g1_card_filter o T hT _ _ (fun z hz => g1_detects_iff hs o T hT z hz)

theorem ZT_card (n r : ℕ) (T : Finset (Fin n)) (hT : T.card = 2*r) :
    (ZT T).card = (2*r).choose r := by
  rw [← words_card]
  have := g1_card_filter (Equiv.refl _) T hT (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simpa using this

end PEqualNP.Outside.L_lib_2479_aux.Tally

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset
noncomputable section
open Classical
variable {n k : ℕ}
lemma rank_transport (T : Finset (Fin n)) (hT : T.card=k)
    (f f' : Fin n ↪ ℕ) (τ : Equiv.Perm (Fin n))
    (closed : ∀ a ∈ T,τ a∈T) (same : ∀ a∈T,f' a=f (τ a)) (i : Fin k) :
    τ (sorted f' (Tally.g1_q (sorted f') T hT i))=sorted f (Tally.g1_q (sorted f) T hT i) := by
  let o := sorted f
  let o' := sorted f'
  let seq (j : Fin k) := o' (Tally.g1_q o' T hT j)
  have mem (j : Fin k) : seq j∈T := Tally.g1_q_mem .. 
  let idx (j : Fin k) := o.symm (τ (seq j))
  have inQ (j : Fin k) : idx j∈Tally.g1_Q o T := (Tally.g1_mem_Q ..).mpr (by simpa [idx] using closed (seq j) (mem j))
  have mono : StrictMono idx := by
    intro a b hab
    apply (sorted_lt f _ _).mpr
    rw [←same _ (mem a),←same _ (mem b)]
    apply (sorted_lt f' _ _).mp
    change o'.symm (o' _) < o'.symm (o' _)
    simpa only [Equiv.symm_apply_apply] using (Tally.g1_q o' T hT).strictMono hab
  have e := orderEmbOfFin_unique (Tally.g1_Q_card' o T hT) inQ mono
  have ei := congrArg o (congrFun e i)
  simpa [idx,Tally.g1_q,o,o',seq] using ei

lemma detections_transport {s : ℕ} (hs : 1≤ s) (T : Finset (Fin n)) (hT : T.card=2*s)
    (f f' : Fin n ↪ ℕ) (τ : Equiv.Perm (Fin n))
    (closed : ∀ a∈T,τ a∈T) (same : ∀ a∈T,f' a=f (τ a))
    (z z' : Fin n→ℤ) (hz : z∈Tally.ZT T) (hz' : z'∈Tally.ZT T) (eq : ∀ i,z (τ i)=z' i) :
    Tally.detects s (sorted f') z' ↔ Tally.detects s (sorted f) z := by
  rw [Tally.g1_detects_iff hs _ T hT _ hz',Tally.g1_detects_iff hs _ T hT _ hz]
  have e : Tally.g1_Phi (sorted f') T hT z'=Tally.g1_Phi (sorted f) T hT z := by
    funext i
    unfold Tally.g1_Phi
    rw [←eq,rank_transport T hT f f' τ closed same i]
  rw [e]
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
variable {n k p s : ℕ} [Fact p.Prime]
def fieldKey (hk : 2≤k) (hn : n≤p) (g : GroupV p k) : Fin n ↪ ℕ where
  toFun i := ((Fintype.equivFin (Vec p k)) (g (point p k i.val))).val
  inj' := fun _ _ e => point_inj hn hk (g.injective ((Fintype.equivFin _).injective (Fin.ext e)))

lemma support_extension (hn : n≤p) (T : Finset (Fin n)) (ht : T.card=k) (τ : Equiv.Perm (Fin n))
    (mapT : ∀ a,τ a∈T ↔ a∈T) :
    ∃ h : GroupV p k, ∀ a∈T,h (point p k a.val)=point p k (τ a).val := by
  let e := (T.orderIsoOfFin ht).toEquiv
  let l : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let σ := (e.trans (τ.subtypePerm mapT)).trans e.symm
  obtain ⟨h,hh⟩ := extend_order hn l σ
  refine ⟨h,fun a ha => ?_⟩
  have eq := hh (e.symm ⟨a,ha⟩)
  simpa [l,σ] using eq

lemma field_row (hs : 1≤ s) (hn : n≤p) (T : Finset (Fin n)) (ht : T.card=2*s)
    {z z' : Fin n→ℤ} (hz : z∈Tally.ZT T) (hz' : z'∈Tally.ZT T) :
    let f := fieldKey (by omega : 2≤2*s) hn
    countOn (fun g : GroupV p (2*s) => Tally.detects s (sorted (f g)) z) =
    countOn (fun g : GroupV p (2*s) => Tally.detects s (sorted (f g)) z') := by
  let f := fieldKey (by omega : 2≤2*s) hn
  let fiber (c : ℤ) := Fintype.equivOfCardEq (α:={a // z' a=c}) (β:={b // z b=c}) (by
    rw [Fintype.card_subtype,Fintype.card_subtype]; exact Tally.g2_fiber T z z' hz hz' c)
  let τ := Equiv.ofFiberEquiv fiber
  have color (a : Fin n) : z (τ a)=z' a := Equiv.ofFiberEquiv_map _ _
  have mapT (a) : τ a∈T ↔ a∈T := by
    rw [←((Tally.g1_mem_ZT T z).mp hz).2.2 (τ a),←((Tally.g1_mem_ZT T z').mp hz').2.2 a,color]
  obtain ⟨h,hh⟩ := support_extension hn T ht τ mapT
  have cov (g : GroupV p (2*s)) : Tally.detects s (sorted (f (h.trans g))) z' ↔ Tally.detects s (sorted (f g)) z := by
    apply detections_transport hs T ht (f g) (f (h.trans g)) τ (fun a ha => (mapT a).mpr ha) _ _ _ hz hz' color
    intro a ha
    change ((Fintype.equivFin _) (g (h (point p (2*s) a.val)))).val = _
    rw [hh a ha]; rfl
  let eqv := Equiv.mulRight h
  calc _ = countOn (fun g : GroupV p (2*s) => Tally.detects s (sorted (f (eqv g))) z') := by
           unfold countOn
           apply congrArg Finset.card
           apply filter_congr
           exact fun g _ => (cov g).symm
       _ = _ := equiv_count eqv (fun g : GroupV p (2*s) => Tally.detects s (sorted (f g)) z')

lemma field_calibrated (hs : 1≤ s) (hn : n≤p) (T : Finset (Fin n)) (ht : T.card=2*s)
    {z : Fin n→ℤ} (hz : z∈Tally.ZT T) :
    let f := fieldKey (by omega : 2≤2*s) hn
    (2*s).choose s*countOn (fun g : GroupV p (2*s) => Tally.detects s (sorted (f g)) z)=2*s*Fintype.card (GroupV p (2*s)) := by
  let f := fieldKey (by omega : 2≤2*s) hn
  let H := fun v (g : GroupV p (2*s)) => Tally.detects s (sorted (f g)) v
  have row (v) (hv : v∈Tally.ZT T) : countOn (H z)=countOn (H v) := field_row hs hn T ht hz hv
  have col (g : GroupV p (2*s)) : ((Tally.ZT T).filter fun v => H v g).card=2*s :=
    (Tally.compress n s s hs _ T ht).trans (Tally.cnt_mid s hs)
  calc _ = ∑ _ ∈ Tally.ZT T,countOn (H z) := by simp [Tally.ZT_card n s T ht,H,f]
       _ = ∑ v ∈ Tally.ZT T,countOn (H v) := sum_congr rfl row
       _ = ∑ g : GroupV p (2*s),((Tally.ZT T).filter fun v => H v g).card := by simp only [countOn,card_filter]; rw [sum_comm]
       _ = _ := by simp [col,Nat.mul_comm]
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux.Cycle
open PEqualNP.Outside.L_lib_2479_aux.Tile
open PEqualNP.Outside.L_lib_2479_aux.Tile.Part3 (Feas tight_path Tight raise walk_sum cycle_exists lattice)
def cubeDef {n : ℕ} (z : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, (z i).natAbs ≤ 1

def totalDef {n : ℕ} (z : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, z i

def validVec {n : ℕ} (z : Fin n → ℤ) : Prop :=
  cubeDef z ∧ totalDef z = 0 ∧ (Finset.univ.filter (fun i : Fin n => z i = 1)).card < 2

def singleDef {n : ℕ} (A : (Fin n → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ), ∀ z, A z ↔
      ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)

lemma next_exists_cube {n N : ℕ} (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (A : (Fin n → ℤ) → Prop)
    (hA : ∀ z, A z ↔ ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i))
    (hbal : ∀ z, cubeDef z → A z → totalDef z = 0)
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
    have hz'_cube : cubeDef z' := by
      intro t; rw [hz'_eq t]
      rcases h01 (dst t) with h1 | h1 <;> rcases h01 (src t) with h2 | h2 <;> simp [h1, h2]
    have hz'_A : A z' := (hA z').mpr ⟨_, hf, fun _ => rfl⟩
    have htot := hbal z' hz'_cube hz'_A
    unfold totalDef at htot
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

lemma global_order {n : ℕ} [NeZero n] (hn : 2≤n) (A : (Fin n→ℤ)→Prop) (hsing : singleDef A)
    (hsub : ∀ z,validVec z → A z) (hbal : ∀ z,cubeDef z → A z → totalDef z=0) :
    ∃ order : Equiv.Perm (Fin n), ∀ z, walk 2 (z ∘ order) → A z := by
  classical
  obtain ⟨N, bound, src, dst, shift, hA⟩ := hsing
  have h0valid : validVec (fun _ : Fin n => (0 : ℤ)) := by
    refine ⟨fun _ => by simp, by simp [totalDef], ?_⟩
    have : (Finset.univ.filter (fun _ : Fin n => (0 : ℤ) = 1)) = ∅ := by ext x; simp
    rw [this]; simp
  obtain ⟨H0, h0, h0z⟩ := (hA _).mp (hsub _ h0valid)
  have h0z' : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0 := fun i => (h0z i).symm
  have hnext := next_exists_cube bound src dst shift A hA hbal H0 h0 h0z'
  choose f hf using hnext
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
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
      by_contra hall; push_neg at hall; apply hne
      ext x; simp [hall x]
    obtain ⟨b, hb⟩ := hne_sub
    let a := o 0
    have ha : a ∈ (Finset.range m).image o := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let x : Fin n → ℤ := fun i => if i = a then 1 else if i = b then -1 else 0
    have hx_valid : validVec x := by
      refine ⟨fun i => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
      · unfold totalDef
        have : (∑ i : Fin n, x i) = x a + x b := by
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
          · rw [Finset.sum_pair hab]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [x, hi.1, hi.2]
        rw [this]; simp [x, hab, hab.symm]
      · have hfilt : Finset.univ.filter (fun i : Fin n => x i = 1) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases h1 : i = a
          · simp [h1]
          · by_cases h2 : i = b <;> simp [h1, h2]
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
    Equiv.ofBijective (fun t : Fin n => o t.val) ⟨
      fun s t hst => Fin.ext (hinj s.val t.val (by omega) (by omega) hst),
      fun i => let ⟨r, hr, hri⟩ := hsurj i; ⟨⟨r, hr⟩, hri⟩⟩
  have hord : ∀ t : Fin n, order t = o t.val := fun _ => rfl
  have htot_o : ∀ z : Fin n → ℤ, totalDef z = ∑ r ∈ Finset.range n, z (o r) := by
    intro z
    unfold totalDef
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun r => z (o r)) n]
    rfl
  have hS0 : Sσ 0 = 0 := by simp [Sσ]
  have hSm : Sσ n = 0 := by
    obtain ⟨H, _, _, e⟩ := hW (fun _ => 0) (hsub _ h0valid)
    have h1 := e n
    have ho2k : o n = o 0 := (congrArg o hmn.symm).trans hom
    rw [ho2k] at h1
    simp only [Finset.sum_const_zero] at h1
    linarith
  have hA_tot0 : ∀ z, A z → totalDef z = 0 := by
    intro z hz
    obtain ⟨H, _, _, e⟩ := hW z hz
    have ho2k : o n = o 0 := (congrArg o hmn.symm).trans hom
    rw [htot_o z, e n, ho2k, hSm]
    ring
  refine ⟨order,fun z hw => ?_⟩
  have hz_tot : totalDef z=0 := (total_comp z order).symm.trans (walk_total hw)
  let Psum (w : Fin n→ℤ) (j : Fin n) := ∑ r ∈ Finset.range j.val,w (o r)
  have ps (w : Fin n→ℤ) (j : Fin n) : Psum w j=pref (w ∘ order) j.val := by
    unfold Psum pref indices
    rw [Finset.sum_filter]
    change _ = ∑ i : Fin n, if i.val<j.val then w (o i.val) else 0
    rw [Fin.sum_univ_eq_sum_range (fun r => if r<j.val then w (o r) else 0)]
    rw [←Finset.sum_filter]
    have eq : (Finset.range n).filter (fun r => r<j.val)=Finset.range j.val := by
      ext l; simp; have := j.isLt; omega
    rw [eq]
  have hpair (i j : Fin n) : ∃ x,validVec x ∧ Psum x j-Psum x i≤Psum z j-Psum z i := by
    let x (a : Fin n) : ℤ := (if a=order j then 1 else 0)-(if a=order i then 1 else 0)
    have goodx : validVec x := by
      refine ⟨fun a => by dsimp [x]; split_ifs <;> norm_num,?_,?_⟩
      · unfold totalDef; simp [x,Finset.sum_sub_distrib]
      · have sub : (Finset.univ.filter fun a => x a=1) ⊆ {order j} := by
          intro a ha
          have h := (Finset.mem_filter.mp ha).2
          by_contra ne
          have no : a≠order j := by simpa using ne
          simp only [x,if_neg no] at h
          split_ifs at h <;> omega
        have := Finset.card_le_card sub
        simp only [Finset.card_singleton] at this
        omega
    have sums (t : Fin n) : Psum x t=(if j<t then 1 else 0)-(if i<t then 1 else 0) := by
      rw [ps]
      unfold pref
      change (∑ a ∈ indices n t.val,((if order a=order j then (1:ℤ) else 0)-(if order a=order i then 1 else 0)))=_
      simp only [order.injective.eq_iff,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,indices,Fin.lt_def]
    refine ⟨x,goodx,?_⟩
    rw [sums,sums,ps,ps]
    have lower := walk_pref hw j i
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.asymm]; omega
    · simp
    · simp [h,h.asymm]; omega
  have hlat := lattice (by omega : 0 < n) bound (fun j : Fin n => src (o j.val))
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
      have a0 : H (src (o 0)) = Psum z ⟨0, by omega⟩ - Sσ 0 := hHg ⟨0, by omega⟩
      dsimp only [Psum] at a1 a0
      simp only [Finset.range_zero, Finset.sum_empty, hS0] at a0
      change Sσ j + H (src (o j)) - H (src (o 0)) = _
      linarith
    · have hjm : j = n := by omega
      subst hjm
      have := hA_tot0 _ hxA
      rw [htot_o] at this
      rw [← htot_o z, hz_tot]
      exact this
  intro i
  obtain ⟨r, hr, rfl⟩ := hsurj i
  have a1 := hP (r + 1) (by omega)
  have a2 := hP r (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at a1
  linarith

end PEqualNP.Outside.L_lib_2479_aux.Cycle

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile PEqualNP.Outside.L_lib_2479_aux.Density
noncomputable section
open Classical
lemma amplified_bank {n s d q : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hd : n≤2^d) (hq : 0<q)
    (seed : Fin q→Orders n)
    (cal : ∀ z,balanced z → mass z=s → (2*s).choose s*PEqualNP.Outside.L_lib_2479_aux.Density.hits s seed z=2*s*q) :
    let B := capacity s d
    let M := (2*s).choose s
    bank n s (2*s*q*B) (B*q*M) := by
  haveI : NeZero n := ⟨by omega⟩
  let B := capacity s d
  let M := (2*s).choose s
  let D := 2*s*q*B
  let Q := B*q*M
  have posB : 0<B := by dsimp [B,capacity]; positivity
  have posD : 0<D := by dsimp [D]; positivity
  obtain ⟨u,hu⟩ := simultaneous hs hn hd hq seed cal
  let F := (Fin B × Fin q) × Fin M
  let e : Fin Q ≃ F := (Fintype.equivFinOfCardEq (by simp [F,Q])).symm
  let o (j : F) := (seed j.1.2).trans (u j.1.1)
  let A (j : Fin Q) (z : Fin n→ℤ) := walk s (z ∘ o (e j))
  refine ⟨A,fun j => walk_single s hs _,fun j z _ ha => (total_comp z _).symm.trans (walk_total ha),?_⟩
  apply (erasures posD (good s) A).mpr
  constructor
  · exact fun z hz j => walk_of_good (good_comp hz _)
  · intro z hz
    have count : ((univ : Finset (Fin Q)).filter fun j => ¬A j z).card=countOn (fun j : F => ¬walk s (z ∘ o j)) := by
      calc _ = countOn (fun j => ¬walk s (z ∘ o (e j))) := by unfold countOn; congr!
           _ = _ := equiv_count e (fun j : F => ¬walk s (z ∘ o j))
    rw [count]
    by_cases hb : balanced z
    · have hm : s≤mass z := by
        rw [mass_eq hb.1]
        by_contra! h; exact hz ⟨hb.1,hb.2,h⟩
      have h := (hu z hb hm).1
      have eqp (j : F) : ¬walk s (z ∘ o j) ↔ detect s (o j) z := (detect_iff _ _ hb).symm
      have size : countOn (fun j : F => ¬walk s (z ∘ o j)) = M*(∑ i,score s seed (u i) z) := by
        simp only [countOn,card_filter,eqp]
        change (∑ j : (Fin B × Fin q) × Fin M,if detect s (o j) z then 1 else 0)=_
        simp only [Fintype.sum_prod_type,score,PEqualNP.Outside.L_lib_2479_aux.Density.hits,card_filter,o,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [size]; exact h
    · have no (j : F) : ¬walk s (z ∘ o j) := by
        intro hw
        apply hb
        exact ⟨fun i => by simpa using hw.1 ((o j).symm i),(total_comp z _).symm.trans (walk_total hw)⟩
      have safe : 2*s≤M := by
        have h := Nat.choose_le_middle 1 (2*s)
        simpa [M,show 2*s/2=s by omega] using h
      simp only [countOn,no,not_false_eq_true,filter_true,card_univ]
      change D≤Fintype.card ((Fin B × Fin q) × Fin M)
      simp only [Fintype.card_prod,Fintype.card_fin]
      calc D = (B*q)*(2*s) := by dsimp [D]; ring
           _ ≤ _ := Nat.mul_le_mul_left _ safe

lemma amplification_size {n s p q : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hp : p≤2*n)
    (hq : q≤p^((2*s)*(2*s))) :
    capacity s n*q*(2*s).choose s ≤ n^(24*s^2) := by
  have hn2 : 2≤n := by omega
  have hp' : p≤n^2 := by nlinarith
  have hq' : q≤n^(8*s^2) := by
    calc q ≤ _ := hq
         _ ≤ (n^2)^((2*s)*(2*s)) := Nat.pow_le_pow_left hp' _
         _ = _ := by rw [←pow_mul]; congr 1; ring
  have hM := Nat.choose_le_two_pow (2*s) s
  have hB : capacity s n≤n^(16*s+2) := by
    unfold capacity
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hn2 _) (by nlinarith)
  have h := Nat.mul_le_mul (Nat.mul_le_mul hB hq') (hM.trans (Nat.pow_le_pow_left hn2 _))
  refine h.trans ?_
  rw [←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  ring_nf
  omega

lemma period_of_batch {n s D Q : ℕ} (hs : 2≤s) (hn : 2*s≤n) (hD : 0<D)
    (eq : (2*s).choose s*D=2*s*Q) (deck : bank n s D Q) :
    (∀ a q : ℕ,bank n s (a*D) q ↔ a*Q≤q) ∧
    ∃ m₀ : ℕ,∀ m q : ℕ,m₀≤m → (bank n s (m+D) (q+Q) ↔ bank n s m q) := by
  obtain ⟨h,th,_,mult,K,per⟩ := from_one_deck hs hn hD rfl eq deck
  exact ⟨fun a q => by rw [th,mult],K,fun m q hm => by rw [th,th,per m hm]; omega⟩
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile PEqualNP.Outside.L_lib_2479_aux.Density
noncomputable section
open Classical
lemma tally_detect {n : ℕ} (s : ℕ) (o : Orders n) (z : Fin n→ℤ) :
    Tally.detects s o z ↔ detect s o z := by
  unfold Tally.detects detect
  simp only [Tally.pref,pref,indices,sum_filter,Function.comp_apply,Fin.lt_def]

lemma equal_bank {n m q : ℕ} (hn : 4≤n) (hm : 0<m) (hb : bank n 2 m q) (he : 6*m=4*q) :
    ∃ o : Fin q→Orders n,∀ T : Finset (Fin n), T.card=4 → ∀ z∈Tally.ZT T,
      countOn (fun j => Tally.detects 2 (o j) z)=m := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,hbal,hE⟩ := hb
  obtain ⟨allGood,allBad⟩ := (erasures hm (good 2) A).mp hE
  have ord (j : Fin q) : ∃ o : Orders n, ∀ z,walk 2 (z ∘ o) → A j z := by
    exact Cycle.global_order (by omega) _ (hA j) (fun z h => allGood z h j) (hbal j)
  choose o ho using ord
  refine ⟨o,fun T hT => ?_⟩
  let W := Tally.ZT T
  let h (z : Fin n→ℤ) := countOn (fun j => Tally.detects 2 (o j) z)
  have lower (z) (hz : z∈W) : m≤h z := by
    obtain ⟨hc,zero,supp⟩ := (Tally.mem_ZT_iff T z).mp hz
    have rank := Tally.support_card z hc zero
    rw [supp,hT] at rank
    have two : mass z=2 := by unfold mass; omega
    have bad : ¬good 2 z := by
      intro goodz
      have := goodz.2.2
      rw [←mass_eq hc] at this
      omega
    apply (allBad z bad).trans
    apply Finset.card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (tally_detect 2 _ _).mpr
    apply (detect_iff _ z ⟨hc,zero⟩).mpr
    exact fun hw => (mem_filter.mp hj).2 (ho j z hw)
  have cols (j : Fin q) : (W.filter fun z => Tally.detects 2 (o j) z).card=4 :=
    (Tally.compress n 2 2 (by decide) (o j) T hT).trans (Tally.cnt_mid 2 (by decide))
  have ws : W.card=6 := Tally.ZT_card n 2 T hT
  have sumH : (∑ z∈W,h z)=4*q := by
    calc _ = ∑ j : Fin q,(W.filter fun z => Tally.detects 2 (o j) z).card := by
           simp only [h,countOn,card_filter]; rw [sum_comm]
         _ = _ := by simp [cols,Nat.mul_comm]
  intro z hz
  change h z=m
  apply le_antisymm _ (lower z hz)
  by_contra! gt
  have lt : (∑ _ ∈ W,m)<∑ w∈W,h w := sum_lt_sum (fun w hw => lower w hw) ⟨z,hz,gt⟩
  rw [sum_const,nsmul_eq_mul,ws,sumH] at lt
  omega
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile PEqualNP.Outside.L_lib_2479_aux.Density
noncomputable section
open Classical
theorem small_deck {n s : ℕ} (hs : 2≤s) (hn : 2*s≤n) :
    ∃ Q D : ℕ, 0<D ∧ Q≤n^(24*s^2) ∧ (2*s).choose s*D=2*s*Q ∧
    (∀ a q,bank n s (a*D) q ↔ a*Q≤q) ∧
    ∃ m₀ : ℕ,∀ m q,m₀≤m → (bank n s (m+D) (q+Q) ↔ bank n s m q) := by
  obtain ⟨p,hp,hnp,pt⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let G := GroupV p (2*s)
  let q := Fintype.card G
  have posq : 0<q := Fintype.card_pos
  let e := (Fintype.equivFin G).symm
  let f := fieldKey (by omega : 2≤2*s) hnp.le
  let seed (j : Fin q) := sorted (f (e j))
  have cal (z : Fin n→ℤ) (hz : balanced z) (hm : mass z=s) :
      (2*s).choose s*PEqualNP.Outside.L_lib_2479_aux.Density.hits s seed z=2*s*q := by
    let T := univ.filter (fun i => z i≠0)
    have cardT : T.card=2*s := (Tally.support_card z hz.1 hz.2).trans (congrArg (2*·) hm)
    have mem : z∈Tally.ZT T := (Tally.mem_ZT_iff T z).mpr ⟨hz.1,hz.2,rfl⟩
    have hh := field_calibrated (by omega : 1≤s) hnp.le T cardT mem
    have map : PEqualNP.Outside.L_lib_2479_aux.Density.hits s seed z=countOn (fun g : G => Tally.detects s (sorted (f g)) z) := by
      calc _ = countOn (fun j => Tally.detects s (sorted (f (e j))) z) := by
             unfold PEqualNP.Outside.L_lib_2479_aux.Density.hits countOn
             apply congrArg Finset.card
             apply filter_congr
             exact fun j _ => (tally_detect s _ z).symm
           _ = _ := equiv_count e (fun g : G => Tally.detects s (sorted (f g)) z)
    rw [map]; exact hh
  let B := capacity s n
  let M := (2*s).choose s
  let D := 2*s*q*B
  let Q := B*q*M
  have hB : 0<B := by dsimp [B,capacity]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have eq : M*D=2*s*Q := by dsimp [D,Q]; ring
  have hdeck : bank n s D Q := amplified_bank hs hn (Nat.lt_two_pow_self.le : n≤2^n) posq seed cal
  exact ⟨Q,D,hD,amplification_size hs hn pt (group_size p (2*s)),eq,period_of_batch hs hn hD eq hdeck⟩
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
def between {α : Type*} [LT α] (a b x : α) : Prop := a<x ∧ x<b ∨ b<x ∧ x<a
def side {n : ℕ} (o : Orders n) (a b x : Fin n) := between (o.symm a) (o.symm b) (o.symm x)
def localWord (π : Equiv.Perm (Fin 4)) (i : Fin 4) : Bool := decide ((π i).val<2)
lemma local_cross (π : Equiv.Perm (Fin 4)) :
    Tally.Det 2 (localWord π) ↔
      (between (π.symm 0) (π.symm 1) (π.symm 2) ↔ between (π.symm 0) (π.symm 1) (π.symm 3)) := by
  have red : Tally.Det 2 (localWord π) ↔ ∃ a b : Fin 5,2 ≤ (Tally.P (localWord π) a.val - Tally.P (localWord π) b.val).natAbs := by
    constructor
    · rintro ⟨a,ha,b,hb,e⟩; exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,e⟩
    · rintro ⟨a,b,e⟩; exact ⟨a.val,by have := a.isLt; omega,b.val,by have := b.isLt; omega,e⟩
  rw [red]
  let a := π.symm 0
  let b := π.symm 1
  let c := π.symm 2
  let d := π.symm 3
  have word : localWord π=fun i => decide (i=a ∨ i=b) := by
    funext i
    unfold localWord
    apply decide_eq_decide.mpr
    have e0 : i=a ↔ π i=0 := by change i=π.symm 0 ↔ _; rw [Equiv.eq_symm_apply]
    have e1 : i=b ↔ π i=1 := by change i=π.symm 1 ↔ _; rw [Equiv.eq_symm_apply]
    rw [e0,e1]
    change (π i).val<2 ↔ _; omega
  rw [word]
  have four : ∀ a b c d : Fin 4, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      ((∃ u v : Fin 5, 2≤(Tally.P (fun i => decide (i=a ∨ i=b)) u.val -
          Tally.P (fun i => decide (i=a ∨ i=b)) v.val).natAbs) ↔
       (between a b c ↔ between a b d)) := by
    unfold between Tally.P Tally.sgn
    decide +kernel
  apply four a b c d <;> simp [a,b,c,d]

variable {n : ℕ}
def quadSet (l : Fin 4 ↪ Fin n) := univ.map l
def quadVec (l : Fin 4 ↪ Fin n) (a : Fin n) : ℤ := ∑ i : Fin 4, if l i=a then Tally.sgn (decide (i.val<2)) else 0
lemma quad_at (l : Fin 4 ↪ Fin n) (i : Fin 4) : quadVec l (l i)=Tally.sgn (decide (i.val<2)) := by simp [quadVec,l.injective.eq_iff]
lemma quad_out (l : Fin 4 ↪ Fin n) {a : Fin n} (h : a∉quadSet l) : quadVec l a=0 := by
  apply sum_eq_zero
  intro i _
  have ne : l i≠a := fun e => h (mem_map.mpr ⟨_,mem_univ _,e⟩)
  simp [ne]
lemma quad_card (l : Fin 4 ↪ Fin n) : (quadSet l).card=4 := by simp [quadSet]
lemma quad_member (l : Fin 4 ↪ Fin n) : quadVec l∈Tally.ZT (quadSet l) := by
  apply (Tally.g1_mem_ZT ..).mpr
  constructor
  · intro a
    by_cases ha : a∈quadSet l
    · obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      rw [quad_at]; unfold Tally.sgn; split_ifs <;> simp
    · simp [quad_out l ha]
  constructor
  · unfold quadVec
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,if_true]
    decide +kernel
  · intro a
    constructor
    · exact fun h => by by_contra ha; exact h (quad_out l ha)
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      rw [quad_at]; unfold Tally.sgn; split_ifs <;> decide

lemma quad_cross (l : Fin 4 ↪ Fin n) (o : Orders n) :
    Tally.detects 2 o (quadVec l) ↔ (side o (l 0) (l 1) (l 2) ↔ side o (l 0) (l 1) (l 3)) := by
  let T := quadSet l
  let q := Tally.g1_q o T (quad_card l)
  let e : Fin 4 ≃ T := Equiv.ofBijective (fun i => ⟨l i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => l.injective (congrArg Subtype.val h),by rintro ⟨a,h⟩; obtain ⟨i,_,rfl⟩ := mem_map.mp h; exact ⟨i,rfl⟩⟩
  let seq : Fin 4≃ T := Equiv.ofBijective (fun i => ⟨o (q i),Tally.g1_q_mem ..⟩)
    ⟨fun _ _ h => q.injective (o.injective (congrArg Subtype.val h)),by
      rintro ⟨a,ha⟩; obtain ⟨i,hi⟩ := Tally.g1_q_surj o T (quad_card l) a ha; exact ⟨i,Subtype.ext hi⟩⟩
  let π := seq.trans e.symm
  have map (i : Fin 4) : l (π i)=o (q i) := congrArg Subtype.val (e.apply_symm_apply (seq i))
  have inv (i : Fin 4) : o.symm (l i)=q (π.symm i) := by
    apply o.injective; rw [Equiv.apply_symm_apply,←map,Equiv.apply_symm_apply]
  have word : Tally.g1_Phi o T (quad_card l) (quadVec l)=localWord π := by
    funext i
    change decide (quadVec l (o (q i))=1)=_
    rw [←map,quad_at]; simp [Tally.sgn,localWord]
  rw [Tally.g1_detects_iff (r:=2) (by decide : 1≤2) o T (quad_card l) _ (quad_member l),word,local_cross]
  simp only [side,between,inv,q.lt_iff_lt]
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset
noncomputable section
open Classical
lemma gram_bound {k q : ℕ} (v : Fin k→Fin q→ℚ) (c d : ℚ) (hc : 0≤c) (hd : c<d)
    (dot : ∀ a b,(∑ j,v a j*v b j)=if a=b then d else c) : k≤q := by
  have ind : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w rel
    let S := ∑ i,w i
    have relj (j : Fin q) : (∑ i,w i*v i j)=0 := by
      have h := congrFun rel j
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
    have eq (a : Fin k) : (d-c)*w a+c*S=0 := by
      have zero : (∑ i,w i*(∑ j,v a j*v i j))=0 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        calc _ = v a j*(∑ i,w i*v i j) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
             _ = 0 := by rw [relj,mul_zero]
      have expand (i) : w i*(if a=i then d else c) = (if i=a then (d-c)*w a else 0)+c*w i := by
        by_cases h : i=a
        · subst i; simp; ring
        · simp [h,Ne.symm h]; ring
      simp_rw [dot,expand] at zero
      simpa [sum_add_distrib,←mul_sum,S] using zero
    have allz : (∑ a : Fin k,((d-c)*w a+c*S))=0 := by simp only [eq,sum_const_zero]
    have hsum : ((d-c)+(k:ℚ)*c)*S=0 := by
      rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at allz
      dsimp [S] at *
      nlinarith only [allz]
    have pos : 0<(d-c)+(k:ℚ)*c := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) hc]
    have sz := (mul_eq_zero.mp hsum).resolve_left pos.ne'
    intro i
    have ei := eq i
    rw [sz,mul_zero,add_zero] at ei
    exact (mul_eq_zero.mp ei).resolve_left (sub_pos.mpr hd).ne'
  have hh := ind.fintype_card_le_finrank
  simpa using hh
end
end PEqualNP.Outside.L_lib_2479_aux

namespace PEqualNP.Outside.L_lib_2479_aux
open Finset PEqualNP.Outside.L_lib_2479_aux.Tile
noncomputable section
open Classical
theorem lower_rank {n q m : ℕ} (hn : 4≤n) (hm : 0<m) (hbank : bank n 2 m q) (he : 6*m=4*q) :
    n≤q+2 := by
  obtain ⟨o,exactHits⟩ := equal_bank hn hm hbank he
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let label (i : Fin (n-2)) : Fin n := ⟨i.val+2,by have := i.isLt; omega⟩
  have li : Function.Injective label := by intro u v h; apply Fin.ext; have e := congrArg Fin.val h; dsimp [label] at e; omega
  have la (i) : label i ≠ a := by intro h; have := congrArg Fin.val h; dsimp [label,a] at this; omega
  have lb (i) : label i ≠ b := by intro h; have := congrArg Fin.val h; dsimp [label,b] at this; omega
  have ab : a≠b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  let sig (i : Fin (n-2)) (j : Fin q) := side (o j) a b (label i)
  have agreements (x y : Fin (n-2)) (ne : x≠y) :
      countOn (fun j => sig x j ↔ sig y j)=m := by
    let l : Fin 4 ↪ Fin n := ⟨![a,b,label x,label y],by
      have xy : label x≠label y := li.ne ne
      intro u v eq
      fin_cases u <;> fin_cases v <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_succ] <;> grind⟩
    have hh := exactHits (quadSet l) (quad_card l) (quadVec l) (quad_member l)
    have eqp : (fun j => Tally.detects 2 (o j) (quadVec l)) = (fun j => sig x j ↔ sig y j) :=
      funext fun j => propext (quad_cross l (o j))
    rwa [eqp] at hh
  let v (i : Fin (n-2)) (j : Fin q) : ℚ := if sig i j then 1 else -1
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have he' : 6*(m:ℚ)=4*q := by exact_mod_cast he
  have dot (x y : Fin (n-2)) : (∑ j,v x j*v y j)=if x=y then (q:ℚ) else (q:ℚ)/3 := by
    by_cases xy : x=y
    · subst y
      have sq (j) : v x j*v x j=1 := by dsimp [v]; split_ifs <;> norm_num
      simp [sq]
    · have each (j) : v x j*v y j=2*(if sig x j ↔ sig y j then (1:ℚ) else 0)-1 := by
        by_cases hx : sig x j <;> by_cases hy : sig y j <;> norm_num [v,hx,hy]
      simp only [each,sum_sub_distrib,←mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,if_neg xy]
      have cnt : (univ.filter fun j => sig x j ↔ sig y j).card=m := by
        convert! agreements x y xy using 1 <;> unfold countOn <;> congr!
      rw [cnt]; linarith
  have h := gram_bound v ((q:ℚ)/3) (q:ℚ) (by positivity) (by linarith) dot
  omega
end
end PEqualNP.Outside.L_lib_2479_aux

open PEqualNP.Outside.L_lib_2479_aux.Tile PEqualNP.Outside.L_lib_2479_aux in
theorem PEqualNP.Outside.L_lib_2479 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t b : ℕ, 1 ≤ t → 2*(t+1) ≤ n → 0 < b →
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
  let single := fun (A : W → Prop) =>
    ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : I → Fin N) (shift : I → ℤ), ∀ z, A z ↔
        ∃ H : Fin N → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i, z i = shift i + H (dst i) - H (src i)
  let bank := fun (m q : ℕ) => ∃ A : Fin q → W → Prop,
    (∀ j, single (A j)) ∧ (∀ j z, cube z → A j z → total z = 0) ∧
    ∀ (z : W) (E : Finset (Fin q)), E.card < m →
      (fits (profile z) ↔ ∀ j, j ∉ E → A j z)
  let s := t+1
  let M := Nat.choose (2*s) s
  (∃ Q D : ℕ, 0 < D ∧ Q ≤ n^(24*s^2) ∧ M*D = 2*s*Q ∧
    (∀ a q : ℕ, bank (a*D) q ↔ a*Q ≤ q) ∧
    (∃ m₀ : ℕ, ∀ m q : ℕ, m₀ ≤ m → (bank (m+D) (q+Q) ↔ bank m q))) ∧
  (t = 1 → ∀ m q : ℕ, 0 < m → bank m q → M*m = 2*s*q → n ≤ q+2)) := by
  intro n t b ht hn hb side l p D mesh C legal rim step hx vy around F V fits profile I W cube total single bank s M
  classical
  have hfits_iff : ∀ z : W, fits (profile z) ↔ good s z := by
    intro z
    have hprof_eq : profile z = Part1.prof t z := by
      funext h
      dsimp only [profile, Part1.prof]
      simp only [Mesh.normalize_ite]
    have hposs : fits (profile z) ↔ Mesh.General.possible b 2 (Part1.prof t z) := by
      rw [hprof_eq]
      dsimp only [fits, Mesh.General.possible,
        Mesh.legal, Mesh.mesh,
        Mesh.rim, Mesh.circ,
        Mesh.east, Mesh.north,
        Mesh.path, Mesh.step,
        legal, mesh, rim, around, hx, vy, step, side, l, p, D]
      simp only [Mesh.normalize_ite]
      exact Iff.rfl
    rw [hposs]
    have eq := Part1.possible_prof_iff (b := b) ht z
    simpa only [good, PEqualNP.Outside.L_lib_2479_aux.Tile.cube, plus, s,Nat.lt_succ_iff] using eq
  have biff (m q : ℕ) : bank m q ↔ PEqualNP.Outside.L_lib_2479_aux.Tile.bank n s m q := by
    constructor
    · rintro ⟨A,ha,hb',he⟩
      exact ⟨A,ha,hb',fun z E h => (hfits_iff z).symm.trans (he z E h)⟩
    · rintro ⟨A,ha,hb',he⟩
      exact ⟨A,ha,hb',fun z E h => (hfits_iff z).trans (he z E h)⟩
  have hs : 2≤s := by dsimp [s]; omega
  obtain ⟨Q,stepD,hD,size,rate,mult,K,per⟩ := small_deck hs hn
  refine ⟨⟨Q,stepD,hD,size,rate,fun a q => (biff _ _).trans (mult a q),K,?_⟩,?_⟩
  · intro m q hm
    exact ((biff _ _).trans (per m q hm)).trans (biff m q).symm
  · intro ht1 m q hm bankOK eq
    have se : s=2 := by dsimp [s]; omega
    have bound := (biff m q).mp bankOK
    rw [se] at bound
    apply lower_rank (by omega : 4≤n) hm bound
    change (2*s).choose s*m=2*s*q at eq
    rw [se] at eq
    exact eq
