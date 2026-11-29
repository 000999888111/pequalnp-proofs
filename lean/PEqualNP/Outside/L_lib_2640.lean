import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_2640_aux

-- Mesh characterization from riftEventMatrix (L-lib-2304, PR 66076), cut realizability from nullptr0807 (L-lib-2613, PR 66376),
-- and the interval criterion from someusername6 (L-lib-2638, PR 66413). The common mesh proof appears once.
namespace MeshCriterion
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

end MeshCriterion

namespace MeshCriterion.General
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

end MeshCriterion.General

namespace MeshCriterion.Several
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

end MeshCriterion.Several

open MeshCriterion MeshCriterion.General MeshCriterion.Several in
theorem MeshCriterion : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let before := fun (a h : F) => a.1 ≤ h.1 ∧ h.2 ≤ a.2
  ∀ w : V, (∀ a h : F, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
    (fits w ↔
      (∑ h : F, w h) = 0 ∧ (∀ h : F, 3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset F, (∀ h ∈ I, ∀ a : F, before a h → a ∈ I) → (∑ h ∈ I, w h) ≤ 0)) := by
  intro s b l hs hb hl
  dsimp only
  intro w separated
  simpa only [possible,Separate,Before,legal,mesh,rim,circ,east,north,path,step,normalize_ite] using
    characterization (b:=b) hl w separated

namespace MeshCriterion.Queries
open MeshCriterion MeshCriterion.General MeshCriterion.Several Finset
open scoped Classical

def placed {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) (h : Cell s) :=
  ∑ i, if p i=h then z i else 0

theorem before_refl {s} (a : Cell s) : Before a a := ⟨le_refl _,le_refl _⟩
theorem before_trans {s} {a b c : Cell s} (h : Before a b) (g : Before b c) : Before a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem at_site {s} {ι : Type*} [Fintype ι] {p : ι→Cell s} (pi : Function.Injective p) (z : ι→ℤ) (i : ι) :
    placed p z (p i)=z i := by simp [placed,pi.eq_iff]

theorem outside_site {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) {v : Cell s} (h : ∀ i, p i≠v) :
    placed p z v=0 := by simp [placed,h]

theorem sum_placed {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) (I : Finset (Cell s)) :
    (∑ h∈I,placed p z h) = ∑ i : ι, if p i∈I then z i else 0 := by
  classical
  rw [show (∑ h∈I,placed p z h)=∑ h∈I, ∑ i : ι, if p i=h then z i else 0 by rfl,sum_comm]
  apply sum_congr rfl
  intro i _
  simp

def cutCondition {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) :=
  ∀ U : Finset (ι), (∀ j∈U, ∀ i, Before (p i) (p j) → i∈U) → (∑ i∈U,z i) ≤ 0

theorem site_characterization {s b l} {ι : Type*} [Fintype ι] (hl : 2 ≤ l) (p : ι→Cell s)
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2)) (z : ι→ℤ) :
    possible b l (placed p z) ↔ (∑ i,z i)=0 ∧ (∀ i,3*(z i).natAbs ≤ 2*l) ∧ cutCondition p z := by
  classical
  have pi : Function.Injective p := fun _ _ h => xi (congrArg Prod.fst h)
  have support (h : Cell s) (hn : placed p z h≠0) : ∃ i, p i=h := by
    by_contra! no
    exact hn (outside_site p z no)
  have sep : Separate (placed p z) := by
    intro a v ha hv dif
    obtain ⟨i,rfl⟩:=support a ha
    obtain ⟨j,rfl⟩:=support v hv
    exact ⟨fun e => dif (congrArg p (xi e)),fun e => dif (congrArg p (yi e))⟩
  rw [characterization hl _ sep,sum_placed]
  simp only [mem_univ,ite_true]
  constructor
  · rintro ⟨total,cap,cuts⟩
    refine ⟨total,fun i => by simpa only [at_site pi] using cap (p i),?_⟩
    intro U closed
    let I:=univ.filter (fun a : Cell s => ∃ j∈U, Before a (p j))
    have mem (a : Cell s) : a∈I ↔ ∃ j∈U, Before a (p j) := by simp [I]
    have atI (i : ι) : p i∈I ↔ i∈U := by
      constructor
      · intro h
        obtain ⟨j,hj,ij⟩:=(mem _).mp h
        exact closed j hj i ij
      · exact fun h => (mem _).mpr ⟨i,h,before_refl _⟩
    have down : ∀ v∈I, ∀ a, Before a v → a∈I := by
      intro v hv a av
      obtain ⟨j,hj,vj⟩:=(mem _).mp hv
      exact (mem _).mpr ⟨j,hj,before_trans av vj⟩
    have le:=cuts I down
    rw [sum_placed] at le
    simpa only [atI,←sum_filter,filter_mem_eq_inter,univ_inter] using le
  · rintro ⟨total,cap,cuts⟩
    refine ⟨total,?_,?_⟩
    · intro a
      by_cases h : ∃i,p i=a
      · obtain ⟨i,rfl⟩:=h
        simpa only [at_site pi] using cap i
      · push Not at h
        simp [outside_site p z h]
    · intro I closed
      let U:=univ.filter (fun i => p i∈I)
      have mem (i : ι) : i∈U ↔ p i∈I := by simp [U]
      have down : ∀ j∈U, ∀ i, Before (p i) (p j) → i∈U :=
        fun j hj i ij => (mem i).mpr (closed _ ((mem j).mp hj) _ ij)
      have le:=cuts U down
      rw [sum_placed,←sum_filter]
      exact le

end MeshCriterion.Queries

namespace K2640Source2613
open Finset MeshCriterion MeshCriterion.General MeshCriterion.Several MeshCriterion.Queries

def rank {s} (c j : Fin s) := (j.val+s-c.val)%s
lemma rank_eq {s} (c j : Fin s) : rank c j = if j<c then j.val+s-c.val else j.val-c.val := by
  unfold rank
  split_ifs with h
  · apply Nat.mod_eq_of_lt; change j.val < c.val at h; omega
  · change ¬j.val < c.val at h
    have e : j.val+s-c.val = (j.val-c.val)+s := by omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma rank_inj {s} (c : Fin s) : Function.Injective (rank c) := by
  intro i j h; apply Fin.ext
  simp only [rank_eq,Fin.lt_def] at h; split_ifs at h <;> omega

def pos {s} (rev : Bool) (c j : Fin s) : Cell s :=
  let r := rank c j
  let k := if rev then s-1-r else r
  have hr : r<s := Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)
  (⟨k,by cases rev <;> simp [k] <;> omega⟩,⟨s-1-k,by omega⟩)
lemma pos_order {s} (v : Bool) (c i j : Fin s) : Before (pos v c i) (pos v c j) ↔ if v then rank c j ≤ rank c i else rank c i ≤ rank c j := by
  have hi : rank c i < s := Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)
  have hj : rank c j < s := Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)
  cases v <;> simp [Before,pos,Fin.le_def] <;> omega

def pre {s} (w : Fin s → ℤ) (c : Fin s) := ∑ j, if j<c then w j else 0
def arcSum {s} (w : Fin s → ℤ) (c e : Fin s) := ∑ j, if rank c j < rank c e then w j else 0
lemma arc_eq {s} (w : Fin s → ℤ) (c e : Fin s) (h : ∑ j,w j=0) : arcSum w c e = pre w e - pre w c := by
  have term (j : Fin s) : (if rank c j < rank c e then w j else 0) = (if j<e then w j else 0) - (if j<c then w j else 0) + (if e<c then w j else 0) := by
    simp only [rank_eq,Fin.lt_def]; split_ifs <;> first | omega | ring
  simp only [arcSum,term,sum_add_distrib,sum_sub_distrib,pre]; split_ifs <;> simp [h]

def down {s} (c : Fin s) (U : Finset (Fin s)) := ∀ j ∈ U, ∀ i, rank c i ≤ rank c j → i ∈ U
lemma down_test {s} (w : Fin s → ℤ) (c : Fin s) (h : ∑ j,w j=0) (sg : Bool) :
  (∀ U, down c U → (if sg then 0 ≤ ∑ j ∈ U,w j else ∑ j ∈ U,w j ≤ 0)) ↔
  (∀ e, if sg then pre w c ≤ pre w e else pre w e ≤ pre w c) := by
  classical
  have sumArc (e : Fin s) : ∑ j ∈ univ.filter (fun j => rank c j < rank c e),w j = pre w e-pre w c := by rw [sum_filter]; exact arc_eq _ _ _ h
  constructor
  · intro test e
    have ne := test (univ.filter (fun j => rank c j < rank c e)) (by intro j hj i hle; simp at hj ⊢; omega)
    rw [sumArc] at ne; cases sg <;> simp_all
  · intro hp U hd
    by_cases he : Uᶜ.Nonempty
    · obtain ⟨e,he,hm⟩ := Uᶜ.exists_min_image (rank c) he
      have eq : U = univ.filter (fun j => rank c j < rank c e) := by
        ext j; simp only [mem_filter,mem_univ,true_and]; constructor
        · intro hj; by_contra! hle; exact (mem_compl.mp he) (hd j hj e hle)
        · intro hlt; by_contra hj; exact (not_le_of_gt hlt) (hm j (mem_compl.mpr hj))
      rw [eq,sumArc]; specialize hp e; cases sg <;> simp_all
    · have eq : U=univ := by ext j; simp only [mem_univ,iff_true]; by_contra hj; exact he ⟨j,mem_compl.mpr hj⟩
      simp [eq,h]

lemma cuts {s} (w : Fin s → ℤ) (c : Fin s) (h : ∑ j,w j=0) (v : Bool) : cutCondition (pos v c) w ↔ ∀ e, if v then pre w c ≤ pre w e else pre w e ≤ pre w c := by
  classical
  rw [← down_test w c h]; cases v
  · simp [cutCondition,down,pos_order]
  · simp only [cutCondition,pos_order,Bool.true_eq,if_true]
    have compl (U : Finset (Fin s)) : (∑ j ∈ Uᶜ,w j) + (∑ j ∈ U,w j) = 0 := (sum_compl_add_sum _ _).trans h
    constructor
    · intro hh U hd; have t := hh Uᶜ (by intro j hj i hij; exact mem_compl.mpr (fun hi => mem_compl.mp hj (hd i hi j hij))); linarith [compl U]
    · intro hh U hd; have t := hh Uᶜ (by intro j hj i hij; exact mem_compl.mpr (fun hi => mem_compl.mp hj (hd i hi j hij))); linarith [compl U]

lemma geometry {s b l} (hl : 2 ≤ l) (v : Bool) (c : Fin s) (w : Fin s → ℤ) : possible b l (placed (pos v c) w) ↔ (∑ i,w i)=0 ∧ (∀ i,3*(w i).natAbs ≤ 2*l) ∧ ∀ e, if v then pre w c ≤ pre w e else pre w e ≤ pre w c := by
  have inj (i j : Fin s) (h₁ : (pos v c i).1 = (pos v c j).1 ∨ (pos v c i).2 = (pos v c j).2) : i=j := by
    apply rank_inj c
    have hi : rank c i<s := Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)
    have hj : rank c j<s := Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)
    rcases h₁ with eq|eq <;> apply_fun Fin.val at eq <;> cases v <;> simp [pos] at eq <;> omega
  rw [site_characterization hl _ (fun i j h => inj i j (.inl h)) (fun i j h => inj i j (.inr h))]
  exact and_congr_right (fun h => and_congr_right (fun _ => cuts w c h v))
end K2640Source2613

namespace K2640Source2613
open Finset
variable {s : ℕ} [NeZero s]
def diff (H : Fin s → ℤ) (i : Fin s) := H (i+1) - H i
lemma sum_diff (H : Fin s → ℤ) : ∑ j,diff H j=0 := by
  simp only [diff,sum_sub_distrib]; exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin s)) H)
lemma val_next (i : Fin s) : (i+1).val=(i.val+1)%s := by simp [Fin.val_add,Fin.val_one,Nat.add_mod_mod]
lemma diff_pre (w : Fin s → ℤ) (hw : ∑ j,w j=0) (i : Fin s) : diff (pre w) i=w i := by
  have st := val_next i
  have eq (j : Fin s) : (if j < i+1 then w j else 0) - (if j < i then w j else 0) = (if i=j then w j else 0) - (if i.val+1=s then w j else 0) := by
    by_cases h : i.val+1=s
    · rw [h,Nat.mod_self] at st; simp only [Fin.lt_def,Fin.ext_iff]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at st; simp only [Fin.lt_def,Fin.ext_iff]; split_ifs <;> omega
  simp only [diff,pre,←sum_sub_distrib,eq]; rw [sum_sub_distrib]; split_ifs <;> simp [hw]
lemma pre_diff (H : Fin s → ℤ) (c : Fin s) : pre (diff H) c = H c - H 0 := by
  obtain ⟨n,hn⟩:=c
  induction n with
  | zero => have e : (⟨0,hn⟩ : Fin s)=0 := Fin.ext rfl; simp [e,pre]
  | succ n ih =>
    let i : Fin s := ⟨n,by omega⟩
    have e : i+1 = ⟨n+1,hn⟩ := Fin.ext ((val_next i).trans (Nat.mod_eq_of_lt hn))
    have eq := diff_pre (diff H) (sum_diff H) i
    have hh := ih i.isLt
    change pre (diff H) i = H i - H 0 at hh
    simp only [diff,e] at eq; omega

def hits (w : Fin s → ℤ) (l : ℕ) (v : Bool) (c : Fin s) := (∑ i,w i)=0 ∧ (∀ i,3*(w i).natAbs≤2*l) ∧ ∀ e, if v then pre w c ≤ pre w e else pre w e ≤ pre w c
lemma hits_diff (H : Fin s → ℤ) {l} (hc : ∀ i,3*(diff H i).natAbs≤2*l) (v : Bool) (c : Fin s) : hits (diff H) l v c ↔ ∀ e, if v then H c ≤ H e else H e ≤ H c := by
  cases v <;> simp [hits,sum_diff,hc,pre_diff]
def high (A B : Finset (Fin s)) (j : Fin s) : ℤ := if j∈A then (if A∪B=univ then 1 else 2) else if j∈B then 0 else 1
lemma high_extrema {A B : Finset (Fin s)} (a : A.Nonempty) (b : B.Nonempty) (dis : Disjoint A B) (c : Fin s) :
  ((∀ j,high A B j ≤ high A B c) ↔ c∈A) ∧ ((∀ j,high A B c ≤ high A B j) ↔ c∈B) := by
  obtain ⟨x,hx⟩:=a; obtain ⟨y,hy⟩:=b
  have yA : y∉A := fun yy => disjoint_left.mp dis yy hy
  have un (hu : A∪B=univ) (i : Fin s) : i∈A ∨ i∈B := mem_union.mp (hu ▸ mem_univ i)
  constructor <;> constructor
  · intro h; specialize h x; simp only [high,if_pos hx] at h; split_ifs at h <;> grind
  · intro h j; simp only [high,if_pos h]; split_ifs <;> omega
  · intro h; specialize h y; simp only [high,if_neg yA,if_pos hy] at h; split_ifs at h <;> grind
  · intro h j; have hh : c∉A := fun hc => disjoint_left.mp dis hc h; simp only [high,if_neg hh,if_pos h]; split_ifs <;> omega
lemma high_bound (A B : Finset (Fin s)) (i : Fin s) : (diff (high A B) i).natAbs≤2 := by
  simp only [diff,high]; split_ifs <;> decide
lemma contract {H : Fin s → ℤ} {A B : Finset (Fin s)} (a : A.Nonempty) (b : B.Nonempty) (dis : Disjoint A B)
    (mx : ∀ c, c∈A ↔ ∀ j,H j≤H c) (mn : ∀ c, c∈B ↔ ∀ j,H c≤H j) (i : Fin s) : (diff (high A B) i).natAbs ≤ (diff H i).natAbs := by
  obtain ⟨x,hx⟩:=a; obtain ⟨y,hy⟩:=b
  have ub := (mx x).mp hx; have lb := (mn y).mp hy
  have ma (j : Fin s) : j∈A ↔ H j=H x := by rw [mx]; constructor <;> intro t; exact le_antisymm (ub _) (t _); simpa [t] using ub
  have mb (j : Fin s) : j∈B ↔ H j=H y := by rw [mn]; constructor <;> intro t; exact le_antisymm (t _) (lb _); simpa [t] using lb
  have sep : H y < H x := lt_of_le_of_ne (lb _) (fun eq => disjoint_left.mp dis ((ma y).mpr eq) hy)
  have wide (hu : A∪B≠univ) : H y+2≤H x := by
    have witness : ∃ j, j∉A∪B := by by_contra! h; exact hu (eq_univ_of_forall h)
    obtain ⟨j,hj⟩ := witness
    simp only [mem_union,not_or] at hj
    have := mt (ma j).mpr hj.1; have := mt (mb j).mpr hj.2; have := ub j; have := lb j; omega
  have cover (hu : A∪B=univ) (j : Fin s) : j∈A ∨ j∈B := mem_union.mp (hu ▸ mem_univ j)
  have c1:=ub i; have c2:=ub (i+1); have c3:=lb i; have c4:=lb (i+1)
  simp only [diff,high]; by_cases hu : A∪B=univ
  · rcases cover hu i with hi|hi <;> rcases cover hu (i+1) with hj|hj <;> simp only [hu,ite_true,ma,mb] at * <;> split_ifs <;> omega
  · have := wide hu; simp only [hu,ite_false,ma,mb]; split_ifs <;> omega
end K2640Source2613

namespace K2640Source2613
open Finset
variable {s : ℕ} [NeZero s]
def rep (l : ℕ) (A B : Finset (Fin s)) (w : Fin s → ℤ) := ∀ c,(hits w l false c ↔ c∈A) ∧ (hits w l true c ↔ c∈B)
def allC (A B : Finset (Fin s)) := A=univ ∧ B=univ
def noneC (A B : Finset (Fin s)) := A=∅ ∧ B=∅
def ordC (l : ℕ) (A B : Finset (Fin s)) := A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ j,3*(diff (high A B) j).natAbs ≤ 2*l
def nn (w : Fin s → ℤ) := (univ.filter fun j => w j≠0).card
def mass (w : Fin s → ℤ) := ∑ j,(w j).natAbs
open Classical in
noncomputable def best (A B : Finset (Fin s)) (f : (Fin s → ℤ) → ℕ) := if allC A B then 0 else if noneC A B then 1 else f (diff (high A B))
def small (w : Fin s → ℤ) := ∀ j,(w j).natAbs≤2
lemma nonzero_cost {w : Fin s → ℤ} {j} (hj : w j≠0) : 1≤nn w ∧ 1≤mass w := by
  refine ⟨card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,?_⟩
  have := single_le_sum (f:=fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold mass; have := Int.natAbs_ne_zero.mpr hj; omega
lemma dominated {w z : Fin s → ℤ} (h : ∀ j,(z j).natAbs≤(w j).natAbs) : nn z≤nn w ∧ mass z≤mass w := by
  refine ⟨card_le_card ?_,sum_le_sum (fun j _ => h j)⟩
  intro j hj; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro hw
  have hh:=h j; simp [hw] at hh; exact (mem_filter.mp hj).2 hh
lemma options (l : ℕ) (A B : Finset (Fin s)) (w : Fin s → ℤ) (hr : rep l A B w) :
  allC A B ∨ noneC A B ∨ (ordC l A B ∧ ∀ j,(diff (high A B) j).natAbs ≤ (w j).natAbs) := by
  classical
  by_cases ok : (∑ j,w j)=0 ∧ ∀ j,3*(w j).natAbs≤2*l
  · have mx (c) : c∈A ↔ ∀ j,pre w j ≤ pre w c := (hr c).1.symm.trans (by simp [hits,ok])
    have mn (c) : c∈B ↔ ∀ j,pre w c ≤ pre w j := (hr c).2.symm.trans (by simp [hits,ok])
    obtain ⟨x,_,hx⟩:= (univ : Finset (Fin s)).exists_max_image (pre w) univ_nonempty
    obtain ⟨y,_,hy⟩:= (univ : Finset (Fin s)).exists_min_image (pre w) univ_nonempty
    have a : A.Nonempty := ⟨x,(mx x).mpr (fun j => hx j (mem_univ _))⟩
    have b : B.Nonempty := ⟨y,(mn y).mpr (fun j => hy j (mem_univ _))⟩
    by_cases dis : Disjoint A B
    · have bound (j) := contract a b dis mx mn j
      simp only [diff_pre w ok.1] at bound
      exact Or.inr (Or.inr ⟨⟨a,b,dis,fun j => (Nat.mul_le_mul_left 3 (bound j)).trans (ok.2 j)⟩,bound⟩)
    · obtain ⟨z,za,zb⟩ := not_disjoint_iff.mp dis
      have eq (j) := le_antisymm ((mx z).mp za j) ((mn z).mp zb j)
      exact Or.inl ⟨eq_univ_of_forall (fun i => (mx i).mpr (fun j => by rw [eq j,eq i])),eq_univ_of_forall (fun i => (mn i).mpr (fun j => by rw [eq j,eq i]))⟩
  · right; left
    have bad (v c) : ¬hits w l v c := fun h => ok ⟨h.1,h.2.1⟩
    exact ⟨eq_empty_iff_forall_notMem.mpr (fun c h => bad _ _ ((hr c).1.mpr h)),eq_empty_iff_forall_notMem.mpr (fun c h => bad _ _ ((hr c).2.mpr h))⟩
lemma zero_hits (l : ℕ) (v : Bool) (c : Fin s) : hits (fun _ => 0) l v c := by cases v <;> simp [hits,pre]
lemma build (l : ℕ) (A B : Finset (Fin s)) (h : allC A B ∨ noneC A B ∨ ordC l A B) : ∃ z, rep l A B z ∧ nn z = best A B nn ∧ mass z = best A B mass ∧ small z := by
  classical
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,b,dis,cap⟩
  · refine ⟨fun _ => 0,fun c => by simp [zero_hits],?_,?_,by simp [small]⟩ <;> simp [nn,mass,best,allC]
  · let z := fun j : Fin s => if j=0 then (1:ℤ) else 0
    have bad (v c) : ¬hits z l v c := by intro hh; have := hh.1; simp [z] at this
    have nz : univ.filter (fun j => z j≠0) = {0} := by ext j; simp [z]
    refine ⟨z,fun c => by simp [bad],?_,?_,?_⟩
    · simp [nn,nz,best,noneC,allC,univ_nonempty.ne_empty.symm]
    · have h (i : Fin s) : (z i).natAbs = if i=0 then 1 else 0 := by simp [z]; split <;> decide
      simp [mass,h,best,noneC,allC,univ_nonempty.ne_empty.symm]
    · intro j; simp [z]; split <;> decide
  · have na : ¬allC A B := by rintro ⟨rfl,rfl⟩; exact disjoint_left.mp dis (mem_univ (0 : Fin s)) (mem_univ _)
    have no : ¬noneC A B := fun h => a.ne_empty h.1
    refine ⟨diff (high A B),?_,by simp [best,na,no],by simp [best,na,no],high_bound A B⟩
    intro c; simp only [hits_diff _ cap,Bool.false_eq_true,ite_false,ite_true]; exact high_extrema a b dis c
lemma lower (l : ℕ) (A B : Finset (Fin s)) (w : Fin s → ℤ) (hr : rep l A B w) : best A B nn ≤ nn w ∧ best A B mass ≤ mass w := by
  classical
  by_cases ha : allC A B
  · simp [best,ha]
  by_cases hn : noneC A B
  · simp only [best,ha,hn,ite_true,ite_false]; by_contra neg
    have wz (j) : w j=0 := by by_contra hj; exact neg (nonzero_cost hj)
    have eh : w = fun _ => 0 := funext wz
    have h0 := (hr (0 : Fin s)).1.mp (eh ▸ zero_hits l false 0)
    simp [hn.1] at h0
  · rcases options l A B w hr with h|h|⟨_,dom⟩
    · contradiction
    · contradiction
    · simpa [best,ha,hn] using dominated dom
end K2640Source2613

open K2640Source2613 in
theorem K2640Source2613 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 3 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let J := Fin s
  let W := J → ℤ
  let layout := Bool × J
  let answers := fun (v : layout) (w : W) => fits (fun h =>
    ∑ j : J,
      let r := (j.val + s - v.2.val) % s
      let k := if v.1 then s-1-r else r
      if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)
  ∀ A B : Finset J,
    let realizes := fun (w : W) => ∀ c : J,
      (answers (false,c) w ↔ c ∈ A) ∧ (answers (true,c) w ↔ c ∈ B)
    let allCuts := A = Finset.univ ∧ B = Finset.univ
    let noCuts := A = ∅ ∧ B = ∅
    let gap : ℤ := if A ∪ B = Finset.univ then 1 else 2
    let ht := fun j : J => if j ∈ A then gap else if j ∈ B then (0 : ℤ) else 1
    let jump := fun j : J => ∑ k : J, if k.val = (j.val+1)%s then ht k - ht j else 0
    let ordinary := A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ j, 3*(jump j).natAbs ≤ 2*l
    let minPins := if allCuts then 0 else if noCuts then 1 else
      (Finset.univ.filter (fun j : J => jump j ≠ 0)).card
    let minMass := if allCuts then 0 else if noCuts then 1 else ∑ j, (jump j).natAbs
    let pins := fun (w : W) => (Finset.univ.filter (fun j : J => w j ≠ 0)).card
    let mass := fun (w : W) => ∑ j, (w j).natAbs
    (Nonempty {w : W // realizes w} ↔ allCuts ∨ noCuts ∨ ordinary) ∧
      ∀ w : W, realizes w → minPins ≤ pins w ∧ minMass ≤ mass w ∧
        ∃ z : W, realizes z ∧ pins z = minPins ∧ mass z = minMass ∧ ∀ j, (z j).natAbs ≤ 2) := by
  classical
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J W layout answers A B realizes allCuts noCuts gap ht jump ordinary minPins minMass pins mass0
  letI : NeZero s := ⟨by omega⟩
  have here (v : Bool) (c j : Fin s) (h : Fin s × Fin s) : (pos v c j = h) ↔ (h.1.val = (pos v c j).1.val ∧ h.2.val = (pos v c j).2.val) := by simp [Prod.ext_iff,Fin.ext_iff,eq_comm]
  have stepEq : step = MeshCriterion.step := by funext a b; dsimp only [step,MeshCriterion.step]; split_ifs <;> rfl
  have fitEq : fits = MeshCriterion.General.possible b l := by dsimp only [fits,around,hx,vy]; rw [stepEq]; rfl
  have ans (v : Bool) (c : Fin s) (w : Fin s → ℤ) : answers (v,c) w ↔ hits w l v c := by
    rw [←show MeshCriterion.General.possible b l (MeshCriterion.Queries.placed (pos v c) w) ↔ hits w l v c from geometry hl v c w]
    dsimp only [answers]; rw [fitEq]; apply iff_of_eq; congr 1; funext h
    unfold MeshCriterion.Queries.placed; simp only [here]; dsimp only [pos,rank]; congr! <;> funext a b <;> split_ifs <;> rfl
  have repEq (w : Fin s → ℤ) : realizes w ↔ rep l A B w := by simp only [realizes,rep,ans]; rfl
  have jumpEq : jump = diff (high A B) := by
    funext j
    have e (k : Fin s) : k.val=(j.val+1)%s ↔ k=j+1 := by rw [←val_next]; exact Fin.ext_iff.symm
    simp only [jump,e,Finset.sum_ite_eq',Finset.mem_univ,ite_true,diff,high,ht,gap]; congr!
  have ordEq : ordinary ↔ ordC l A B := by dsimp only [ordinary]; rw [jumpEq]; rfl
  have pinsEq (w : Fin s → ℤ) : pins w = nn w := by unfold pins nn; congr!
  have pinEq : minPins = best A B nn := by dsimp only [minPins]; rw [jumpEq]; unfold best; dsimp only [allCuts,noCuts,allC,noneC]; congr!; exact pinsEq _
  have massEq : minMass = best A B mass := by dsimp only [minMass]; rw [jumpEq]; rfl
  simp only [repEq,ordEq,pinEq,massEq,pinsEq]
  change (Nonempty {w // rep l A B w} ↔ allC A B ∨ noneC A B ∨ ordC l A B) ∧ ∀ w, rep l A B w → best A B nn ≤ nn w ∧ best A B mass ≤ mass w ∧ ∃ z, rep l A B z ∧ nn z = best A B nn ∧ mass z = best A B mass ∧ small z
  have opt (w) (h : rep l A B w) : allC A B ∨ noneC A B ∨ ordC l A B := (options l A B w h).imp_right (Or.imp_right And.left)
  constructor
  · constructor
    · rintro ⟨⟨w,h⟩⟩; exact opt w h
    · intro h; obtain ⟨z,hz,_⟩:=build l A B h; exact ⟨⟨z,hz⟩⟩
  · intro w h; exact ⟨(lower l A B w h).1,(lower l A B w h).2,build l A B (opt w h)⟩

namespace K2640Source2638

open Finset

def nx {s : ℕ} (v : Fin s) : Fin s := ⟨(v.val + 1) % s, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩

def arcS {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) : ℤ :=
  ∑ j : Fin s, if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0

def cdist {s : ℕ} (lo hi : Fin s → ℤ) (u v : Fin s) : ℤ := min (arcS hi u v) (-arcS lo v u)

def spanS {s : ℕ} (lo hi : Fin s → ℤ) : ℕ :=
  Finset.univ.sup fun u : Fin s => Finset.univ.sup fun v : Fin s => (-(cdist lo hi u v)).toNat

def swingS {s : ℕ} (w : Fin s → ℤ) : ℕ :=
  Finset.univ.sup fun u : Fin s => Finset.univ.sup fun v : Fin s => (arcS w u v).toNat

def kpos {s : ℕ} (v : Bool × Fin s) (j : Fin s) : ℕ :=
  if v.1 then s - 1 - (j.val + s - v.2.val) % s else (j.val + s - v.2.val) % s

def prof {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) : ℤ :=
  ∑ j : Fin s, if h.1.val = kpos v j ∧ h.2.val = s - 1 - kpos v j then w j else 0

def closedI {s : ℕ} (I : Finset (Fin s × Fin s)) : Prop :=
  ∀ h ∈ I, ∀ a : Fin s × Fin s, (a.1 ≤ h.1 ∧ h.2 ≤ a.2) → a ∈ I

def servesS {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ) : Prop :=
  (∀ j, lo j ≤ w j ∧ w j ≤ hi j) ∧ (∑ j, w j) = 0 ∧
    (∀ a ∈ A, ∀ u, arcS w a u ≤ 0) ∧ ∀ b ∈ B, ∀ u, 0 ≤ arcS w b u

def critS {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) : Prop :=
  (∀ a ∈ A, ∀ u, 0 ≤ cdist lo hi u a) ∧ (∀ b ∈ B, ∀ v, 0 ≤ cdist lo hi b v) ∧
    ∀ a ∈ A, ∀ b ∈ B, (spanS lo hi : ℤ) ≤ cdist lo hi b a

end K2640Source2638

namespace K2640Source2638

open Finset

theorem g4_res {s : ℕ} (a b : ℕ) (ha : a < s) (hb : b < s) :
    ((a + s - b) % s = a - b ∧ b ≤ a) ∨ ((a + s - b) % s = a + s - b ∧ a < b) := by
  by_cases h : b ≤ a
  · left
    refine ⟨?_, h⟩
    have e : a + s - b = (a - b) + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem g4_nxval {s : ℕ} (v : Fin s) :
    ((nx v).val = v.val + 1 ∧ v.val + 1 < s) ∨ ((nx v).val = 0 ∧ v.val + 1 = s) := by
  have hv := v.isLt
  show ((v.val + 1) % s = v.val + 1 ∧ v.val + 1 < s) ∨ ((v.val + 1) % s = 0 ∧ v.val + 1 = s)
  by_cases h : v.val + 1 < s
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    have h2 : v.val + 1 = s := by omega
    refine ⟨?_, h2⟩
    rw [h2, Nat.mod_self]

theorem g4_self_res {s : ℕ} (u : Fin s) : (u.val + s - u.val) % s = 0 := by
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem arcS_self {s : ℕ} (w : Fin s → ℤ) (u : Fin s) : arcS w u u = 0 := by
  unfold arcS
  apply Finset.sum_eq_zero
  intro j _
  rw [g4_self_res u]
  simp

theorem arcS_mono {s : ℕ} (w w' : Fin s → ℤ) (h : ∀ j, w j ≤ w' j) (u v : Fin s) :
    arcS w u v ≤ arcS w' u v := by
  unfold arcS
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact h j
  · exact le_refl _

theorem arcS_nx {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) :
    arcS w u (nx v) = arcS w u v + w v - (if nx v = u then ∑ j, w j else 0) := by
  have key : ∀ j : Fin s,
      (if (j.val + s - u.val) % s < ((nx v).val + s - u.val) % s then w j else 0) =
      (if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0)
        + (if j = v then w j else 0) - (if nx v = u then w j else 0) := by
    intro j
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res (nx v).val u.val (nx v).isLt u.isLt
    have h5 := g4_nxval v
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  unfold arcS
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  by_cases h : nx v = u <;> simp [h]

theorem arcS_compl {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) :
    arcS w u v + arcS w v u = if u = v then 0 else ∑ j, w j := by
  unfold arcS
  rw [← Finset.sum_add_distrib]
  split_ifs with huv
  · subst huv
    apply Finset.sum_eq_zero
    intro j _
    rw [g4_self_res u]
    simp
  · apply Finset.sum_congr rfl
    intro j _
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res j.val v.val j.isLt v.isLt
    have h4 := g4_res u.val v.val u.isLt v.isLt
    split_ifs <;> omega

theorem arcS_shift {s : ℕ} (w : Fin s → ℤ) (hw : ∑ j, w j = 0) (z u v : Fin s) :
    arcS w u v = arcS w z v - arcS w z u := by
  have key : ∀ j : Fin s,
      (if (j.val + s - u.val) % s < (v.val + s - u.val) % s then w j else 0) =
      (if (j.val + s - z.val) % s < (v.val + s - z.val) % s then w j else 0)
        - (if (j.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0)
        + (if (v.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0) := by
    intro j
    have h1 := g4_res j.val u.val j.isLt u.isLt
    have h2 := g4_res v.val u.val v.isLt u.isLt
    have h3 := g4_res j.val z.val j.isLt z.isLt
    have h4 := g4_res v.val z.val v.isLt z.isLt
    have h5 := g4_res u.val z.val u.isLt z.isLt
    split_ifs <;> omega
  unfold arcS
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc : (∑ j : Fin s,
      if (v.val + s - z.val) % s < (u.val + s - z.val) % s then w j else 0) = 0 := by
    by_cases h : (v.val + s - z.val) % s < (u.val + s - z.val) % s
    · simp only [h, ite_true]; exact hw
    · simp [h]
  rw [hc, add_zero]

theorem g4_nx_inj {s : ℕ} : Function.Injective (nx : Fin s → Fin s) := by
  intro a b h
  have ha := g4_nxval a
  have hb := g4_nxval b
  have h' := congrArg Fin.val h
  apply Fin.ext
  omega

theorem g4_sum_tele {s : ℕ} (H : Fin s → ℤ) : ∑ j : Fin s, (H (nx j) - H j) = 0 := by
  have hb : Function.Bijective (nx : Fin s → Fin s) :=
    (Finite.injective_iff_bijective).mp g4_nx_inj
  rw [Finset.sum_sub_distrib,
    Fintype.sum_bijective nx hb (fun j => H (nx j)) H (fun _ => rfl), sub_self]

theorem arcS_tele {s : ℕ} (H : Fin s → ℤ) (u v : Fin s) :
    arcS (fun j => H (nx j) - H j) u v = H v - H u := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have htot : ∑ j : Fin s, (H (nx j) - H j) = 0 := g4_sum_tele H
  have step : ∀ t : ℕ, arcS (fun j => H (nx j) - H j) u ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩
      = H ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩ - H u := by
    intro t
    induction t with
    | zero =>
      have e : (⟨(u.val + 0) % s, Nat.mod_lt _ hs⟩ : Fin s) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      rw [e, arcS_self, sub_self]
    | succ t ih =>
      have hn : (⟨(u.val + (t + 1)) % s, Nat.mod_lt _ hs⟩ : Fin s)
          = nx ⟨(u.val + t) % s, Nat.mod_lt _ hs⟩ := by
        apply Fin.ext
        show (u.val + (t + 1)) % s = ((u.val + t) % s + 1) % s
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hn, arcS_nx, ih]
      split_ifs
      · linarith [htot]
      · ring
  have hv : (⟨(u.val + (v.val + s - u.val)) % s, Nat.mod_lt _ hs⟩ : Fin s) = v := by
    apply Fin.ext
    show (u.val + (v.val + s - u.val)) % s = v.val
    have e : u.val + (v.val + s - u.val) = v.val + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have := step (v.val + s - u.val)
  rwa [hv] at this

theorem sum_tele {s : ℕ} (H : Fin s → ℤ) : ∑ j : Fin s, (H (nx j) - H j) = 0 :=
  g4_sum_tele H

theorem nx_ne_self {s : ℕ} (hs : 2 ≤ s) (v : Fin s) : nx v ≠ v := by
  intro h
  have h1 := g4_nxval v
  have h2 := congrArg Fin.val h
  omega

end K2640Source2638

namespace K2640Source2638

open Finset

theorem g1_rcase {s : ℕ} (j b : ℕ) (hj : j < s) (hb : b < s) :
    ((j + s - b) % s = j - b ∧ b ≤ j) ∨ ((j + s - b) % s = j + s - b ∧ j < b) := by
  by_cases h : b ≤ j
  · left
    refine ⟨?_, h⟩
    have e : j + s - b = (j - b) + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

theorem g1_addcase {s : ℕ} (r b : ℕ) (hr : r < s) (hb : b < s) :
    ((r + b) % s = r + b ∧ r + b < s) ∨ ((r + b) % s = r + b - s ∧ s ≤ r + b) := by
  by_cases h : r + b < s
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem kpos_lt {s : ℕ} (v : Bool × Fin s) (j : Fin s) : kpos v j < s := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have := Nat.mod_lt (j.val + s - v.2.val) hs
  unfold kpos
  split_ifs <;> omega

theorem kpos_inj {s : ℕ} (v : Bool × Fin s) : Function.Injective (kpos v) := by
  intro j j' h
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := Nat.mod_lt (j.val + s - v.2.val) hs
  have h2 := Nat.mod_lt (j'.val + s - v.2.val) hs
  have key : (j.val + s - v.2.val) % s = (j'.val + s - v.2.val) % s := by
    unfold kpos at h
    split_ifs at h <;> omega
  have c1 := g1_rcase j.val v.2.val j.isLt v.2.isLt
  have c2 := g1_rcase j'.val v.2.val j'.isLt v.2.isLt
  apply Fin.ext
  omega

theorem kpos_surj {s : ℕ} (v : Bool × Fin s) (k : ℕ) (hk : k < s) : ∃ j, kpos v j = k := by
  have hs : 0 < s := by omega
  obtain ⟨r, hr, hrk⟩ : ∃ r, r < s ∧ (if v.1 then s - 1 - r else r) = k := by
    by_cases hv : v.1 = true
    · exact ⟨s - 1 - k, by omega, by simp [hv]; omega⟩
    · exact ⟨k, hk, by simp [hv]⟩
  refine ⟨⟨(r + v.2.val) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have ca := g1_addcase r v.2.val hr v.2.isLt
  have cr := g1_rcase ((r + v.2.val) % s) v.2.val (Nat.mod_lt _ hs) v.2.isLt
  have e : ((r + v.2.val) % s + s - v.2.val) % s = r := by omega
  unfold kpos
  simp only [e]
  exact hrk

theorem g1_prof_on {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) (j : Fin s)
    (hj : kpos v j = h.1.val) (hh : h.2.val = s - 1 - h.1.val) : prof v w h = w j := by
  unfold prof
  rw [Finset.sum_eq_single j]
  · rw [if_pos ⟨hj.symm, by rw [hh, hj]⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hb (kpos_inj v (h1.symm.trans hj.symm))
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

theorem prof_diag {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (j : Fin s) :
    prof v w (⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩) = w j := by
  exact g1_prof_on v w _ j rfl rfl

theorem prof_off {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s)
    (hh : h.2.val ≠ s - 1 - h.1.val) : prof v w h = 0 := by
  unfold prof
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply hh
  omega

theorem prof_on {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (h : Fin s × Fin s) (j : Fin s)
    (hj : kpos v j = h.1.val) (hh : h.2.val = s - 1 - h.1.val) : prof v w h = w j := by
  exact g1_prof_on v w h j hj hh

theorem prof_sep {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    ∀ a h : Fin s × Fin s, prof v w a ≠ 0 → prof v w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2 := by
  intro a h ha hh hne
  have ha' : a.2.val = s - 1 - a.1.val := by
    by_contra c
    exact ha (prof_off v w a c)
  have hh' : h.2.val = s - 1 - h.1.val := by
    by_contra c
    exact hh (prof_off v w h c)
  have la := a.1.isLt
  have lh := h.1.isLt
  constructor
  · intro e
    apply hne
    have e1 := congrArg Fin.val e
    exact Prod.ext e (Fin.ext (by omega))
  · intro e
    apply hne
    have e2 := congrArg Fin.val e
    exact Prod.ext (Fin.ext (by omega)) e

theorem prof_sum {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    ∑ h : Fin s × Fin s, prof v w h = ∑ j, w j := by
  unfold prof
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single
    ((⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩) : Fin s × Fin s)]
  · rw [if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hb
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro hj'
    exact absurd (Finset.mem_univ _) hj'

theorem prof_bound {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (l : ℕ) :
    (∀ h : Fin s × Fin s, 3 * (prof v w h).natAbs ≤ 2 * l) ↔ ∀ j, 3 * (w j).natAbs ≤ 2 * l := by
  constructor
  · intro H j
    have := H (⟨kpos v j, kpos_lt v j⟩, ⟨s - 1 - kpos v j, by have := kpos_lt v j; omega⟩)
    rwa [prof_diag] at this
  · intro H h
    by_cases hh : h.2.val = s - 1 - h.1.val
    · obtain ⟨j, hj⟩ := kpos_surj v h.1.val h.1.isLt
      rw [prof_on v w h j hj hh]
      exact H j
    · rw [prof_off v w h hh]
      simp

end K2640Source2638

namespace K2640Source2638

open Finset

theorem cdist_self {s : ℕ} (lo hi : Fin s → ℤ) (u : Fin s) : cdist lo hi u u = 0 := by
  unfold cdist
  rw [arcS_self, arcS_self]
  simp

theorem cdist_nx_le {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (u j : Fin s) :
    cdist lo hi u (nx j) ≤ cdist lo hi u j + hi j := by
  have hX := arcS_nx hi u j
  have hYc := arcS_compl lo (nx j) u
  have hY2 := arcS_nx lo u j
  have hY0c := arcS_compl lo j u
  have hn := nx_ne_self hs j
  have hl := hlh j
  unfold cdist
  by_cases h1 : j = u
  · subst h1
    rw [arcS_self, arcS_self]
    rw [arcS_self] at hX hY2
    simp only [hn, ite_false] at hX hY2 hYc
    simp only [min_def]; split_ifs <;> linarith
  · simp only [h1, ite_false] at hY0c
    by_cases h2 : nx j = u
    · subst h2
      have s1 := arcS_self hi (nx j)
      have s2 := arcS_self lo (nx j)
      simp only [ite_true] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith
    · simp only [h2, ite_false] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith

theorem cdist_le_nx {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (u j : Fin s) :
    cdist lo hi u j ≤ cdist lo hi u (nx j) - lo j := by
  have hX := arcS_nx hi u j
  have hYc := arcS_compl lo (nx j) u
  have hY2 := arcS_nx lo u j
  have hY0c := arcS_compl lo j u
  have hjj := arcS_nx lo j j
  have hn := nx_ne_self hs j
  have hl := hlh j
  have s3 := arcS_self lo j
  unfold cdist
  by_cases h1 : j = u
  · subst h1
    rw [arcS_self, arcS_self]
    rw [arcS_self] at hX hY2
    simp only [hn, ite_false] at hX hY2 hYc
    simp only [min_def]; split_ifs <;> linarith
  · simp only [h1, ite_false] at hY0c
    by_cases h2 : nx j = u
    · subst h2
      have s1 := arcS_self hi (nx j)
      have s2 := arcS_self lo (nx j)
      simp only [hn, ite_true, ite_false] at hX hY2 hYc hjj hY0c
      simp only [min_def]; split_ifs <;> linarith
    · simp only [h2, ite_false] at hX hY2 hYc
      simp only [min_def]; split_ifs <;> linarith

theorem arcS_le_cdist {s : ℕ} (lo hi w : Fin s → ℤ) (hw : ∀ j, lo j ≤ w j ∧ w j ≤ hi j)
    (hsum : ∑ j, w j = 0) (u v : Fin s) : arcS w u v ≤ cdist lo hi u v := by
  unfold cdist
  have h1 := arcS_mono w hi (fun j => (hw j).2) u v
  have h2 := arcS_mono lo w (fun j => (hw j).1) v u
  have h3 : arcS w u v + arcS w v u = 0 := by
    rw [arcS_compl]; split_ifs <;> simp [hsum]
  exact le_min h1 (by linarith)

end K2640Source2638

namespace K2640Source2638

open Finset

def g2_d {s : ℕ} (k : ℕ) (hk : k < s) : Fin s × Fin s := (⟨k, hk⟩, ⟨s - 1 - k, by omega⟩)

def g2_P {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (t : ℕ) : ℤ :=
  ∑ j : Fin s, if kpos v j < t then w j else 0

def g2_Q {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (m : ℕ) : ℤ :=
  ∑ j : Fin s, if (j.val + s - a.val) % s < m then w j else 0

theorem g2_mod {s x : ℕ} (hx : x < 2 * s) : x % s = if x < s then x else x - s := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem g2_sum_eq {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) (I : Finset (Fin s × Fin s)) :
    ∑ h ∈ I, prof v w h = ∑ j, if g2_d (kpos v j) (kpos_lt v j) ∈ I then w j else 0 := by
  unfold prof
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_ite_eq I (g2_d (kpos v j) (kpos_lt v j)) (fun _ => w j)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have key : (h.1.val = kpos v j ∧ h.2.val = s - 1 - kpos v j) ↔
      g2_d (kpos v j) (kpos_lt v j) = h := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  by_cases hc : g2_d (kpos v j) (kpos_lt v j) = h
  · rw [ite_eq_left hc, ite_eq_left (key.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (key.mp h'))]

theorem g2_closed_prefix {s : ℕ} (I : Finset (Fin s × Fin s)) (hI : closedI I) :
    ∃ t ≤ s, ∀ k (hk : k < s), g2_d k hk ∈ I ↔ k < t := by
  classical
  have hex : ∃ k, ¬ (∃ hk : k < s, g2_d k hk ∈ I) := ⟨s, fun ⟨hk, _⟩ => by omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun ⟨hk, _⟩ => by omega), ?_⟩
  intro k hk
  constructor
  · intro hm
    by_contra hlt
    apply Nat.find_spec hex
    refine ⟨by omega, ?_⟩
    exact hI _ hm _ ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  · intro hlt
    obtain ⟨_, h⟩ := not_not.mp (Nat.find_min hex hlt)
    exact h

def g2_It (s t : ℕ) : Finset (Fin s × Fin s) :=
  univ.filter (fun h => h.1.val < t ∧ s - t ≤ h.2.val)

theorem g2_closed_It (s t : ℕ) : closedI (g2_It s t) := by
  intro h hh a ha
  obtain ⟨h1, h2⟩ := ha
  simp only [g2_It, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  rw [Fin.le_def] at h1 h2
  omega

theorem g2_mem_It {s t : ℕ} (ht : t ≤ s) (k : ℕ) (hk : k < s) : g2_d k hk ∈ g2_It s t ↔ k < t := by
  simp only [g2_It, g2_d, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem g2_key {s : ℕ} (v : Bool × Fin s) (w : Fin s → ℤ) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof v w h ≤ 0) ↔
      ∀ t ≤ s, g2_P v w t ≤ 0 := by
  constructor
  · intro h t ht
    have := h (g2_It s t) (g2_closed_It s t)
    rw [g2_sum_eq] at this
    have e : ∑ j, (if g2_d (kpos v j) (kpos_lt v j) ∈ g2_It s t then w j else 0) = g2_P v w t := by
      unfold g2_P
      refine sum_congr rfl (fun j _ => ?_)
      simp only [g2_mem_It ht]
    rwa [e] at this
  · intro h I hI
    obtain ⟨t, ht, hiff⟩ := g2_closed_prefix I hI
    rw [g2_sum_eq]
    have e : ∑ j, (if g2_d (kpos v j) (kpos_lt v j) ∈ I then w j else 0) = g2_P v w t := by
      unfold g2_P
      refine sum_congr rfl (fun j _ => ?_)
      simp only [hiff]
    rw [e]
    exact h t ht

theorem g2_arc_Q {s : ℕ} (a u : Fin s) (w : Fin s → ℤ) :
    arcS w a u = g2_Q a w ((u.val + s - a.val) % s) := by
  rfl

theorem g2_Q_s {s : ℕ} (a : Fin s) (w : Fin s → ℤ) : g2_Q a w s = ∑ j, w j := by
  unfold g2_Q
  refine sum_congr rfl (fun j _ => ?_)
  have := j.isLt
  rw [ite_eq_left (Nat.mod_lt _ (by omega))]

theorem g2_range {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (R : ℤ → Prop) (h0 : R (∑ j, w j)) :
    (∀ m ≤ s, R (g2_Q a w m)) ↔ ∀ u, R (arcS w a u) := by
  constructor
  · intro h u
    rw [g2_arc_Q]
    exact h _ (Nat.le_of_lt (Nat.mod_lt _ (by have := u.isLt; omega)))
  · intro h m hm
    rcases Nat.lt_or_ge m s with hlt | hge
    · have hs : 0 < s := by omega
      set u : Fin s := ⟨(m + a.val) % s, Nat.mod_lt _ hs⟩ with hu
      have hu' : u.val = (m + a.val) % s := rfl
      have ha := a.isLt
      have e : (u.val + s - a.val) % s = m := by
        rw [hu']
        have h1 := g2_mod (s := s) (x := m + a.val) (by omega)
        split_ifs at h1 with c1
        · rw [h1]
          have h2 := g2_mod (s := s) (x := m + a.val + s - a.val) (by omega)
          split_ifs at h2 with c2 <;> omega
        · rw [h1]
          have h2 := g2_mod (s := s) (x := m + a.val - s + s - a.val) (by omega)
          split_ifs at h2 with c2 <;> omega
      have := h u
      rwa [g2_arc_Q, e] at this
    · have : m = s := by omega
      subst this
      rw [g2_Q_s]
      exact h0

theorem g2_P_false {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (t : ℕ) : g2_P (false, a) w t = g2_Q a w t := by
  simp [g2_P, g2_Q, kpos]

theorem g2_P_true {s : ℕ} (b : Fin s) (w : Fin s → ℤ) (t : ℕ) :
    g2_P (true, b) w t = ∑ j, w j - g2_Q b w (s - t) := by
  unfold g2_P g2_Q
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  show (if s - 1 - (j.val + s - b.val) % s < t then w j else 0) =
    w j - (if (j.val + s - b.val) % s < s - t then w j else 0)
  have := Nat.mod_lt (j.val + s - b.val) (show 0 < s by have := j.isLt; omega)
  by_cases c : s - 1 - (j.val + s - b.val) % s < t
  · rw [ite_eq_left c, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right c, ite_eq_left (by omega)]
    ring

theorem prof_ideal_false {s : ℕ} (a : Fin s) (w : Fin s → ℤ) (hw : ∑ j, w j = 0) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof (false, a) w h ≤ 0) ↔
      ∀ u, arcS w a u ≤ 0 := by
  rw [g2_key, ← g2_range a w (fun x => x ≤ 0) (by simp [hw])]
  simp only [g2_P_false]

theorem prof_ideal_true {s : ℕ} (b : Fin s) (w : Fin s → ℤ) (hw : ∑ j, w j = 0) :
    (∀ I : Finset (Fin s × Fin s), closedI I → ∑ h ∈ I, prof (true, b) w h ≤ 0) ↔
      ∀ u, 0 ≤ arcS w b u := by
  rw [g2_key, ← g2_range b w (fun x => 0 ≤ x) (by simp [hw])]
  simp only [g2_P_true, hw, zero_sub, neg_nonpos]
  constructor
  · intro h m hm
    have := h (s - m) (by omega)
    rwa [show s - (s - m) = m by omega] at this
  · intro h t _
    exact h (s - t) (by omega)

end K2640Source2638

namespace K2640Source2638

open Finset

theorem g5_span_ge {s : ℕ} (lo hi : Fin s → ℤ) (u v : Fin s) :
    -(cdist lo hi u v) ≤ (spanS lo hi : ℤ) := by
  have h1 : (-(cdist lo hi u v)).toNat ≤
      Finset.univ.sup (fun v : Fin s => (-(cdist lo hi u v)).toNat) :=
    Finset.le_sup (f := fun v : Fin s => (-(cdist lo hi u v)).toNat) (Finset.mem_univ v)
  have h2 : Finset.univ.sup (fun v : Fin s => (-(cdist lo hi u v)).toNat) ≤ spanS lo hi :=
    Finset.le_sup (f := fun u : Fin s => Finset.univ.sup fun v : Fin s => (-(cdist lo hi u v)).toNat)
      (Finset.mem_univ u)
  have h3 : -(cdist lo hi u v) ≤ ((-(cdist lo hi u v)).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((-(cdist lo hi u v)).toNat : ℤ) ≤ (spanS lo hi : ℤ) := by exact_mod_cast h1.trans h2
  linarith

theorem g5_swing_ge {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) : arcS w u v ≤ (swingS w : ℤ) := by
  have h1 : (arcS w u v).toNat ≤ Finset.univ.sup (fun v : Fin s => (arcS w u v).toNat) :=
    Finset.le_sup (f := fun v : Fin s => (arcS w u v).toNat) (Finset.mem_univ v)
  have h2 : Finset.univ.sup (fun v : Fin s => (arcS w u v).toNat) ≤ swingS w :=
    Finset.le_sup (f := fun u : Fin s => Finset.univ.sup fun v : Fin s => (arcS w u v).toNat)
      (Finset.mem_univ u)
  have h3 : arcS w u v ≤ ((arcS w u v).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((arcS w u v).toNat : ℤ) ≤ (swingS w : ℤ) := by exact_mod_cast h1.trans h2
  linarith

theorem g5_swing_le {s : ℕ} (w : Fin s → ℤ) (R : ℤ) (hR : 0 ≤ R) (h : ∀ u v, arcS w u v ≤ R) :
    (swingS w : ℤ) ≤ R := by
  have : swingS w ≤ R.toNat := by
    apply Finset.sup_le
    intro u _
    apply Finset.sup_le
    intro v _
    exact Int.toNat_le_toNat (h u v)
  have h2 : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg hR
  have h3 : (swingS w : ℤ) ≤ ((R.toNat : ℕ) : ℤ) := by exact_mod_cast this
  linarith

theorem g5_compl {s : ℕ} (w : Fin s → ℤ) (hsum : ∑ j, w j = 0) (u v : Fin s) :
    arcS w v u = -arcS w u v := by
  have := arcS_compl w u v
  rw [hsum] at this
  split_ifs at this <;> linarith

theorem g5_part2 {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ)
    (hw : servesS lo hi A B w) : spanS lo hi ≤ swingS w := by
  obtain ⟨hb, hsum, -, -⟩ := hw
  apply Finset.sup_le
  intro u _
  apply Finset.sup_le
  intro v _
  rw [Int.toNat_le]
  have h1 := arcS_le_cdist lo hi w hb hsum u v
  have h2 := g5_compl w hsum u v
  have h3 := g5_swing_ge w v u
  linarith

theorem g5_part1 {s : ℕ} (lo hi : Fin s → ℤ) (A B : Finset (Fin s)) (w : Fin s → ℤ)
    (hw : servesS lo hi A B w) : critS lo hi A B := by
  have hspan := g5_part2 lo hi A B w hw
  obtain ⟨hb, hsum, hA, hB⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro a ha u
    have h1 := arcS_le_cdist lo hi w hb hsum u a
    have h2 := g5_compl w hsum a u
    have h3 := hA a ha u
    linarith
  · intro b hb' v
    have h1 := arcS_le_cdist lo hi w hb hsum b v
    have h3 := hB b hb' v
    linarith
  · intro a ha b hb'
    have h1 := arcS_le_cdist lo hi w hb hsum b a
    have h2 : (swingS w : ℤ) ≤ arcS w b a := by
      apply g5_swing_le w _ (hB b hb' a)
      intro u v
      have e1 := arcS_shift w hsum b u v
      have e2 := arcS_shift w hsum b a v
      have e3 := hA a ha v
      have e4 := hB b hb' u
      linarith
    have h3 : (spanS lo hi : ℤ) ≤ (swingS w : ℤ) := by exact_mod_cast hspan
    linarith

theorem g5_heights {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (A B : Finset (Fin s))
    (hc : critS lo hi A B) :
    ∃ H : Fin s → ℤ, (∀ v, 0 ≤ H v) ∧ (∀ v, H v ≤ (spanS lo hi : ℤ)) ∧ (∀ b ∈ B, H b ≤ 0) ∧
      (∀ a ∈ A, (spanS lo hi : ℤ) ≤ H a) ∧ (∀ j, H (nx j) ≤ H j + hi j) ∧
      (∀ j, H j ≤ H (nx j) - lo j) := by
  obtain ⟨hcA, hcB, hcAB⟩ := hc
  set R : ℤ := (spanS lo hi : ℤ) with hRdef
  have hR0 : (0 : ℤ) ≤ R := Nat.cast_nonneg _
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c : Fin s → ℤ := fun u => if u ∈ B then 0 else R
  have hcR : ∀ u, c u ≤ R := by
    intro u
    by_cases hu : u ∈ B
    · simp [c, hu, hR0]
    · simp [c, hu]
  let H : Fin s → ℤ := fun v => Finset.univ.inf' hne (fun u => c u + cdist lo hi u v)
  have hHle : ∀ u v, H v ≤ c u + cdist lo hi u v := fun u v =>
    Finset.inf'_le (fun u => c u + cdist lo hi u v) (Finset.mem_univ u)
  have hHex : ∀ v, ∃ u, H v = c u + cdist lo hi u v := by
    intro v
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' hne (fun u => c u + cdist lo hi u v)
    exact ⟨u, hu⟩
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    apply Finset.le_inf'
    intro u _
    by_cases hu : u ∈ B
    · have := hcB u hu v
      simp only [c, hu, ite_true]
      linarith
    · have := g5_span_ge lo hi u v
      simp only [c, hu, ite_false]
      linarith
  · intro v
    have := hHle v v
    rw [cdist_self] at this
    have := hcR v
    linarith
  · intro b hb
    have := hHle b b
    rw [cdist_self] at this
    simpa [c, hb] using this
  · intro a ha
    apply Finset.le_inf'
    intro u _
    by_cases hu : u ∈ B
    · have := hcAB a ha u hu
      simp only [c, hu, ite_true]
      linarith
    · have := hcA a ha u
      simp only [c, hu, ite_false]
      linarith
  · intro j
    obtain ⟨u, hu⟩ := hHex j
    have h1 := hHle u (nx j)
    have h2 := cdist_nx_le hs lo hi hlh hlo hhi u j
    linarith
  · intro j
    obtain ⟨u, hu⟩ := hHex (nx j)
    have h1 := hHle u j
    have h2 := cdist_le_nx hs lo hi hlh hlo hhi u j
    linarith

theorem core_thm {s : ℕ} (hs : 2 ≤ s) (lo hi : Fin s → ℤ) (hlh : ∀ j, lo j ≤ hi j)
    (hlo : ∑ j, lo j ≤ 0) (hhi : 0 ≤ ∑ j, hi j) (A B : Finset (Fin s)) :
    ((∃ w, servesS lo hi A B w) ↔ critS lo hi A B) ∧
      (∀ w, servesS lo hi A B w → spanS lo hi ≤ swingS w) ∧
      (critS lo hi A B → ∃ w, servesS lo hi A B w ∧ swingS w = spanS lo hi) := by
  have p3 : critS lo hi A B → ∃ w, servesS lo hi A B w ∧ swingS w = spanS lo hi := by
    intro hc
    obtain ⟨H, h0, hR, hBz, hAR, hd1, hd2⟩ := g5_heights hs lo hi hlh hlo hhi A B hc
    have hR0 : (0 : ℤ) ≤ (spanS lo hi : ℤ) := Nat.cast_nonneg _
    have hw : servesS lo hi A B (fun j => H (nx j) - H j) := by
      refine ⟨?_, sum_tele H, ?_, ?_⟩
      · intro j
        constructor
        · have := hd2 j; linarith
        · have := hd1 j; linarith
      · intro a ha u
        rw [arcS_tele]
        have := hR u
        have := hAR a ha
        linarith
      · intro b hb u
        rw [arcS_tele]
        have := h0 u
        have := hBz b hb
        linarith
    refine ⟨_, hw, ?_⟩
    apply le_antisymm _ (g5_part2 lo hi A B _ hw)
    have : (swingS (fun j => H (nx j) - H j) : ℤ) ≤ (spanS lo hi : ℤ) := by
      apply g5_swing_le _ _ hR0
      intro u v
      rw [arcS_tele]
      have := hR v
      have := h0 u
      linarith
    exact_mod_cast this
  refine ⟨⟨?_, ?_⟩, fun w hw => g5_part2 lo hi A B w hw, p3⟩
  · rintro ⟨w, hw⟩
    exact g5_part1 lo hi A B w hw
  · intro hc
    obtain ⟨w, hw, -⟩ := p3 hc
    exact ⟨w, hw⟩

end K2640Source2638

open K2640Source2638 in
theorem K2640Source2638_main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 3 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let J := Fin s
  let W := J → ℤ
  let layout := Bool × J
  let answers := fun (v : layout) (w : W) => fits (fun h =>
    ∑ j : J,
      let r := (j.val + s - v.2.val) % s
      let k := if v.1 then s-1-r else r
      if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)
  let arc := fun (w : W) (u v : J) => ∑ j : J,
    if (j.val+s-u.val) % s < (v.val+s-u.val) % s then w j else 0
  ∀ lo hi : W, (∀ j, lo j ≤ hi j ∧ 3*(lo j).natAbs ≤ 2*l ∧ 3*(hi j).natAbs ≤ 2*l) →
    (∑ j, lo j) ≤ 0 → 0 ≤ (∑ j, hi j) →
    let dist := fun u v => min (arc hi u v) (-arc lo v u)
    let span := (Finset.univ.sup fun u : J => Finset.univ.sup fun v : J => (-(dist u v)).toNat)
    let swing := fun (w : W) => Finset.univ.sup fun u : J =>
      Finset.univ.sup fun v : J => (arc w u v).toNat
    ∀ A B : Finset J,
      let serves := fun (w : W) => (∀ j, lo j ≤ w j ∧ w j ≤ hi j) ∧ (∑ j, w j) = 0 ∧
        (∀ a ∈ A, answers (false,a) w) ∧ ∀ b' ∈ B, answers (true,b') w
      let criterion := (∀ a ∈ A, ∀ u, 0 ≤ dist u a) ∧ (∀ b' ∈ B, ∀ v, 0 ≤ dist b' v) ∧
        ∀ a ∈ A, ∀ b' ∈ B, (span : ℤ) ≤ dist b' a
      ((∃ w, serves w) ↔ criterion) ∧
        (∀ w, serves w → span ≤ swing w) ∧
        (criterion → ∃ w, serves w ∧ swing w = span)) := by
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J W layout answers arc lo hi hbd hlo hhi
    dist span swing A B serves criterion
  have key := MeshCriterion s b l (by omega) hb hl
  have harc : ∀ (w : W) (u v : J), arc w u v = arcS w u v := by
    intro w u v
    simp only [arc, arcS]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (j.val + s - u.val) % s < (v.val + s - u.val) % s <;> simp [h]
  have hans : ∀ (v : layout) (w : W), answers v w ↔ fits (prof v w) := by
    intro v w
    simp only [answers]
    apply Iff.of_eq
    congr 1
    funext h
    simp only [prof, kpos]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : v.1 = true <;> simp only [hv]
  have hfits : ∀ (v : layout) (w : W), fits (prof v w) ↔
      ((∑ h : F, prof v w h) = 0 ∧ (∀ h : F, 3 * (prof v w h).natAbs ≤ 2 * l) ∧
        ∀ I : Finset F, closedI I → (∑ h ∈ I, prof v w h) ≤ 0) := by
    intro v w
    exact key (prof v w) (prof_sep v w)
  have hfalse : ∀ (a : J) (w : W), answers (false, a) w ↔
      ((∑ j, w j) = 0 ∧ (∀ j, 3 * (w j).natAbs ≤ 2 * l) ∧ ∀ u, arcS w a u ≤ 0) := by
    intro a w
    rw [hans, hfits, prof_sum, prof_bound]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_false a w h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_false a w h1).2 h3⟩
  have htrue : ∀ (a : J) (w : W), answers (true, a) w ↔
      ((∑ j, w j) = 0 ∧ (∀ j, 3 * (w j).natAbs ≤ 2 * l) ∧ ∀ u, 0 ≤ arcS w a u) := by
    intro a w
    rw [hans, hfits, prof_sum, prof_bound]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_true a w h1).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (prof_ideal_true a w h1).2 h3⟩
  have hdist : ∀ u v : J, dist u v = cdist lo hi u v := by
    intro u v
    simp only [dist, cdist, harc]
  have hspan : span = spanS lo hi := by
    simp only [span, spanS, hdist]
    rfl
  have hswing : ∀ w : W, swing w = swingS w := by
    intro w
    simp only [swing, swingS, harc]
    rfl
  have hserves : ∀ w : W, serves w ↔ servesS lo hi A B w := by
    intro w
    simp only [serves, servesS]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun a ha => ((hfalse a w).1 (h3 a ha)).2.2,
        fun b' hb' => ((htrue b' w).1 (h4 b' hb')).2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hB : ∀ j, 3 * (w j).natAbs ≤ 2 * l := by
        intro j
        have := hbd j
        have := h1 j
        omega
      exact ⟨h1, h2, fun a ha => (hfalse a w).2 ⟨h2, hB, h3 a ha⟩,
        fun b' hb' => (htrue b' w).2 ⟨h2, hB, h4 b' hb'⟩⟩
  have hcrit : criterion ↔ critS lo hi A B := by
    simp only [criterion, critS, hdist, hspan]
    exact Iff.rfl
  rw [hcrit, hspan]
  simp only [hserves, hswing]
  exact core_thm (by omega) lo hi (fun j => (hbd j).1) hlo hhi A B

namespace K2640
def Local {C W : Type} (allowed : W → Prop) (answer : C → W → Prop) (R : C → Prop) (bad : Prop) : Prop :=
  (∃ w0 w1, allowed w0 ∧ allowed w1 ∧
    (∀ c, R c ↔ answer c w0 ∨ answer c w1) ∧ (¬bad → w0 = w1)) ∧
  (∃ c0 c1, R c0 ∧ R c1 ∧
    (bad → ∀ w, allowed w → (∀ c, answer c w → R c) → answer c0 w → answer c1 w → False))
end K2640

namespace K2640
private def bit {m : ℕ} (S : Finset (Fin m)) (x : S → Bool) (i : Fin m) : Bool :=
  if hi : i ∈ S then x ⟨i,hi⟩ else false

theorem tensor {m : ℕ} {C W : Fin m → Type} (allow : (i : Fin m) → W i → Prop)
    (ans : (i : Fin m) → C i → W i → Prop) (R : (i : Fin m) → C i → Prop)
    (bad : Fin m → Prop) [DecidablePred bad]
    (h : ∀ i, Local (allow i) (ans i) (R i) (bad i)) (q : ℕ) :
    (∃ f : Fin q → (i : Fin m) → W i, (∀ j i, allow i (f j i)) ∧
      ∀ c : (i : Fin m) → C i, (∀ i, R i (c i)) ↔ ∃ j, ∀ i, ans i (c i) (f j i)) ↔
    2 ^ (Finset.univ.filter bad).card ≤ q := by
  classical
  let S := Finset.univ.filter bad
  let B := ↥S → Bool
  have hc : Fintype.card B = 2 ^ S.card := by simp [B]
  constructor
  · rintro ⟨f, hf, cover⟩
    choose c0 c1 h0 h1 hsep using fun i => (h i).2
    let row (x : B) (i : Fin m) : C i := if bit S x i then c1 i else c0 i
    have hr (x : B) : ∀ i, R i (row x i) := by
      intro i
      change R i (if bit S x i then c1 i else c0 i)
      split <;> first | exact h1 i | exact h0 i
    choose sel hsel using fun x : B => (cover (row x)).mp (hr x)
    have hsafe (x : B) (i : Fin m) (c : C i) (hx : ans i c (f (sel x) i)) : R i c := by
      let row' := Function.update (row x) i c
      have hall : ∀ j, ans j (row' j) (f (sel x) j) := by
        intro j
        by_cases e : j = i
        · subst j; simpa [row'] using hx
        · simpa [row', Function.update_of_ne e] using hsel x j
      simpa [row'] using (cover row').mpr ⟨sel x,hall⟩ i
    have hinj : Function.Injective sel := by
      intro x y eq
      funext i
      have hib : bad i.val := (Finset.mem_filter.mp i.property).2
      have hx := hsel x i.val
      have hy := hsel y i.val
      rw [← eq] at hy
      have sep := hsep i.val hib (f (sel x) i.val) (hf (sel x) i.val) (hsafe x i.val)
      cases hxv : x i <;> cases hyv : y i <;> try rfl
      · exfalso
        exact sep (by simpa [row,bit,i.property,hxv] using hx) (by simpa [row,bit,i.property,hyv] using hy)
      · exfalso
        exact sep (by simpa [row,bit,i.property,hyv] using hy) (by simpa [row,bit,i.property,hxv] using hx)
    simpa [hc, S] using Fintype.card_le_of_injective sel hinj
  · intro hq
    choose w0 w1 hw0 hw1 hunion heq using fun i => (h i).1
    let pick (x : B) (i : Fin m) : W i := if bit S x i then w1 i else w0 i
    have hpc (x : B) (i : Fin m) : allow i (pick x i) := by
      dsimp only [pick]
      split <;> first | exact hw1 i | exact hw0 i
    have hcq : Fintype.card B ≤ Fintype.card (Fin q) := by simpa [hc,S] using hq
    let emb := (Function.Embedding.nonempty_of_card_le hcq).some
    letI : Nonempty B := ⟨fun _ => false⟩
    let ret := Function.invFun emb
    have hl : Function.LeftInverse ret emb := Function.leftInverse_invFun emb.injective
    refine ⟨fun j => pick (ret j), fun j i => hpc _ _, ?_⟩
    intro c
    constructor
    · intro hr
      let x (i : S) : Bool := decide (ans i.val (c i.val) (w1 i.val))
      refine ⟨emb x, ?_⟩
      intro i
      change ans i (c i) (pick (ret (emb x)) i)
      rw [hl]
      rcases (hunion i (c i)).mp (hr i) with hz | hz
      · by_cases hi : i ∈ S
        · by_cases h1 : ans i (c i) (w1 i) <;> simp [pick,bit,hi,x,h1,hz]
        · simpa [pick,bit,hi] using hz
      · by_cases hi : i ∈ S
        · simpa [pick,bit,hi,x,hz] using hz
        · have hn : ¬bad i := by simpa [S] using hi
          simpa [pick,bit,hi,heq i hn] using hz
    · rintro ⟨j,hj⟩ i
      apply (hunion i (c i)).mpr
      have hh := hj i
      change ans i (c i) (pick (ret j) i) at hh
      dsimp only [pick] at hh
      split at hh
      · exact Or.inr hh
      · exact Or.inl hh
end K2640

namespace K2640
namespace Scalar
variable {n : ℕ} {W : Type} 
abbrev J (n : ℕ) := Fin n
def Good (T S : Finset (Fin n)) (c : Bool × Fin n) : Prop :=
  if c.1 then c.2 ∈ S else c.2 ∈ T
def Adj (A B : Finset (Fin n)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, (a.val+1)%n=b.val ∨ (b.val+1)%n=a.val
def Hard (T S : Finset (Fin n)) (l : ℕ) : Prop :=
  ((∃a, a ∈ T ∧ a ∈ S) ∧ ¬(∀a, a ∈ T ∧ a ∈ S)) ∨
  (l=2 ∧ (∃x, x ∉ T ∧ x ∉ S) ∧ Adj T S)
def Clash (T S : Finset (Fin n)) (d : Fin n → Fin n → ℤ) (r : ℤ) : Prop :=
  ∃ a ∈ T, ∃ b ∈ S, d b a < r
def Serves (ok : W → Prop) (ans : Bool × Fin n → W → Prop) (T S : Finset (Fin n))
    (d : Fin n → Fin n → ℤ) (r : ℤ) : Prop :=
  ∀ A B : Finset (Fin n),
    (∃ w, ok w ∧ (∀ a ∈ A, ans (false,a) w) ∧ ∀ b ∈ B, ans (true,b) w) ↔
    A ⊆ T ∧ B ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ B, r ≤ d b a
def Patterns (ans : Bool × Fin n → W → Prop) (l : ℕ) : Prop :=
  ∀ A B : Finset (Fin n),
    (∃ w, ∀ c, (ans (false,c) w ↔ c ∈ A) ∧ (ans (true,c) w ↔ c ∈ B)) ↔
    (A=Finset.univ ∧ B=Finset.univ) ∨ (A=∅ ∧ B=∅) ∨
    (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (l ≠ 2 ∨ A ∪ B=Finset.univ ∨ ¬Adj A B))

theorem safe_of_ok {ok : W → Prop} {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ}
    (h : Serves ok ans T S d r) {w : W} (hw : ok w) (c : Bool × Fin n) :
    ans c w → Good T S c := by
  classical
  rcases c with ⟨b,j⟩
  cases b
  · intro ha
    exact ((h {j} ∅).mp ⟨w,hw,by simpa using ha,by simp⟩).1 (by simp)
  · intro ha
    exact ((h ∅ {j}).mp ⟨w,hw,by simp,by simpa using ha⟩).2.1 (by simp)

theorem two {ok : W → Prop} {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ}
    (h : Serves ok ans T S d r) :
    ∃ w z, ok w ∧ ok z ∧ ∀ c, Good T S c ↔ ans c w ∨ ans c z := by
  classical
  obtain ⟨w, hw, hT, _⟩ := (h T ∅).mpr (by simp)
  obtain ⟨z, hz, _, hS⟩ := (h ∅ S).mpr (by simp)
  refine ⟨w,z,hw,hz,?_⟩
  intro c
  constructor
  · rcases c with ⟨b,j⟩; cases b
    · exact fun hc => Or.inl (hT j hc)
    · exact fun hc => Or.inr (hS j hc)
  · exact fun hc => hc.elim (safe_of_ok h hw c) (safe_of_ok h hz c)

theorem same_of_noClash {ok : W → Prop} {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ}
    (h : Serves ok ans T S d r) (hn : ¬ Clash T S d r) :
    ∃ w, ok w ∧ ∀ c, Good T S c ↔ ans c w := by
  classical
  obtain ⟨w,hw,ha,hb⟩ := (h T S).mpr ⟨fun _ h => h,fun _ h => h,
    fun a ha b hb => le_of_not_gt (fun hc => hn ⟨a,ha,b,hb,hc⟩)⟩
  refine ⟨w,hw, fun c => ⟨?_, safe_of_ok h hw c⟩⟩
  rcases c with ⟨t,j⟩
  cases t
  · exact ha j
  · exact hb j

theorem clash_pair {ok : W → Prop} {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ}
    (h : Serves ok ans T S d r) (hc : Clash T S d r) :
    ∃ c e, Good T S c ∧ Good T S e ∧
      ∀ w, ok w → ans c w → ans e w → False := by
  classical
  obtain ⟨a,ha,b,hb,hlt⟩ := hc
  refine ⟨(false,a),(true,b),ha,hb,?_⟩
  intro w hw h1 h2
  have hle := ((h {a} {b}).mp ⟨w,hw,by simpa using h1,by simpa using h2⟩).2.2 a (by simp) b (by simp)
  exact (not_lt_of_ge hle) hlt

theorem same_of_noHard {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {l : ℕ} (h : Patterns ans l) (hT : T.Nonempty)
    (hS : S.Nonempty) (hn : ¬ Hard T S l) :
    ∃ w, ∀ c, Good T S c ↔ ans c w := by
  classical
  obtain ⟨w,hw⟩ : ∃ w, ∀ c, (ans (false,c) w ↔ c ∈ T) ∧ (ans (true,c) w ↔ c ∈ S) := by
    apply (h T S).mpr
    by_cases hi : ∃a, a ∈ T ∧ a ∈ S
    · have hall : ∀a, a ∈ T ∧ a ∈ S := Classical.byContradiction (fun hv => hn (Or.inl ⟨hi,hv⟩))
      exact Or.inl ⟨Finset.eq_univ_of_forall fun a => (hall a).1,
        Finset.eq_univ_of_forall fun a => (hall a).2⟩
    · right; right
      refine ⟨hT,hS,Finset.disjoint_left.mpr (fun _ ha hb => hi ⟨_,ha,hb⟩),?_⟩
      by_cases hl : l=2
      · by_cases hu : T ∪ S = Finset.univ
        · exact Or.inr (Or.inl hu)
        · refine Or.inr (Or.inr (fun ha => hn (Or.inr ⟨hl,?_,ha⟩)))
          by_contra! hh
          apply hu (Finset.eq_univ_of_forall (fun a => by
            by_cases ha : a ∈ T
            · exact Finset.mem_union_left _ ha
            · exact Finset.mem_union_right _ (hh a ha)))
      · exact Or.inl hl
  refine ⟨w,fun c => ?_⟩
  rcases c with ⟨t,j⟩
  cases t
  · exact (hw j).1.symm
  · exact (hw j).2.symm

theorem hard_pair {ans : Bool × Fin n → W → Prop}
    {T S : Finset (Fin n)} {l : ℕ} (h : Patterns ans l) (hh : Hard T S l) :
    ∃ c e, Good T S c ∧ Good T S e ∧
      ∀ w, (∀ t, ans t w → Good T S t) → ans c w → ans e w → False := by
  classical
  have pair : ∀ a ∈ T, ∀ b ∈ S,
      (((a=b) ∧ ¬ (∀ j, j ∈ T ∧ j ∈ S)) ∨
       (l=2 ∧ (∃x, x ∉ T ∧ x ∉ S) ∧ ((a.val+1)%n=b.val ∨ (b.val+1)%n=a.val))) →
      ∀ w, (∀ t, ans t w → Good T S t) →
        ans (false,a) w → ans (true,b) w → False := by
    intro a _ b _ hcase w hsafe ha hb
    let A := Finset.univ.filter fun j : Fin n => ans (false,j) w
    let B := Finset.univ.filter fun j : Fin n => ans (true,j) w
    have hA (j) : ans (false,j) w ↔ j ∈ A := by simp [A]
    have hB (j) : ans (true,j) w ↔ j ∈ B := by simp [B]
    have hAT {j} (ha : j ∈ A) : j ∈ T := hsafe (false,j) ((hA _).mpr ha)
    have hBS {j} (hb : j ∈ B) : j ∈ S := hsafe (true,j) ((hB _).mpr hb)
    have h1 := (hA _).mp ha
    have h2 := (hB _).mp hb
    obtain hall | hempty | hord := (h A B).mp ⟨w,fun j => ⟨hA j,hB j⟩⟩
    · have hfull (j : Fin n) : j ∈ T ∧ j ∈ S :=
        ⟨hAT (hall.1 ▸ Finset.mem_univ j),hBS (hall.2 ▸ Finset.mem_univ j)⟩
      rcases hcase with hh | ⟨_,⟨x,hx,_⟩,_⟩
      · exact hh.2 hfull
      · exact hx (hfull x).1
    · simpa [hempty.1] using h1
    · rcases hcase with ⟨he,_⟩ | ⟨hl,⟨x,hxt,hxs⟩,hadj⟩
      · exact (Finset.disjoint_left.mp hord.2.2.1 h1) (he ▸ h2)
      · rcases hord.2.2.2 with hne | hu | hna
        · exact hne hl
        · have hx : x ∈ A ∪ B := hu ▸ Finset.mem_univ x
          exact (Finset.mem_union.mp hx).elim (fun hx => hxt (hAT hx)) (fun hx => hxs (hBS hx))
        · exact hna ⟨a,h1,b,h2,hadj⟩
  rcases hh with ⟨⟨j,hj1,hj2⟩, hn⟩ | ⟨hl,ho,a,ha,b,hb,he⟩
  · exact ⟨(false,j),(true,j),hj1,hj2,pair j hj1 j hj2 (Or.inl ⟨rfl,hn⟩)⟩
  · exact ⟨(false,a),(true,b),ha,hb,pair a ha b hb (Or.inr ⟨hl,ho,he⟩)⟩


theorem pack {ans : Bool × Fin n → W → Prop} {allowed : W → Prop}
    {T S : Finset (Fin n)} {bad : Prop} (hT : T.Nonempty)
    (h2 : ∃ w z, allowed w ∧ allowed z ∧ ∀ c, Good T S c ↔ ans c w ∨ ans c z)
    (h1 : ¬bad → ∃ w, allowed w ∧ ∀ c, Good T S c ↔ ans c w)
    (hsep : bad → ∃ c e, Good T S c ∧ Good T S e ∧
      ∀ w, allowed w → (∀ t, ans t w → Good T S t) → ans c w → ans e w → False) :
    Local allowed ans (Good T S) bad := by
  classical
  by_cases hb : bad
  · obtain ⟨w,z,hw,hz,h⟩ := h2
    obtain ⟨c,e,hc,he,hs⟩ := hsep hb
    exact ⟨⟨w,z,hw,hz,h,fun hn => (hn hb).elim⟩,
      ⟨c,e,hc,he,fun _ => hs⟩⟩
  · obtain ⟨w,hw,h⟩ := h1 hb
    obtain ⟨j,hj⟩ := hT
    exact ⟨⟨w,w,hw,hw,fun c => by simpa only [or_self] using h c,fun _ => rfl⟩,
      ⟨(false,j),(false,j),hj,hj,fun hc => (hb hc).elim⟩⟩

theorem menu {ans : Bool × Fin n → W → Prop} {ok allowed : W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ}
    (h : Serves ok ans T S d r) (hT : T.Nonempty)
    (lift : ∀ w, ok w → allowed w)
    (tight : ∀ w, allowed w → ∀ c, ans c w → ok w) :
    Local allowed ans (Good T S) (Clash T S d r) := by
  apply pack hT
  · obtain ⟨w,z,hw,hz,he⟩ := two h
    exact ⟨w,z,lift w hw,lift z hz,he⟩
  · intro hn
    obtain ⟨w,hw,he⟩ := same_of_noClash h hn
    exact ⟨w,lift w hw,he⟩
  · intro hb
    obtain ⟨c,e,hc,he,hs⟩ := clash_pair h hb
    exact ⟨c,e,hc,he,fun w hw _ ha => hs w (tight w hw c ha) ha⟩

theorem free {ans : Bool × Fin n → W → Prop} {ok : W → Prop}
    {T S : Finset (Fin n)} {d : Fin n → Fin n → ℤ} {r : ℤ} {l : ℕ}
    (h : Serves ok ans T S d r) (hT : T.Nonempty) (hS : S.Nonempty)
    (hr : Patterns ans l) : Local (fun _ => True) ans (Good T S) (Hard T S l) := by
  apply pack hT
  · obtain ⟨w,z,_,_,he⟩ := two h
    exact ⟨w,z,trivial,trivial,he⟩
  · intro hn
    obtain ⟨w,hw⟩ := same_of_noHard hr hT hS hn
    exact ⟨w,trivial,hw⟩
  · intro hb
    obtain ⟨c,e,hc,he,hs⟩ := hard_pair hr hb
    exact ⟨c,e,hc,he,fun w _ => hs w⟩

noncomputable def RawJump (A B : Finset (Fin n)) (j : Fin n) : ℤ := by
  classical
  let gap : ℤ := if A ∪ B = Finset.univ then 1 else 2
  let ht := fun j : Fin n => if j ∈ A then gap else if j ∈ B then (0:ℤ) else 1
  exact ∑ k : Fin n, if k.val = (j.val+1)%n then ht k - ht j else 0

theorem jump_iff (hn : 0 < n) {l : ℕ} (hl : 2 ≤ l) (A B : Finset (Fin n))
    (hd : Disjoint A B) :
    (∀ j, 3*(RawJump A B j).natAbs ≤ 2*l) ↔
      (l ≠ 2 ∨ A ∪ B = Finset.univ ∨ ¬Adj A B) := by
  classical
  let succ (j : Fin n) : Fin n := ⟨(j.val+1)%n,Nat.mod_lt _ hn⟩
  let ht := fun j : Fin n => if j ∈ A then (if A ∪ B = Finset.univ then (1:ℤ) else 2) else if j ∈ B then 0 else 1
  have jump (j : Fin n) : RawJump A B j = ht (succ j) - ht j := by
    unfold RawJump
    change (∑ k : Fin n, if k.val = (j.val+1)%n then ht k - ht j else 0) = _
    rw [Finset.sum_eq_single (succ j)]
    · simp [succ]
    · intro k _ hk
      exact if_neg (fun e => hk (Fin.ext e))
    · simp
  constructor
  · intro h
    by_cases hl2 : l=2
    · by_cases hu : A ∪ B = Finset.univ
      · exact Or.inr (Or.inl hu)
      · refine Or.inr (Or.inr ?_)
        rintro ⟨a,ha,b,hb,he|he⟩
        · have eq : succ a = b := Fin.ext he
          have hc := h a
          rw [jump a,eq] at hc
          have hb' : b ∉ A := fun hv => Finset.disjoint_left.mp hd hv hb
          simp [ht,ha,hb,hb',hu,hl2] at hc
        · have eq : succ b = a := Fin.ext he
          have hc := h b
          rw [jump b,eq] at hc
          have hb' : b ∉ A := fun hv => Finset.disjoint_left.mp hd hv hb
          simp [ht,ha,hb,hb',hu,hl2] at hc
    · exact Or.inl hl2
  · intro h j
    rw [jump]
    by_cases u : A ∪ B = Finset.univ
    · by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
        by_cases sa : succ j ∈ A <;> by_cases sb : succ j ∈ B <;>
        simp [ht,ja,jb,sa,sb,u] <;> omega
    · by_cases hl2 : l = 2
      · have hna : ¬Adj A B := h.elim (fun hn => False.elim (hn hl2)) (fun hd => hd.resolve_left u)
        have h1 : ¬ (j ∈ A ∧ succ j ∈ B) := fun h => hna ⟨j,h.1,succ j,h.2,Or.inl rfl⟩
        have h2 : ¬ (succ j ∈ A ∧ j ∈ B) := fun h => hna ⟨succ j,h.1,j,h.2,Or.inr rfl⟩
        by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
          by_cases sa : succ j ∈ A <;> by_cases sb : succ j ∈ B <;>
          simp_all [ht]
      · have hl3 : 3 ≤ l := by omega
        by_cases ja : j ∈ A <;> by_cases jb : j ∈ B <;>
          by_cases sa : succ j ∈ A <;> by_cases sb : succ j ∈ B <;>
          simp [ht,ja,jb,sa,sb,u] <;> omega

theorem patterns_of_raw {ans : Bool × Fin n → W → Prop} {l : ℕ} (hn : 0 < n) (hl : 2 ≤ l)
    (h : ∀ A B : Finset (Fin n),
      (Nonempty {w : W // ∀ c, (ans (false,c) w ↔ c ∈ A) ∧ (ans (true,c) w ↔ c ∈ B)}) ↔
      (A=Finset.univ ∧ B=Finset.univ) ∨ (A=∅ ∧ B=∅) ∨
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ j, 3*(RawJump A B j).natAbs ≤ 2*l)) :
    Patterns ans l := by
  intro A B
  rw [← nonempty_subtype]
  rw [h]
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro hd
  exact jump_iff hn hl A B hd

end Scalar
end K2640

namespace K2640Row
noncomputable def ans {s : ℕ} (b l : ℕ) : (Bool × Fin s) → (Fin s → ℤ) → Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let J := Fin s
  let W := J → ℤ
  let layout := Bool × J
  let answers := fun (v : layout) (w : W) => fits (fun h =>
    ∑ j : J,
      let r := (j.val + s - v.2.val) % s
      let k := if v.1 then s-1-r else r
      if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)
  answers
end K2640Row

namespace K2640
namespace Extrema
open Finset MeshCriterion MeshCriterion.General
open MeshCriterion.Queries
def field {n : ℕ} (v : Bool × Fin n) (w : Fin n → ℤ) (h : Cell n) : ℤ :=
  ∑ j : Fin n,
    let r := (j.val+n-v.2.val)%n
    let k := if v.1 then n-1-r else r
    if h.1.val=k ∧ h.2.val=n-1-k then w j else 0
def answer {n : ℕ} (b l : ℕ) (v : Bool × Fin n) (w : Fin n → ℤ) :=
  possible b l (field v w)
theorem row_eq {n b l : ℕ} (v : Bool × Fin n) (w : Fin n → ℤ) :
    K2640Row.ans b l v w = answer b l v w := by
  classical
  unfold K2640Row.ans
  have stepEq : (fun (a c : Fin 3) => @ite Int ((a.val+1)%3=c.val) (Classical.propDecidable _) 1 (-1)) = MeshCriterion.step := by
    funext a c
    unfold MeshCriterion.step
    split_ifs <;> rfl
  rw [stepEq]
  unfold answer
  change possible b l _ = possible b l _
  congr 1
  funext h
  unfold field
  apply sum_congr rfl
  intro j _
  rcases v with ⟨t,c⟩
  cases t <;> dsimp only <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> rfl

lemma formula {n b l : ℕ} (hl : 2≤l) (v : Bool × Fin n) (w : Fin n→ℤ) :
    answer b l v w ↔ (∑ j, w j)=0 ∧ (∀ j, 3*(w j).natAbs ≤ 2*l) ∧
      ∀ e, if v.1 then K2640Source2613.pre w v.2 ≤ K2640Source2613.pre w e
           else K2640Source2613.pre w e ≤ K2640Source2613.pre w v.2 := by
  rw [← K2640Source2613.geometry (b:=b) hl v.1 v.2 w]
  apply iff_of_eq
  unfold answer
  congr 1
  funext h
  unfold placed field
  apply sum_congr rfl
  intro j _
  have eq : K2640Source2613.pos v.1 v.2 j = h ↔
      h.1.val=(K2640Source2613.pos v.1 v.2 j).1.val ∧
      h.2.val=(K2640Source2613.pos v.1 v.2 j).2.val := by
    simp [Prod.ext_iff,Fin.ext_iff,eq_comm]
  simp only [eq]
  rfl

theorem both {n b l : ℕ} (hn : 0 < n) (hl : 2 ≤ l) (w : Fin n → ℤ)
    (hz : (∑ j, w j) = 0) (hc : ∀ j, 3*(w j).natAbs ≤ 2*l) :
    (∃ a, answer b l (false,a) w) ∧ (∃ b', answer b l (true,b') w) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,_,hx⟩ := (univ : Finset (Fin n)).exists_max_image (K2640Source2613.pre w) univ_nonempty
  obtain ⟨y,_,hy⟩ := (univ : Finset (Fin n)).exists_min_image (K2640Source2613.pre w) univ_nonempty
  exact ⟨⟨x,(formula hl (false,x) w).mpr ⟨hz,hc,fun j => hx j (mem_univ j)⟩⟩,
    ⟨y,(formula hl (true,y) w).mpr ⟨hz,hc,fun j => hy j (mem_univ j)⟩⟩⟩

theorem balanced_of_answer {n b l : ℕ} (hl : 2≤l) {v : Bool × Fin n} {w : Fin n → ℤ}
    (h : K2640Row.ans b l v w) : (∑ j,w j)=0 :=
  ((formula hl v w).mp ((row_eq v w).mp h)).1

theorem both_row {n b l : ℕ} (hn : 0 < n) (hl : 2 ≤ l) (w : Fin n → ℤ)
    (hz : (∑ j, w j) = 0) (hc : ∀ j, 3*(w j).natAbs ≤ 2*l) :
    (∃ a, K2640Row.ans b l (false,a) w) ∧ (∃ b', K2640Row.ans b l (true,b') w) := by
  simpa only [row_eq] using (both (b:=b) hn hl w hz hc)

theorem cap_of_interval {lo hi x : ℤ} {l : ℕ} (hx : lo ≤ x ∧ x ≤ hi)
    (hlo : 3 * lo.natAbs ≤ 2*l) (hhi : 3 * hi.natAbs ≤ 2*l) :
    3 * x.natAbs ≤ 2*l := by
  omega
end Extrema
end K2640

namespace K2640Row
open K2640 K2640.Scalar
variable {s : ℕ}
abbrev W (s : ℕ) := Fin s → ℤ
def allowed (lo hi w : W s) := ∀ j, lo j ≤ w j ∧ w j ≤ hi j
def valid (lo hi : W s) (l : ℕ) := ((∑ j,lo j) ≤ 0 ∧ 0 ≤ ∑ j,hi j) ∧
  ∀ j, lo j ≤ hi j ∧ 3*(lo j).natAbs ≤ 2*l ∧ 3*(hi j).natAbs ≤ 2*l
noncomputable def arc (w : W s) (u v : Fin s) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ j : Fin s, if (j.val+s-u.val)%s < (v.val+s-u.val)%s then w j else 0
noncomputable def dist (lo hi : W s) (u v : Fin s) := min (arc hi u v) (-arc lo v u)
noncomputable def span (lo hi : W s) : ℕ := Finset.univ.sup fun u : Fin s => Finset.univ.sup fun v : Fin s => (-(dist lo hi u v)).toNat
noncomputable def T (lo hi : W s) : Finset (Fin s) := by classical exact Finset.univ.filter fun a => ∀ u, 0 ≤ dist lo hi u a
noncomputable def S (lo hi : W s) : Finset (Fin s) := by classical exact Finset.univ.filter fun a => ∀ v, 0 ≤ dist lo hi a v
theorem service {b l : ℕ} (hs : 3 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) (lo hi : W s) (hv : valid lo hi l) :
    Serves (fun w => allowed lo hi w ∧ (∑ j,w j)=0) (ans b l) (T lo hi) (S lo hi) (dist lo hi) (span lo hi) := by
  classical
  intro A B
  have hh := (K2640Source2638_main s b l hs hb hl lo hi hv.2 hv.1.1 hv.1.2 A B).1
  change (∃ w, allowed lo hi w ∧ (∑ i,w i)=0 ∧ (∀a ∈ A, ans b l (false,a) w) ∧ ∀z ∈ B, ans b l (true,z) w) ↔
    (∀a ∈ A, ∀u,0≤dist lo hi u a) ∧ (∀z ∈ B, ∀v,0≤dist lo hi z v) ∧ ∀a ∈ A, ∀z ∈ B, (span lo hi : ℤ) ≤ dist lo hi z a at hh
  simpa only [and_assoc, Finset.subset_iff, T, S, Finset.mem_filter, Finset.mem_univ, true_and] using hh

theorem patterns {b l : ℕ} (hs : 3 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) : Patterns (@ans s b l) l := by
  apply patterns_of_raw (by omega) hl
  intro A B
  have eu : @max (Finset (Fin s)) (@Finset.instMax (Fin s) (fun a b => Classical.propDecidable (a=b))) A B = A ∪ B := by
    have e : (fun (a b : Fin s) => Classical.propDecidable (a=b)) = instDecidableEqFin s := Subsingleton.elim _ _
    rw [e]
  simpa only [ans,RawJump,MeshCriterion.normalize_ite,eu] using (K2640Source2613 s b l hs hb hl A B).1
end K2640Row

namespace K2640
namespace Worst

def Arc {s : ℕ} (w : Fin s → ℤ) (u v : Fin s) : ℤ :=
  ∑ j : Fin s, if (j.val+s-u.val)%s < (v.val+s-u.val)%s then w j else 0

def D {s} (lo hi : Fin s → ℤ) (u v : Fin s) : ℤ := min (Arc hi u v) (-Arc lo v u)

def pt {s : ℕ} (a x : Fin s) : ℤ := if x=a then 1 else 0

private theorem sumpt {s : ℕ} (a : Fin s) : (∑x,pt a x) = 1 := by
  classical
  simp [pt]

private theorem arcpt {s : ℕ} (a u v : Fin s) :
    Arc (pt a) u v = if (a.val+s-u.val)%s < (v.val+s-u.val)%s then 1 else 0 := by
  classical
  unfold Arc pt
  have re (j : Fin s) : (if (j.val+s-u.val)%s < (v.val+s-u.val)%s then
       if j=a then (1:ℤ) else 0 else 0) =
       if j=a then (if (a.val+s-u.val)%s < (v.val+s-u.val)%s then 1 else 0) else 0 := by
    by_cases h:j=a
    · subst j; simp
    · simp [h]
  simp only [re,Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem arcsub {s : ℕ} (w z : Fin s→ℤ) (u v : Fin s) :
    Arc (fun j=>w j-z j) u v = Arc w u v-Arc z u v := by
  unfold Arc
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

/-- A three-site obstruction embedded in every cycle of length at least three. -/
theorem example_row {s l : ℕ} (hs : 3≤s) (hl : 2≤l) :
    ∃ lo hi : Fin s → ℤ,
      ((∑ j,lo j)≤0 ∧ 0≤∑ j,hi j) ∧
      (∀ j, lo j ≤ hi j ∧ 3*(lo j).natAbs≤2*l ∧ 3*(hi j).natAbs≤2*l) ∧
      (∃ a, (∀ u,0≤D lo hi u a) ∧ (∀ v,0≤D lo hi a v)) ∧
      ¬ (∀ a, (∀ u,0≤D lo hi u a) ∧ (∀ v,0≤D lo hi a v)) := by
  classical
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  let c : Fin s := ⟨2,by omega⟩
  let lo := fun j=>pt b j-pt a j-pt c j
  let hi := pt b
  have hac : a≠c := by intro h; have hh := congrArg Fin.val h; change 0=2 at hh; omega
  have hab : a≠b := by intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega
  have hbc : b≠c := by intro h; have hh := congrArg Fin.val h; change 1=2 at hh; omega
  have lower (u v : Fin s) : Arc lo u v =
      (if (1+s-u.val)%s < (v.val+s-u.val)%s then 1 else 0) -
      (if (0+s-u.val)%s < (v.val+s-u.val)%s then 1 else 0) -
      (if (2+s-u.val)%s < (v.val+s-u.val)%s then 1 else 0) := by
    simp only [lo,arcsub,arcpt,a,b,c]
  have hi0 (u v : Fin s) : 0≤Arc hi u v := by
    rw [show hi = pt b from rfl,arcpt]
    split <;> decide
  have val (u j : Fin s) : (j.val+s-u.val)%s =
      if u.val ≤ j.val then j.val-u.val else j.val+s-u.val := by
    have hu :=u.isLt; have hj :=j.isLt
    split
    · rename_i h
      rw [show j.val+s-u.val=(j.val-u.val)+s by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have first (v : Fin s) : Arc lo a v ≤ 0 := by
    rw [lower]
    simp only [a, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < s),
      Nat.mod_eq_of_lt (by omega : 2 < s),Nat.mod_eq_of_lt (by omega : 0 < s),
      Nat.mod_eq_of_lt v.isLt]
    split_ifs <;> omega
  have last (u : Fin s) : Arc lo u a ≤ 0 := by
    rw [lower]
    change (if (b.val+s-u.val)%s < (a.val+s-u.val)%s then (1:ℤ) else 0) -
      (if (a.val+s-u.val)%s < (a.val+s-u.val)%s then 1 else 0) -
      (if (c.val+s-u.val)%s < (a.val+s-u.val)%s then 1 else 0) ≤ 0
    repeat rw [val]
    simp only [a,b,c]
    split_ifs <;> omega
  refine ⟨lo,hi,?_,?_,⟨a,fun u=>le_min (hi0 _ _) (by have:=first u; omega),
      fun v=>le_min (hi0 _ _) (by have:=last v; omega)⟩,?_⟩
  · simp [lo,hi,Finset.sum_sub_distrib,sumpt]
  · intro j
    by_cases ja : j=a
    · subst j
      simp [lo,hi,pt,hac,hab] <;> omega
    by_cases jb : j=b
    · subst j
      simp [lo,hi,pt,hab.symm,hbc] <;> omega
    by_cases jc : j=c
    · subst j
      simp [lo,hi,pt,hac.symm,hbc.symm] <;> omega
    · simp [lo,hi,pt,ja,jb,jc]
  · intro h
    have := (le_min_iff.mp ((h b).1 c)).2
    have one : Arc lo b c=1 := by
      rw [lower]
      change (if (b.val+s-b.val)%s < (c.val+s-b.val)%s then (1:ℤ) else 0) -
        (if (a.val+s-b.val)%s < (c.val+s-b.val)%s then 1 else 0) -
        (if (c.val+s-b.val)%s < (c.val+s-b.val)%s then 1 else 0) = 1
      repeat rw [val]
      simp only [a,b,c]
      split_ifs <;> omega
    omega

end Worst
end K2640

namespace K2640Row
open K2640 K2640.Scalar
variable {s : ℕ}

def goods (lo hi : W s) := Good (T lo hi) (S lo hi)
def clash (lo hi : W s) := ∃ a z, (∀ u,0 ≤ dist lo hi u a) ∧ (∀ v,0 ≤ dist lo hi z v) ∧ dist lo hi z a < (span lo hi : ℤ)
def hard (lo hi : W s) (l : ℕ) :=
  ((∃ a, (∀ u,0 ≤ dist lo hi u a) ∧ ∀ v,0 ≤ dist lo hi a v) ∧ ¬∀ a, (∀ u,0 ≤ dist lo hi u a) ∧ ∀ v,0 ≤ dist lo hi a v) ∨
  (l=2 ∧ (∃ x, ¬ (∀ u,0 ≤ dist lo hi u x) ∧ ¬ (∀ v,0 ≤ dist lo hi x v)) ∧
    ∃ a z, (∀u,0 ≤ dist lo hi u a) ∧ (∀v,0 ≤ dist lo hi z v) ∧ ((a.val+1)%s=z.val ∨ (z.val+1)%s=a.val))

theorem packs {b l : ℕ} (hs : 3 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) (lo hi : W s) (hv : valid lo hi l) :
    (∀ c, goods lo hi c ↔ ∃ w, allowed lo hi w ∧ ans b l c w) ∧
    Local (allowed lo hi) (ans b l) (goods lo hi) (clash lo hi) ∧
    Local (fun _ => True) (ans b l) (goods lo hi) (hard lo hi l) := by
  classical
  have h := service (b:=b) hs hb hl lo hi hv
  obtain ⟨w,⟨hw,hz⟩,_⟩ := (h ∅ ∅).mpr (by simp)
  obtain ⟨⟨a,ha⟩,⟨z,hzz⟩⟩ := Extrema.both_row (b:=b) (by omega) hl w hz
    (fun i => Extrema.cap_of_interval (hw i) (hv.2 i).2.1 (hv.2 i).2.2)
  have hT : (T lo hi).Nonempty := ⟨a, safe_of_ok h ⟨hw,hz⟩ (false,a) ha⟩
  have hS : (S lo hi).Nonempty := ⟨z, safe_of_ok h ⟨hw,hz⟩ (true,z) hzz⟩
  have tight (w : W s) (hw : allowed lo hi w) (c : Bool × Fin s) (ha : ans b l c w) :=
    And.intro hw (Extrema.balanced_of_answer hl ha)
  have hCB : Clash (T lo hi) (S lo hi) (dist lo hi) (span lo hi) ↔ clash lo hi := by
    simp only [Clash,clash,T,S,Finset.mem_filter,Finset.mem_univ,true_and]; grind
  have hHB : Hard (T lo hi) (S lo hi) l ↔ hard lo hi l := by
    simp only [Hard,hard,Adj,T,S,Finset.mem_filter,Finset.mem_univ,true_and]; grind
  refine ⟨?_,(propext hCB) ▸ menu h hT (fun _ hw => hw.1) tight, (propext hHB) ▸ free h hT hS (patterns hs hb hl)⟩
  intro c
  obtain ⟨x,y,hx,hy,hu⟩ := two h
  exact ⟨fun hc => ((hu c).mp hc).elim (fun h => ⟨x,hx.1,h⟩) (fun h => ⟨y,hy.1,h⟩),
    fun ⟨w,hw,ha⟩ => safe_of_ok h (tight w hw c ha) c ha⟩

theorem worst {l : ℕ} (hs : 3≤s) (hl : 2≤l) : ∃ lo hi : W s, valid lo hi l ∧ hard lo hi l := by
  classical
  obtain ⟨lo,hi,hz,hb,ha,hn⟩ := Worst.example_row hs hl
  have eq (u v : Fin s) : dist lo hi u v = Worst.D lo hi u v := by
    simp only [dist,Worst.D,arc,Worst.Arc,MeshCriterion.normalize_ite]
  refine ⟨lo,hi,⟨hz,hb⟩,Or.inl ?_⟩
  simpa only [eq] using And.intro ha hn
end K2640Row

namespace K2640P
open Finset MeshCriterion MeshCriterion.General MeshCriterion.Several
variable {m : ℕ} (n : Fin m → ℕ)

def offset (i : Fin m) := ∑ j ∈ univ.filter (fun t : Fin m => t < i), n j
theorem offset_le (i : Fin m) : offset n i + n i ≤ ∑ j,n j := by
  classical
  let A := univ.filter (fun t : Fin m => t < i)
  have ni : i ∉ A := by simp [A]
  have h := sum_le_sum_of_subset_of_nonneg (show insert i A ⊆ univ from subset_univ _) (by intros; exact Nat.zero_le _ : ∀ j ∈ (univ : Finset (Fin m)), j ∉ insert i A → 0 ≤ n j)
  rw [sum_insert ni, Nat.add_comm] at h
  exact h
theorem offset_next {i j : Fin m} (hij : i<j) : offset n i + n i ≤ offset n j := by
  classical
  let A := univ.filter (fun t : Fin m => t < i)
  have ni : i ∉ A := by simp [A]
  have sub : insert i A ⊆ univ.filter (fun t : Fin m => t < j) := by
    intro t ht; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp ht with rfl | h
    · exact hij
    · exact lt_trans (mem_filter.mp h).2 hij
  have h := sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _ : ∀ j' ∈ univ.filter (fun t : Fin m => t < j), j' ∉ insert i A → 0 ≤ n j')
  rw [sum_insert ni, Nat.add_comm] at h
  exact h

def coord (i : Fin m) (x : Fin (n i)) : Fin (∑j,n j) :=
  ⟨offset n i+x.val, by have := offset_le n i; have := x.isLt; omega⟩
def emb (i : Fin m) (x : Cell (n i)) : Cell (∑j,n j) := (coord n i x.1,coord n i x.2)
theorem coord_lt {i j : Fin m} (h : i<j) (x : Fin (n i)) (y : Fin (n j)) : coord n i x < coord n j y := by
  change offset n i+x.val < offset n j+y.val
  have := offset_next n h; have := x.isLt; omega
theorem coord_inj (i : Fin m) {x y : Fin (n i)} : coord n i x=coord n i y ↔ x=y := by
  simp [coord,Fin.ext_iff]
theorem emb_inj (i : Fin m) {x y : Cell (n i)} : emb n i x = emb n i y ↔ x=y := by
  simp [emb, Prod.ext_iff,coord_inj]
theorem before_emb {i j : Fin m} {x : Cell (n i)} {y : Cell (n j)} (h : Before (emb n i x) (emb n j y)) : i=j := by
  rcases lt_trichotomy i j with hj|hj|hj
  · exact False.elim ((not_lt_of_ge h.2) (coord_lt n hj x.2 y.2))
  · exact hj
  · exact False.elim ((not_lt_of_ge h.1) (coord_lt n hj y.1 x.1))
theorem before_same (i : Fin m) (x y : Cell (n i)) : Before (emb n i x) (emb n i y) ↔ Before x y := by
  change (offset n i + x.1.val ≤ offset n i+y.1.val ∧ offset n i+y.2.val ≤ offset n i+x.2.val) ↔ _
  simp only [Nat.add_le_add_iff_left]; rfl

def pos {s : ℕ} (v : Bool × Fin s) (j : Fin s) : Cell s :=
  let r := (j.val+s-v.2.val)%s
  let k := if v.1 then s-1-r else r
  have hr : r<s := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
  have hk : k<s := by dsimp [k]; split <;> omega
  (⟨k,hk⟩,⟨s-1-k,by omega⟩)
def single {s : ℕ} (v : Bool × Fin s) (w : Fin s→ℤ) (h : Cell s) : ℤ :=
  ∑ j, if h=pos v j then w j else 0
def answer {s : ℕ} (b l : ℕ) (v : Bool × Fin s) (w : Fin s→ℤ) : Prop := possible b l (single v w)
def many (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) (h : Cell (∑j,n j)) : ℤ :=
  ∑ i,∑ j, if h=emb n i (pos (c i) j) then w i j else 0
def answers (b l : ℕ) (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) : Prop := possible b l (many n c w)

theorem pos_eqs {s : ℕ} (v : Bool × Fin s) (j : Fin s) : (pos v j).2.val=s-1-(pos v j).1.val := rfl
theorem single_sep {s : ℕ} (v : Bool × Fin s) (w : Fin s→ℤ) : Separate (single v w) := by
  classical
  have diag (x : Cell s) (hx : single v w x≠0) : x.2.val=s-1-x.1.val := by
    by_contra! hn
    apply hx
    apply sum_eq_zero; intro j _
    split_ifs with heq
    · subst x; exact False.elim (hn (pos_eqs v j))
    · rfl
  intro x y hx hy hne
  have dx:=diag x hx; have dy:=diag y hy; have bx:=x.1.isLt; have by':=y.1.isLt
  constructor
  · intro eq; apply hne; apply Prod.ext eq; apply Fin.ext; simpa [eq] using dx.trans (by simpa [eq] using dy.symm)
  · intro eq; apply hne; apply Prod.ext _ eq; apply Fin.ext
    have := congrArg Fin.val eq; omega

theorem emb_ne {i j : Fin m} (hne : i≠j) (x : Cell (n i)) (y : Cell (n j)) : emb n i x ≠ emb n j y := by
  intro h; exact hne (before_emb n (i:=i) (j:=j) (x:=x) (y:=y) (by rw [h]; exact ⟨le_rfl,le_rfl⟩))
theorem many_emb (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) (i) (x : Cell (n i)) :
    many n c w (emb n i x)=single (c i) (w i) x := by
  classical
  unfold many
  rw [sum_eq_single i]
  · simp [single,emb_inj]
  · intro j _ hj; simp [emb_ne n (Ne.symm hj)]
  · simp
theorem many_supp (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) {x} (hx : many n c w x≠0) :
    ∃ i y, x=emb n i y := by
  by_contra! hn; apply hx; unfold many
  apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _; simp [hn i]
theorem many_sep (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) : Separate (many n c w) := by
  intro x y hx hy hxy
  obtain ⟨i,x',rfl⟩:=many_supp n c w hx
  obtain ⟨j,y',rfl⟩:=many_supp n c w hy
  rcases lt_trichotomy i j with hh|rfl|hh
  · exact ⟨(coord_lt n hh x'.1 y'.1).ne,(coord_lt n hh x'.2 y'.2).ne⟩
  · rw [many_emb] at hx hy
    have h := single_sep (c i) (w i) x' y' hx hy (by exact fun he=>hxy (he ▸ rfl))
    exact ⟨fun e=>h.1 ((coord_inj n i).mp e),fun e=>h.2 ((coord_inj n i).mp e)⟩
  · exact ⟨(coord_lt n hh y'.1 x'.1).ne',(coord_lt n hh y'.2 x'.2).ne'⟩

def slice (i : Fin m) (I : Finset (Cell (∑j,n j))) : Finset (Cell (n i)) := univ.filter fun x => emb n i x ∈ I
@[simp] theorem mem_slice (i : Fin m) (I : Finset (Cell (∑j,n j))) (x) : x ∈ slice n i I ↔ emb n i x ∈ I := by simp [slice]
theorem sum_lumps {α β : Type} [DecidableEq α] [Fintype β] (I : Finset α) (e : β → α) (a : β → ℤ) :
    (∑ x ∈ I, ∑ j, if x=e j then a j else 0) = ∑ j, if e j ∈ I then a j else 0 := by
  rw [sum_comm]; simp
theorem sum_slices (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) (I : Finset (Cell (∑j,n j))) :
    (∑ x ∈ I, many n c w x)=∑ i, ∑ x ∈ slice n i I, single (c i) (w i) x := by
  unfold many single
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_lumps, sum_lumps]; simp
theorem all_slices (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) :
    (∑ x, many n c w x)=∑ i, ∑ x, single (c i) (w i) x := by
  simpa [slice] using sum_slices n c w univ
def closed {s : ℕ} (I : Finset (Cell s)) := ∀ x∈I, ∀ y, Before y x → y∈I
theorem slice_closed (i : Fin m) {I : Finset (Cell (∑j,n j))} (h : closed I) : closed (slice n i I) := by
  intro x hx y hy; exact (mem_slice n i I y).mpr (h _ ((mem_slice n i I x).mp hx) _ ((before_same n i y x).mpr hy))
noncomputable def liftCut (i : Fin m) (I : Finset (Cell (n i))) : Finset (Cell (∑j,n j)) := by
  classical
  exact univ.filter fun x => ∃ y ∈ I, Before x (emb n i y)
theorem lift_closed (i : Fin m) (I : Finset (Cell (n i))) : closed (liftCut n i I) := by
  classical
  intro x hx y h; change x ∈ univ.filter (fun z => ∃ q ∈ I, Before z (emb n i q)) at hx
  change y ∈ univ.filter (fun z => ∃ q ∈ I, Before z (emb n i q))
  obtain ⟨z,hz,hz'⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,z,hz,le_trans h.1 hz'.1,le_trans hz'.2 h.2⟩
theorem slice_lift_same (i : Fin m) (I : Finset (Cell (n i))) (hI : closed I) : slice n i (liftCut n i I) = I := by
  classical
  ext x; rw [mem_slice, liftCut, mem_filter]; simp only [mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,h⟩; exact hI y hy x ((before_same n i x y).mp h)
  · intro hx; exact ⟨x,hx,le_rfl,le_rfl⟩
theorem slice_lift_ne {i j : Fin m} (hne : j ≠ i) (I : Finset (Cell (n i))) : slice n j (liftCut n i I) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr; intro x hx
  have hh := (mem_slice n j _ _).mp hx
  simp only [liftCut, mem_filter, mem_univ, true_and] at hh
  obtain ⟨y,_,hb⟩ := hh
  exact hne (before_emb n hb)
theorem sum_lift (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ)
    (i : Fin m) {I : Finset (Cell (n i))} (hI : closed I) :
    (∑ x ∈ liftCut n i I, many n c w x) = ∑ x ∈ I,single (c i) (w i) x := by
  rw [sum_slices,sum_eq_single i]
  · rw [slice_lift_same n i I hI]
  · intro j _ hj; rw [slice_lift_ne n hj,sum_empty]
  · simp

theorem factors (b l : ℕ) (_hm : 0 < m) (_hb : 0 < b) (hl : 2 ≤ l) (_hn : ∀ i,3 ≤ n i)
    (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) :
    answers n b l c w ↔ ∀ i, answer b l (c i) (w i) := by
  unfold answers answer
  rw [characterization hl _ (many_sep n c w)]
  simp_rw [characterization hl _ (single_sep _ _)]
  constructor
  · rintro ⟨total,cap,cuts⟩
    have cut (i : Fin m) (I : Finset (Cell (n i))) (hI : closed I) : (∑ x ∈ I,single (c i) (w i) x)≤0 := by
      rw [← sum_lift n c w i hI]; exact cuts _ (lift_closed n i I)
    have nonpos (i : Fin m) : ∑ x,single (c i) (w i) x ≤ 0 := cut i univ (fun _ _ _ _ => mem_univ _)
    have z : ∀ i : Fin m, ∑ x, single (c i) (w i) x = 0 := by
      have eq := (all_slices n c w).symm.trans total
      exact fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp eq i (mem_univ i)
    intro i; refine ⟨z i,fun x => ?_,cut i⟩
    simpa [many_emb] using cap (emb n i x)
  · intro h
    refine ⟨?_,?_,?_⟩
    · rw [all_slices]; exact sum_eq_zero (fun i _ => (h i).1)
    · intro x; by_cases hx : many n c w x = 0
      · simp [hx]
      · obtain ⟨i,y,rfl⟩ := many_supp n c w hx
        rw [many_emb]; exact (h i).2.1 y
    · intro I hI; rw [sum_slices]; exact sum_nonpos (fun i _ => (h i).2.2 _ (slice_closed n i hI))

theorem balance {s : ℕ} (b l : ℕ) (_hs : 3≤s) (_hb : 0<b) (hl : 2≤l) (v : Bool × Fin s) (w : Fin s→ℤ) (hw : answer b l v w) :
    ∑ j,w j=0 := by
  have ht := ((characterization hl _ (single_sep v w)).mp hw).1
  unfold single at ht
  rw [sum_lumps] at ht
  simpa using ht
end K2640P

namespace K2640P
open Finset MeshCriterion MeshCriterion.General MeshCriterion.Several
noncomputable def raw {m : ℕ} (n : Fin m → ℕ) (b l : ℕ) :
    ((i : Fin m) → Bool × Fin (n i)) → ((i : Fin m) → Fin (n i) → ℤ) → Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin m
  let s := ∑ a : I, n a
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let offset := fun (a : I) => ∑ i ∈ (Finset.univ.filter (fun t : I => t < a)), n i
  let layout := (i : I) → Bool × Fin (n i)
  let W := (i : I) → Fin (n i) → ℤ
  let answers := fun (c : layout) (w : W) => fits (fun h =>
    ∑ i : I, ∑ j : Fin (n i),
      let r := (j.val + n i - (c i).2.val) % n i
      let k := if (c i).1 then n i - 1 - r else r
      if h.1.val = offset i + k ∧ h.2.val = offset i + (n i - 1 - k) then w i j else 0)
  answers

theorem realRow {s : ℕ} (b l : ℕ) (v : Bool × Fin s) (w : Fin s → ℤ) : K2640Row.ans b l v w ↔ answer b l v w := by
  simp only [K2640Row.ans,answer,possible,single,pos,Prod.ext_iff,Fin.ext_iff,legal,mesh,rim,circ,east,north,path,step,normalize_ite]
theorem normFilter {m : ℕ} (a : Fin m) :
    @Finset.filter (Fin m) (fun x => x < a) (fun _ => Classical.propDecidable _) univ = univ.filter (fun x => x < a) := by congr
theorem realGlobal {m : ℕ} (n : Fin m → ℕ) (b l : ℕ) (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m) → Fin (n i) → ℤ) :
    raw n b l c w ↔ answers n b l c w := by
  simp only [raw,answers,possible,many,emb,coord,offset,normFilter,pos,Prod.ext_iff,Fin.ext_iff,legal,mesh,rim,circ,east,north,path,step,normalize_ite]
theorem realFactors {m : ℕ} (n : Fin m → ℕ) (b l : ℕ) (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (hn : ∀ i,3 ≤ n i)
    (c : (i : Fin m) → Bool × Fin (n i)) (w : (i : Fin m)→Fin (n i)→ℤ) :
    raw n b l c w ↔ ∀ i, K2640Row.ans b l (c i) (w i) := by
  simp only [realGlobal,realRow]; exact factors n b l hm hb hl hn c w
theorem realBalance {s : ℕ} (b l : ℕ) (hs : 3≤s) (hb : 0<b) (hl : 2≤l) (v : Bool × Fin s) (w : Fin s→ℤ) (hw : K2640Row.ans b l v w) :
    ∑ j,w j=0 := balance b l hs hb hl v w ((realRow _ _ _ _).mp hw)
end K2640P

namespace K2640P
variable {m : ℕ} (n : Fin m → ℕ)
abbrev Weight (i : Fin m) := Fin (n i) → ℤ
abbrev Place (i : Fin m) := Bool × Fin (n i)
def inBox {n : Fin m → ℕ} (lo hi w : (i : Fin m) → Weight n i) := ∀ i j, lo i j ≤ w i j ∧ w i j ≤ hi i j
def coversRaw (b l : ℕ) (lo hi : (i : Fin m) → Weight n i) (q : ℕ) (f : Fin q → (i : Fin m) → Weight n i) :=
  ∀ c : (i : Fin m) → Place n i, (∃ w, inBox lo hi w ∧ raw n b l c w) ↔ ∃ t, raw n b l c (f t)

theorem product (b l : ℕ) (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (hn : ∀ i, 3 ≤ n i)
    (lo hi : (i : Fin m) → Weight n i) (R : (i : Fin m) → Place n i → Prop)
    (hR : ∀ i c, R i c ↔ ∃ w : Weight n i, (∀ j,lo i j ≤ w j ∧ w j ≤ hi i j) ∧ K2640Row.ans b l c w)
    (allow : (i : Fin m) → Weight n i → Prop) (bad : Fin m → Prop) [DecidablePred bad]
    (h : ∀ i, K2640.Local (allow i) (K2640Row.ans b l) (R i) (bad i)) (q : ℕ) :
    (∃ f : Fin q → (i : Fin m) → Weight n i, (∀ t i, allow i (f t i)) ∧ coversRaw n b l lo hi q f) ↔
    2^(Finset.univ.filter bad).card ≤ q := by
  classical
  have menu (c : (i : Fin m) → Place n i) :
      (∃ w, inBox lo hi w ∧ raw n b l c w) ↔ ∀ i, R i (c i) := by
    constructor
    · rintro ⟨w,box,phy⟩ i
      exact (hR i (c i)).mpr ⟨w i,box i,(realFactors n b l hm hb hl hn c w).mp phy i⟩
    · intro hr
      choose w box phy using fun i => (hR i (c i)).mp (hr i)
      exact ⟨w,box,(realFactors n b l hm hb hl hn c w).mpr phy⟩
  have cover (f : Fin q → (i : Fin m) → Weight n i) :
      coversRaw n b l lo hi q f ↔ ∀ c : (i : Fin m) → Place n i,
        (∀ i, R i (c i)) ↔ ∃ t, ∀ i, K2640Row.ans b l (c i) (f t i) := by
    simp only [coversRaw,menu]
    simp only [realFactors n b l hm hb hl hn]
  simp only [cover]
  exact K2640.tensor allow (fun _ => K2640Row.ans b l) R bad h q

theorem bounded (b l : ℕ) (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (hn : ∀ i, 3 ≤ n i)
    (lo hi : (i : Fin m) → Weight n i) (R : (i : Fin m) → Place n i → Prop)
    (hR : ∀ i c, R i c ↔ ∃ w : Weight n i, (∀ j,lo i j ≤ w j ∧ w j ≤ hi i j) ∧ K2640Row.ans b l c w)
    (bad : Fin m → Prop) [DecidablePred bad]
    (h : ∀ i, K2640.Local (fun w : Weight n i => ∀ j,lo i j ≤ w j ∧ w j ≤ hi i j) (K2640Row.ans b l) (R i) (bad i)) (q : ℕ) :
    (∃ f : Fin q → (i : Fin m) → Weight n i, (∀ t, inBox lo hi (f t)) ∧ coversRaw n b l lo hi q f) ↔
    2^(Finset.univ.filter bad).card ≤ q := product n b l hm hb hl hn lo hi R hR _ bad h q

theorem unrestricted (b l : ℕ) (hm : 0 < m) (hb : 0 < b) (hl : 2 ≤ l) (hn : ∀ i, 3 ≤ n i)
    (lo hi : (i : Fin m) → Weight n i) (R : (i : Fin m) → Place n i → Prop)
    (hR : ∀ i c, R i c ↔ ∃ w : Weight n i, (∀ j,lo i j ≤ w j ∧ w j ≤ hi i j) ∧ K2640Row.ans b l c w)
    (bad : Fin m → Prop) [DecidablePred bad]
    (h : ∀ i, K2640.Local (fun _ : Weight n i => True) (K2640Row.ans b l) (R i) (bad i)) (q : ℕ) :
    (∃ f : Fin q → (i : Fin m) → Weight n i, coversRaw n b l lo hi q f) ↔
    2^(Finset.univ.filter bad).card ≤ q := by
  simpa only [implies_true,true_and] using product n b l hm hb hl hn lo hi R hR (fun _ _ => True) bad h q
end K2640P

namespace K2640Main
open K2640Row K2640P
variable {m : ℕ}
abbrev Fam (n : Fin m → ℕ) := (i : Fin m) → K2640Row.W (n i)
theorem complete (n : Fin m → ℕ) (b l : ℕ) (hm : 0<m) (hb : 0<b) (hl : 2≤l)
    (hn : ∀ i,3≤n i) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∀ lo hi : Fam n, (∀i,valid (lo i) (hi i) l) → ∀ q : ℕ,
      ((∃ f : Fin q → Fam n, (∀j i, allowed (lo i) (hi i) (f j i)) ∧ coversRaw n b l lo hi q f) ↔
        2 ^ (Finset.univ.filter (fun i => clash (lo i) (hi i))).card ≤ q) ∧
      ((∃ f : Fin q → Fam n, coversRaw n b l lo hi q f) ↔
        2 ^ (Finset.univ.filter (fun i => hard (lo i) (hi i) l)).card ≤ q)) ∧
    (∀ q : ℕ, (∀ lo hi : Fam n, (∀i,valid (lo i) (hi i) l) → ∃ f : Fin q → Fam n, coversRaw n b l lo hi q f) ↔ 2^m ≤ q) := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have base (lo hi : Fam n) (hv : ∀ i, valid (lo i) (hi i) l) (q : ℕ) := by
    let rs := fun i => goods (lo i) (hi i)
    have hp (i) := packs (hn i) hb hl (lo i) (hi i) (hv i)
    have bounded := product n b l hm hb hl hn lo hi rs (fun i => (hp i).1)
      (fun i => allowed (lo i) (hi i)) (fun i => clash (lo i) (hi i)) (fun i => (hp i).2.1) q
    have free := product n b l hm hb hl hn lo hi rs (fun i => (hp i).1)
      (fun _ _ => True) (fun i => hard (lo i) (hi i) l) (fun i => (hp i).2.2) q
    exact And.intro bounded (show (∃ f : Fin q → Fam n, coversRaw n b l lo hi q f) ↔
        2 ^ (Finset.univ.filter (fun i => hard (lo i) (hi i) l)).card ≤ q from by simpa using free)
  refine ⟨base,?_⟩
  intro q
  constructor
  · intro hall
    choose lo hi hv hh using fun i => worst (hn i) hl
    have bound := ((base lo hi hv q).2).mp (hall lo hi hv)
    have eq : (Finset.univ.filter (fun i => hard (lo i) (hi i) l)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh i⟩
    simpa [eq] using bound
  · intro bound lo hi hv
    apply (base lo hi hv q).2.mpr
    apply le_trans _ bound
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    simpa using (Finset.card_le_univ (Finset.univ.filter fun i => hard (lo i) (hi i) l))
end K2640Main
end PEqualNP.Outside.L_lib_2640_aux

open PEqualNP.Outside.L_lib_2640_aux

theorem PEqualNP.Outside.L_lib_2640 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m b l : ℕ, 0 < m → 0 < b → 2 ≤ l →
  let I := Fin m
  ∀ n : I → ℕ, (∀ a, 3 ≤ n a) →
  let s := ∑ a : I, n a
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let offset := fun (a : I) => ∑ i ∈ (Finset.univ.filter (fun t : I => t < a)), n i
  let layout := (i : I) → Bool × Fin (n i)
  let W := (i : I) → Fin (n i) → ℤ
  let answers := fun (c : layout) (w : W) => fits (fun h =>
    ∑ i : I, ∑ j : Fin (n i),
      let r := (j.val + n i - (c i).2.val) % n i
      let k := if (c i).1 then n i - 1 - r else r
      if h.1.val = offset i + k ∧ h.2.val = offset i + (n i - 1 - k) then w i j else 0)
  let arc := fun (w : W) (i : I) (u v : Fin (n i)) => ∑ j : Fin (n i),
    if (j.val+n i-u.val) % n i < (v.val+n i-u.val) % n i then w i j else 0
  let valid := fun (lo hi : W) => ∀ i, ((∑ j, lo i j) ≤ 0 ∧ 0 ≤ ∑ j, hi i j) ∧
    ∀ j, lo i j ≤ hi i j ∧ 3*(lo i j).natAbs ≤ 2*l ∧ 3*(hi i j).natAbs ≤ 2*l
  let ok := fun (lo hi w : W) => ∀ i j, lo i j ≤ w i j ∧ w i j ≤ hi i j
  let covers := fun (lo hi : W) (q : ℕ) (f : Fin q → W) => ∀ c : layout,
    (∃ w : W, ok lo hi w ∧ answers c w) ↔ ∃ t, answers c (f t)
  (∀ lo hi : W, valid lo hi →
    let dist := fun (i : I) (u v : Fin (n i)) => min (arc hi i u v) (-arc lo i v u)
    let top := fun i a => ∀ u, 0 ≤ dist i u a
    let bot := fun i b' => ∀ v, 0 ≤ dist i b' v
    let span := fun i => Finset.univ.sup fun u : Fin (n i) =>
      Finset.univ.sup fun v : Fin (n i) => (-(dist i u v)).toNat
    let clash := fun i => ∃ a b', top i a ∧ bot i b' ∧ dist i b' a < (span i : ℤ)
    let hard := fun i =>
      (∃ a, top i a ∧ bot i a) ∧ ¬ (∀ a, top i a ∧ bot i a) ∨
      (l = 2 ∧ (∃ x, ¬ top i x ∧ ¬ bot i x) ∧ ∃ a b', top i a ∧ bot i b' ∧
        ((a.val+1) % n i = b'.val ∨ (b'.val+1) % n i = a.val))
    ∀ q : ℕ,
      ((∃ f : Fin q → W, (∀ t, ok lo hi (f t)) ∧ covers lo hi q f) ↔
        2^(Finset.univ.filter clash).card ≤ q) ∧
      ((∃ f : Fin q → W, covers lo hi q f) ↔ 2^(Finset.univ.filter hard).card ≤ q)) ∧
    ∀ q : ℕ, (∀ lo hi : W, valid lo hi → ∃ f : Fin q → W, covers lo hi q f) ↔ 2^m ≤ q := by
  intro m b l hm hb hl I n hn
  exact K2640Main.complete n b l hm hb hl hn
